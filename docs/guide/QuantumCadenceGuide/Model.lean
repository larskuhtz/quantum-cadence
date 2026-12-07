/-
`{model "file" "header" …}` — Veil commands quoted from a model file by their
header.

What the modeller wrote in a Veil `action`, `safety` or `relation` is the
command, not the declarations Veil generates from it, so a name-based element
would show the wrong thing; this one reads the file. Each header must begin
exactly one line of the file (column 0, outside comments, not followed by a
character that continues a name: `action vote` does not match
`action vote1`). The quotation is the `/-- … -/` comment directly in front,
rendered as prose, and the command itself, to its matching `}` when its first
bracket-level `{` ends a line, otherwise to the line before the next blank
line or line in column 0 ([Source.lean](Source.lean), `commandEnd`). A header
that matches no line, or several, fails the build. Under the quotation, a line
links the source on GitHub and, for a command the model explorer has a card
for, that card (`explorerLink` below).

    {model "QuantumCadence/QChorus.lean" "action vote"}
    {model "QuantumCadence/Coda.lean" "safety [agreement]" "safety [obligation]"}

`{explorer "qchorus"}[text]` links chapter prose to a page of the explorer,
`{explorer "qchorus" "action-vote"}[text]` to a card on it.
-/
import VersoManual
import QuantumCadenceGuide.Source
import QuantumCadenceGuide.Blocks
import QuantumCadenceGuide.Decl

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre Manual

namespace QuantumCadenceGuide

structure ModelConfig where
  file : String
  headers : List String

/-! ## Links into the model explorer

The model explorer ([explorer.py](../../../scripts/explorer.py)) renders each
model file as one page under `explorer/` beside the guide, with one card per
command. A quoted command links to its card when the explorer has one. The
card's id is a function of the command's kind and name, computed here from
the header and by `anchor` in the script; the script's site check fails the
guide build on a link whose page or id does not exist. -/

/-- The explorer's page for a model file (`MODELS` in the script). -/
def explorerPage : String → Option String
  | "QuantumCadence/QChorus.lean" => some "qchorus.html"
  | "QuantumCadence/Coda.lean" => some "coda.html"
  | "QuantumCadence/Gate.lean" => some "gate.html"
  | "QuantumCadence/Glue.lean" => some "glue.html"
  | _ => none

/-- The id of a command's card, from its header: `action vote` is
`action-vote`, `relation msg_vote` is `row-msg_vote`, `safety [agreement]` is
`safety-agreement`. `none` for a kind without cards (`invariant`). -/
def explorerAnchor (header : String) : Option String :=
  let ws := (header.splitOn " ").filter (fun w => !w.isEmpty)
  let nameOf (w : String) : String :=
    String.ofList (w.toList.takeWhile fun c => c != '(' && c != ':' && c != '{')
  let bracketed (w : String) : Option String :=
    match w.toList with
    | '[' :: rest =>
      if rest.getLast? == some ']' && rest.length > 1 then some (String.ofList rest.dropLast)
      else none
    | _ => none
  let rowKinds := ["relation", "individual", "function"]
  match ws with
  | "action" :: n :: _ => some ("action-" ++ nameOf n)
  | "immutable" :: k :: n :: _ => if rowKinds.contains k then some ("config-" ++ nameOf n) else none
  | "ghost" :: "relation" :: n :: _ => some ("ghost-" ++ nameOf n)
  | "type" :: n :: _ => some ("sort-" ++ nameOf n)
  | "instantiate" :: n :: _ => some ("instance-" ++ nameOf n)
  | "safety" :: n :: _ => (bracketed n).map ("safety-" ++ ·)
  | "step_property" :: n :: _ => (bracketed n).map ("step-" ++ ·)
  | "assumption" :: n :: _ => (bracketed n).map ("assumption-" ++ ·)
  | "sat" :: "trace" :: n :: _ => (bracketed n).map ("run-" ++ ·)
  | k :: n :: _ => if rowKinds.contains k then some ("row-" ++ nameOf n) else none
  | _ => none

/-- The explorer link of a quoted command, as HTML, or nothing. The site's
pages carry a `<base href>` at the site's root, so the path is relative to
it. -/
def explorerLink (file header : String) : String :=
  match explorerPage file, explorerAnchor header with
  | some p, some a => " · <a href=\"" ++ esc ("explorer/" ++ p ++ "#" ++ a) ++ "\">Explorer</a>"
  | _, _ => ""

instance : FromArgs ModelConfig DocElabM :=
  ⟨ModelConfig.mk <$> .positional `file .string <*> .many (.positional `header .string)⟩

/-- `{model "QuantumCadence/QChorus.lean" "action vote"}` — the command of the
file that begins with the header, with its doc comment; several headers quote
several commands in one block, in the order given. -/
@[block_command]
def model : BlockCommandOf ModelConfig
  | ⟨file, headers⟩ => do
    if headers.isEmpty then
      throwError "name at least one command: {"{"}model \"{file}\" \"action vote\"}"
    unless file.startsWith "QuantumCadence/" do
      throwError "`{file}` is not a file of the development (QuantumCadence/…)"
    let f ← SourceFile.load file
    let ref ← guideRef
    let mut items : Array Term := #[]
    for h in headers do
      let c ← match findCommand f h with
        | .ok c => pure c
        | .error e => throwError e
      if let some d := c.doc then
        items := items ++ (← markdownBlocks file d)
      items := items.push (← codeBlock c.code)
      let url := blobUrl ref file (c.docLine, c.endLine)
      items := items.push (← htmlBlock
        s!"<div class=\"qg-line\">Source: <a href=\"{esc url}\">{esc (rangeText file c.docLine c.endLine)}</a>{explorerLink file h}</div>")
    wrapBlocks "qg-decl qg-model" items

structure ExplorerConfig where
  page : String
  anchors : List String

instance : FromArgs ExplorerConfig DocElabM :=
  ⟨ExplorerConfig.mk <$> .positional `page .string <*> .many (.positional `anchor .string)⟩

/-- `{explorer "qchorus"}[text]` — `text` linked to a page of the model
explorer: `"index"`, or a model's page (`"qchorus"`, `"coda"`, `"gate"`,
`"glue"`), optionally at
a card, `{explorer "qchorus" "action-vote"}[text]`. An unknown page fails
here; an id the page does not have fails the script's site check. -/
@[role]
def explorer : RoleExpanderOf ExplorerConfig
  | ⟨page, anchors⟩, inls => do
    unless ["index", "qchorus", "coda", "gate", "glue"].contains page do
      throwError "`{page}` is not a page of the model explorer (index, qchorus, coda, gate, glue)"
    let frag ← match anchors with
      | [] => pure ""
      | [a] => pure ("#" ++ a)
      | _ => throwError "at most one anchor: {"{"}explorer \"{page}\" \"action-vote\"}[text]"
    if inls.isEmpty then
      throwError "give the link's text: {"{"}explorer \"{page}\"}[text]"
    let url := "explorer/" ++ page ++ ".html" ++ frag
    let content ← inls.mapM elabInline
    ``(Verso.Doc.Inline.link #[$content,*] $(quote url))

end QuantumCadenceGuide
