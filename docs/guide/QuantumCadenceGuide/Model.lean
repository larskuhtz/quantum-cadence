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
that matches no line, or several, fails the build.

    {model "QuantumCadence/QChorus.lean" "action vote"}
    {model "QuantumCadence/Coda.lean" "safety [agreement]" "safety [obligation]"}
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
        s!"<div class=\"qg-line\">Source: <a href=\"{esc url}\">{esc (rangeText file c.docLine c.endLine)}</a></div>")
    wrapBlocks "qg-decl qg-model" items

end QuantumCadenceGuide
