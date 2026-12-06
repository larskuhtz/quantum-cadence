/-
The elements that show declarations of the development, resolved in the
compiled environment, so a renamed or removed declaration fails the guide's
build:

* `{decl}` — an inline name, linked to its source on GitHub;
* `{claim X}` — a theorem or instance-valued definition as an auditor meets
  it: its doc comment, its statement as written in the source, the axioms the
  kernel found (the build fails on any beyond Lean's standard three), the full
  signature collapsed, and the source link;
* `{defn X}` — a definition whose body is the point (a premise, an
  observable, a structure, a class): its doc comment, its whole source text,
  the axioms if it uses any, and the source link. It also quotes a
  definition of Veil that the statements use, from lake's checkout, linked to
  Veil's repository at the pinned revision;
* `{src}` — an inline link to a file of the repository on GitHub, checked to
  exist.

The source text is read from the file at the declaration's range
([Source.lean](Source.lean) says how the statement's end is found).
-/
import VersoManual
import QuantumCadenceGuide.Source
import QuantumCadenceGuide.Blocks

open Lean Elab Meta
open Verso Doc Elab ArgParse
open Verso.Genre Manual
open SubVerso.Highlighting

namespace QuantumCadenceGuide

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The GitHub address of `n`'s source, with its line range; `none` for a
declaration outside this development (Lean's, Mathlib's, Veil's). -/
def declUrl? (n : Name) : DocElabM (Option String) := do
  let some m := moduleOf (← getEnv) n | return none
  unless (`QuantumCadence).isPrefixOf m do return none
  let lines := (← findDeclarationRanges? n).map fun r => (r.range.pos.line, r.range.endPos.line)
  return some (blobUrl (← guideRef) (moduleFile m) lines)

/-- Markdown, written in `file`, as Verso blocks; its relative links go to
GitHub. With `elab := some n`, code spans are elaborated in the scope of
`n`'s parameters where they can be, as Verso's own docstrings are. -/
def markdownBlocks (file md : String) (elab_ : Option Name := none) : DocElabM (Array Term) := do
  let md := rewriteRelativeLinks (← guideRef) file md
  let some ast := MD4Lean.parse md
    | throwError "a doc comment in {file} is not valid Markdown"
  match elab_ with
  | some n => ast.blocks.mapM (blockFromMarkdownWithLean [n])
  | none => ast.blocks.mapM (Markdown.blockFromMarkdown (handleHeaders := Markdown.strongEmphHeaders))

/-- `n`'s doc comment as blocks; a declaration the guide shows must have one. -/
def docOf (n : Name) (file : String) : DocElabM (Array Term) := do
  let some d ← findDocString? (← getEnv) n
    | throwError "{n} has no doc comment; the guide shows a declaration with what its \
        author says it means, so give it one in {file}"
  -- Not elaborated: the doc comments cite paper labels in code spans, as in
  -- Lemma 1 (`lem:qv:agreement`), which elaboration would highlight as
  -- variables.
  markdownBlocks file d

/-- The axioms the kernel found for `n`; an error if any is not standard. -/
def checkedAxioms (n : Name) : DocElabM (Array Name) := do
  let axs ← collectAxioms n
  let extra := axs.filter (!standardAxioms.contains ·)
  unless extra.isEmpty do
    throwError m!"{n} depends on {extra.toList} beyond Lean's three standard axioms \
      (propext, Classical.choice, Quot.sound)"
  return axs

def axiomsHtml (axs : Array Name) : String :=
  if axs.isEmpty then "<div class=\"qg-line qg-ok\">Checked by Lean's kernel; no axioms.</div>"
  else "<div class=\"qg-line qg-ok\">Checked by Lean's kernel; axioms: " ++
    ", ".intercalate (axs.toList.map (s!"<code>{esc ·.toString}</code>")) ++ ".</div>"

def sourceHtml (ref : String) (dt : DeclText) : String :=
  let range := rangeText dt.file dt.startLine dt.endLine
  let (url, text) := match dt.external with
    | none => (blobUrl ref dt.file (dt.startLine, dt.endLine), range)
    | some base =>
      (base ++ (if dt.startLine == dt.endLine then s!"#L{dt.startLine}"
        else s!"#L{dt.startLine}-L{dt.endLine}"), s!"Veil, {range}")
  s!"<div class=\"qg-line\">Source: <a href=\"{esc url}\">{esc text}</a></div>"

/-- Unelaborated source text as a highlighted code block. -/
def codeBlock (code : String) : DocElabM Term := do
  let hl := highlightLexically code
  let cfg : Verso.Code.External.CodeConfig := { showProofStates := false, defSite := some false }
  ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.lean $(quote hl) $(quote cfg)) #[])

def htmlBlock (h : String) : DocElabM Term :=
  ``(Verso.Doc.Block.other (QuantumCadenceGuide.Block.html $(quote h)) #[])

def wrapBlocks (cls : String) (items : Array Term) : DocElabM Term :=
  ``(Verso.Doc.Block.other (QuantumCadenceGuide.Block.wrap $(quote cls)) #[$items,*])

/-! ## `{decl}` -/

/-- `{decl}`X`` — the declaration `X`, resolved, as code linked to its source
on GitHub. A declaration outside the development is shown unlinked. -/
@[role]
def decl : RoleExpanderOf Unit
  | (), inls => do
    let some s ← oneCodeStr? inls | `(Verso.Doc.Inline.empty)
    let n ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom s s.getString.toName)
    let some url ← declUrl? n
      | ``(Verso.Doc.Inline.code $(quote n.toString))
    ``(Verso.Doc.Inline.link #[Verso.Doc.Inline.code $(quote n.toString)] $(quote url))

/-! ## `{claim X}` and `{defn X}` -/

structure DeclConfig where
  name : Ident × Name

instance : FromArgs DeclConfig DocElabM :=
  ⟨DeclConfig.mk <$> .positional `name .documentableName⟩

/-- `{claim X}` — the theorem or instance-valued definition `X`: its doc
comment; its statement as written in the source, up to the `:=` (or `where`)
that starts its body; the axioms the kernel found, failing the build on any
beyond the standard three; the full signature as the kernel has it,
collapsed; and the source link. -/
@[block_command]
def claim : BlockCommandOf DeclConfig
  | ⟨(x, name)⟩ => do
    let dt ← declText name
    if dt.external.isSome then
      throwErrorAt x "{name} is a declaration of Veil; a claim is a result of this development \
        (use {"{"}defn} to quote a definition of Veil)"
    let stmt ← match dt.statement with
      | .ok s => pure s
      | .error e => throwErrorAt x e
    let doc ← docOf name dt.file
    let axs ← checkedAxioms name
    let ref ← guideRef
    let declType ← Verso.Genre.Manual.Block.Docstring.DeclType.ofName name
    let signature ← Verso.Genre.Manual.Signature.forName name
    let sig ← ``(Verso.Doc.Block.other (Verso.Genre.Manual.Block.docstring $(quote name)
        $(quote declType) $(quote signature) none #[]) #[])
    Doc.PointOfInterest.save x name.toString (detail? := some "Claim")
    let details ← ``(Verso.Doc.Block.other
        (QuantumCadenceGuide.Block.details "The full signature, with every implicit argument") #[$sig])
    wrapBlocks "qg-decl qg-claim" <| doc ++
      #[← codeBlock stmt, ← htmlBlock (axiomsHtml axs), details, ← htmlBlock (sourceHtml ref dt)]

/-- `{defn X}` — the definition `X` whose body is the point: its doc comment,
its whole source text (a structure's or class's fields with their doc
comments included), the axioms if the kernel found any (failing the build on
a non-standard one), and the source link. -/
@[block_command]
def defn : BlockCommandOf DeclConfig
  | ⟨(x, name)⟩ => do
    let dt ← declText name
    -- A definition of Veil is quoted as it is, with or without a doc comment.
    let doc ← if dt.external.isSome && (← findDocString? (← getEnv) name).isNone then pure #[]
      else docOf name dt.file
    let axs ← checkedAxioms name
    let ref ← guideRef
    Doc.PointOfInterest.save x name.toString (detail? := some "Definition")
    let axLine ← if axs.isEmpty then pure #[] else pure #[← htmlBlock (axiomsHtml axs)]
    wrapBlocks "qg-decl qg-defn" <| doc ++ #[← codeBlock dt.whole] ++ axLine ++
      #[← htmlBlock (sourceHtml ref dt)]

/-! ## `{src}` -/

structure SrcConfig where
  path : List String

instance : FromArgs SrcConfig DocElabM :=
  ⟨SrcConfig.mk <$> .many (.positional `path .string)⟩

/-- `{src}`docs/Premises.md`` — the path, as code, linked to the file on
GitHub; `{src "docs/Premises.md"}[the premises]` — the text, linked. The path
is relative to the repository root and must name an existing file or
directory. -/
@[role]
def src : RoleExpanderOf SrcConfig
  | ⟨paths⟩, inls => do
    let (path, content?) ← match paths with
      | [p] => pure (p, if inls.isEmpty then none else some inls)
      | [] => do
        let some s ← oneCodeStr? inls
          | throwError "write the path as code, {"{"}src}`docs/Premises.md`, or as an argument, \
              {"{"}src \"docs/Premises.md\"}[text]"
        pure (s.getString, none)
      | _ => throwError "{"{"}src} takes one path"
    let some norm := normalizePath path
      | throwError "`{path}` leaves the repository"
    let fp : System.FilePath := norm
    unless !path.startsWith "/" && (← fp.pathExists) do
      throwError "`{path}` is not a file of the repository (paths are relative to its root)"
    let kind := if ← fp.isDir then "tree" else "blob"
    let url := s!"{repoUrl}/{kind}/{← guideRef}/{norm}"
    match content? with
    | none => ``(Verso.Doc.Inline.link #[Verso.Doc.Inline.code $(quote path)] $(quote url))
    | some c =>
      let c ← c.mapM elabInline
      ``(Verso.Doc.Inline.link #[$c,*] $(quote url))

end QuantumCadenceGuide
