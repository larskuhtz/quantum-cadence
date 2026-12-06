/-
`{cite}` — a paper citation, rendered from the label map.

[paper-cites.sh](../../../scripts/paper-cites.sh) checks the citations in Lean
comments and Markdown; the guide's prose is neither, so the guide cites
through this role. The author writes the label and the reader sees the
reference as the rendered PDF shows it, with the label as the tooltip: the
role applied to the label of the agreement lemma renders "Lemma 1". The
reference is read from [paper-labels.tsv](../../paper-labels.tsv), so it
cannot drift from the target revision, and a label not in the map fails the
build.
-/
import VersoManual

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre Manual

namespace QuantumCadenceGuide

/-- The label map, relative to the project root, where lake elaborates the guide. -/
def paperLabelsFile : System.FilePath := "docs/paper-labels.tsv"

/-- Every label of the target revision with its rendered reference. -/
def loadPaperLabels : IO (Std.HashMap String String) := do
  unless ← paperLabelsFile.pathExists do
    throw <| IO.userError s!"{paperLabelsFile} is missing"
  let mut m := {}
  for line in (← IO.FS.lines paperLabelsFile) do
    if line.startsWith "#" then continue
    match line.splitOn "\t" with
    | label :: ref :: _ => m := m.insert label ref
    | _ => pure ()
  return m

-- A reference, with its label as the tooltip. (`inline_extension` takes no doc comment.)
inline_extension Inline.paperRef (label : String) (ref : String) where
  data := toJson (label, ref)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      let .ok ((label, ref) : String × String) := fromJson? data
        | reportError "paperRef: expected a label and a reference" *> pure .empty
      pure (.tag "span" #[("class", "qg-cite"), ("title", label)] (.text true ref))

/-- `{cite}`lem:qv:agreement`` — "Lemma 1", with the label as the tooltip,
checked against the label map. -/
@[role]
def cite : RoleExpanderOf Unit
  | (), inls => do
    let some s ← oneCodeStr? inls
      | throwError "write the label as code: {"{"}cite}`lem:qv:agreement`"
    let label := s.getString
    let some ref := (← loadPaperLabels).get? label
      | throwErrorAt s "`{label}` is not a label of the target revision \
          (docs/paper-labels.tsv); look the label up there"
    ``(Verso.Doc.Inline.other (QuantumCadenceGuide.Inline.paperRef $(quote label) $(quote ref)) #[])

end QuantumCadenceGuide
