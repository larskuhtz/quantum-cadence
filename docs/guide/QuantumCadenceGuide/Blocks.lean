/-
The presentation blocks the elements share: raw HTML for a status or source
line, a wrapper `<div>` that sets one element off from the prose around it,
and a collapsed `<details>`. The elements' styles are here too, attached to
the wrapper, which every element uses.

Presentation only; nothing here checks anything.
-/
import VersoManual

open Lean
open Verso Doc
open Verso.Genre Manual

namespace QuantumCadenceGuide

-- A line of HTML computed by an element. (`block_extension` takes no doc comment.)
block_extension Block.html (html : String) where
  data := .str html
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .str h := data | reportError "html: expected a string" *> pure .empty
      pure (Verso.Output.Html.text false h)
  toTeX := none

-- One element, set off from the prose: a `<div>` with the given classes.
block_extension Block.wrap (cls : String) where
  data := .str cls
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ data contents => do
      let .str c := data | reportError "wrap: expected a string" *> pure .empty
      pure (.tag "div" #[("class", c)] (.seq (← contents.mapM goB)))
  toTeX := none
  -- Several elements in a row stay compact: small margins inside, one rule
  -- on the left to group an element's parts, a modest gap between elements.
  extraCss := [r#"
.qg-decl { margin: 0.9rem 0 1.1rem; padding: 0.1rem 0 0.1rem 0.9rem;
  border-left: 3px solid #d0d7de; }
.qg-decl + .qg-decl { margin-top: 0.6rem; }
.qg-decl > p, .qg-decl > ul, .qg-decl > ol { margin: 0.35rem 0; }
.qg-decl pre, .qg-decl .hl.lean.block { margin: 0.4rem 0; }
.qg-decl .docstring { margin: 0.3rem 0; }
.qg-line { font-size: 0.88em; color: #57606a; margin: 0.25rem 0; }
.qg-line code { font-size: 0.95em; }
.qg-line.qg-ok::before { content: "\2713\00a0"; color: #1a7f37; font-weight: 700; }
.qg-details { margin: 0.25rem 0; }
.qg-details > summary { cursor: pointer; font-size: 0.88em; color: #57606a; }
"#]

-- A collapsed part of an element, with its summary line.
block_extension Block.details (summary : String) where
  data := .str summary
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ data contents => do
      let .str summ := data | reportError "details: expected a string" *> pure .empty
      pure {{<details class="qg-details"><summary>{{summ}}</summary>{{← contents.mapM goB}}</details>}}
  toTeX := none

end QuantumCadenceGuide
