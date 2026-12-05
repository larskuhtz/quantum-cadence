import Veil

-- Carried over from the Cadence verification project, Cadence/ProofPrelude.lean.

/-! # Shared prelude for per-action proof files

When a model's proofs are split into one `<Model>/Proofs/<Action>.lean` file
per action, those files share their option blocks. This module carries them:

* **`veil_proof_options`** and **`veil_large_clump_budgets`** — the option
  blocks each proof file sets, with the reasoning for each option stated
  once instead of once per file. One option is deliberately *not* here:
  `veil.smt.trust false` stays written out in every file that relies on it,
  so the no-trusted-solver rule remains checkable by grepping.

The tactics manual cells use — `unveil_local` and `veil_inv_have h :=
<invariant>` (projects one conjunct out of the invariant clump *by name*) —
are Veil's own and need no `open` beyond `Veil`.

Nothing here is part of any theorem's trust base: these commands only set
options. -/

open Lean Elab Command

/-- The option block every Veil proof file sets — except
`veil.smt.trust false`, which each file writes out itself so the
no-trusted-solver rule stays greppable.

* `veil.smt.timeout 180` — three times Veil's 60 s default. The budget has
  to be sized for the *slowest machine that runs the proofs cold* (a small CI
  runner with no proof cache), not for a workstation. A timeout bounds a
  **failing** search only, so a green run costs the same either way. A cell
  that starts needing minutes is diverging; the remedy is a manual proof,
  not a bigger number.
* `veil.cache.proofs true` — consume and store proof-cache entries
  (`.lake/build/veilcache/`). Every hit is kernel-replayed, so the cache
  skips *search*, not checking.
* `linter.unreachableTactic` / `linter.unusedTactic` off — a kernel-replay
  hit consumes a manual `#prove_vc … by <tac>` cell without elaborating the
  `by` suffix, which those linters would otherwise flag. It also means a
  warm cache green-lights a cell without exercising its tactic script, so an
  edited cell must be solved cold once. `linter.unusedTactic` is Mathlib's,
  so it is switched off only where an import registers it. -/
elab "veil_proof_options" : command => do
  for stx in #[← `(command| set_option veil.smt.timeout 180),
               ← `(command| set_option veil.cache.proofs true),
               ← `(command| set_option linter.unreachableTactic false)] do
    elabCommand stx
  if (← getOptionDecls).contains `linter.unusedTactic then
    elabCommand (← `(command| set_option linter.unusedTactic false))

/-- The elaboration budgets a model with a large invariant clump needs.

These mirror the budgets the defining model file sets before `#gen_spec`:
on the cross-file path the VC statements are re-created in *this* file, so
this file has to afford the same instance search and recursion depth. Too
small a budget shows up as an elaboration failure, not as an unsound
proof. -/
elab "veil_large_clump_budgets" : command => do
  for stx in #[← `(command| set_option synthInstance.maxHeartbeats 2000000),
               ← `(command| set_option synthInstance.maxSize 4096),
               ← `(command| set_option maxRecDepth 8192),
               ← `(command| set_option maxHeartbeats 1000000)] do
    elabCommand stx
