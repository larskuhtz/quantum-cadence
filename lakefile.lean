import Lake
open Lake DSL

/-! # Quantum Cadence — machine-checked verification

Standalone Lean 4 project for the formal verification of the **Quantum
Cadence** protocol, written in Veil. Everything lives in one library,
`QuantumCadence`, whose root module [QuantumCadence.lean](./QuantumCadence.lean)
imports every module, so `lake build` verifies the whole development.

## Dependencies

Two direct dependencies: a public Veil fork, which pins the verification
tree (Loom, lean-smt, cvc5), and Mathlib. Both are pinned to the same
revisions as the sibling Cadence verification project (`lake-manifest.json`). -/

/- No package-level `leanOptions`: every Veil option is set in the file that
needs it. Solver options are captured when a module elaborates its
specification (`#gen_spec`), so a package-level default would be a second,
invisible place to look. -/
package «quantum-cadence»

require veil from git "https://github.com/larskuhtz/veil" @ "port/integration"

/- Mathlib's own pins of batteries, aesop, Qq and ProofWidgets are the ones
Veil requires, so both resolve to one tree and the Mathlib cache applies. -/
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.32.0"

/-- The whole development. -/
@[default_target]
lean_lib QuantumCadence where
  globs := #[`QuantumCadence, .submodules `QuantumCadence]
