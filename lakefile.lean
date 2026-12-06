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

/- The guide's renderer, Verso, behind a config flag so it never enters the
normal build: `lake build` neither resolves nor builds it. It is pinned to the
tag matching the toolchain, at the revisions the Cadence project pins
(`lake-manifest.json`); its two dependencies shared with this tree resolve to
the revisions already pinned, so adding it moves no existing entry. -/
meta if get_config? env = some "dev" then
require verso from git "https://github.com/leanprover/verso" @ "v4.32.0"

/- The guide: a Verso document under `docs/guide/`, built and rendered by
[scripts/guide.sh](./scripts/guide.sh), behind `-Kenv=dev`. A library, not a
`lean_exe`: the document imports the development, which is what makes its
references checked, so an executable would push the whole import closure,
Mathlib included, through native compilation. The renderer runs on the
interpreter instead. -/
meta if get_config? env = some "dev" then
lean_lib QuantumCadenceGuide where
  srcDir := "docs/guide"
  roots := #[`QuantumCadenceGuide]

/-- The whole development. -/
@[default_target]
lean_lib QuantumCadence where
  globs := #[`QuantumCadence, .submodules `QuantumCadence]
