import QuantumCadence.Gate
import QuantumCadence.ProofPrelude

/-! # `Gate` proofs — action `initializer`

Proves every registered verification condition of `initializer` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc Gate initializer <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil Gate

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options

namespace Gate.Proofs

#prove_action Gate initializer

end Gate.Proofs
