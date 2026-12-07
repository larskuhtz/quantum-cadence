import QuantumCadence.Glue
import QuantumCadence.ProofPrelude

/-! # `Glue` proofs — action `on_deadline`

Proves every registered verification condition of `on_deadline` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc Glue on_deadline <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil Glue

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options

namespace Glue.Proofs

#prove_action Glue on_deadline

end Glue.Proofs
