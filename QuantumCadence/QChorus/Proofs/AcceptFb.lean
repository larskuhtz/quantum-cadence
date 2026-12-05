import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `accept_fb`

Proves every registered verification condition of `accept_fb` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus accept_fb <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

#prove_action QChorus accept_fb

end QChorus.Proofs
