import QuantumCadence.Coda
import QuantumCadence.ProofPrelude

/-! # `Coda` proofs — action `recv_vote2_none`

Proves every registered verification condition of `recv_vote2_none` from the model's
VC registry ([Coda.lean](../../Coda.lean)), persists each as a
kernel-checked theorem, and emits the per-action preservation lemma that
[Certify.lean](../Certify.lean) composes. A manual cell is a
`#prove_vc Coda recv_vote2_none <property> by <tac>` line before the `#prove_action`,
which consumes it after a statement check. -/

open Veil Coda

-- No trusted solver step: written out per proof file so it stays greppable.
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace Coda.Proofs

#prove_action Coda recv_vote2_none

end Coda.Proofs
