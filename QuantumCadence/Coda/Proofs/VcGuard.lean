import QuantumCadence.Coda
import QuantumCadence.ProofPrelude

/-! # `Coda` proofs — action `vc_guard`

Proves every registered verification condition of `vc_guard` from the model's
VC registry ([Coda.lean](../../Coda.lean)), persists each as a
kernel-checked theorem, and emits the per-action preservation lemma that
[Certify.lean](../Certify.lean) composes. A manual cell is a
`#prove_vc Coda vc_guard <property> by <tac>` line before the `#prove_action`,
which consumes it after a statement check. -/

open Veil Coda

-- No trusted solver step: written out per proof file so it stays greppable.
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace Coda.Proofs

#prove_action Coda vc_guard

end Coda.Proofs
