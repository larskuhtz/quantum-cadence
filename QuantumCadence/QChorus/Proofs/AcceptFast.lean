import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `accept_fast`

Proves every registered verification condition of `accept_fast` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus accept_fast <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. The solver proves this cell from the named invariants alone, but not
against the whole invariant clump within the budget. The guard is the
corroboration the invariant states. -/
#prove_vc QChorus accept_fast accfast_corrob by
  unveil_local
  veil_inv_have h1 := accfast_corrob
  clear hinv
  veil_fol !
  veil_solve

#prove_action QChorus accept_fast

end QChorus.Proofs
