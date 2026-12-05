import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `entry_fb_bot`

Proves every registered verification condition of `entry_fb_bot` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus entry_fb_bot <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. The solver proves this cell from the named invariants alone, but not
against the whole invariant clump within the budget. The `f+1` correct
votes of the held supermajority name the good root `v`, so the `⊥` case
cannot apply. -/
#prove_vc QChorus entry_fb_bot incl_efb by
  unveil_local
  veil_inv_have h1 := incl_efb
  veil_inv_have h2 := rcv_vote_backed
  clear hinv
  veil_fol !
  veil_solve

/- Manual cell. The new snapshot is the held votes, so the action's guard is the
invariant's conclusion for `(i, p)`; every other snapshot is unchanged.
Written out because the solver handles the bulk snapshot update slowly. -/
#prove_vc QChorus entry_fb_bot snap_bot by
  unveil_local
  veil_inv_have h1 := snap_bot
  clear hinv
  intro _ _ _ _ _ _ _ _ _ _ hguard I P hI hE
  by_cases hnew : i = I ∧ p = P
  · obtain ⟨rfl, rfl⟩ := hnew
    simp only [and_self, ↓reduceIte]
    exact hguard
  · simp only [hnew, ↓reduceIte]
    exact h1 I P hI (hE (fun a b => hnew ⟨a, b⟩))

/- Manual cell. The solver proves this cell from the named invariants alone, but not
against the whole invariant clump within the budget. -/
#prove_vc QChorus entry_fb_bot snap_super by
  unveil_local
  veil_inv_have h1 := snap_super
  veil_inv_have h2 := entry_unique
  clear hinv
  veil_fol !
  veil_solve

#prove_action QChorus entry_fb_bot

end QChorus.Proofs
