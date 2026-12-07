import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `entry_fb_root`

Proves every registered verification condition of `entry_fb_root` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus entry_fb_root <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. The solver proves this cell from the named invariants alone, but not
against the whole invariant clump within the budget. The `f+1` votes
naming the chosen root include a correct one, which names `v`. -/
#prove_vc QChorus entry_fb_root incl_efb by
  unveil_local
  veil_inv_have h1 := incl_efb
  veil_inv_have h2 := rcv_vote_backed
  clear hinv
  veil_fol !
  veil_solve

/- Manual cell. The new entry is a root, and `i` had no entry for `p` before, so no `⊥`
entry gains a snapshot; written out because the snapshot update is a bulk
assignment the solver handles slowly. -/
#prove_vc QChorus entry_fb_root snap_bot by
  unveil_local
  veil_inv_have h1 := snap_bot
  clear hinv
  intro _ _ _ hne _ _ _ _ _ _ hvb _ _ _ _ I P hI hE
  by_cases hnew : i = I ∧ p = P
  · obtain ⟨rfl, rfl⟩ := hnew
    exfalso
    have h := hE (fun _ _ h => hvb h)
    rw [(hne th.bot).2] at h
    cases h
  · simp only [hnew, ↓reduceIte]
    exact h1 I P hI (hE (fun a b _ => hnew ⟨a, b⟩))

/- Manual cell. The solver proves this cell from the named invariants alone, but not
against the whole invariant clump within the budget. -/
#prove_vc QChorus entry_fb_root snap_super by
  unveil_local
  veil_inv_have h1 := snap_super
  veil_inv_have h2 := entry_unique
  clear hinv
  veil_fol !
  veil_solve

/- Manual cell. The `f+1` votes naming the chosen root include a correct one,
which names `⊥`; so the case cannot arise. Narrowed to the invariants it
needs. -/
#prove_vc QChorus entry_fb_root excl_efb by
  unveil_local
  veil_inv_have h1 := excl_efb
  veil_inv_have h2 := rcv_vote_backed
  clear hinv
  veil_fol !
  veil_solve

#prove_action QChorus entry_fb_root

end QChorus.Proofs
