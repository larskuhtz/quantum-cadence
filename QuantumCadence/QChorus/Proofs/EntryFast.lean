import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `entry_fast`

Proves every registered verification condition of `entry_fast` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus entry_fast <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. The `spec_efb` argument gives every correct fallback entry for `p`; a fast
adoption's corroborating `f+1` votes meet the new supermajority, and the
fallback adoptions read correct fallback entries. -/
#prove_vc QChorus entry_fast spec_adopt by
  unveil_local
  veil_inv_have h_sa := spec_adopt
  veil_inv_have h_ss := snap_super
  veil_inv_have h_sh := snap_held
  veil_inv_have h_sr := snap_root
  veil_inv_have h_sb := snap_bot
  veil_inv_have h_acl := adopted_clean
  veil_inv_have h_af := adopted_fast
  veil_inv_have h_afr := adopted_fb_root
  veil_inv_have h_afb := adopted_fb_bot
  veil_inv_have h_corr := accfast_corrob
  veil_inv_have h_abh := accfb_held
  veil_inv_have h_pvb := rcv_pathvote_backed
  veil_inv_have h_pve := pathvote_entries
  veil_inv_have h_cs := clean_super
  veil_inv_have h_ca := clean_accepted
  clear hinv
  obtain ⟨-, -, -, -, -, hgb, -⟩ := has
  intro hi _ _ _ _ q hq hqm hH S I P V U hS hI hV hU
  by_cases hnew : i = S ∧ p = P ∧ v = V
  · obtain ⟨rfl, rfl, rfl⟩ := hnew
    have hEfb : ∀ (C : node) (W : val), ByzNodeSet.is_byz C = false → st.local_efb C p W = true →
        (th.good v = true ∧ W = v) ∨ (th.good v = false ∧ W = th.bot) := by
      intro C W hC hW
      have hA : ∀ (t' : nodeset) (X : val), ByzNodeSet.greater_than_third node t' →
          (∀ (S : node), ByzNodeSet.member S t' = true →
            ∃ E, st.aux_seen C p S E = true ∧ th.vent E p = X) → X = v := by
        intro t' X ht' hm
        obtain ⟨a, haq, hat⟩ := cnt.supermajority_meets_third q t' hq ht'
        obtain ⟨E1, hE1, hv1⟩ := hqm a haq
        obtain ⟨E2, hE2, hv2⟩ := hm a hat
        have h := hH i C a p E1 E2 hi hC hE1 (h_sh C p a E2 hC hE2)
        rw [hv1, hv2] at h
        exact h.symm
      have hB : ∃ t, ByzNodeSet.greater_than_third node t ∧ ∀ (S : node), ByzNodeSet.member S t = true →
          ∃ E, st.aux_seen C p S E = true ∧ th.vent E p = v := by
        obtain ⟨Qc, hQc, hQcm⟩ := h_ss C p W hC hW
        obtain ⟨t, ht, htm⟩ := cnt.supermajorities_share_third q Qc hq hQc
        refine ⟨t, ht, fun a ha => ?_⟩
        obtain ⟨haq, haQ⟩ := htm a ha
        obtain ⟨E1, hE1, hv1⟩ := hqm a haq
        obtain ⟨E2, hE2⟩ := hQcm a haQ
        have h := hH i C a p E1 E2 hi hC hE1 (h_sh C p a E2 hC hE2)
        exact ⟨E2, hE2, by rw [← h, hv1]⟩
      by_cases hWb : W = th.bot
      · rw [hWb] at hW ⊢
        rcases h_sb C p hC hW with h1 | ⟨t', ht', W', -, hW'g, hm⟩
        · by_cases hvb : v = th.bot
          · exact Or.inl ⟨by rw [hvb]; exact hgb, hvb.symm⟩
          · obtain ⟨t, ht, htm⟩ := hB
            obtain ⟨a, ha, hall⟩ := h1 t ht v hvb
            obtain ⟨E, hE, hEv⟩ := htm a ha
            exact absurd hEv (hall E hE)
        · have h := hA t' W' ht' hm
          rw [h] at hW'g
          exact Or.inr ⟨hW'g, rfl⟩
      · obtain ⟨hg, t', ht', hm⟩ := h_sr C p W hC hW hWb
        have h := hA t' W ht' hm
        rw [h] at hg
        exact Or.inl ⟨hg, h⟩
    have hacc : ∀ (h : node) (W : val), ByzNodeSet.is_byz h = false →
        st.local_accfb I h p W = true → st.local_efb h p W = true := by
      intro h W hh hW
      obtain ⟨F, hF, hFf, hFv⟩ := h_abh I h p W hI hW
      rcases h_pve h F p hh (h_pvb I h F hI hh hF) with ⟨hf, -⟩ | ⟨-, he⟩
      · rw [hFf] at hf; cases hf
      · rw [hFv] at he; exact he
    obtain ⟨Q, hQ⟩ := h_acl I p U hI hU
    by_cases hf : ∃ S W, ByzNodeSet.member S Q = true ∧ st.local_accfast I S p W = true
    · obtain ⟨S, W, hSQ, hSW⟩ := hf
      have hc := h_af I p U Q S W hI hU hQ hSQ hSW
      obtain ⟨t', ht', hm⟩ := h_corr I S p W hI hSW
      obtain ⟨a, haq, hat⟩ := cnt.supermajority_meets_third q t' hq ht'
      obtain ⟨E1, hE1, hv1⟩ := hqm a haq
      obtain ⟨E2, hE2, hv2⟩ := hm a hat
      have h := hH i I a p E1 E2 hi hI hE1 hE2
      rw [hv1, hv2] at h
      rw [← h] at hc
      exact hc
    · have hnf : ∀ (S : node) (W : val), ByzNodeSet.member S Q = true →
          st.local_accfast I S p W = false := by
        intro S W hS
        cases hb : st.local_accfast I S p W
        · rfl
        · exact absurd ⟨S, W, hS, hb⟩ hf
      by_cases hUb : U = th.bot
      · rw [hUb] at hU ⊢
        cases hg : th.good v
        · exact Or.inr ⟨rfl, rfl⟩
        · by_cases hvb : v = th.bot
          · exact Or.inl ⟨rfl, hvb.symm⟩
          · exfalso
            obtain ⟨t, ht, htm⟩ := cnt.honest_third_in_supermajority Q (h_cs I p Q hI hQ)
            obtain ⟨h, hh, hacc'⟩ := h_afb I p Q hI hU hQ hnf t ht v hvb
            obtain ⟨hhQ, hhon⟩ := htm h hh
            have hhon' : ByzNodeSet.is_byz h = false := Bool.eq_false_iff.mpr hhon
            obtain ⟨W, hW⟩ := h_ca I p Q h hI hQ hhQ
            rcases hW with hW | hW
            · rw [hnf h W hhQ] at hW; cases hW
            · rcases hEfb h W hhon' (hacc h W hhon' hW) with ⟨-, hWv⟩ | ⟨hg', -⟩
              · rw [hWv, hacc' hhQ] at hW; cases hW
              · rw [hg] at hg'; cases hg'
      · obtain ⟨t', ht', hm⟩ := h_afr I p U Q hI hU hQ hnf hUb
        obtain ⟨h, hh, hhon⟩ := nset.greater_than_third_one_honest t' ht'
        have hhon' : ByzNodeSet.is_byz h = false := Bool.eq_false_iff.mpr hhon
        obtain ⟨-, hW⟩ := hm h hh
        exact hEfb h U hhon' (hacc h U hhon' hW)
  · exact h_sa hH S I P V U hS hI (hV (fun a b c => hnew ⟨a, b, c⟩)) hU

/- Manual cell. With no evidence of misbehaviour, the new fast entry's supermajority of
votes for `v` and a fallback entry's snapshot (a supermajority) share an
`f+1`-set naming `v`, and any `f+1`-set of the snapshot meets the
supermajority, so it names `v` too; the fallback rule then yields the
checked value of `v`. -/
#prove_vc QChorus entry_fast spec_efb by
  unveil_local
  veil_inv_have h_se := spec_efb
  veil_inv_have h_ss := snap_super
  veil_inv_have h_sh := snap_held
  veil_inv_have h_sr := snap_root
  veil_inv_have h_sb := snap_bot
  clear hinv
  obtain ⟨-, -, -, -, -, hgb, -⟩ := has
  intro hi _ _ _ _ q hq hqm hH S C P V W hS hC hV hW
  by_cases hnew : i = S ∧ p = P ∧ v = V
  · obtain ⟨rfl, rfl, rfl⟩ := hnew
    have hEfb : ∀ (C : node) (W : val), ByzNodeSet.is_byz C = false → st.local_efb C p W = true →
        (th.good v = true ∧ W = v) ∨ (th.good v = false ∧ W = th.bot) := by
      intro C W hC hW
      have hA : ∀ (t' : nodeset) (X : val), ByzNodeSet.greater_than_third node t' →
          (∀ (S : node), ByzNodeSet.member S t' = true →
            ∃ E, st.aux_seen C p S E = true ∧ th.vent E p = X) → X = v := by
        intro t' X ht' hm
        obtain ⟨a, haq, hat⟩ := cnt.supermajority_meets_third q t' hq ht'
        obtain ⟨E1, hE1, hv1⟩ := hqm a haq
        obtain ⟨E2, hE2, hv2⟩ := hm a hat
        have h := hH i C a p E1 E2 hi hC hE1 (h_sh C p a E2 hC hE2)
        rw [hv1, hv2] at h
        exact h.symm
      have hB : ∃ t, ByzNodeSet.greater_than_third node t ∧ ∀ (S : node), ByzNodeSet.member S t = true →
          ∃ E, st.aux_seen C p S E = true ∧ th.vent E p = v := by
        obtain ⟨Qc, hQc, hQcm⟩ := h_ss C p W hC hW
        obtain ⟨t, ht, htm⟩ := cnt.supermajorities_share_third q Qc hq hQc
        refine ⟨t, ht, fun a ha => ?_⟩
        obtain ⟨haq, haQ⟩ := htm a ha
        obtain ⟨E1, hE1, hv1⟩ := hqm a haq
        obtain ⟨E2, hE2⟩ := hQcm a haQ
        have h := hH i C a p E1 E2 hi hC hE1 (h_sh C p a E2 hC hE2)
        exact ⟨E2, hE2, by rw [← h, hv1]⟩
      by_cases hWb : W = th.bot
      · rw [hWb] at hW ⊢
        rcases h_sb C p hC hW with h1 | ⟨t', ht', W', -, hW'g, hm⟩
        · by_cases hvb : v = th.bot
          · exact Or.inl ⟨by rw [hvb]; exact hgb, hvb.symm⟩
          · obtain ⟨t, ht, htm⟩ := hB
            obtain ⟨a, ha, hall⟩ := h1 t ht v hvb
            obtain ⟨E, hE, hEv⟩ := htm a ha
            exact absurd hEv (hall E hE)
        · have h := hA t' W' ht' hm
          rw [h] at hW'g
          exact Or.inr ⟨hW'g, rfl⟩
      · obtain ⟨hg, t', ht', hm⟩ := h_sr C p W hC hW hWb
        have h := hA t' W ht' hm
        rw [h] at hg
        exact Or.inl ⟨hg, h⟩
    exact hEfb C W hC hW
  · exact h_se hH S C P V W hS hC (hV (fun a b c => hnew ⟨a, b, c⟩)) hW

#prove_action QChorus entry_fast

end QChorus.Proofs
