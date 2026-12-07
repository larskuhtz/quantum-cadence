import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `adopt_fast`

Proves every registered verification condition of `adopt_fast` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus adopt_fast <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. A fast-path threshold for `(P, V)` meets the clean set in an honest member
whose accepted entry is fast for `V` (`fastq_backed`, the shared
`f+1`-set, `entry_unique`); the clean set's fast entries agree
(`clean_agree`), so the adopted value is the checked value of `V`. -/
#prove_vc QChorus adopt_fast fastq_adopt by
  unveil_local
  veil_inv_have h_fq := fastq_adopt
  veil_inv_have h_cag := clean_agree
  veil_inv_have h_fqb := fastq_backed
  veil_inv_have h_cs := clean_super
  veil_inv_have h_ca := clean_accepted
  veil_inv_have h_afh := accfast_held
  veil_inv_have h_abh := accfb_held
  veil_inv_have h_pvb := rcv_pathvote_backed
  veil_inv_have h_pve := pathvote_entries
  veil_inv_have h_eu := entry_unique
  clear hinv
  intro hi _ _ _ _ Q hQ S hS hSu hchk P V U I hV hI hU
  by_cases hnew : i = I ∧ p = P ∧ v = U
  · obtain ⟨rfl, rfl, rfl⟩ := hnew
    have hcf : ∀ (I : node) (P : proposer) (V : val) (Q : nodeset), st.aux_fastq P V = true →
        ByzNodeSet.is_byz I = false → st.local_clean I P Q = true →
        ∃ S, ByzNodeSet.member S Q = true ∧ st.local_accfast I S P V = true := by
      intro I P V Q hV hI hQ
      obtain ⟨Q', hQ's, hQ'm⟩ := h_fqb P V hV
      obtain ⟨t, ht, htm⟩ := cnt.supermajorities_share_third Q' Q hQ's (h_cs I P Q hI hQ)
      obtain ⟨h, hh, hhon⟩ := nset.greater_than_third_one_honest t ht
      have hhon' : ByzNodeSet.is_byz h = false := Bool.eq_false_iff.mpr hhon
      obtain ⟨hhQ', hhQ⟩ := htm h hh
      have hef := hQ'm h hhQ' hhon'
      obtain ⟨W, hW⟩ := h_ca I P Q h hI hQ hhQ
      rcases hW with hW | hW
      · obtain ⟨F, hF, hFf, hFv⟩ := h_afh I h P W hI hW
        rcases h_pve h F P hhon' (h_pvb I h F hI hhon' hF) with ⟨-, he⟩ | ⟨hf, -⟩
        · have hWV : th.pval F P = V := (h_eu h P (th.pval F P) V hhon').1 he hef
          rw [← hFv, hWV] at hW
          exact ⟨h, hhQ, hW⟩
        · rw [hFf] at hf; cases hf
      · obtain ⟨F, hF, hFf, -⟩ := h_abh I h P W hI hW
        rcases h_pve h F P hhon' (h_pvb I h F hI hhon' hF) with ⟨hf, -⟩ | ⟨-, he⟩
        · rw [hFf] at hf; cases hf
        · rw [(h_eu h P V (th.pval F P) hhon').2.2 hef] at he
          cases he
    obtain ⟨S', hS', hS'f⟩ := hcf i p V Q hV hi hQ
    have hu : u = V := h_cag i p Q S S' u V hi hQ hS hS' hSu hS'f
    rw [hu] at hchk
    exact hchk
  · exact h_fq P V U I hV hI (hU (fun a b c => hnew ⟨a, b, c⟩))

/- Manual cell. The adopted fast entry is corroborated by `f+1` held votes
(`accfast_corrob`); one of them is correct and names `v`. -/
#prove_vc QChorus adopt_fast incl_adopt by
  unveil_local
  veil_inv_have h_ia := incl_adopt
  veil_inv_have h_corr := accfast_corrob
  veil_inv_have h_rvb := rcv_vote_backed
  clear hinv
  intro hi _ _ _ _ _ _ S _ hSu hchk P V hg hnb hvotes I U hI hU
  by_cases hnew : i = I ∧ p = P ∧ v = U
  · obtain ⟨rfl, rfl, rfl⟩ := hnew
    obtain ⟨t, ht, htm⟩ := h_corr i S p u hi hSu
    obtain ⟨a, ha, hahon⟩ := nset.greater_than_third_one_honest t ht
    have hahon' : ByzNodeSet.is_byz a = false := Bool.eq_false_iff.mpr hahon
    obtain ⟨E, hE, hEu⟩ := htm a ha
    have huV : u = V := hEu.symm.trans (hvotes a E hahon' (h_rvb i a E hi hahon' hE))
    rw [huV, hg] at hchk
    rcases hchk with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · cases h
  · exact h_ia P V hg hnb hvotes I U hI (hU (fun a b c => hnew ⟨a, b, c⟩))

/- Manual cell. The adopted fast entry's corroborating `f+1` votes meet any correct fast
entry's supermajority; with no evidence of misbehaviour the shared voter's
votes agree. -/
#prove_vc QChorus adopt_fast spec_adopt by
  unveil_local
  veil_inv_have h_sa := spec_adopt
  veil_inv_have h_corr := accfast_corrob
  veil_inv_have h_eb := efast_backed
  clear hinv
  intro hi _ _ _ _ _ _ S _ hSu hchk hH S0 I P V U hS0 hI hV hU
  by_cases hnew : i = I ∧ p = P ∧ v = U
  · obtain ⟨rfl, rfl, rfl⟩ := hnew
    obtain ⟨t', ht', hm⟩ := h_corr i S p u hi hSu
    obtain ⟨q, hq, hqm⟩ := h_eb S0 p V hS0 hV
    obtain ⟨a, haq, hat⟩ := cnt.supermajority_meets_third q t' hq ht'
    obtain ⟨E1, hE1, hv1⟩ := hqm a haq
    obtain ⟨E2, hE2, hv2⟩ := hm a hat
    have h := hH S0 i a p E1 E2 hS0 hi hE1 hE2
    rw [hv1, hv2] at h
    rw [← h] at hchk
    exact hchk
  · exact h_sa hH S0 I P V U hS0 hI hV (hU (fun a b c => hnew ⟨a, b, c⟩))

/- Manual cell. The adopted fast entry is corroborated by `f+1` held votes
(`accfast_corrob`); one of them is correct and names `⊥`, so the adopted
checked value is `⊥`. Narrowed to the invariants it needs. -/
#prove_vc QChorus adopt_fast excl_adopt by
  unveil_local
  veil_inv_have h1 := excl_adopt
  veil_inv_have h2 := accfast_corrob
  veil_inv_have h3 := rcv_vote_backed
  clear hinv
  veil_fol !
  veil_solve

#prove_action QChorus adopt_fast

end QChorus.Proofs
