import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `adopt_fb_bot`

Proves every registered verification condition of `adopt_fb_bot` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus adopt_fb_bot <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. The solver proves this cell from the named invariants alone, but not
against the whole invariant clump within the budget. The clean set is
recorded once (`clean_unique`). -/
#prove_vc QChorus adopt_fb_bot adopted_fb_bot by
  unveil_local
  veil_inv_have h1 := adopted_fb_bot
  veil_inv_have h2 := clean_unique
  clear hinv
  veil_fol !
  veil_solve

/- Manual cell. As in `adopt_fast`: a fast-path threshold would put a fast entry into the
clean set, which the action's guard excludes. -/
#prove_vc QChorus adopt_fb_bot fastq_adopt by
  unveil_local
  veil_inv_have h_fq := fastq_adopt
  veil_inv_have h_fqb := fastq_backed
  veil_inv_have h_cs := clean_super
  veil_inv_have h_ca := clean_accepted
  veil_inv_have h_afh := accfast_held
  veil_inv_have h_abh := accfb_held
  veil_inv_have h_pvb := rcv_pathvote_backed
  veil_inv_have h_pve := pathvote_entries
  veil_inv_have h_eu := entry_unique
  clear hinv
  intro hi _ _ _ _ Q hQ hnf _ P V U I hV hI hU
  by_cases hnew : i = I ∧ p = P ∧ th.bot = U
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
    rw [hnf S' V hS'] at hS'f
    cases hS'f
  · exact h_fq P V U I hV hI (hU (fun a b c => hnew ⟨a, b, c⟩))

/- Manual cell. The clean set has `f+1` honest members (`honest_third_in_supermajority`),
whose fallback entries are all `v` (`incl_efb`), so the `⊥` case cannot
apply. -/
#prove_vc QChorus adopt_fb_bot incl_adopt by
  unveil_local
  veil_inv_have h_ia := incl_adopt
  veil_inv_have h_ie := incl_efb
  veil_inv_have h_cs := clean_super
  veil_inv_have h_ca := clean_accepted
  veil_inv_have h_abh := accfb_held
  veil_inv_have h_pvb := rcv_pathvote_backed
  veil_inv_have h_pve := pathvote_entries
  clear hinv
  intro hi _ _ _ _ Q hQ hnf hno P V hg hnb hvotes I U hI hU
  by_cases hnew : i = I ∧ p = P ∧ th.bot = U
  · obtain ⟨rfl, rfl, rfl⟩ := hnew
    exfalso
    obtain ⟨t, ht, htm⟩ := cnt.honest_third_in_supermajority Q (h_cs i p Q hi hQ)
    obtain ⟨h, hht, hacc⟩ := hno t ht V hnb
    obtain ⟨hhQ, hhon⟩ := htm h hht
    have hhon' : ByzNodeSet.is_byz h = false := Bool.eq_false_iff.mpr hhon
    obtain ⟨W, hW⟩ := h_ca i p Q h hi hQ hhQ
    rcases hW with hW | hW
    · rw [hnf h W hhQ] at hW; cases hW
    · obtain ⟨F, hF, hFf, hFv⟩ := h_abh i h p W hi hW
      rcases h_pve h F p hhon' (h_pvb i h F hi hhon' hF) with ⟨hf, -⟩ | ⟨-, he⟩
      · rw [hFf] at hf; cases hf
      · rw [hFv] at he
        have hWV := h_ie p V hg hnb hvotes h W hhon' he
        rw [hWV, hacc hhQ] at hW
        cases hW
  · exact h_ia P V hg hnb hvotes I U hI (hU (fun a b c => hnew ⟨a, b, c⟩))

#prove_action QChorus adopt_fb_bot

end QChorus.Proofs
