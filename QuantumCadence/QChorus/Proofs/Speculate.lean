import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `speculate`

Proves every registered verification condition of `speculate` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus speculate <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. Against a fast finalization: correct fast entries agree (`efast_agree`).
Against a fallback finalization: with no evidence of misbehaviour every
correct input carries the speculation's entry (`spec_adopt`), so strong
unanimity and obligation fix the decision's entry. -/
#prove_vc QChorus speculate speculation by
  unveil_local
  veil_inv_have h_spec := speculation
  veil_inv_have h_gb := gadget_backed
  veil_inv_have h_ff := fin_fast
  veil_inv_have h_fb := fin_fb
  veil_inv_have h_fqb := fastq_backed
  veil_inv_have h_eag := efast_agree
  veil_inv_have h_pve := pathvote_entries
  veil_inv_have h_sa := spec_adopt
  veil_inv_have h_ia := input_adopted
  veil_inv_have h_reach := fb_reachable
  clear hinv
  obtain ⟨-, hfext, -, hinj, hne, -, -⟩ := has
  intro hi _ _ _ _ F hF hFall hH S I X Y hS hI hX hY
  by_cases hnew : i = S ∧ x = X
  · obtain ⟨rfl, rfl⟩ := hnew
    have hdecfix : ∀ (J : node) (Y : mb) (Z : fmb) (P : proposer) (c : val),
        ByzNodeSet.is_byz J = false → fb.decided st.fb_st J Y →
        (fb.ent Y P = th.ofVal (th.fent Z P) ∨ (fb.ent Y P = fb.allsafe ∧ th.fent Z P = th.bot)) →
        (∀ (w : node) (a : mb), ¬ (fun n => ByzNodeSet.is_byz n = true) w →
          fb.hasInput st.fb_st w a → fb.ent a P = th.ofVal c) →
        th.fent Z P = c := by
      intro J Y Z P c hJ hY hs hin
      have hJ' : ¬ (fun n => ByzNodeSet.is_byz n = true) J := by simp [hJ]
      have hna := fb.strong_unanimity st.fb_st h_reach P (th.ofVal c) (hne c) hin J Y hJ' hY
      rcases hs with hs | ⟨hs, -⟩
      · obtain ⟨w, a, hw, ha, hae⟩ := fb.obligation st.fb_st h_reach J Y P hJ' hY hna
        have h1 := hin w a hw ha
        rw [hae, hs] at h1
        exact hinj _ _ h1
      · exact absurd hs hna
    apply hfext
    intro P
    obtain ⟨hpf, hcx⟩ := hFall P
    have hef : st.local_efast i P (th.pval F P) = true := by
      rcases h_pve i F P hi hF with ⟨-, he⟩ | ⟨hf, -⟩
      · exact he
      · rw [hpf] at hf; cases hf
    rcases h_gb I Y hI hY with hf | hf
    · obtain ⟨V, hV, hcy⟩ := h_ff Y hf P
      obtain ⟨Q, hQ, hQm⟩ := h_fqb P V hV
      obtain ⟨a, haQ, -, hahon⟩ := nset.supermajorities_intersect_in_honest Q Q hQ hQ
      have hahon' : ByzNodeSet.is_byz a = false := Bool.eq_false_iff.mpr hahon
      have hVp : V = th.pval F P := h_eag a i P V (th.pval F P) hahon' hi (hQm a haQ hahon') hef
      rw [hVp] at hcy
      rcases hcx with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;> rcases hcy with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
        first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2)
    · obtain ⟨J, hJ, Y', hY', hs⟩ := h_fb Y hf
      obtain ⟨c, hc⟩ : ∃ c, (th.good (th.pval F P) = true ∧ c = (th.pval F P)) ∨ (th.good (th.pval F P) = false ∧ c = th.bot) := by
        cases th.good (th.pval F P) <;> simp
      have hy := hdecfix J Y' Y P c hJ hY' (hs P) (by
        intro w a hw ha
        have hw' : ByzNodeSet.is_byz w = false := by simpa using hw
        obtain ⟨-, hall⟩ := h_ia w a hw' ha
        obtain ⟨U, hU, hent⟩ := hall P
        rw [hent]
        rcases h_sa hH i w P (th.pval F P) U hi hw' hef hU with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;>
          rcases hc with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
          first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2))
      rw [hy]
      rcases hcx with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;> rcases hc with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
        first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2)
  · exact h_spec hH S I X Y hS hI (hX (fun a b => hnew ⟨a, b⟩)) hY

#prove_action QChorus speculate

end QChorus.Proofs
