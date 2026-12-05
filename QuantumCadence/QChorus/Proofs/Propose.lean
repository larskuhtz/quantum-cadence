import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `propose`

Proves every registered verification condition of `propose` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus propose <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. The proposer had sent nothing before, so the statement is new for `(p,
v)`; it follows from `incl_efast` and `incl_input` through the
finalization's backing, as in `fast_finalize` and `fallback_finalize`. -/
#prove_vc QChorus propose inclusion_if_recorded by
  unveil_local
  veil_inv_have h_incl := inclusion_if_recorded
  veil_inv_have h_gb := gadget_backed
  veil_inv_have h_ff := fin_fast
  veil_inv_have h_fb := fin_fb
  veil_inv_have h_fqb := fastq_backed
  veil_inv_have h_ie := incl_efast
  veil_inv_have h_ii := incl_input
  veil_inv_have h_reach := fb_reachable
  clear hinv
  obtain ⟨-, -, -, hinj, hne, -, -⟩ := has
  intro _ _ _ _ hg hnb P V hpn R hR hvotes I X hI hX
  by_cases hnew : p = P ∧ v = V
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
    rcases h_gb I X hI hX with hf | hf
    · obtain ⟨W, hW, hc⟩ := h_ff X hf p
      obtain ⟨Q, hQ, hQm⟩ := h_fqb p W hW
      obtain ⟨a, haQ, -, hahon⟩ := nset.supermajorities_intersect_in_honest Q Q hQ hQ
      have hahon' : ByzNodeSet.is_byz a = false := Bool.eq_false_iff.mpr hahon
      have hWv := h_ie p v hg hnb hvotes a W hahon' (hQm a haQ hahon')
      rw [hWv] at hc
      rcases hc with ⟨-, h⟩ | ⟨hg', -⟩
      · exact h
      · rw [hg] at hg'; cases hg'
    · obtain ⟨J, hJ, Y, hY, hs⟩ := h_fb X hf
      exact hdecfix J Y X p v hJ hY (hs p)
        (fun w a hw ha => h_ii p v hg hnb hvotes w a (by simpa using hw) ha)
  · exact h_incl P V hpn R (hR (fun a b => hnew ⟨a, b⟩)) hvotes I X hI hX

#prove_action QChorus propose

end QChorus.Proofs
