import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `fallback_finalize`

Proves every registered verification condition of `fallback_finalize` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus fallback_finalize <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. Against a fast finalization: every correct input carries the threshold's
checked value (`fastq_input`), so strong unanimity and obligation fix the
decision's entry. Against a fallback finalization: the contract's
agreement makes the decisions equal. -/
#prove_vc QChorus fallback_finalize agreement by
  unveil_local
  veil_inv_have h_gb := gadget_backed
  veil_inv_have h_ff := fin_fast
  veil_inv_have h_fb := fin_fb
  veil_inv_have h_fqi := fastq_input
  veil_inv_have h_reach := fb_reachable
  clear hinv
  obtain ⟨-, hfext, -, hinj, hne, -, -⟩ := has
  intro hi _ _ _ hdec hstrip I I' X X' hI hI' hX hX'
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
  have hold : ∀ (J : node) (Z : fmb), ByzNodeSet.is_byz J = false →
      st.local_finalized J Z = true → Z = x := by
    intro J Z hJ hZ
    apply hfext
    intro P
    rcases h_gb J Z hJ hZ with hf | hf
    · obtain ⟨V, hV, hcz⟩ := h_ff Z hf P
      obtain ⟨c, hc⟩ : ∃ c, (th.good V = true ∧ c = V) ∨ (th.good V = false ∧ c = th.bot) := by
        cases th.good V <;> simp
      have hx := hdecfix i y x P c hi hdec (hstrip P) (by
        intro w a hw ha
        have hw' : ByzNodeSet.is_byz w = false := by simpa using hw
        rcases h_fqi P V w a hV hw' ha with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;>
          rcases hc with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
          first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2))
      rw [hx]
      rcases hcz with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;> rcases hc with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
        first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2)
    · obtain ⟨J', hJ', Y', hY', hs'⟩ := h_fb Z hf
      have hyy := fb.agreement st.fb_st h_reach i J' y Y' (by simp [hi]) (by simp [hJ']) hdec hY'
      rw [← hyy] at hs'
      rcases hs' P with e1 | ⟨e1, f1⟩ <;> rcases hstrip P with e2 | ⟨e2, f2⟩
      · exact hinj _ _ (e1.symm.trans e2)
      · exact absurd (e1.symm.trans e2) (hne _)
      · exact absurd (e2.symm.trans e1) (hne _)
      · rw [f1, f2]
  have hall : ∀ (J : node) (Z : fmb), ByzNodeSet.is_byz J = false →
      ((i = J → ¬x = Z) → st.local_finalized J Z = true) → Z = x := by
    intro J Z hJ hZ
    by_cases h : i = J ∧ x = Z
    · exact h.2.symm
    · exact hold J Z hJ (hZ (fun a b => h ⟨a, b⟩))
  rw [hall I X hI hX, hall I' X' hI' hX']

/- Manual cell. Every correct input carries the threshold's checked value (`fastq_input`),
so strong unanimity and obligation fix the decision's entry. -/
#prove_vc QChorus fallback_finalize fastq_fin_fb by
  unveil_local
  veil_inv_have h_ffb := fastq_fin_fb
  veil_inv_have h_fqi := fastq_input
  veil_inv_have h_reach := fb_reachable
  clear hinv
  obtain ⟨-, -, -, hinj, hne, -, -⟩ := has
  intro hi _ _ _ hdec hstrip P V X hV hX
  by_cases hnew : x = X
  · subst hnew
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
    obtain ⟨c, hc⟩ : ∃ c, (th.good V = true ∧ c = V) ∨ (th.good V = false ∧ c = th.bot) := by
      cases th.good V <;> simp
    have hx := hdecfix i y x P c hi hdec (hstrip P) (by
      intro w a hw ha
      have hw' : ByzNodeSet.is_byz w = false := by simpa using hw
      rcases h_fqi P V w a hV hw' ha with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;>
        rcases hc with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
        first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2))
    rw [hx]
    rcases hc with ⟨g, e⟩ | ⟨g, e⟩
    · exact Or.inl ⟨g, e⟩
    · exact Or.inr ⟨g, e⟩
  · exact h_ffb P V X hV (hX hnew)

/- Manual cell. Every correct input has `v` at `p` (`incl_input`), so strong unanimity and
obligation fix the decision's entry. -/
#prove_vc QChorus fallback_finalize inclusion_if_recorded by
  unveil_local
  veil_inv_have h_incl := inclusion_if_recorded
  veil_inv_have h_cs := chunk_sent
  veil_inv_have h_ii := incl_input
  veil_inv_have h_reach := fb_reachable
  clear hinv
  obtain ⟨-, -, -, hinj, hne, -, -⟩ := has
  intro hi _ _ _ hdec hstrip P V hpn R hR hvotes I X hI hX
  by_cases hnew : i = I ∧ x = X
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
    obtain ⟨-, hg, hnb, -⟩ := h_cs P R R V V hR hR
    exact hdecfix i y x P V hi hdec (hstrip P)
      (fun w a hw ha => h_ii P V hg hnb hvotes w a (by simpa using hw) ha)
  · exact h_incl P V hpn R hR hvotes I X hI (hX (fun a b => hnew ⟨a, b⟩))

/- Manual cell. With no evidence of misbehaviour every correct adoption, hence every
correct input, carries the speculation's entry (`spec_adopt`,
`input_adopted`), so strong unanimity and obligation fix the decision's
entry. -/
#prove_vc QChorus fallback_finalize speculation by
  unveil_local
  veil_inv_have h_spec := speculation
  veil_inv_have h_se := spec_entries
  veil_inv_have h_sa := spec_adopt
  veil_inv_have h_ia := input_adopted
  veil_inv_have h_reach := fb_reachable
  clear hinv
  obtain ⟨-, hfext, -, hinj, hne, -, -⟩ := has
  intro hi _ _ _ hdec hstrip hH S I X Y hS hI hX hY
  by_cases hnew : i = I ∧ x = Y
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
    obtain ⟨V, hV, hcX⟩ := h_se S X hS hX P
    obtain ⟨c, hc⟩ : ∃ c, (th.good V = true ∧ c = V) ∨ (th.good V = false ∧ c = th.bot) := by
      cases th.good V <;> simp
    have hx := hdecfix i y x P c hi hdec (hstrip P) (by
      intro w a hw ha
      have hw' : ByzNodeSet.is_byz w = false := by simpa using hw
      obtain ⟨-, hall⟩ := h_ia w a hw' ha
      obtain ⟨U, hU, hent⟩ := hall P
      rw [hent]
      rcases h_sa hH S w P V U hS hw' hV hU with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;>
        rcases hc with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
        first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2))
    rw [hx]
    rcases hcX with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;> rcases hc with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
      first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2)
  · exact h_spec hH S I X Y hS hI hX (hY (fun a b => hnew ⟨a, b⟩))

/- Manual cell. Every correct input has `⊥` at `p` (`excl_input`), so
obligation leaves the decision's entry `⊥` or `ALLSAFE`, and both strip to
`⊥`. Narrowed to the invariants it needs. -/
#prove_vc QChorus fallback_finalize exclusion_if_unvoted by
  unveil_local
  veil_inv_have h1 := exclusion_if_unvoted
  veil_inv_have h2 := excl_input
  veil_inv_have h3 := fb_reachable
  clear hinv
  veil_fol !
  veil_solve

#prove_action QChorus fallback_finalize

end QChorus.Proofs
