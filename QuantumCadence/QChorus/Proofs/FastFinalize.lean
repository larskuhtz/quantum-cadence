import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `fast_finalize`

Proves every registered verification condition of `fast_finalize` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus fast_finalize <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. Every other finalization is backed by a fast or a fallback finalization
(`gadget_backed`); each agrees with the fast-path thresholds the new one
reads (`fastq_agree`, `fastq_fin_fb`), and meta-blocks with equal entries
are equal. -/
#prove_vc QChorus fast_finalize agreement by
  unveil_local
  veil_inv_have h_gb := gadget_backed
  veil_inv_have h_ff := fin_fast
  veil_inv_have h_fqa := fastq_aux
  veil_inv_have h_fqag := fastq_agree
  veil_inv_have h_fqfb := fastq_fin_fb
  clear hinv
  obtain ⟨-, hfext, -, -, -, -, -⟩ := has
  intro hi _ _ _ hfq I I' X X' hI hI' hX hX'
  have hold : ∀ (J : node) (Z : fmb), ByzNodeSet.is_byz J = false →
      st.local_finalized J Z = true → Z = x := by
    intro J Z hJ hZ
    apply hfext
    intro P
    obtain ⟨v, hv, hcx⟩ := hfq P
    have hav := h_fqa i P v hi hv
    rcases h_gb J Z hJ hZ with hf | hf
    · obtain ⟨V, hV, hcz⟩ := h_ff Z hf P
      rw [h_fqag P V v hV hav] at hcz
      rcases hcz with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;> rcases hcx with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
        first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2)
    · have hcz := h_fqfb P v Z hav hf
      rcases hcz with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;> rcases hcx with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;>
        first | (rw [e1, e2]; done) | (rw [g1] at g2; cases g2)
  have hall : ∀ (J : node) (Z : fmb), ByzNodeSet.is_byz J = false →
      ((i = J → ¬x = Z) → st.local_finalized J Z = true) → Z = x := by
    intro J Z hJ hZ
    by_cases h : i = J ∧ x = Z
    · exact h.2.symm
    · exact hold J Z hJ (hZ (fun a b => h ⟨a, b⟩))
  rw [hall I X hI hX, hall I' X' hI' hX']

/- Manual cell. The threshold's supermajority has an honest member whose fast entry is `v`
(`incl_efast`). -/
#prove_vc QChorus fast_finalize inclusion_if_recorded by
  unveil_local
  veil_inv_have h_incl := inclusion_if_recorded
  veil_inv_have h_cs := chunk_sent
  veil_inv_have h_fqa := fastq_aux
  veil_inv_have h_fqb := fastq_backed
  veil_inv_have h_ie := incl_efast
  clear hinv
  intro hi _ _ _ hfq P V hpn R hR hvotes I X hI hX
  by_cases hnew : i = I ∧ x = X
  · obtain ⟨rfl, rfl⟩ := hnew
    obtain ⟨-, hg, hnb, -⟩ := h_cs P R R V V hR hR
    obtain ⟨v, hv, hc⟩ := hfq P
    obtain ⟨Q, hQ, hQm⟩ := h_fqb P v (h_fqa i P v hi hv)
    obtain ⟨a, haQ, -, hahon⟩ := nset.supermajorities_intersect_in_honest Q Q hQ hQ
    have hahon' : ByzNodeSet.is_byz a = false := Bool.eq_false_iff.mpr hahon
    have hvV := h_ie P V hg hnb hvotes a v hahon' (hQm a haQ hahon')
    rw [hvV] at hc
    rcases hc with ⟨-, h⟩ | ⟨hg', -⟩
    · exact h
    · rw [hg] at hg'; cases hg'
  · exact h_incl P V hpn R hR hvotes I X hI (hX (fun a b => hnew ⟨a, b⟩))

/- Manual cell. The threshold's supermajority has an honest member whose
fast entry is `⊥` (`excl_efast`), and `⊥` passes the check. Narrowed to the
invariants it needs. -/
#prove_vc QChorus fast_finalize exclusion_if_unvoted by
  unveil_local
  veil_inv_have h1 := exclusion_if_unvoted
  veil_inv_have h2 := fastq_aux
  veil_inv_have h3 := fastq_backed
  veil_inv_have h4 := excl_efast
  clear hinv
  veil_fol !
  veil_solve

#prove_action QChorus fast_finalize

end QChorus.Proofs
