import QuantumCadence.QChorus
import QuantumCadence.ProofPrelude

/-! # `QChorus` proofs — action `note_fast`

Proves every registered verification condition of `note_fast` from the model's
VC registry, persists the proofs as kernel-checked theorems, and emits the
per-action preservation lemma that [Certify.lean](../Certify.lean) composes.
Manual cells, if any, are `#prove_vc QChorus note_fast <property> by <tac>` lines
before the `#prove_action`, which consumes them after a statement check. -/

open Veil QChorus

-- No trusted solver step; written out per file so the rule stays greppable.
-- The other options: [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace QChorus.Proofs

/- Manual cell. The solver proves this cell from the named invariants alone, but not
against the whole invariant clump within the budget. -/
#prove_vc QChorus note_fast avail_held by
  unveil_local
  veil_inv_have h1 := avail_held
  clear hinv
  veil_fol !
  veil_solve

/- Manual cell. The new fast-path threshold rests on a supermajority of path votes fast
for `v` at `p`; it shares an `f+1`-set with any correct clean set for `p`,
which contains an honest member whose one path vote is therefore accepted
as fast for `v`, so the adoption is the checked value of `v`
(`adopted_fast`). The counting step is beyond the solver. -/
#prove_vc QChorus note_fast fastq_adopt by
  unveil_local
  veil_inv_have h_fq := fastq_adopt
  veil_inv_have h_ac := adopted_clean
  veil_inv_have h_af := adopted_fast
  veil_inv_have h_cs := clean_super
  veil_inv_have h_ca := clean_accepted
  veil_inv_have h_afh := accfast_held
  veil_inv_have h_abh := accfb_held
  veil_inv_have h_pvb := rcv_pathvote_backed
  veil_inv_have h_one := one_pathvote
  clear hinv
  intro hi _ _ _ q hq hpv _ P V U I hfq hI hU
  by_cases hnew : p = P ∧ v = V
  · obtain ⟨rfl, rfl⟩ := hnew
    have hQfast : ∀ (I : node) (Q : nodeset), ByzNodeSet.is_byz I = false →
        st.local_clean I p Q = true →
        ∃ S, ByzNodeSet.member S Q = true ∧ st.local_accfast I S p v = true := by
      intro I Q hI hQ
      obtain ⟨t, ht, htm⟩ := cnt.supermajorities_share_third q Q hq (h_cs I p Q hI hQ)
      obtain ⟨h, hh, hhon⟩ := nset.greater_than_third_one_honest t ht
      have hhon' : ByzNodeSet.is_byz h = false := Bool.eq_false_iff.mpr hhon
      obtain ⟨hhq, hhQ⟩ := htm h hh
      obtain ⟨F, hF, hFf, hFv⟩ := hpv h hhq
      have hmF := h_pvb i h F hi hhon' hF
      obtain ⟨W, hW⟩ := h_ca I p Q h hI hQ hhQ
      rcases hW with hW | hW
      · obtain ⟨F', hF', -, hF'v⟩ := h_afh I h p W hI hW
        have hFF : F = F' := h_one h F F' hhon' hmF (h_pvb I h F' hI hhon' hF')
        rw [← hFF, hFv] at hF'v
        rw [← hF'v] at hW
        exact ⟨h, hhQ, hW⟩
      · obtain ⟨F', hF', hF'f, -⟩ := h_abh I h p W hI hW
        have hFF : F = F' := h_one h F F' hhon' hmF (h_pvb I h F' hI hhon' hF')
        rw [← hFF, hFf] at hF'f
        cases hF'f
    have hadopt : ∀ (I : node) (U : val), ByzNodeSet.is_byz I = false →
        st.local_adopted I p U = true →
        (th.good v = true ∧ U = v) ∨ (th.good v = false ∧ U = th.bot) := by
      intro I U hI hU
      obtain ⟨Q, hQ⟩ := h_ac I p U hI hU
      obtain ⟨S, hS, hSf⟩ := hQfast I Q hI hQ
      exact h_af I p U Q S v hI hU hQ hS hSf
    exact hadopt I U hI hU
  · exact h_fq P V U I (hfq (fun h1 h2 => hnew ⟨h1, h2⟩)) hI hU

/- Manual cell. As for `fastq_adopt`: every correct input has at `p` the checked value of
`v`, so by the contract's strong unanimity the decision behind the
fallback finalization is not `ALLSAFE` at `p`, and by its obligation it is
that value. -/
#prove_vc QChorus note_fast fastq_fin_fb by
  unveil_local
  veil_inv_have h_ff := fastq_fin_fb
  veil_inv_have h_finfb := fin_fb
  veil_inv_have h_reach := fb_reachable
  veil_inv_have h_ia := input_adopted
  veil_inv_have h_ac := adopted_clean
  veil_inv_have h_af := adopted_fast
  veil_inv_have h_cs := clean_super
  veil_inv_have h_ca := clean_accepted
  veil_inv_have h_afh := accfast_held
  veil_inv_have h_abh := accfb_held
  veil_inv_have h_pvb := rcv_pathvote_backed
  veil_inv_have h_one := one_pathvote
  clear hinv
  obtain ⟨-, -, -, hinj, hne, -⟩ := has
  intro hi _ _ _ q hq hpv _ P V X hfq hX
  by_cases hnew : p = P ∧ v = V
  · obtain ⟨rfl, rfl⟩ := hnew
    have hQfast : ∀ (I : node) (Q : nodeset), ByzNodeSet.is_byz I = false →
        st.local_clean I p Q = true →
        ∃ S, ByzNodeSet.member S Q = true ∧ st.local_accfast I S p v = true := by
      intro I Q hI hQ
      obtain ⟨t, ht, htm⟩ := cnt.supermajorities_share_third q Q hq (h_cs I p Q hI hQ)
      obtain ⟨h, hh, hhon⟩ := nset.greater_than_third_one_honest t ht
      have hhon' : ByzNodeSet.is_byz h = false := Bool.eq_false_iff.mpr hhon
      obtain ⟨hhq, hhQ⟩ := htm h hh
      obtain ⟨F, hF, hFf, hFv⟩ := hpv h hhq
      have hmF := h_pvb i h F hi hhon' hF
      obtain ⟨W, hW⟩ := h_ca I p Q h hI hQ hhQ
      rcases hW with hW | hW
      · obtain ⟨F', hF', -, hF'v⟩ := h_afh I h p W hI hW
        have hFF : F = F' := h_one h F F' hhon' hmF (h_pvb I h F' hI hhon' hF')
        rw [← hFF, hFv] at hF'v
        rw [← hF'v] at hW
        exact ⟨h, hhQ, hW⟩
      · obtain ⟨F', hF', hF'f, -⟩ := h_abh I h p W hI hW
        have hFF : F = F' := h_one h F F' hhon' hmF (h_pvb I h F' hI hhon' hF')
        rw [← hFF, hFf] at hF'f
        cases hF'f
    have hadopt : ∀ (I : node) (U : val), ByzNodeSet.is_byz I = false →
        st.local_adopted I p U = true →
        (th.good v = true ∧ U = v) ∨ (th.good v = false ∧ U = th.bot) := by
      intro I U hI hU
      obtain ⟨Q, hQ⟩ := h_ac I p U hI hU
      obtain ⟨S, hS, hSf⟩ := hQfast I Q hI hQ
      exact h_af I p U Q S v hI hU hQ hS hSf
    obtain ⟨c, hc⟩ : ∃ c, (th.good v = true ∧ c = v) ∨ (th.good v = false ∧ c = th.bot) := by
      cases th.good v <;> simp
    have hinput : ∀ (w : node) (x : mb), ¬ (fun n => ByzNodeSet.is_byz n = true) w →
        fb.hasInput st.fb_st w x → fb.ent x p = th.ofVal c := by
      intro w x hw hx
      have hw' : ByzNodeSet.is_byz w = false := by simpa using hw
      obtain ⟨-, hall⟩ := h_ia w x hw' hx
      obtain ⟨U, hU, hent⟩ := hall p
      rw [hent]
      rcases hadopt w U hw' hU with ⟨hg, hU'⟩ | ⟨hg, hU'⟩ <;>
        rcases hc with ⟨hg', hc'⟩ | ⟨hg', hc'⟩
      · rw [hU', hc']
      · rw [hg] at hg'; cases hg'
      · rw [hg] at hg'; cases hg'
      · rw [hU', hc']
    obtain ⟨I, hI, Y, hY, hstrip⟩ := h_finfb X hX
    have hI' : ¬ (fun n => ByzNodeSet.is_byz n = true) I := by simp [hI]
    have hna := fb.strong_unanimity st.fb_st h_reach p (th.ofVal c) (hne c) hinput I Y hI' hY
    rcases hstrip p with hs | ⟨hs, -⟩
    · obtain ⟨w, x, hw, hx, hxe⟩ := fb.obligation st.fb_st h_reach I Y p hI' hY hna
      have h1 := hinput w x hw hx
      rw [hxe, hs] at h1
      have h2 := hinj _ _ h1
      rcases hc with ⟨hg, hc'⟩ | ⟨hg, hc'⟩
      · exact Or.inl ⟨hg, h2.trans hc'⟩
      · exact Or.inr ⟨hg, h2.trans hc'⟩
    · exact absurd hs hna
  · exact h_ff P V X (hfq (fun h1 h2 => hnew ⟨h1, h2⟩)) hX

/- Manual cell. As for `fastq_adopt`, with the input's entry for `p` read off the adoption
(`input_adopted`). -/
#prove_vc QChorus note_fast fastq_input by
  unveil_local
  veil_inv_have h_fi := fastq_input
  veil_inv_have h_ia := input_adopted
  veil_inv_have h_ac := adopted_clean
  veil_inv_have h_af := adopted_fast
  veil_inv_have h_cs := clean_super
  veil_inv_have h_ca := clean_accepted
  veil_inv_have h_afh := accfast_held
  veil_inv_have h_abh := accfb_held
  veil_inv_have h_pvb := rcv_pathvote_backed
  veil_inv_have h_one := one_pathvote
  clear hinv
  intro hi _ _ _ q hq hpv _ P V I A hfq hI hA
  by_cases hnew : p = P ∧ v = V
  · obtain ⟨rfl, rfl⟩ := hnew
    have hQfast : ∀ (I : node) (Q : nodeset), ByzNodeSet.is_byz I = false →
        st.local_clean I p Q = true →
        ∃ S, ByzNodeSet.member S Q = true ∧ st.local_accfast I S p v = true := by
      intro I Q hI hQ
      obtain ⟨t, ht, htm⟩ := cnt.supermajorities_share_third q Q hq (h_cs I p Q hI hQ)
      obtain ⟨h, hh, hhon⟩ := nset.greater_than_third_one_honest t ht
      have hhon' : ByzNodeSet.is_byz h = false := Bool.eq_false_iff.mpr hhon
      obtain ⟨hhq, hhQ⟩ := htm h hh
      obtain ⟨F, hF, hFf, hFv⟩ := hpv h hhq
      have hmF := h_pvb i h F hi hhon' hF
      obtain ⟨W, hW⟩ := h_ca I p Q h hI hQ hhQ
      rcases hW with hW | hW
      · obtain ⟨F', hF', -, hF'v⟩ := h_afh I h p W hI hW
        have hFF : F = F' := h_one h F F' hhon' hmF (h_pvb I h F' hI hhon' hF')
        rw [← hFF, hFv] at hF'v
        rw [← hF'v] at hW
        exact ⟨h, hhQ, hW⟩
      · obtain ⟨F', hF', hF'f, -⟩ := h_abh I h p W hI hW
        have hFF : F = F' := h_one h F F' hhon' hmF (h_pvb I h F' hI hhon' hF')
        rw [← hFF, hFf] at hF'f
        cases hF'f
    have hadopt : ∀ (I : node) (U : val), ByzNodeSet.is_byz I = false →
        st.local_adopted I p U = true →
        (th.good v = true ∧ U = v) ∨ (th.good v = false ∧ U = th.bot) := by
      intro I U hI hU
      obtain ⟨Q, hQ⟩ := h_ac I p U hI hU
      obtain ⟨S, hS, hSf⟩ := hQfast I Q hI hQ
      exact h_af I p U Q S v hI hU hQ hS hSf
    obtain ⟨-, hall⟩ := h_ia I A hI hA
    obtain ⟨U, hU, hent⟩ := hall p
    rcases hadopt I U hI hU with ⟨hg, hU'⟩ | ⟨hg, hU'⟩
    · exact Or.inl ⟨hg, by rw [hent, hU']⟩
    · exact Or.inr ⟨hg, by rw [hent, hU']⟩
  · exact h_fi P V I A (hfq (fun h1 h2 => hnew ⟨h1, h2⟩)) hI hA

#prove_action QChorus note_fast

end QChorus.Proofs
