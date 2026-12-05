import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.Liveness.Pipeline
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Abel

/-! # QChorus.AccountabilityF — accountability under `f` faults

Lemma 8 (`lem:qv:acc-f`) as `AccountabilityFClaim` states it
([Claims.lean](Claims.lean)): over the contract of the fallback consensus
([Interfaces.lean](../Interfaces.lean)), of which the proof uses the field
`unanimous_fast` and nothing else timed.

The proof is the paper's, in four parts.

* **No proposer.** The fast path then needs no threshold, so a correct
  validator finalizes as soon as it participates, by `D − Δ`.
* **Halting.** If a correct validator halts by `D + 3Δ`, Claim 2
  (`clm:qv:halting`, [Halting.lean](Halting.lean)) makes every correct
  validator finalize by `D + 4Δ`.
* **The timeline.** Otherwise no correct validator halts by `D + 3Δ`, and in
  a timely slot every correct validator votes at `D`, holds every correct vote
  by `D + Δ`, path-votes at `D + Δ`, holds every correct path vote by
  `D + 2Δ`, accepts every correct entry, obtains a clean set for every
  proposer, adopts and inputs at `D + 2Δ`, and inputs nothing earlier
  ([Liveness/Pipeline.lean](Liveness/Pipeline.lean), one stage at a time,
  each at its deadline).
* **The inputs.** If neither of the lemma's two kinds of evidence exists for
  any proposer, all correct validators adopt the same value for every
  proposer (`Liveness.adoption_split`), so they input one meta-block at one
  time `t = D + 2Δ ≥ GST`, none stops by `t + Δ`, and the contract's
  `unanimous_fast` makes each decide or stop by `t + 2Δ = D + 4Δ`; either way
  it finalizes by then.

Of the claim's hypotheses the proof uses all but finitely many proposers
(`Finite proposer`). -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical
open Liveness

section AccountabilityF

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- **Accountability under `f` faults** (Lemma 8 (`lem:qv:acc-f`)) — "Suppose
that Quantum Chorus runs with Coda as its fallback consensus and that the
slot is timely. If some correct validator has not finalized by time
`D + 4Δ`, then there exists a proposer `p_j` such that either some correct
validator holds `2f + 1` `PathVote` messages, from different validators,
whose entry for `p_j` is a fallback entry, or two correct validators together
hold two `Vote` messages signed by the same validator whose entries for
`p_j` differ."

For every fallback consensus `T` whose part of the run is admissible; of `T`
the proof uses `unanimous_fast`. The paper's proof: if a correct validator
halts by `D + 3Δ`, Claim 2 (`clm:qv:halting`). Otherwise every correct
validator inputs at `D + 2Δ`, and if all inputs are the same meta-block the
fallback consensus decides by `D + 4Δ`. So two correct validators adopted
different values for some proposer `p_j`: either no correct validator issued
a fast entry for `p_j`, and every correct validator holds the `2f+1` correct
path votes with fallback entries for it; or the clean set of one of the two
has fallback entries alone; or the fast entries of their clean sets name
different values, one of which differs from the correct fast entries' value,
and the votes behind them share a sender, who signed two votes that differ
at `p_j`.

Premises: (S-timely), (S-config), (N-delivery), (L-eager), (S-clock),
`FbAdmissible`; finitely many validators, a supermajority of correct ones,
the vectors, a fallback consensus that accepts its inputs, `0 < Δ`. The
hypothesis `Finite proposer` of the claim is not used. -/
theorem accountability_f (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    AccountabilityFClaim th Δ T := by
  intro hpos hfin _ hcq hv hacc hcfg r hT hN hE hS hadm ⟨i, hi, hnf⟩
  haveI : NoMaxOrder time := noMaxOrder_of_pos hpos
  haveI : Finite node := hfin
  have hΔ : 0 ≤ Δ := le_of_lt hpos
  obtain ⟨s, hsD, hgs, hpartS⟩ := hT
  -- the times of the slot
  have hmono : ∀ a b : ℕ, a ≤ b → th.t_dead + a • Δ ≤ th.t_dead + b • Δ :=
    fun a b hab => add_le_add le_rfl (nsmul_le_nsmul_left hΔ hab)
  have hsD' : s ≤ th.t_dead := hsD ▸ le_add_of_nonneg_right hΔ
  have hD0 : ∀ a : ℕ, th.t_dead ≤ th.t_dead + a • Δ :=
    fun a => le_add_of_nonneg_right (nsmul_nonneg hΔ a)
  have hgD : ∀ a : ℕ, r.gst ≤ th.t_dead + a • Δ := fun a => le_trans hgs (le_trans hsD' (hD0 a))
  have hP : th.t_path = th.t_dead + 1 • Δ := by rw [hcfg.1, one_nsmul]
  have hA : th.t_adopt = th.t_dead + 2 • Δ := hcfg.2
  by_contra hcon
  suffices hfin' : FinalizedBy r i (th.t_dead + 4 • Δ) from hnf hfin'
  -- every correct validator participates at one index by `D − Δ`
  obtain ⟨nS0, hcS0, -⟩ := hpartS i hi
  obtain ⟨NS, -, hcNS, hNS⟩ := assemble r (fun j st => Correct j → Participating st j)
    (fun j st l st' htr h hj => QChorus.local_participating.mono htr j (h hj)) (N := 0)
    (le_trans (r.clk_le_of_le (Nat.zero_le nS0)) hcS0) (fun j => by
      by_cases hj : Correct j
      · obtain ⟨n, hcn, hn⟩ := hpartS j hj
        exact ⟨n, Nat.zero_le _, hcn, fun _ => hn⟩
      · exact ⟨0, le_rfl, le_trans (r.clk_le_of_le (Nat.zero_le nS0)) hcS0, fun h => absurd h hj⟩)
  have hpart : ∀ n, NS ≤ n → ∀ j, Correct j → Participating (r.at' n) j :=
    fun n hn j hj => participating_mono r hn (hNS j hj)
  rcases isEmpty_or_nonempty proposer with hemp | hne
  · -- no proposer: the fast path finalizes at once
    obtain ⟨m, -, hcm, hm⟩ := LEager.establish hE (E := fun st => HasFinalized st i)
      hcNS hgs (fun m hnm _ hnE => by
        have hrm := r.reachable m
        have ha : Active (r.at' m) i :=
          ⟨hi, hpart m hnm i hi, fun hh => hnE (halted_finalized hrm i hi hh)⟩
        obtain ⟨x, hx⟩ := fast_finalize_enabled_of hv ha (fun X h => hnE ⟨X, h⟩)
          (fun P => isEmptyElim P)
        exact RuleEnabled.intro (l := .fast_finalize i x) hi trivial rfl hx)
    exact ⟨m, le_trans hcm (le_trans hsD' (hD0 4)), hm⟩
  -- a correct validator halts by `D + 3Δ`: Claim 2
  by_cases hh : ∃ h, Correct h ∧ HaltedBy r h (th.t_dead + 3 • Δ)
  · obtain ⟨h, hhc, hhb⟩ := hh
    refine FinalizedBy.mono r
      (finalize_after_halt th Δ hpos hfin r hN hE h _ hhc hhb i s hi (hpartS i hi)) (le_of_eq ?_)
    rw [max_eq_right (le_trans hsD' (hD0 3)), max_eq_left (hgD 3)]
    abel
  have hnh : ∀ t, t ≤ th.t_dead + 3 • Δ → NoHaltBy r t :=
    fun t ht m j hm hj hhj => hh ⟨j, hj, m, le_trans hm ht, hhj⟩
  -- the timeline: the vote at `D`
  obtain ⟨nD, hSD, hcD⟩ := reach_deadline hS (Or.inl rfl) (le_trans hcNS hsD')
  obtain ⟨m1, hD1, hc1, hvote⟩ := votes_by hE (t := th.t_dead) hcD.le (hgD 0 |>.trans_eq (by simp))
    (hnh _ (hD0 3)) (hpart nD hSD) hv hS hcD.ge
  have hc1' : r.clk m1 = th.t_dead := le_antisymm hc1 (hcD ▸ r.clk_le_of_le hD1)
  have href1 : r.ref m1 = th.t_dead := by
    rw [r.ref_eq_of_gst_le (by rw [hc1']; exact le_trans hgs hsD'), hc1']
  -- every correct vote held by `D + Δ`
  obtain ⟨m2, h12, hc2, hvh⟩ := votes_held_by hN hΔ
    (hnh _ (by rw [href1]; simpa only [one_nsmul] using hmono 1 3 (by omega)))
    (hpart m1 (by omega)) hvote
  rw [href1] at hc2
  -- the path vote at `D + Δ`
  obtain ⟨m3, h23, hc3⟩ := reach_deadline hS (Or.inr (Or.inl rfl))
    (by rw [hP, one_nsmul]; exact hc2)
  have hvh3 : ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' m3) j s E :=
    fun j hj s hs => let ⟨E, hE'⟩ := hvh j hj s hs; ⟨E, holdsVote_mono r h23 hE'⟩
  obtain ⟨m4, h34, hc4, hent⟩ := entries_by hE (t := th.t_path) hc3.le (hP ▸ hgD 1)
    (hnh _ (hP ▸ hmono 1 3 (by omega))) (hpart m3 (by omega)) hS hcq hc3.ge hvh3
  obtain ⟨m5, h45, hc5, hpv⟩ := pathvotes_by hE (t := th.t_path) hc4 (hP ▸ hgD 1)
    (hnh _ (hP ▸ hmono 1 3 (by omega))) (hpart m4 (by omega)) hv hent
  -- every correct path vote held by `D + 2Δ`
  have href5 : r.ref m5 + Δ ≤ th.t_dead + 2 • Δ := by
    have : r.ref m5 ≤ th.t_dead + 1 • Δ := r.ref_le (hP ▸ hc5) (hgD 1)
    calc r.ref m5 + Δ ≤ th.t_dead + 1 • Δ + Δ := add_le_add this le_rfl
      _ = th.t_dead + 2 • Δ := by abel
  obtain ⟨m6, h56, hc6, hpvh⟩ := pathvotes_held_by hN hΔ
    (hnh _ (le_trans href5 (hmono 2 3 (by omega)))) (hpart m5 (by omega)) hpv
  -- adoption and input at `D + 2Δ`
  obtain ⟨m7, h67, hc7⟩ := reach_deadline hS (Or.inr (Or.inr rfl)) (hA ▸ le_trans hc6 href5)
  have hvh7 : ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' m7) j s E :=
    fun j hj s hs => let ⟨E, hE'⟩ := hvh j hj s hs; ⟨E, holdsVote_mono r (by omega) hE'⟩
  have hpvh7 : ∀ j, Correct j → ∀ s, Correct s → ∃ F, HoldsPathVote (r.at' m7) j s F :=
    fun j hj s hs => let ⟨F, hF⟩ := hpvh j hj s hs; ⟨F, holdsPathVote_mono r h67 hF⟩
  have hnhA : NoHaltBy r th.t_adopt := hnh _ (hA ▸ hmono 2 3 (by omega))
  have hgA : r.gst ≤ th.t_adopt := hA ▸ hgD 2
  obtain ⟨m8, h78, hc8, hac⟩ := accepted_by hE hc7.le hgA hnhA (hpart m7 (by omega)) hvh7 hpvh7
  obtain ⟨m9, h89, hc9, hcl⟩ := clean_by hE hc8 hgA hnhA (hpart m8 (by omega)) hcq hac
  obtain ⟨m10, h910, hc10, had⟩ := adopted_by hE hc9 hgA hnhA (hpart m9 (by omega)) hS
    (hc7 ▸ r.clk_le_of_le (by omega)) hcl
  obtain ⟨m11, h1011, hc11, hin⟩ := inputs_by hE hc10 hgA hnhA (hpart m10 (by omega)) hv hacc had
  have hr11 := r.reachable m11
  -- without evidence, all correct validators adopt the same values
  obtain ⟨q0, hq0, hq0c⟩ := hcq
  have hsame : ∀ j k p U U', Correct j → Correct k → Adopted (r.at' m11) j p U →
      Adopted (r.at' m11) k p U' → U = U' := by
    intro j k p U U' hj hk hU hU'
    by_contra hne'
    rcases adoption_split hr11 hj hk hU hU' hne' with ⟨q, hq, hqS⟩ | ⟨q, hq, hqS⟩ | hve | hnofast
    · exact hcon ⟨p, Or.inl ⟨m11, j, q, hj, hq, hqS⟩⟩
    · exact hcon ⟨p, Or.inl ⟨m11, k, q, hk, hq, hqS⟩⟩
    · obtain ⟨j₁, j₂, w, e, e', h₁, h₂, he, he', hd⟩ := hve
      exact hcon ⟨p, Or.inr ⟨m11, j₁, j₂, w, e, e', h₁, h₂, he, he', hd⟩⟩
    · refine hcon ⟨p, Or.inl ⟨m11, j, q0, hj, hq0, fun s' hs' => ?_⟩⟩
      obtain ⟨F, hF⟩ := hpvh7 j hj s' (hq0c s' hs')
      have hF11 := holdsPathVote_mono r (by omega : m7 ≤ m11) hF
      refine ⟨F, hF11, ?_⟩
      rcases sentPathVote_entry hr11 (hq0c s' hs') (holdsPathVote_sent hr11 hj (hq0c s' hs') hF11) p
        with ⟨-, hfast⟩ | ⟨hpf, -⟩
      · exact absurd hfast (hnofast s' _ (hq0c s' hs'))
      · exact hpf
  -- so every correct validator inputs one meta-block `x`
  have hrec : ∀ j, Correct j → ∃ a, fb.hasInput (fbPart (r.at' m11)) j a :=
    fun j hj => inputGiven_hasInput hr11 j hj (hin j hj)
  obtain ⟨x, hx⟩ := hrec i hi
  have hallx : ∀ j, Correct j → fb.hasInput (fbPart (r.at' m11)) j x := by
    intro j hj
    obtain ⟨a, ha⟩ := hrec j hj
    have : a = x := ent_ext_of hr11 a x fun P => by
      obtain ⟨-, hadj⟩ := hasInput_adopted hr11 j a hj ha
      obtain ⟨-, hadi⟩ := hasInput_adopted hr11 i x hi hx
      obtain ⟨U, hU, hUe⟩ := hadj P
      obtain ⟨U', hU', hU'e⟩ := hadi P
      rw [hUe, hU'e, hsame j i P U U' hj hi hU hU']
    exact this ▸ ha
  -- the fallback consensus's two-delay decision at `t = D + 2Δ`
  obtain ⟨p, hp⟩ := hadm ⟨m11, i, x, hi, hx⟩
  have hres := T.unanimous_fast (partRun p) hp x th.t_adopt hgA
    (fun j hj => (partRun_byTime_iff p _ _).mpr ⟨m11, hc11, hallx j hj⟩)
    (fun j hj k y hlt hin' => by
      rw [partRun_at'] at hin'
      rw [partRun_clk] at hlt
      exact no_input_before hS (not_le.mp hlt) hj y hin')
    (fun j hj k hle hst => by
      rw [partRun_at'] at hst
      rw [partRun_clk] at hle
      refine hnh (th.t_adopt + Δ) (le_of_eq ?_) _ j hle hj
        (stopped_halted (r.reachable _) j hj hst)
      rw [hA]; abel)
    i hi
  obtain ⟨n, hcn, hdec⟩ := (partRun_byTime_iff p _ _).mp hres
  have h4 : th.t_adopt + Δ + Δ = th.t_dead + 4 • Δ := by rw [hA]; abel
  rw [h4] at hcn
  rcases hdec with ⟨y, hy⟩ | hst
  · -- decided: the validator finalizes the output by `D + 4Δ`
    have hcn' : r.clk (max n NS) ≤ th.t_dead + 4 • Δ :=
      le_trans (clk_max_le r hcn (le_trans hcNS (le_trans hsD' (hD0 4)))) (max_self _).le
    obtain ⟨m, -, hcm, hm⟩ := finalized_of_decided hE hcn' (hgD 4) hv hi
      (hpart _ (le_max_right _ _) i hi) (fbDecided_mono r (le_max_left _ _) hy)
    exact ⟨m, hcm, hm⟩
  · -- stopped: it has halted, so it has finalized
    exact HaltedBy.finalizedBy r hi ⟨n, hcn, stopped_halted (r.reachable n) i hi hst⟩

end AccountabilityF

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.accountability_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.accountability_f
