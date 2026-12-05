import QuantumCadence.Coda.Liveness.GoodView
import QuantumCadence.ViewOrder

/-! # Coda.Termination — Lemma 12, proven

The three termination results of Coda, over the admissible runs of
[Schedule.lean](Schedule.lean):

* `Coda.termination : TerminationClaim Δ th` — Lemma 12
  (`lem:coda:termination`) in the late-start form of the remark that follows
  it (Appendix B (`app:coda`)): every correct validator decides by
  `τ(V*) + 5Δ`, where `V*` is the first view above view 1 that no correct
  validator enters before `T₀` and whose leader is correct;
* `Coda.termination_gst : TerminationGstClaim Δ th` — the lemma as the paper
  states it, at `T₀ = GST`;
* `Coda.eventual_termination` — the untimed form the contract field
  `FallbackConsensusTemporal.termination` ([Interfaces.lean](../Interfaces.lean))
  asks for: if every correct validator eventually starts and none stops,
  every correct validator eventually decides (`T₀` is the larger of GST and
  a time by which all of them have started); `eventual_termination_timed`
  is the same over the contract's runs (`TimedAdmissible`).

## What the theorems rest on

Besides the fields of `Admissible`, the configuration hypotheses: finitely
many validators and proposers, the honest-quorum class, `0 < Δ`, an ordered
cancellative time, and `EntryVectorsAreMetaBlocks th` (every entry vector is
the vector of a meta-block, used in Claim 13 (`clm:coda:all_enter`)).

And `ViewsHaveSuccessors view`: every view has an immediate successor.
With a last view both claims are false, by a run with two views that enters
the second before GST ([Views.lean](Liveness/Views.lean), at
`ViewsHaveSuccessors`). `viewsHaveSuccessors_of_enum` derives it from
`ViewOrderEnum` ([ViewOrder.lean](../ViewOrder.lean)), so at `view := ℕ`
(`natViewOrderEnum`) it holds.

## The proof

`V*` exists (`exists_vstar`): only finitely many views have been entered by
the time the clock reaches `T₀` (`entered_finite`), so (L-rotation) at a
view of the chain beyond all of them gives a candidate, and the least
candidate on the chain is the least of all (`vchain_or_above`). By Claim 13
(`clm:coda:all_enter`) some correct validator enters `V*`, first at a state
`m`, which is at or after `T₀` because `V*` is not entered before `T₀`; and
from there `good_view_decides` ([GoodView.lean](Liveness/GoodView.lean)). -/

namespace Coda

open Classical
open QuantumCadence

section Termination

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}
  {time : Type} [LinearOrder time]

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] in
/-- **Successors from `ViewOrderEnum`** ([ViewOrder.lean](../ViewOrder.lean)):
a view order with the liveness class has the hypothesis
`ViewsHaveSuccessors` of the theorems below. -/
theorem viewsHaveSuccessors_of_enum [e : ViewOrderEnum view vord] : ViewsHaveSuccessors view :=
  fun V => ⟨e.succ V, e.next_succ V⟩

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] in
/-- Every finite list of views misses the chain from some index on. -/
theorem vchain_eventually_notin (hsucc : ViewsHaveSuccessors view) :
    ∀ L : List view, ∃ K, ∀ k, K ≤ k → vchain hsucc k ∉ L
  | [] => ⟨0, fun _ _ h => by simp at h⟩
  | Y :: L => by
    obtain ⟨K, hK⟩ := vchain_eventually_notin hsucc L
    by_cases hY : ∃ k₀, Y = vchain hsucc k₀
    · obtain ⟨k₀, rfl⟩ := hY
      refine ⟨max K (k₀ + 1), fun k hk h => ?_⟩
      rcases List.mem_cons.mp h with h | h
      · have := vchain_inj hsucc h
        omega
      · exact hK k (le_trans (le_max_left _ _) hk) h
    · refine ⟨K, fun k hk h => ?_⟩
      rcases List.mem_cons.mp h with h | h
      · exact hY ⟨k, h.symm⟩
      · exact hK k hk h

/-- **A candidate for `V*` on the chain**: under (L-rotation), for every
time `T₀` some view of the chain is above view 1, is entered by no correct
validator before `T₀`, and has a correct leader. -/
theorem exists_vstar_candidate (hsucc : ViewsHaveSuccessors view) {r : TCodaRun th time}
    (hrot : ∃ k, LeaderRotation k th) (T₀ : time) :
    ∃ k, VStarCandidate r T₀ (vchain hsucc k) := by
  obtain ⟨N, hN⟩ := r.clk_unbounded T₀
  obtain ⟨L, hL⟩ := entered_finite r N
  obtain ⟨K, hK⟩ := vchain_eventually_notin hsucc L
  obtain ⟨w, hw⟩ := hrot
  obtain ⟨j, W, -, hVP, hCL⟩ := hw (vchain hsucc (max K 1))
  obtain rfl := viewPlus_vchain hsucc _ j W hVP
  refine ⟨max K 1 + j, ?_, ?_, hCL⟩
  · exact vchain_lt hsucc (k := 0) (by omega)
  · rintro ⟨n, i, -, hn, hE⟩
    have hnN : n ≤ N := by
      rcases le_or_gt n N with h | h
      · exact h
      · exact absurd (lt_of_lt_of_le hn (le_trans hN (r.clk_le_of_le h.le))) (lt_irrefl _)
    exact hK _ (by omega) (hL i _ (entered_run r hE hnN))

/-- **`V*` exists** (Appendix B (`app:coda`), the remark after Lemma 12
(`lem:coda:termination`)): under (L-rotation), for every time `T₀` there is
a first view above view 1 that no correct validator enters before `T₀` and
whose leader is correct, and it is on the chain. -/
theorem exists_vstar (hsucc : ViewsHaveSuccessors view) {r : TCodaRun th time}
    (hrot : ∃ k, LeaderRotation k th) (T₀ : time) :
    ∃ k, IsVStar r T₀ (vchain hsucc k) := by
  have hex := exists_vstar_candidate hsucc (r := r) hrot T₀
  refine ⟨Nat.find hex, Nat.find_spec hex, fun W hW => ?_⟩
  rcases vchain_or_above hsucc W with ⟨k, rfl⟩ | hab
  · exact vchain_le hsucc (Nat.find_min' hex hW)
  · exact vle_of_lt (hab _)

/-- **Termination with a late start** — Lemma 12 (`lem:coda:termination`) in
the form of the remark that follows it (Appendix B (`app:coda`)):
`TerminationClaim` of [Schedule.lean](Schedule.lean): if every correct
validator has started by a time `T₀ ≥ GST` and none stops, every correct
validator decides by `τ(V*) + 5Δ`. Hypotheses on the configuration:
finitely many validators and proposers, a supermajority of correct
validators, `0 < Δ`, every entry vector is a meta-block, every view has a
successor. -/
theorem termination [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view) :
    TerminationClaim Δ th := by
  intro r adm T₀ hgT hstart hnostop
  obtain ⟨k, hvs⟩ := exists_vstar hsucc (r := r) adm.rotation T₀
  obtain ⟨n, j, hj, hE⟩ := all_enter hΔ hmb hsucc adm (fun i hi => by
      obtain ⟨n, x, -, hs⟩ := hstart i hi
      exact ⟨n, _, startedWith_entered (r.reachable n) hs⟩) hnostop k
  obtain ⟨m, hm⟩ := exists_firstCorrectEntry r ⟨n, j, hj, hE⟩
  have hTm : T₀ ≤ r.clk m := by
    by_contra h
    obtain ⟨i, hi, hEi⟩ := hm.1
    exact hvs.1.2.1 ⟨m, i, hi, not_le.mp h, hEi⟩
  have hV0 : vchain hsucc k ≠ vord.zero := fun h => vlt_irrefl vord.zero (by
    have := hvs.1.1
    rwa [h] at this)
  refine ⟨_, m, hvs, hm, good_view_decides hΔ hsucc adm hnostop hm hV0 (le_trans hgT hTm)
    hvs.1.2.2 (fun i hi => ?_)⟩
  obtain ⟨n, x, hc, hs⟩ := hstart i hi
  exact ⟨n, le_trans hc hTm, _, startedWith_entered (r.reachable n) hs⟩

/-- **Termination** — Lemma 12 (`lem:coda:termination`) as the paper states
it, at `T₀ = GST`: `TerminationGstClaim` of [Schedule.lean](Schedule.lean),
verbatim, under the hypotheses of `termination`. -/
theorem termination_gst [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view) :
    TerminationGstClaim Δ th := fun r adm hstart hnostop =>
  termination hΔ hmb hsucc r adm r.gst le_rfl hstart hnostop

/-- **Eventual termination** — the termination property of the fallback
consensus ("If every correct validator inputs, every correct validator
eventually outputs", required "only when no correct validator stops taking
part"), in an admissible run of Coda: if every correct validator eventually
starts with some input and none ever stops, every correct validator
eventually decides. `termination` at `T₀`, the larger of GST and a time by
which every correct validator has started. -/
theorem eventual_termination [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    (r : TCodaRun th time) (adm : Admissible Δ r)
    (hstart : ∀ i, ¬ nset.is_byz i = true → ∃ n x, StartedWith (r.at' n) i x)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i) :
    ∀ i, ¬ nset.is_byz i = true → ∃ n x, HasDecided (r.at' n) i x := by
  obtain ⟨N, hN⟩ := exists_common_eventually (α := node) (fun i => ¬ nset.is_byz i = true)
    (fun i k => ∃ x, StartedWith (r.at' k) i x) (fun i hi => by
      obtain ⟨n, x, hs⟩ := hstart i hi
      exact ⟨n, fun k hk => ⟨x, startedWith_run r hs hk⟩⟩)
  obtain ⟨_, _, -, -, hdec⟩ := termination hΔ hmb hsucc r adm (max r.gst (r.clk N))
    (le_max_left _ _) (fun i hi => by
      obtain ⟨x, hx⟩ := hN i hi N le_rfl
      exact ⟨N, x, le_max_right _ _, hx⟩) hnostop
  intro i hi
  obtain ⟨n, x, -, h⟩ := hdec i hi
  exact ⟨n, x, h⟩

/-- **Eventual termination on the contract's runs**: `eventual_termination`
for a run as `FallbackConsensusTemporal` sees it, admissible in the sense of
`TimedAdmissible` (an admissible labelling with the same states). -/
theorem eventual_termination_timed [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    (tr : TimedCodaRun th time) (adm : TimedAdmissible Δ tr)
    (hstart : ∀ i, ¬ nset.is_byz i = true → ∃ n x, StartedWith (tr.at' n) i x)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (tr.at' n) i) :
    ∀ i, ¬ nset.is_byz i = true → ∃ n x, HasDecided (tr.at' n) i x := by
  obtain ⟨r, hat, -, -, hadm⟩ := adm
  intro i hi
  obtain ⟨n, x, h⟩ := eventual_termination hΔ hmb hsucc r hadm
    (fun i hi => by
      obtain ⟨n, x, h⟩ := hstart i hi
      exact ⟨n, x, by rw [← hat n]; exact h⟩)
    (fun i hi n => by rw [← hat n]; exact hnostop i hi n) i hi
  exact ⟨n, x, by rw [hat n]; exact h⟩

end Termination

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.exists_vstar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.exists_vstar

/--
info: 'Coda.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.termination

/--
info: 'Coda.termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.termination_gst

/--
info: 'Coda.eventual_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.eventual_termination

/--
info: 'Coda.eventual_termination_timed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.eventual_termination_timed
