import QuantumCadence.Coda.Latency
import QuantumCadence.Coda.Witness.Termination

/-! # Coda.LatencyWitness — the premises of the latency bound are jointly satisfiable

A conditional theorem whose premises can never hold together proves nothing.
`Coda.bounded_decision` ([Latency.lean](../Latency.lean)) holds in every run
that meets `BoundedAdmissible Δ k` ([Schedule.lean](../Schedule.lean)) and
the antecedents of `BoundedDecisionClaim`. This file exhibits one
configuration and one labelled timed run of the Coda model that meet all of
them at once, with a view entered before GST, so that the one premise the
bound adds, (T-bounded), has an instance:

* `boundedG : TimerBounded 1 runG`, and `runG_boundedAdmissible :
  BoundedAdmissible 1 2 runG`;
* `runG_view_before_gst`: a correct validator enters view 1 at a state
  before GST;
* `bounded_decision_premises_satisfiable`: every hypothesis of
  `Coda.bounded_decision` and every antecedent of its claim, together, with
  a view entered before GST;
* `runG_bounded_decision`: the conclusion for this run, by applying the
  theorem, and `runG_contract_boundedAdmissible`, the run read without
  labels is admissible for the bound in the contract's sense.

## The run

It is the run `runG` of [Termination.lean](Termination.lean): the
termination witness's run with GST at 5. View 1 is entered by the three
correct validators at clock 0, before GST, and its timers expire at clock 5,
at GST, within `GST + 5Δ = 10`; every later view is entered at or after GST,
where (T-punctual) applies. No correct validator ever stops, so the
antecedent on stopping holds over every horizon, and every correct
validator has started by clock 0. (L-rotation) holds with `k = 2`, so the
bound is `(9 · 2 + 5)Δ = 23` after `t = GST = 5`. -/

namespace Coda.LatencyWitness

open QuantumCadence
open Coda.TerminationWitness
open scoped QuantumCadence.Timed

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder hqeW

/-- Evaluate the observables of [Schedule.lean](../Schedule.lean) at `st`. -/
local macro "wobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Sent, Holds, Entered, StartedWith, HasStopped, HasDecided,
      TimerExpired, Veil.FieldRepresentation.get, st, run, runG])

/-- **(T-bounded)** with GST 5: only view 1 is entered before GST, at clock
0, and the timer of view 1 of the correct validator `i` expires at step
`36 + i`, at clock 5. -/
theorem boundedG : TimerBounded 1 runG := by
  intro m i V _ hent hlt
  obtain ⟨hi3, he⟩ := entersAtG_bound hent
  have hlt' : clk m < 5 := hlt
  refine ⟨54 * V + 36 + i.val, ?_, ?_⟩
  · show lbl _ = _
    rw [lbl_period (by omega)]
    revert hi3
    fin_cases i <;> intro hi3 <;> first | rfl | (simp at hi3)
  · show clk (54 * V + 36 + i.val + 1) ≤ 10
    simp only [clk] at hlt' ⊢
    split_ifs at hlt' ⊢ <;> omega

/-- **The run with GST 5 is admissible for the bound** at `Δ = 1` and the
rotation window `k = 2`. -/
theorem runG_boundedAdmissible : BoundedAdmissible 1 2 runG :=
  ⟨runG_admissible, rotation, boundedG⟩

/-- **A view entered before GST**: validator 0 enters view 1 (the number
`0`) at a state whose clock, 0, is below GST, 5. -/
theorem runG_view_before_gst :
    ∃ (i : Fin 4) (m : Nat), ¬ nsetW.is_byz i = true ∧ EntersAt runG i 0 m ∧ runG.clk m < runG.gst := by
  have h1 : Entered (runG.at' 1) (0 : Fin 4) (0 : ℕ) := by wobs
  obtain ⟨m, hm, hent⟩ := exists_entersAt runG h1
  refine ⟨0, m, by decide, hent, ?_⟩
  show clk m < 5
  simp only [clk]
  split_ifs <;> omega

/-- **The premises of the latency bound are jointly satisfiable.** The
instance binders are those of `Coda.bounded_decision`; the conjuncts are
`0 < Δ`, `EntryVectorsAreMetaBlocks`, `ViewsHaveSuccessors`,
`BoundedAdmissible Δ k`, `t ≥ GST`, every correct validator started by `t`,
none stopped by `t + (9k + 5)Δ`, and a correct validator entering a view
before GST. -/
theorem bounded_decision_premises_satisfiable :
    ∃ (node nodeset proposer entry mb view : Type) (_ : Inhabited node) (_ : Inhabited nodeset)
      (_ : Inhabited proposer) (_ : Inhabited entry) (_ : Inhabited mb) (_ : Inhabited view)
      (nset : ByzNodeSet node nodeset) (_ : ByzNodeSetCounting node nodeset nset)
      (_ : TotalOrderWithMinimum view) (_ : Fintype node) (_ : Fintype proposer)
      (_ : ByzNodeSetHonestQuorum node nodeset nset)
      (time : Type) (_ : LinearOrder time) (_ : AddCommMonoid time)
      (_ : IsOrderedCancelAddMonoid time) (Δ : time)
      (th : Coda.Theory node nodeset proposer entry mb view) (r : TCodaRun th time) (k : Nat)
      (t : time),
      0 < Δ ∧ EntryVectorsAreMetaBlocks th ∧ ViewsHaveSuccessors view ∧
      BoundedAdmissible Δ k r ∧ r.gst ≤ t ∧
      (∀ i, ¬ nset.is_byz i = true → ∃ n x, r.clk n ≤ t ∧ StartedWith (r.at' n) i x) ∧
      (∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ t + (9 * k + 5) • Δ →
        ¬ HasStopped (r.at' n) i) ∧
      (∃ i V m, ¬ nset.is_byz i = true ∧ EntersAt r i V m ∧ r.clk m < r.gst) :=
  ⟨Fin 4, ByzNSet 4, Unit, Bool, Bool, ℕ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, nsetW, cntW, QuantumCadence.natViewOrder,
    fintypeNode, fintypeProposer, hqeW, ℕ, inferInstance, inferInstance, inferInstance, 1, theory,
    runG, 2, 5, delta_pos, entryVectorsAreMetaBlocks, viewsHaveSuccessors, runG_boundedAdmissible,
    le_rfl,
    fun i hi => let ⟨n, x, h, hs⟩ := run_antecedents.2.1 i hi;
      ⟨n, x, le_trans h (Nat.zero_le 5), hs⟩,
    fun i hi n _ => run_never_stops i hi n,
    let ⟨i, m, hi, hent, hlt⟩ := runG_view_before_gst; ⟨i, 0, m, hi, hent, hlt⟩⟩

/-- **`Coda.bounded_decision` applies to the run with GST 5**, at `k = 2`
and `t = GST = 5`: every correct validator has decided by `5 + 23`. -/
theorem runG_bounded_decision :
    ∀ i, ¬ nsetW.is_byz i = true →
      ∃ n x, runG.clk n ≤ 5 + (9 * 2 + 5) • 1 ∧ HasDecided (runG.at' n) i x :=
  Coda.bounded_decision delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors 2 runG
    runG_boundedAdmissible 5 le_rfl
    (fun i hi => let ⟨n, x, h, hs⟩ := run_antecedents.2.1 i hi;
      ⟨n, x, le_trans h (Nat.zero_le 5), hs⟩)
    (fun i hi n _ => run_never_stops i hi n)

/-- The run with GST 5 without its labels: a run of the contract's
`TimedRun`. -/
noncomputable def trG : TimedCodaRun theory ℕ :=
  runG.toTimedRun _ _ ⟨holds, starts⟩ (fun n => ⟨_, runG.steps n⟩)

/-- **The unlabelled run is admissible for the bound** in the contract's
sense: `runG` is its labelling. -/
theorem runG_contract_boundedAdmissible : TimedBoundedAdmissible 1 2 trG :=
  ⟨runG, fun _ => rfl, fun _ => rfl, rfl, runG_boundedAdmissible⟩

/-- **The unlabelled run is admissible for the bound of Coda's instance of
the contract**, `Coda.fallbackConsensusTemporal` at this configuration and
the rotation window `2`, whose latency constant is `23`. -/
theorem runG_instance_boundedAdmissible :
    (Coda.fallbackConsensusTemporal theory delta_pos entryVectorsAreMetaBlocks
      viewsHaveSuccessors 2).BoundedAdmissible trG ∧
    (Coda.fallbackConsensusTemporal theory delta_pos entryVectorsAreMetaBlocks
      viewsHaveSuccessors 2).ℓ = 23 :=
  ⟨runG_contract_boundedAdmissible, rfl⟩

end Coda.LatencyWitness

/-! ## The pinned trust base -/

/--
info: 'Coda.LatencyWitness.runG_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_boundedAdmissible

/--
info: 'Coda.LatencyWitness.bounded_decision_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.bounded_decision_premises_satisfiable

/--
info: 'Coda.LatencyWitness.runG_bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_bounded_decision

/--
info: 'Coda.LatencyWitness.runG_contract_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_contract_boundedAdmissible

/--
info: 'Coda.LatencyWitness.runG_instance_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_instance_boundedAdmissible
