import QuantumCadence.Composed.WitnessBacklog.Steps
import QuantumCadence.Composed.Witness.Orch

/-! # Composed.Witness.Backlog.Orch — the gate's part and the glue's premises on the backlog witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R1.
Three of the premises of [Composed/Schedule.lean](../Schedule.lean) on the
run of [Steps.lean](Steps.lean):

* **`OrchAdmissible`**: the gate's part of the run is the composed run read
  off at the gate. Its labelled run `bgrun` meets the gate's (O-eager): the
  clock moves before GST with openings enabled (slot 33's from clock 36 on
  would be, were it not for the width; before that the stalled slots'
  openings are fired at once, but nothing obliges it), and from GST on only
  at the end of a block, when every slot that has started is opened. It
  meets the gate's (S-clock): the clock is `now` and moves by one.
* **(G-eager)**: the clock moves past GST only at the end of a block from
  block 70 on, when every opened slot is participated in, completed and
  appended, and no slot that is not opened has passed its deadline on its
  instance's clock. Before GST the stalled slots' completions are not
  enabled (nobody has halted), so no handler is pending at a clock move
  there either; the premise asks nothing of those moves.
* **(G-decline)**: slots 33–35 are declined by every validator at their
  deadlines `D_s ≤ 36 = max(GST, D_s)`, by the "declined" disjunct; every
  other slot is opened at its starting time. -/

namespace Composed.Witness.Backlog

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

-- The kernel's check of `bgrun_contract` reads the clock through the runs'
-- structures and needs more than the default budget.
set_option maxHeartbeats 4000000

/-! ## The gate's run -/

/-- The gate starts where the composed witness's does. -/
theorem bgate_zero : bgate 0 = gate 0 := by
  simp only [bgate, gate, Gate.State.mk.injEq]
  refine ⟨bclk_pre (by decide), ?_, ?_⟩ <;> funext i s <;> simp

/-- **The gate's labelled run** under the backlog witness: its states, its
own labels, the run's clock, GST `36`. -/
noncomputable def bgrun : Gate.TGateRun thO where
  at' := bgate
  lbl := bclbl
  holds := Gate.assumptions_trivial
  starts := by rw [bgate_zero]; exact gate_init
  steps := bgate_tr
  clk := bclk
  clk_mono := bclk_mono
  clk_unbounded t := ⟨102 * t + 7140, by rw [bclk_reg (by omega)]; omega⟩
  gst := 36

@[simp] theorem bgrun_at' (n : ℕ) : bgrun.at' n = bgate n := rfl
@[simp] theorem bgrun_clk (n : ℕ) : bgrun.clk n = bclk n := rfl
@[simp] theorem bgrun_gst : bgrun.gst = 36 := rfl

/-- A clock move before block 36 is to a time no later than GST. -/
theorem bclk_succ_le_gst {n : ℕ} (h : n < 3672) : bclk (n + 1) ≤ 36 := by
  unfold bclk; split_ifs <;> omega

/-- At the end of a block from block 70 on, every validator has opened every
slot that has started. -/
theorem opened_all {n s : ℕ} (hn : 7140 ≤ n) (h101 : n % 102 = 101) (hs : s ≤ bclk n)
    (j : Fin 4) : openAt s j < n := by
  rw [bclk_reg hn] at hs
  have := j.isLt
  unfold openAt; split_ifs <;> omega

/-- **The gate's (O-eager)**: the clock moves past GST only at the end of a
block from block 70 on, when every slot that has started is opened. -/
theorem bgrun_eager : Gate.LEager bgrun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [bgrun_clk, bgrun_gst] at hclk ⊢
  obtain ⟨h101, hr⟩ := bclk_move hclk
  rcases hr with hlt | hge
  · exact bclk_succ_le_gst hlt
  exfalso
  cases l with
  | open_slot j s =>
    simp only [Gate.Label.actor, Option.some.injEq] at ha
    subst ha
    obtain ⟨-, hno, hst, -, -⟩ := Gate.enabled_open_slot_iff.mp he
    have hs : s ≤ bclk n := hst
    exact absurd (show decide _ = true by
      simp only [decide_eq_true_eq]; exact opened_all hge h101 hs j) hno
  | _ => exact absurd hl id

/-- **The gate's (S-clock)**: one clock, and the clock passes no starting
time. -/
theorem bgrun_clock : Gate.SClock bgrun where
  clock_is_now _ := rfl
  stops_at_starts n s h := by
    simp only [bgrun_clk] at h ⊢
    have : s = thO.start_time s := rfl
    have := bclk_succ_le n
    omega

theorem orch_allB (n : ℕ) :
    (orchOf cW).trans (OC.proj (brun.at' n)) (OC.proj (brun.at' (n + 1))) :=
  ⟨bclbl n, bgate_tr n⟩

/-- The orchestrator's part of the run is the gate's run, read as a run of
its contract. -/
theorem bgrun_contract : Gate.contractRun bgrun = partRun (projOfAll orch_allB) := by
  refine timedRun_ext (fun k => ?_) (fun k => ?_) rfl
  · rw [partRun_at'_of_all orch_allB]; rfl
  · rw [partRun_clk_of_all orch_allB]; rfl

/-- **The gate meets its timing model on the backlog witness.** -/
theorem orchAdmissibleB : OrchAdmissible brun :=
  ⟨projOfAll orch_allB, bgrun, bgrun_contract.symm ▸ rfl, bgrun_eager, bgrun_clock⟩

/-! ## (G-eager) and (G-decline) -/

/-- **(G-eager)**: the clock moves past GST only at the end of a block from
block 70 on, where no handler of the glue is enabled. -/
theorem gEagerB : GEager brun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [brun_clk, brun_gst] at hclk ⊢
  obtain ⟨h101, hr⟩ := bclk_move hclk
  rcases hr with hlt | hge
  · exact bclk_succ_le_gst hlt
  exfalso
  simp only [brun_at'] at he
  cases l with
  | on_open j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_open_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    refine hp ((participating_bgs n s j).2 ?_)
    have := j.isLt
    unfold openAt at ho; unfold locSt locDc loc
    split_ifs at ho <;> omega
  | on_propose j s v a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_propose_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    refine hp ((participating_bgs n s j).2 ?_)
    have := j.isLt
    unfold openAt at ho; unfold locSt locDc loc
    split_ifs at ho <;> omega
  | on_deadline j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hd⟩ := on_deadline_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    have := j.isLt
    by_cases hs : s < 36
    · exact ho (by unfold openAt; split_ifs <;> omega)
    · rw [sc_bgs, scB_reg (by omega)] at hd
      generalize hm : n - 3468 = m at hd
      have hd' : s + 1 ≤ nowOf s m := hd
      have := nowOf_le s m
      unfold openAt at ho; rw [if_neg (by omega), if_neg hs] at ho
      omega
  | on_halt j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hc⟩ := on_halt_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    rw [completed_bgate] at hc
    have := j.isLt
    unfold openAt at ho; unfold doneAt at hc
    split_ifs at ho hc <;> omega
  | append j s v =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨hf, hna⟩ := append_guards (orch := orchOf cW) (sc := scOf cW) he
    have := j.isLt
    have h' := hna (blkB s)
    rw [← Bool.not_eq_true, appended_bgs] at h'
    refine h' ⟨rfl, ?_⟩
    rw [finalized_bgs] at hf
    unfold appAt
    rcases hf with ⟨hs, -, -⟩ | ⟨hs1, hs2, -, -⟩ | ⟨hs, -, hk⟩
    · rw [if_pos hs]; omega
    · rw [if_neg (by omega), if_pos hs2]; omega
    · unfold loc at hk
      rw [if_neg (by omega), if_neg (by omega)]; omega
  | _ => exact absurd hl id

/-- **(G-decline)**: every validator declines slots 33–35 at their
deadlines, by `max(GST, D_s) = 36`, the "declined" disjunct; every other
slot `s` is opened at its starting time `s`, before its deadline. -/
theorem gDeclineB : GDecline brun := by
  intro s i _
  have := i.isLt
  by_cases h1 : s < 33
  · refine ⟨102 * s + 8, ?_, Or.inl ?_⟩
    · have e := bclk_pre (n := 102 * s + 8) (by omega)
      show bclk (102 * s + 8) ≤ max 36 (s + 1)
      omega
    · show (orchOf cW).opened (bgs (102 * s + 8)).os i s
      rw [opened_bgate]; unfold openAt; rw [if_pos h1]; omega
  by_cases h2 : s < 36
  · refine ⟨102 * s + 110, ?_, Or.inr ?_⟩
    · show bclk (102 * s + 110) ≤ max 36 (s + 1)
      unfold bclk; split_ifs <;> omega
    · show (scOf cW).declined ((bgs (102 * s + 110)).sc_state s) i
      rw [declined_bgs]; unfold locDc; omega
  · refine ⟨102 * s + 3480, ?_, Or.inl ?_⟩
    · have e := bclk_reg (n := 102 * s + 3480) (by omega)
      show bclk (102 * s + 3480) ≤ max 36 (s + 1)
      omega
    · show (orchOf cW).opened (bgs (102 * s + 3480)).os i s
      rw [opened_bgate]; unfold openAt; rw [if_neg h1, if_neg h2]; omega

end Composed.Witness.Backlog

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Backlog.orchAdmissibleB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.orchAdmissibleB

/--
info: 'Composed.Witness.Backlog.gEagerB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.gEagerB

/--
info: 'Composed.Witness.Backlog.gDeclineB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.gDeclineB
