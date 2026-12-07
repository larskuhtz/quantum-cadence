import QuantumCadence.Composed.WitnessStall.Steps
import QuantumCadence.Composed.Witness.Orch

/-! # Composed.Witness.Stall.Orch — the gate's part and the glue's premises on the stall witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage W1.
Three of the premises of [Composed/Schedule.lean](../Schedule.lean) on the
run of [Steps.lean](Steps.lean):

* **`OrchAdmissible`**: the gate's part of the run is the composed run read
  off at the gate (its state can stutter at every index). Its labelled run
  `sgrun` meets the gate's (O-eager): the clock moves at index 0 with slot
  0's opening enabled, to `1 ≤ GST`, and at the end of plateau 1, to
  `2 = GST`; at every later move every slot that has started is opened. It
  meets the gate's (S-clock): the clock is `now` and moves by one.
* **(G-eager)**: the clock moves past GST only at the end of a plateau from
  plateau 2 on, when every opened slot, slot 0 included, is participated in,
  completed and appended, and no slot that is not opened has passed its
  deadline on its instance's clock.
* **(G-decline)**: slot 0 is declined by every validator at clock
  `1 ≤ max(GST, D_0)`, by the "declined" disjunct; every other slot is
  opened at its starting time. -/

namespace Composed.Witness.Stall

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

/-! ## The gate's run -/

/-- The gate starts where the composed witness's does. -/
theorem sgate_zero : sgate 0 = gate 0 := by
  simp only [sgate, gate, Gate.State.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩ <;> funext i s <;> simp

/-- **The gate's labelled run** under the stall witness: its states, its
own labels, the run's clock, GST `2`. -/
noncomputable def sgrun : Gate.TGateRun thO where
  at' := sgate
  lbl := sclbl
  holds := Gate.assumptions_trivial
  starts := by rw [sgate_zero]; exact gate_init
  steps := sgate_tr
  clk := sclk
  clk_mono := sclk_mono
  clk_unbounded t := ⟨(t + 1) * 102, by rw [sclk_of_ge (by omega)]; omega⟩
  gst := 2

@[simp] theorem sgrun_at' (n : ℕ) : sgrun.at' n = sgate n := rfl
@[simp] theorem sgrun_clk (n : ℕ) : sgrun.clk n = sclk n := rfl
@[simp] theorem sgrun_gst : sgrun.gst = 2 := rfl

/-- At the end of a plateau from plateau 2 on, every validator has opened
every slot that has started. -/
theorem opened_all {n s : ℕ} (h101 : n % 102 = 101) (hs : s ≤ n / 102)
    (j : Fin 4) : openAt s j < n := by
  have := j.isLt
  unfold openAt; split_ifs <;> omega

/-- **The gate's (O-eager)**: the clock moves past GST only at the end of a
plateau from plateau 2 on, when every slot that has started is opened. The
stall: at index 0 slot 0's opening is enabled and the clock moves to
`1 ≤ GST`. -/
theorem sgrun_eager : Gate.LEager sgrun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [sgrun_clk, sgrun_gst] at hclk ⊢
  rcases sclk_move hclk with h0 | ⟨hn, h101⟩
  · subst h0; decide
  by_cases h1 : n / 102 = 1
  · rw [sclk_of_ge (by omega)]; omega
  exfalso
  cases l with
  | open_slot j s =>
    simp only [Gate.Label.actor, Option.some.injEq] at ha
    subst ha
    obtain ⟨-, hno, hst, -, -⟩ := Gate.enabled_open_slot_iff.mp he
    have hs : s ≤ sclk n := hst
    rw [sclk_of_ge hn] at hs
    exact absurd (show decide _ = true by
      simp only [decide_eq_true_eq]; exact opened_all h101 hs j) hno
  | _ => exact absurd hl id

/-- **The gate's (S-clock)**: one clock, and the clock passes no starting
time. -/
theorem sgrun_clock : Gate.SClock sgrun where
  clock_is_now _ := rfl
  stops_at_starts n s h := by
    simp only [sgrun_clk] at h ⊢
    have : s = thO.start_time s := rfl
    have := sclk_succ_le n
    omega

theorem orch_allS (n : ℕ) :
    (orchOf cW).trans (OC.proj (srun.at' n)) (OC.proj (srun.at' (n + 1))) :=
  ⟨sclbl n, sgate_tr n⟩

/-- The orchestrator's part of the run is the gate's run, read as a run of
its contract. -/
theorem sgrun_contract : Gate.contractRun sgrun = partRun (projOfAll orch_allS) := by
  refine timedRun_ext (fun k => ?_) (fun k => ?_) rfl
  · rw [partRun_at'_of_all orch_allS]; rfl
  · rw [partRun_clk_of_all orch_allS]; rfl

/-- **The gate meets its timing model on the stall witness.** -/
theorem orchAdmissibleS : OrchAdmissible srun :=
  ⟨projOfAll orch_allS, sgrun, sgrun_contract.symm ▸ rfl, sgrun_eager, sgrun_clock⟩

/-! ## (G-eager) and (G-decline) -/

/-- **(G-eager)**: the clock moves past GST only at the end of a plateau
from plateau 2 on, where no handler of the glue is enabled. -/
theorem gEagerS : GEager srun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [srun_clk, srun_gst] at hclk ⊢
  rcases sclk_move hclk with h0 | ⟨hn, h101⟩
  · subst h0; decide
  by_cases h1 : n / 102 = 1
  · rw [sclk_of_ge (by omega)]; omega
  exfalso
  have ht : 2 ≤ n / 102 := by omega
  simp only [srun_at'] at he
  cases l with
  | on_open j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_open_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_sgate] at ho
    by_cases hs : s = 0
    · subst hs
      have hl : loc0 n = 76 := by unfold loc0; rw [if_neg (by omega), if_neg (by omega)]; omega
      exact hp ((participating_sgs0 n j).2 (by rw [hl]; omega))
    · unfold openAt at ho; rw [if_neg hs] at ho
      exact hp ((participating_sgs hs n j).2 (by unfold loc; have := j.isLt; omega))
  | on_propose j s v a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_propose_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_sgate] at ho
    by_cases hs : s = 0
    · subst hs
      have hl : loc0 n = 76 := by unfold loc0; rw [if_neg (by omega), if_neg (by omega)]; omega
      exact hp ((participating_sgs0 n j).2 (by rw [hl]; omega))
    · unfold openAt at ho; rw [if_neg hs] at ho
      exact hp ((participating_sgs hs n j).2 (by unfold loc; have := j.isLt; omega))
  | on_deadline j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hd⟩ := on_deadline_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_sgate] at ho
    by_cases hs : s = 0
    · subst hs
      exact ho (by unfold openAt; rw [if_pos rfl]; have := j.isLt; omega)
    · rw [sc_sgs, scS_ne hs] at hd
      have hd' : s + 1 ≤ nowOf s n := hd
      have := nowOf_le s n
      unfold openAt at ho; rw [if_neg hs] at ho
      omega
  | on_halt j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hc⟩ := on_halt_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_sgate] at ho
    rw [completed_sgate] at hc
    have := j.isLt
    unfold openAt at ho; unfold doneAt at hc
    split_ifs at ho hc <;> omega
  | append j s v =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨hf, hna⟩ := append_guards (orch := orchOf cW) (sc := scOf cW) he
    have := j.isLt
    by_cases hs : s = 0
    · subst hs
      rw [finalized_sgs0] at hf
      obtain ⟨rfl, -⟩ := hf
      have h' := hna WitnessDecline.X0
      rw [← Bool.not_eq_true, appended_sgs] at h'
      exact h' ⟨by simp [blk], by rw [show appAt 0 j = 86 + j.val from if_pos rfl]; omega⟩
    · rw [finalized_sgs hs] at hf
      obtain ⟨rfl, hf⟩ := hf
      have hl : 60 + j.val < loc s n := hf
      unfold loc at hl
      have h' := hna QChorus.Witness.X
      rw [← Bool.not_eq_true, appended_sgs] at h'
      exact h' ⟨by simp [blk, hs], by simp only [appAt, if_neg hs]; omega⟩
  | _ => exact absurd hl id

/-- **(G-decline)**: every validator declines slot 0 at clock `1`, by
`max(GST, D_0) = 2`, the "declined" disjunct; every other slot `s` is
opened at its starting time `s`, before its deadline. -/
theorem gDeclineS : GDecline srun := by
  intro s i _
  by_cases hs : s = 0
  · subst hs
    refine ⟨6, ?_, Or.inr ?_⟩
    · show sclk 6 ≤ max 2 (0 + 1); decide
    · show (scOf cW).declined ((sgs 6).sc_state 0) i
      rw [declined_sgs0, show loc0 6 = 4 from rfl]; exact i.isLt
  · refine ⟨s * 102 + 8, ?_, Or.inl ?_⟩
    · show sclk (s * 102 + 8) ≤ max 2 (s + 1)
      rw [sclk_of_ge (by omega)]; omega
    · show (orchOf cW).opened (sgs (s * 102 + 8)).os i s
      rw [opened_sgate]; unfold openAt; rw [if_neg hs]; have := i.isLt; omega

end Composed.Witness.Stall

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Stall.orchAdmissibleS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.orchAdmissibleS

/--
info: 'Composed.Witness.Stall.gEagerS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.gEagerS

/--
info: 'Composed.Witness.Stall.gDeclineS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.gDeclineS
