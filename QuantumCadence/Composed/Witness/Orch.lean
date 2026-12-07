import QuantumCadence.Composed.Witness.Steps

/-! # Composed.Witness.Orch — the gate's part and the glue's premises on the composed witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3. Three of
the premises of [Composed/Schedule.lean](../Schedule.lean) on the run of
[Steps.lean](Steps.lean):

* **`OrchAdmissible`**: the gate's state can stutter at every index (its
  `tick` to the time it already reads), so its part of the run is stepped at
  every index and is the composed run read off at the gate
  (`partRun_at'_of_all`). Its labelled run is `grun`, which meets the gate's
  (O-eager) (no opening is enabled when the clock moves: every slot that
  has started is opened) and its (S-clock) (the clock is the plateau, and so
  is `now`; the starting times are whole numbers).
* **(G-eager)**: when the clock moves, every opened slot is participated
  in, completed and appended, and no slot that is not opened has passed its
  deadline on its instance's clock.
* **(G-decline)**: every slot is opened at its starting time, before its
  deadline. -/

namespace Composed.Witness

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

/-! ## The gate's run -/

/-- **The gate's labelled run** under the composed run: its states, its own
labels (a `tick` in place where the composed step is not its), the plateau
clock, GST 0. -/
noncomputable def grun : Gate.TGateRun thO :=
  plateauRun 102 (by decide) gate clbl Gate.assumptions_trivial gate_init gate_tr

@[simp] theorem grun_at' (n : ℕ) : grun.at' n = gate n := rfl
@[simp] theorem grun_clk (n : ℕ) : grun.clk n = n / 102 := rfl

/-- **The gate's (O-eager)**: the clock moves only at the end of a plateau,
when every slot that has started is opened. -/
theorem grun_eager : Gate.LEager grun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [grun_clk] at hclk
  have h101 : n % 102 = 101 := by omega
  cases l with
  | open_slot j s =>
    simp only [Gate.Label.actor, Option.some.injEq] at ha
    subst ha
    obtain ⟨-, hno, hst, -, -⟩ := Gate.enabled_open_slot_iff.mp he
    have hs : s ≤ n / 102 := hst
    exact absurd (show decide _ = true by simp only [decide_eq_true_eq]; have := j.isLt; omega) hno
  | _ => exact absurd hl id

/-- **The gate's (S-clock)**: one clock, and the clock passes no starting
time. -/
theorem grun_clock : Gate.SClock grun where
  clock_is_now _ := rfl
  stops_at_starts n s h := by
    simp only [grun_clk] at h ⊢
    have : s = thO.start_time s := rfl
    omega

/-- The orchestrator, as a component of the composed system. -/
noncomputable abbrev OC := orchC cW thG

theorem orch_all (n : ℕ) : (orchOf cW).trans (OC.proj (run.at' n)) (OC.proj (run.at' (n + 1))) :=
  ⟨clbl n, gate_tr n⟩

/-- The orchestrator's part of the run is the gate's run, read as a run of
its contract. -/
theorem grun_contract : Gate.contractRun grun = partRun (projOfAll orch_all) := by
  refine timedRun_ext (fun k => ?_) (fun k => ?_) rfl
  · rw [partRun_at'_of_all orch_all]; rfl
  · rw [partRun_clk_of_all orch_all]; rfl

/-- **The gate meets its timing model on the composed witness.** -/
theorem orchAdmissible : OrchAdmissible run :=
  ⟨projOfAll orch_all, grun, grun_contract.symm ▸ rfl, grun_eager, grun_clock⟩

/-! ## (G-eager) and (G-decline) -/

/-- **(G-eager)**: the clock moves only at the end of a plateau, where no
handler of the glue is enabled. -/
theorem gEager : GEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [run_clk] at hclk
  have h101 : n % 102 = 101 := by omega
  have hi := i.isLt
  simp only [run_at'] at he
  cases l with
  | on_open j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_open_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_gate] at ho
    exact absurd ((participating_scAt n s j).2 (by unfold loc; omega)) hp
  | on_propose j s v a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_propose_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_gate] at ho
    exact absurd ((participating_scAt n s j).2 (by unfold loc; omega)) hp
  | on_deadline j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hd⟩ := on_deadline_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_gate] at ho
    have hd' : s + 1 ≤ nowOf s n := hd
    have := nowOf_le s n
    omega
  | on_halt j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hc⟩ := on_halt_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_gate] at ho
    exact absurd ((completed_gate n s j).2 (by omega)) hc
  | append j s v =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨hf, hna⟩ := append_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [finalized_scAt] at hf
    obtain ⟨rfl, hf⟩ := hf
    have hl : 60 + j.val < loc s n := hf
    unfold loc at hl
    have := hna QChorus.Witness.X
    rw [← Bool.not_eq_true, appended_gs] at this
    exact absurd ⟨rfl, by omega⟩ this
  | _ => exact absurd hl id

/-- **(G-decline)**: every validator opens slot `s` at its starting time
`s`, before its deadline `s + 1`. -/
theorem gDecline : GDecline run := by
  intro s i _
  refine ⟨s * 102 + 8, ?_, Or.inl ?_⟩
  · show (s * 102 + 8) / 102 ≤ max 0 (s + 1); omega
  · show (orchOf cW).opened (gs (s * 102 + 8)).os i s
    rw [opened_gate]; have := i.isLt; omega

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.orchAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.orchAdmissible

/--
info: 'Composed.Witness.gEager' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.gEager

/--
info: 'Composed.Witness.gDecline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.gDecline
