import QuantumCadence.Composed.WitnessByz.Steps
import QuantumCadence.Composed.Witness.Orch

/-! # Composed.WitnessByz.Orch — the gate's part and the glue's premises on the run with a Byzantine validator

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R5. As
[Witness/Orch.lean](../Witness/Orch.lean), on the run of
[Steps.lean](Steps.lean):

* **`OrchAdmissible`**: the gate's part of the run is the composed run read
  off at the gate; its labelled run `bgrun` meets (O-eager) (every slot that
  has started is opened by every correct validator when the clock moves;
  validator 3 has no opening to take, `open_slot` requires a correct actor)
  and the gate's (S-clock).
* **(G-eager)**: when the clock moves, every slot opened by a correct
  validator is participated in, completed and appended by it.
* **(G-decline)**: every correct validator opens slot `s` at its starting
  time, before its deadline. -/

namespace Composed.WitnessByz

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness (cW thO nd nd_val dv TickOf StepOf nowOf loc nowOf_le plateauRun
  on_open_guards on_propose_guards on_deadline_guards on_halt_guards append_guards projOfAll
  partRun_at'_of_all partRun_clk_of_all timedRun_ext)

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
  Gate.natSlotOrder fbB
attribute [local instance high] Pi.instInhabited

/-! ## The gate's run -/

/-- **The gate's labelled run** under the composed run: its states, its own
labels, the plateau clock, GST 0. -/
noncomputable def bgrun : Gate.TGateRun thO :=
  plateauRun 102 (by decide) bgate bclbl Gate.assumptions_trivial bgate_init bgate_tr

@[simp] theorem bgrun_at' (n : ℕ) : bgrun.at' n = bgate n := rfl
@[simp] theorem bgrun_clk (n : ℕ) : bgrun.clk n = n / 102 := rfl

/-- **The gate's (O-eager)**: the clock moves only at the end of a plateau,
when every correct validator has opened every slot that has started. -/
theorem bgrun_eager : Gate.LEager bgrun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [bgrun_clk] at hclk
  have h101 : n % 102 = 101 := by omega
  cases l with
  | open_slot j s =>
    simp only [Gate.Label.actor, Option.some.injEq] at ha
    subst ha
    obtain ⟨hj, hno, hst, -, -⟩ := Gate.enabled_open_slot_iff.mp he
    have hj3 : j.val < 3 := System.FallbackWitness.correct_lt hj
    have hs : s ≤ n / 102 := hst
    exact absurd (show decide _ = true by simp only [decide_eq_true_eq]; omega) hno
  | _ => exact absurd hl id

/-- **The gate's (S-clock)**: one clock, and the clock passes no starting
time. -/
theorem bgrun_clock : Gate.SClock bgrun where
  clock_is_now _ := rfl
  stops_at_starts n s h := by
    simp only [bgrun_clk] at h ⊢
    have : s = thO.start_time s := rfl
    omega

/-- The orchestrator, as a component of the composed system. -/
noncomputable abbrev OC := orchC cW bthG

theorem borch_all (n : ℕ) :
    (orchOf cW).trans (OC.proj (brun.at' n)) (OC.proj (brun.at' (n + 1))) :=
  ⟨bclbl n, bgate_tr n⟩

/-- The orchestrator's part of the run is the gate's run, read as a run of
its contract. -/
theorem bgrun_contract : Gate.contractRun bgrun = partRun (projOfAll borch_all) := by
  refine timedRun_ext (fun k => ?_) (fun k => ?_) rfl
  · rw [partRun_at'_of_all borch_all]; rfl
  · rw [partRun_clk_of_all borch_all]; rfl

/-- **The gate meets its timing model on the run.** -/
theorem borchAdmissible : OrchAdmissible brun :=
  ⟨projOfAll borch_all, bgrun, bgrun_contract.symm ▸ rfl, bgrun_eager, bgrun_clock⟩

/-! ## (G-eager) and (G-decline) -/

/-- **(G-eager)**: the clock moves only at the end of a plateau, where no
handler of a correct validator is enabled. -/
theorem bgEager : GEager brun := by
  intro n ⟨i, l, hi, hl, ha, he⟩ hclk
  simp only [brun_clk] at hclk
  have h101 : n % 102 = 101 := by omega
  have hi3 : i.val < 3 := System.FallbackWitness.correct_lt hi
  simp only [brun_at'] at he
  cases l with
  | on_open j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_open_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    exact absurd ((participating_bscAt n s j).2 ⟨hi3, by unfold loc; omega⟩) hp
  | on_propose j s v a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp⟩ := on_propose_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    exact absurd ((participating_bscAt n s j).2 ⟨hi3, by unfold loc; omega⟩) hp
  | on_deadline j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hd⟩ := on_deadline_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    have hd' : s + 1 ≤ nowOf s n := hd
    have := nowOf_le s n
    omega
  | on_halt j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hc⟩ := on_halt_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_bgate] at ho
    exact absurd ((completed_bgate n s j).2 ⟨hi3, by omega⟩) hc
  | append j s v =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨hf, hna⟩ := append_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [finalized_bscAt] at hf
    obtain ⟨rfl, -, hf⟩ := hf
    have hl : 60 + j.val < loc s n := hf
    unfold loc at hl
    have := hna QChorus.Witness.X
    rw [← Bool.not_eq_true, appended_bgs] at this
    exact absurd ⟨rfl, hi3, by omega⟩ this
  | _ => exact absurd hl id

/-- **(G-decline)**: every correct validator opens slot `s` at its starting
time `s`, before its deadline `s + 1`. -/
theorem bgDecline : GDecline brun := by
  intro s i hi
  have hi3 : i.val < 3 := System.FallbackWitness.correct_lt hi
  refine ⟨s * 102 + 8, ?_, Or.inl ?_⟩
  · show (s * 102 + 8) / 102 ≤ max 0 (s + 1); omega
  · show (orchOf cW).opened (bgs (s * 102 + 8)).os i s
    rw [opened_bgate]; omega

end Composed.WitnessByz

/-! ## The pinned trust base -/

/--
info: 'Composed.WitnessByz.borchAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.borchAdmissible

/--
info: 'Composed.WitnessByz.bgEager' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.bgEager

/--
info: 'Composed.WitnessByz.bgDecline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.bgDecline
