import QuantumCadence.Composed.WitnessMixed.Steps
import QuantumCadence.Composed.Witness.Orch

/-! # Composed.Witness.Mixed.Orch — the gate's part and the glue's premises on the mixed witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R2.
Three of the premises of [Composed/Schedule.lean](../Schedule.lean) on the
run of [Steps.lean](Steps.lean):

* **`OrchAdmissible`**: the gate's labelled run `mgrun` meets the gate's
  (O-eager): the clock moves at index 8 with the openings of slot 0 at
  validators 1 and 2 enabled, to `1 ≤ GST`, and at the ends of the
  composed witness's plateaus; past GST only once every slot that has
  started is opened. It meets the gate's (S-clock): the clock is `now` and
  moves by at most one.
* **(G-eager)**: the clock moves past GST only at the end of a plateau of
  the composed witness's part from its plateau 4 on, when every opened slot
  is participated in, completed and appended, and no slot that is not
  opened has passed its deadline on its instance's clock.
* **(G-decline)**: every slot is opened by every validator by
  `max(GST, D_s)`: slot 0 by index 14 (clock 1), after validators 1 and 2
  have declined it; every other slot at its starting time. -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A E0 E1 F0 Xb Q3)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

/-! ## The gate's run -/

/-- The gate starts where the composed witness's does. -/
theorem mgate_zero : mgate 0 = gate 0 := by
  simp only [mgate, gate, Gate.State.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩ <;> funext i s <;> simp

/-- **The gate's labelled run** under the mixed witness: its states, its own
labels, the run's clock, GST `4`. -/
noncomputable def mgrun : Gate.TGateRun thO where
  at' := mgate
  lbl := mclbl
  holds := Gate.assumptions_trivial
  starts := by rw [mgate_zero]; exact gate_init
  steps := mgate_tr
  clk := mclk
  clk_mono := mclk_mono
  clk_unbounded t := ⟨(t + 3) * 102, by unfold mclk; split_ifs <;> omega⟩
  gst := 4

@[simp] theorem mgrun_at' (n : ℕ) : mgrun.at' n = mgate n := rfl
@[simp] theorem mgrun_clk (n : ℕ) : mgrun.clk n = mclk n := rfl
@[simp] theorem mgrun_gst : mgrun.gst = 4 := rfl

/-- At the end of a plateau of the composed witness's part, every validator
has opened every slot that has started. -/
theorem opened_allM {n s : ℕ} (hp : Post n) (h101 : xm n % 102 = 101) (hs : s ≤ xm n / 102)
    (j : Fin 4) : openAt s j < n := by
  have := j.isLt
  have := xm_ge hp
  unfold Post at hp
  unfold openAt open0
  split_ifs
  · omega
  · omega
  · omega
  · rw [sh_lt_iff]; omega

/-- **The gate's (O-eager)**: the clock moves past GST only at the end of a
plateau of the composed witness's part, when every slot that has started
is opened. The stall: at index 8 slot 0's openings at validators 1 and 2
are enabled and the clock moves to `1 ≤ GST`. -/
theorem mgrun_eager : Gate.LEager mgrun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [mgrun_clk, mgrun_gst] at hclk ⊢
  rcases mclk_move hclk with h8 | ⟨hp, h101⟩
  · subst h8; decide
  rw [mclk_succ_of_post hp]
  by_contra hgt
  cases l with
  | open_slot j s =>
    simp only [Gate.Label.actor, Option.some.injEq] at ha
    subst ha
    obtain ⟨-, hno, hst, -, -⟩ := Gate.enabled_open_slot_iff.mp he
    have hs : s ≤ mclk n := hst
    rw [mclk_of_post hp] at hs
    apply hno
    show decide _ = true
    simp only [decide_eq_true_eq]
    exact opened_allM hp h101 hs j
  | _ => exact absurd hl id

/-- **The gate's (S-clock)**: one clock, and the clock passes no starting
time. -/
theorem mgrun_clock : Gate.SClock mgrun where
  clock_is_now _ := rfl
  stops_at_starts n s h := by
    simp only [mgrun_clk] at h ⊢
    have : s = thO.start_time s := rfl
    have := mclk_succ_le n
    omega

theorem orch_allM (n : ℕ) :
    (orchOf cW).trans (OC.proj (mrun.at' n)) (OC.proj (mrun.at' (n + 1))) :=
  ⟨mclbl n, mgate_tr n⟩

/-- The orchestrator's part of the run is the gate's run, read as a run of
its contract. -/
theorem mgrun_contract : Gate.contractRun mgrun = partRun (projOfAll orch_allM) := by
  refine timedRun_ext (fun k => ?_) (fun k => ?_) rfl
  · rw [partRun_at'_of_all orch_allM]; rfl
  · rw [partRun_clk_of_all orch_allM]; rfl

/-- **The gate meets its timing model on the mixed witness.** -/
theorem orchAdmissibleM : OrchAdmissible mrun :=
  ⟨projOfAll orch_allM, mgrun, mgrun_contract.symm ▸ rfl, mgrun_eager, mgrun_clock⟩

/-! ## (G-eager) and (G-decline) -/

/-- **(G-eager)**: the clock moves past GST only at the end of a plateau of
the composed witness's part, from its plateau 4 on, where no handler of the
glue is enabled. -/
theorem gEagerM : GEager mrun := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [mrun_clk, mrun_gst] at hclk ⊢
  rcases mclk_move hclk with h8 | ⟨hp, h101⟩
  · subst h8; decide
  rw [mclk_succ_of_post hp]
  by_contra hgt
  have hxc := xm_cases n
  have hm := xm_ge hp
  have ht : 4 ≤ xm n / 102 := by omega
  have hn : 611 ≤ n := by omega
  have hl0 : loc0 n = 142 := by unfold loc0; split_ifs <;> omega
  simp only [mrun_at'] at he
  cases l with
  | on_open j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp'⟩ := on_open_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_mgate] at ho
    by_cases hs : s = 0
    · subst hs
      exact hp' ((participating_mgs0 n j).2 (by rw [hl0]; have := j.isLt; omega))
    · simp only [openAt, if_neg hs, sh_lt_iff] at ho
      exact hp' ((participating_mgs hs n j).2 (by unfold loc; have := j.isLt; omega))
  | on_propose j s v a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hp'⟩ := on_propose_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_mgate] at ho
    by_cases hs : s = 0
    · subst hs
      exact hp' ((participating_mgs0 n j).2 (by rw [hl0]; have := j.isLt; omega))
    · simp only [openAt, if_neg hs, sh_lt_iff] at ho
      exact hp' ((participating_mgs hs n j).2 (by unfold loc; have := j.isLt; omega))
  | on_deadline j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hd⟩ := on_deadline_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_mgate] at ho
    by_cases hs : s = 0
    · subst hs
      exact ho (by simp only [openAt, ↓reduceIte, open0]; split_ifs <;> omega)
    · rw [sc_mgs, scM_ne hs] at hd
      have hd' : s + 1 ≤ nowOf s (xm n) := hd
      have := nowOf_le s (xm n)
      simp only [openAt, if_neg hs, sh_lt_iff] at ho
      omega
  | on_halt j s a =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨ho, hc⟩ := on_halt_guards (orch := orchOf cW) (sc := scOf cW) he
    rw [opened_mgate] at ho
    rw [completed_mgate] at hc
    have := j.isLt
    by_cases hs : s = 0
    · subst hs; simp only [doneAt, ↓reduceIte] at hc; omega
    · simp only [openAt, doneAt, if_neg hs, sh_lt_iff] at ho hc; omega
  | append j s v =>
    simp only [Glue.Label.actor, Option.some.injEq] at ha; subst ha
    obtain ⟨hf, hna⟩ := append_guards (orch := orchOf cW) (sc := scOf cW) he
    have := j.isLt
    by_cases hs : s = 0
    · subst hs
      rw [finalized_mgs0] at hf
      obtain ⟨rfl, -⟩ := hf
      have h' := hna Xb
      rw [← Bool.not_eq_true, appended_mgs] at h'
      exact h' ⟨by simp [blk], by simp only [appAt]; rw [if_pos (by omega)]; omega⟩
    · rw [finalized_mgs hs] at hf
      obtain ⟨rfl, hf⟩ := hf
      have hl : 60 + j.val < loc s (xm n) := hf
      unfold loc at hl
      have h' := hna QChorus.Witness.X
      rw [← Bool.not_eq_true, appended_mgs] at h'
      refine h' ⟨by simp [blk, hs], ?_⟩
      simp only [appAt]
      split_ifs
      · omega
      · rw [sh_lt_iff]; omega
  | _ => exact absurd hl id

theorem xm_sh (m : ℕ) : xm (sh m) = m := by
  have := xm_cases (sh m); unfold sh at *; split_ifs at * <;> omega

/-- **(G-decline)**: every validator has opened slot 0 by index 14 (clock
`1`), validators 1 and 2 after declining it; every other slot `s` is opened
at its starting time `s`, before its deadline. -/
theorem gDeclineM : GDecline mrun := by
  intro s i _
  have := i.isLt
  by_cases hs : s = 0
  · subst hs
    refine ⟨14, ?_, Or.inl ?_⟩
    · show mclk 14 ≤ max 4 (0 + 1); decide
    · show (orchOf cW).opened (mgs 14).os i 0
      rw [opened_mgate]; simp only [openAt, ↓reduceIte, open0]; split_ifs <;> omega
  · refine ⟨sh (s * 102 + 8), ?_, Or.inl ?_⟩
    · show mclk (sh (s * 102 + 8)) ≤ max 4 (s + 1)
      unfold mclk sh; split_ifs <;> omega
    · show (orchOf cW).opened (mgs (sh (s * 102 + 8))).os i s
      rw [opened_mgate]; simp only [openAt, if_neg hs]
      rw [sh_lt_iff, xm_sh]; omega

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.orchAdmissibleM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.orchAdmissibleM

/--
info: 'Composed.Witness.Mixed.gEagerM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.gEagerM

/--
info: 'Composed.Witness.Mixed.gDeclineM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.gDeclineM
