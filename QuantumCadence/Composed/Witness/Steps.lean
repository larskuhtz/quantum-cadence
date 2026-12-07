import QuantumCadence.Composed.Witness.Run

/-! # Composed.Witness.Steps — every step of the composed witness is a transition

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3. The states
and labels of [Run.lean](Run.lean) form a run of the composed system:

* `gate_tr` — the gate's state steps by the gate's label at every index
  (its `tick` in place where the composed step is not the gate's);
* `slot_tr` — slot `y`'s instance steps by its label at each of its steps;
* `steps` — every composed step is a transition of the glue, its parts'
  steps included; with the initial state and the configuration's
  assumptions, `run` is a timed run of the composed system. -/

namespace Composed.Witness

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000

/-! ## Reading the states -/

theorem opened_gate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).opened (gs n).os i s ↔ s * 102 + 4 + i.val < n := by
  show decide _ = true ↔ _
  simp

theorem completed_gate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).completed (gs n).os i s ↔ s * 102 + 93 + i.val < n := by
  show decide _ = true ↔ _
  simp

theorem clock_gate (n : ℕ) : Gate.Clock (gate n) = n / 102 := rfl

theorem participating_scAt (n y : ℕ) (i : Fin 4) :
    (scOf cW).participating ((gs n).sc_state y) i ↔ i.val < loc y n :=
  participating_qst _ _ i

theorem halted_scAt (n y : ℕ) (i : Fin 4) :
    (scOf cW).halted ((gs n).sc_state y) i ↔ 80 + i.val < loc y n :=
  halted_qst _ _ i

theorem finalized_scAt (n y : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (scOf cW).finalized ((gs n).sc_state y) i v ↔ v = QChorus.Witness.X ∧ 60 + i.val < loc y n := by
  show decide _ = true ↔ _
  simp

theorem appended_gs (n s : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (gs n).local_appended i s v = true ↔ v = QChorus.Witness.X ∧ s * 102 + 97 + i.val < n := by
  show decide _ = true ↔ _
  simp

/-! ## The gate's steps -/

/-- The `Fin 4` validator of a position, read back. -/
theorem nd_val (k : ℕ) : (nd k).val = k % 4 := rfl

/-- The completions do not change at the openings. -/
theorem rows_frame {n : ℕ} (h : ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 96)) :
    (gate (n + 1)).local_completed = (gate n).local_completed := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt; omega

/-- The openings do not change at the completions. -/
theorem rows_frame' {n : ℕ} (h : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 7)) :
    (gate (n + 1)).local_opened = (gate n).local_opened := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt; omega

/-- **The gate steps by its label at every index.** -/
theorem gate_tr (n : ℕ) :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thO (gate n) (clbl n)
      (gate (n + 1)) := by
  unfold clbl
  split_ifs with h1 h2 h3
  · refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ ?_ ?_ (rows_frame (by omega))
    · show decide _ = false; simp only [nd_val, decide_eq_false_iff_not]; omega
    · show n / 102 ≤ n / 102; exact le_rfl
    · intro s' hs hne; show decide _ = true; simp only [nd_val, decide_eq_true_eq]
      have : s' ≤ n / 102 := hs; have : s' ≠ n / 102 := hne; omega
    · intro s' hb; show decide _ = true; simp only [nd_val, decide_eq_true_eq]
      have : s' + 33 ≤ n / 102 := by simpa [thO] using hb
      omega
    · show (n + 1) / 102 = n / 102; omega
    · intro j x; show decide _ = true ↔ _ ∨ decide _ = true
      simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]
      have := j.isLt; omega
  · refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ ?_ (rows_frame' (by omega)) ?_
    · show decide _ = true; simp only [nd_val, decide_eq_true_eq]; omega
    · show decide _ = false; simp only [nd_val, decide_eq_false_iff_not]; omega
    · show (n + 1) / 102 = n / 102; omega
    · intro j x; show decide _ = true ↔ _ ∨ decide _ = true
      simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]
      have := j.isLt; omega
  · refine tr_tick ?_ ?_ ?_ ?_
    · show n / 102 ≤ n / 102 + 1; omega
    · show (n + 1) / 102 = n / 102 + 1; omega
    · funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt; omega
    · funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt; omega
  · rw [gate_frame ⟨h1, h2, h3⟩]
    refine tr_tick ?_ rfl rfl rfl
    show n / 102 ≤ n / 102; exact le_rfl

/-- The gate's label is never the `complete(s)` input but at the
completions. -/
theorem clbl_not_complete {n : ℕ} (h : ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 96)) :
    ¬ Gate.Label.isComplete (clbl n) := by
  unfold clbl
  split_ifs <;> exact id

/-! ## The instances' steps -/

/-- Where an instance takes no trajectory step, its position does not move. -/
theorem loc_frame' {y n : ℕ} (h : ¬ (n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 92)) :
    loc y (n + 1) = loc y n := by
  unfold loc; omega

/-- **Slot `y`'s instance steps by its label at each of its steps.** -/
theorem slot_tr {y n : ℕ} (h : StepOf y n) :
    (qsys y).tr (qth y) (scAt n y).2 (qlbl y n) (scAt (n + 1) y).2 := by
  by_cases ht : TickOf y n
  · have hl : ¬ (n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 92) := by unfold TickOf at ht; omega
    simp only [scAt, qlbl, loc_frame' hl, nowOf_succ, if_pos ht]
    exact step_tick _ (nowOf_le y n)
  · have h' : n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 92 := h.resolve_left ht
    have hl1 : loc y n = n % 102 - 9 := by unfold loc; omega
    have hl2 : loc y (n + 1) = n % 102 - 9 + 1 := by unfold loc; omega
    simp only [scAt, qlbl, if_neg ht, hl1, hl2, nowOf_frame' ht]
    rw [nowOf_during (by omega) (by omega)]
    exact step_slot _ (by omega) (by omega)
where
  nowOf_frame' {y n : ℕ} (ht : ¬ TickOf y n) : nowOf y (n + 1) = nowOf y n := by
    rw [nowOf_succ, if_neg ht]

/-- The instance's step is no input from position 13 on, and at a tick. -/
theorem qlbl_not_input {y n : ℕ} (h : TickOf y n ∨ (n / 102 = y ∧ 13 ≤ n % 102 ∧ n % 102 ≤ 92)) :
    ¬ QChorus.Label.isInput (qlbl y n) := by
  by_cases ht : TickOf y n
  · simp only [qlbl, if_pos ht]; exact id
  · simp only [qlbl, if_neg ht]
    have h' := h.resolve_left ht
    exact lblAt_not_input (by omega) (by omega)

/-! ## The composed steps -/

/-- The trajectory's label at position 9 is validator 0's proposal. -/
theorem qlbl_propose {n : ℕ} (h : n % 102 = 9) :
    qlbl (n / 102) n = .propose 0 () (some ()) := by
  rw [qlbl, if_neg (by unfold TickOf; omega), show n % 102 - 9 = 0 by omega]
  exact QChorus.Witness.lbl_propose rfl

/-- The trajectory's labels at positions 10–12 are the participations. -/
theorem qlbl_participate {n : ℕ} (h1 : 10 ≤ n % 102) (h2 : n % 102 ≤ 12) :
    qlbl (n / 102) n = .participate (nd (n % 102 - 9)) := by
  rw [qlbl, if_neg (by unfold TickOf; omega),
    QChorus.Witness.lbl_participate (n := n % 102 - 9) (by omega) (by omega)]
  congr 1
  exact Fin.ext (by simp only [nd_val]; omega)

/-- The gate's label at positions 93–96 is a completion. -/
theorem clbl_complete {n : ℕ} (h1 : 93 ≤ n % 102) (h2 : n % 102 ≤ 96) :
    clbl n = .complete_slot (nd (n % 102 - 93)) (n / 102) := by
  rw [clbl, if_neg (by omega), if_pos ⟨h1, h2⟩]

/-- The logs change only at the appends. -/
theorem appended_frame {n : ℕ} (h : ¬ (97 ≤ n % 102 ∧ n % 102 ≤ 100)) :
    (gs (n + 1)).local_appended = (gs n).local_appended := by
  funext i s v
  show decide _ = decide _
  simp only [decide_eq_decide]
  have := i.isLt
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Where no instance steps, no instance's state changes. -/
theorem sc_frame {n : ℕ} (h : ∀ y, ¬ StepOf y n) : (gs (n + 1)).sc_state = (gs n).sc_state :=
  funext fun y => scAt_frame (h y)

open Classical in
/-- Where slot `y`'s instance steps, every other instance's state stays. -/
theorem sc_update {y n : ℕ} (hs : StepOf y n) (z : ℕ) :
    (gs (n + 1)).sc_state z =
      @ite _ (z = y) (Classical.propDecidable _) (scAt (n + 1) y) ((gs n).sc_state z) := by
  by_cases hz : z = y
  · subst hz; rw [if_pos rfl]; rfl
  · rw [if_neg hz]
    exact scAt_frame (fun h => hz (stepOf_unique h hs))

/-- The trajectory's step of slot `y`, as the contract's `step`. -/
theorem sc_step_of {y n : ℕ} (hs : StepOf y n) (hin : ¬ QChorus.Label.isInput (qlbl y n)) :
    (scOf cW).step (scAt n y) (scAt (n + 1) y) :=
  ⟨rfl, qlbl y n, hin, slot_tr hs⟩

/-- An instance's tick or trajectory step from position 13 on, as a glue
transition. -/
theorem steps_sc {y n : ℕ} (hs : StepOf y n)
    (hin : TickOf y n ∨ (n / 102 = y ∧ 13 ≤ n % 102 ∧ n % 102 ≤ 92)) :
    (rts cW).tr thG (gs n) (.sc_step y (scAt (n + 1) y)) (gs (n + 1)) := by
  have hp := stepOf_pos hs
  have hg : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 7) ∧ ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 96) ∧ n % 102 ≠ 101 := by
    unfold TickOf at hin; omega
  exact tr_sc_step (orch := orchOf cW) (sc := scOf cW) (sc_step_of hs (qlbl_not_input hin))
    (gate_frame hg) (sc_update hs) (appended_frame (by unfold TickOf at hin; omega))

/-- **Every composed step is a transition of the composed system.** -/
theorem steps (n : ℕ) : (rts cW).tr thG (gs n) (glbl n) (gs (n + 1)) := by
  unfold glbl
  dsimp only
  split_ifs with h0 h1 h2 h3 h8 h9 h10 h13 h93 h97
  · exact steps_sc (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, by omega⟩)))))
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, by omega⟩)))))
  · exact steps_sc (Or.inl (Or.inr (Or.inr (Or.inl ⟨h1.1, by omega⟩))))
      (Or.inl (Or.inr (Or.inr (Or.inl ⟨h1.1, by omega⟩))))
  · exact steps_sc (Or.inl (Or.inr (Or.inl ⟨h2.1, by omega⟩))) (Or.inl (Or.inr (Or.inl ⟨h2.1, by omega⟩)))
  · exact steps_sc (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3.1, rfl, h3.2⟩)))))
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3.1, rfl, h3.2⟩)))))
  · exact steps_sc (Or.inl (Or.inl ⟨h8, rfl⟩)) (Or.inl (Or.inl ⟨h8, rfl⟩))
  · -- Position 9: validator 0 proposes.
    have hs : StepOf (n / 102) n := Or.inr ⟨rfl, by omega, by omega⟩
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
      ((opened_gate n _ 0).2 (by simp; omega)) rfl ?_ ⟨rfl, (), ?_⟩ (gate_frame (by omega))
      (sc_update hs) (appended_frame (by omega))
    · rw [participating_scAt]; unfold loc; simp; omega
    · have := slot_tr hs; rwa [qlbl_propose h9] at this
  · -- Positions 10–12: validators 1–3 participate.
    have hs : StepOf (n / 102) n := Or.inr ⟨rfl, by omega, by omega⟩
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_gate n _ _).2 (by simp only [nd_val]; omega)) ?_ ?_ ⟨rfl, ?_⟩ (gate_frame (by omega))
      (sc_update hs) (appended_frame (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; simp; omega
    · rw [participating_scAt]; unfold loc; simp only [nd_val]; omega
    · have := slot_tr hs; rwa [qlbl_participate h10.1 h10.2] at this
  · exact steps_sc (Or.inr ⟨rfl, by omega, by omega⟩) (Or.inr ⟨rfl, h13.1, h13.2⟩)
  · -- Positions 93–96: validators complete the slot at the gate.
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_gate n _ _).2 (by simp only [nd_val]; omega)) ?_ ?_ ?_ rfl
      (sc_frame fun y hy => by unfold StepOf TickOf at hy; omega) (appended_frame (by omega))
    · rw [halted_scAt]; unfold loc; simp only [nd_val]; omega
    · rw [completed_gate]; simp only [nd_val]; omega
    · have := gate_tr n; rwa [clbl_complete h93.1 h93.2] at this
  · -- Positions 97–100: validators append the slot's meta-block.
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (gate_frame (by omega)) (sc_frame fun y hy => by unfold StepOf TickOf at hy; omega) ?_
    · rw [finalized_scAt]; unfold loc; simp only [nd_val]; exact ⟨by trivial, by omega⟩
    · intro v'; show decide _ = false; simp only [nd_val, decide_eq_false_iff_not]; omega
    · intro y hy hne
      have h1 : y ≤ n / 102 := hy
      have h2 : y ≠ n / 102 := hne
      exact ⟨QChorus.Witness.X, (appended_gs n y _ _).2 ⟨rfl, by simp only [nd_val]; omega⟩⟩
    · intro j y w
      rw [appended_gs, appended_gs]
      have := j.isLt
      simp only [Fin.ext_iff, nd_val]
      by_cases hw : w = QChorus.Witness.X
      · simp only [hw, true_and, and_true]; omega
      · simp only [hw, false_and, and_false, or_false]
  · -- Everywhere else: the gate's step (an opening, the end-of-plateau
    -- tick, or a tick in place).
    have hns : ∀ y, ¬ StepOf y n := fun y hy => by unfold StepOf TickOf at hy; omega
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨clbl n, clbl_not_complete (by omega), gate_tr n⟩ rfl (sc_frame hns) (appended_frame (by omega))

/-! ## The run -/

/-- The gate's initial state. -/
theorem gate_init : (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).init thO (gate 0) := by
  simp only [Gate.relationalTransitionSystem, Gate.Init, Gate.initializer.ext.tr]
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, gate, thO]

/-- The composed configuration meets the glue's assumptions. -/
theorem holds : (rts cW).assumptions thG := by
  simp only [Glue.relationalTransitionSystem, Glue.Assumptions, Glue.orch_init, Glue.sc_init,
    Glue.sc_tag_init, instIsSubReaderOfRefl.readFrom_id]
  exact ⟨⟨Gate.assumptions_trivial, gate_init⟩,
    fun s => ⟨(System.assumptions_iff _).mpr (scfg_valid s), qst_init⟩, fun _ => rfl⟩

/-- Index 0 is an initial state of the composed system. -/
theorem starts : (rts cW).init thG (gs 0) := by
  simp only [Glue.relationalTransitionSystem, Glue.Init, Glue.initializer.ext.tr]
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, gs, thG, scAt, loc, nowOf]

/-- **The composed witness's run**: the states `gs`, the labels `glbl`, the
clock the plateau `n / 102`, GST `0`. -/
noncomputable def run : TSysRun cW thG :=
  plateauRun 102 (by decide) gs glbl holds starts steps

@[simp] theorem run_at' (n : ℕ) : run.at' n = gs n := rfl
@[simp] theorem run_lbl (n : ℕ) : run.lbl n = glbl n := rfl
@[simp] theorem run_clk (n : ℕ) : run.clk n = n / 102 := rfl
@[simp] theorem run_gst : run.gst = 0 := rfl

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.gate_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.gate_tr

/--
info: 'Composed.Witness.slot_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.slot_tr

/--
info: 'Composed.Witness.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run
