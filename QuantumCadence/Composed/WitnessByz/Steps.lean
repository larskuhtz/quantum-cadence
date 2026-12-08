import QuantumCadence.Composed.WitnessByz.Run
import QuantumCadence.Composed.Witness.Steps

/-! # Composed.WitnessByz.Steps — every step of the run with a Byzantine validator is a transition

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R5. The
states and labels of [Run.lean](Run.lean) form a run of the composed system
at `System.witnessQuorums`:

* `bgate_tr` — the gate's state steps by the gate's label at every index;
* `bslot_tr` — slot `y`'s instance steps by its label at each of its steps;
* `bsteps` — every composed step is a transition of the glue; `brun` is a
  timed run of the composed system. -/

namespace Composed.WitnessByz

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness (cW thO scfg scfg_valid nd nd_val dv TickOf StepOf nowOf loc GS OS GL OL
  nowOf_le nowOf_during nowOf_succ stepOf_pos stepOf_unique loc_frame' tr_tick tr_open_slot
  tr_complete_slot tr_orch_step tr_sc_step tr_on_open tr_on_propose tr_on_halt tr_append
  plateauRun)

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
  Gate.natSlotOrder fbB
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000

/-! ## Reading the states -/

/-- A validator of a correct validator's position is correct. -/
theorem nd_correct {k : ℕ} (h : k % 4 < 3) : ¬ System.witnessQuorums.is_byz (nd k) = true := by
  rw [System.FallbackWitness.byz_w]; simp only [nd_val, decide_eq_true_eq]; omega

theorem opened_bgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).opened (bgs n).os i s ↔ i.val < 3 ∧ s * 102 + 4 + i.val < n := by
  show decide _ = true ↔ _
  simp

theorem completed_bgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).completed (bgs n).os i s ↔ i.val < 3 ∧ s * 102 + 93 + i.val < n := by
  show decide _ = true ↔ _
  simp

theorem participating_bscAt (n y : ℕ) (i : Fin 4) :
    (scOf cW).participating ((bgs n).sc_state y) i ↔ i.val < 3 ∧ i.val < loc y n :=
  participating_bst _ _ i

theorem halted_bscAt (n y : ℕ) (i : Fin 4) :
    (scOf cW).halted ((bgs n).sc_state y) i ↔ i.val < 3 ∧ 80 + i.val < loc y n :=
  halted_bst _ _ i

theorem finalized_bscAt (n y : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (scOf cW).finalized ((bgs n).sc_state y) i v ↔
      v = QChorus.Witness.X ∧ i.val < 3 ∧ 60 + i.val < loc y n := by
  show decide _ = true ↔ _
  simp

theorem appended_bgs (n s : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (bgs n).local_appended i s v = true ↔
      v = QChorus.Witness.X ∧ i.val < 3 ∧ s * 102 + 97 + i.val < n := by
  show decide _ = true ↔ _
  simp

/-! ## The gate's steps -/

/-- The completions do not change at the openings. -/
theorem brows_frame {n : ℕ} (h : ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 95)) :
    (bgate (n + 1)).local_completed = (bgate n).local_completed := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt; omega

/-- The openings do not change at the completions. -/
theorem brows_frame' {n : ℕ} (h : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 6)) :
    (bgate (n + 1)).local_opened = (bgate n).local_opened := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt; omega

/-- **The gate steps by its label at every index.** -/
theorem bgate_tr (n : ℕ) :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thO (bgate n) (bclbl n)
      (bgate (n + 1)) := by
  unfold bclbl
  split_ifs with h1 h2 h3
  · refine tr_open_slot (nd_correct (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ (brows_frame (by omega))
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
  · refine tr_complete_slot (nd_correct (by omega)) ?_ ?_ ?_ (brows_frame' (by omega)) ?_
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
  · rw [bgate_frame ⟨h1, h2, h3⟩]
    refine tr_tick ?_ rfl rfl rfl
    show n / 102 ≤ n / 102; exact le_rfl

/-- The gate's label is never the `complete(s)` input but at the
completions. -/
theorem bclbl_not_complete {n : ℕ} (h : ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 95)) :
    ¬ Gate.Label.isComplete (bclbl n) := by
  unfold bclbl
  split_ifs <;> exact id

/-! ## The instances' steps -/

/-- **Slot `y`'s instance steps by its label at each of its steps.** -/
theorem bslot_tr {y n : ℕ} (h : StepOf y n) :
    (qsys y).tr (qth y) (bscAt n y).2 (bqlbl y n) (bscAt (n + 1) y).2 := by
  by_cases ht : TickOf y n
  · have hl : ¬ (n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 92) := by unfold TickOf at ht; omega
    simp only [bscAt, bqlbl, loc_frame' hl, nowOf_succ, if_pos ht]
    exact step_tick _ (nowOf_le y n)
  · have h' : n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 92 := h.resolve_left ht
    have hl1 : loc y n = n % 102 - 9 := by unfold loc; omega
    have hl2 : loc y (n + 1) = n % 102 - 9 + 1 := by unfold loc; omega
    simp only [bscAt, bqlbl, if_neg ht, hl1, hl2, nowOf_frame' ht]
    rw [nowOf_during (by omega) (by omega), h'.1]
    exact step_slot _ (by omega) (by omega)
where
  nowOf_frame' {y n : ℕ} (ht : ¬ TickOf y n) : nowOf y (n + 1) = nowOf y n := by
    rw [nowOf_succ, if_neg ht]

/-- The instance's step is no input from position 12 on, and at a tick. -/
theorem bqlbl_not_input {y n : ℕ} (h : TickOf y n ∨ (n / 102 = y ∧ 12 ≤ n % 102 ∧ n % 102 ≤ 92)) :
    ¬ QChorus.Label.isInput (bqlbl y n) := by
  by_cases ht : TickOf y n
  · simp only [bqlbl, if_pos ht]; exact id
  · simp only [bqlbl, if_neg ht]
    have h' := h.resolve_left ht
    refine bLbl_not_input ?_ (by omega)
    by_cases h12 : n % 102 = 12
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)

/-! ## The composed steps -/

/-- The trajectory's label at position 9 is validator 0's proposal. -/
theorem bqlbl_propose {n : ℕ} (h : n % 102 = 9) :
    bqlbl (n / 102) n = .propose 0 () (some ()) := by
  rw [bqlbl, if_neg (by unfold TickOf; omega), show n % 102 - 9 = 0 by omega, bLbl,
    if_neg (by unfold V3; omega)]
  exact QChorus.Witness.lbl_propose rfl

/-- The trajectory's labels at positions 10–11 are the participations of
validators 1 and 2. -/
theorem bqlbl_participate {n : ℕ} (h1 : 10 ≤ n % 102) (h2 : n % 102 ≤ 11) :
    bqlbl (n / 102) n = .participate (nd (n % 102 - 9)) := by
  rw [bqlbl, if_neg (by unfold TickOf; omega), bLbl, if_neg (by unfold V3; omega),
    QChorus.Witness.lbl_participate (n := n % 102 - 9) (by omega) (by omega)]
  congr 1
  exact Fin.ext (by simp only [nd_val]; omega)

/-- The gate's label at positions 93–95 is a completion. -/
theorem bclbl_complete {n : ℕ} (h1 : 93 ≤ n % 102) (h2 : n % 102 ≤ 95) :
    bclbl n = .complete_slot (nd (n % 102 - 93)) (n / 102) := by
  rw [bclbl, if_neg (by omega), if_pos ⟨h1, h2⟩]

/-- The logs change only at the appends. -/
theorem bappended_frame {n : ℕ} (h : ¬ (97 ≤ n % 102 ∧ n % 102 ≤ 99)) :
    (bgs (n + 1)).local_appended = (bgs n).local_appended := by
  funext i s v
  show decide _ = decide _
  simp only [decide_eq_decide]
  have := i.isLt
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩

/-- Where no instance steps, no instance's state changes. -/
theorem bsc_frame {n : ℕ} (h : ∀ y, ¬ StepOf y n) : (bgs (n + 1)).sc_state = (bgs n).sc_state :=
  funext fun y => bscAt_frame (h y)

open Classical in
/-- Where slot `y`'s instance steps, every other instance's state stays. -/
theorem bsc_update {y n : ℕ} (hs : StepOf y n) (z : ℕ) :
    (bgs (n + 1)).sc_state z =
      @ite _ (z = y) (Classical.propDecidable _) (bscAt (n + 1) y) ((bgs n).sc_state z) := by
  by_cases hz : z = y
  · subst hz; rw [if_pos rfl]; rfl
  · rw [if_neg hz]
    exact bscAt_frame (fun h => hz (stepOf_unique h hs))

/-- The trajectory's step of slot `y`, as the contract's `step`. -/
theorem bsc_step_of {y n : ℕ} (hs : StepOf y n) (hin : ¬ QChorus.Label.isInput (bqlbl y n)) :
    (scOf cW).step (bscAt n y) (bscAt (n + 1) y) :=
  ⟨rfl, bqlbl y n, hin, bslot_tr hs⟩

/-- An instance's tick or trajectory step from position 12 on, as a glue
transition. -/
theorem bsteps_sc {y n : ℕ} (hs : StepOf y n)
    (hin : TickOf y n ∨ (n / 102 = y ∧ 12 ≤ n % 102 ∧ n % 102 ≤ 92)) :
    (rts cW).tr bthG (bgs n) (.sc_step y (bscAt (n + 1) y)) (bgs (n + 1)) := by
  have hp := stepOf_pos hs
  have hg : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 6) ∧ ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 95) ∧ n % 102 ≠ 101 := by
    unfold TickOf at hin; omega
  exact tr_sc_step (orch := orchOf cW) (sc := scOf cW) (bsc_step_of hs (bqlbl_not_input hin))
    (bgate_frame hg) (bsc_update hs) (bappended_frame (by unfold TickOf at hin; omega))

/-- **Every composed step is a transition of the composed system.** -/
theorem bsteps (n : ℕ) : (rts cW).tr bthG (bgs n) (bglbl n) (bgs (n + 1)) := by
  unfold bglbl
  dsimp only
  split_ifs with h0 h1 h2 h3 h8 h9 h10 h12 h93 h97
  · exact bsteps_sc (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, by omega⟩)))))
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, by omega⟩)))))
  · exact bsteps_sc (Or.inl (Or.inr (Or.inr (Or.inl ⟨h1.1, by omega⟩))))
      (Or.inl (Or.inr (Or.inr (Or.inl ⟨h1.1, by omega⟩))))
  · exact bsteps_sc (Or.inl (Or.inr (Or.inl ⟨h2.1, by omega⟩)))
      (Or.inl (Or.inr (Or.inl ⟨h2.1, by omega⟩)))
  · exact bsteps_sc (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3.1, rfl, h3.2⟩)))))
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3.1, rfl, h3.2⟩)))))
  · exact bsteps_sc (Or.inl (Or.inl ⟨h8, rfl⟩)) (Or.inl (Or.inl ⟨h8, rfl⟩))
  · -- Position 9: validator 0 proposes.
    have hs : StepOf (n / 102) n := Or.inr ⟨rfl, by omega, by omega⟩
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (nd_correct (k := 0) (by decide))
      ((opened_bgate n _ 0).2 ⟨by decide, by simp; omega⟩) rfl ?_ ⟨rfl, (), ?_⟩
      (bgate_frame (by omega)) (bsc_update hs) (bappended_frame (by omega))
    · rw [participating_bscAt]; unfold loc; simp; omega
    · have := bslot_tr hs; rwa [bqlbl_propose h9] at this
  · -- Positions 10–11: validators 1 and 2 participate.
    have hs : StepOf (n / 102) n := Or.inr ⟨rfl, by omega, by omega⟩
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (nd_correct (by omega))
      ((opened_bgate n _ _).2 (by simp only [nd_val]; omega)) ?_ ?_ ⟨rfl, ?_⟩
      (bgate_frame (by omega)) (bsc_update hs) (bappended_frame (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; simp; omega
    · rw [participating_bscAt]; unfold loc; simp only [nd_val]; omega
    · have := bslot_tr hs; rwa [bqlbl_participate h10.1 h10.2] at this
  · exact bsteps_sc (Or.inr ⟨rfl, by omega, by omega⟩) (Or.inr ⟨rfl, h12.1, h12.2⟩)
  · -- Positions 93–95: validators 0–2 complete the slot at the gate.
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (nd_correct (by omega))
      ((opened_bgate n _ _).2 (by simp only [nd_val]; omega)) ?_ ?_ ?_ rfl
      (bsc_frame fun y hy => by unfold StepOf TickOf at hy; omega) (bappended_frame (by omega))
    · rw [halted_bscAt]; unfold loc; simp only [nd_val]; omega
    · rw [completed_bgate]; simp only [nd_val]; omega
    · have := bgate_tr n; rwa [bclbl_complete h93.1 h93.2] at this
  · -- Positions 97–99: validators 0–2 append the slot's meta-block.
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (nd_correct (by omega)) ?_ ?_ ?_
      (bgate_frame (by omega)) (bsc_frame fun y hy => by unfold StepOf TickOf at hy; omega) ?_
    · rw [finalized_bscAt]; unfold loc; simp only [nd_val]; exact ⟨by trivial, by omega, by omega⟩
    · intro v'; show decide _ = false; simp only [nd_val, decide_eq_false_iff_not]; omega
    · intro y hy hne
      have h1 : y ≤ n / 102 := hy
      have h2 : y ≠ n / 102 := hne
      exact ⟨QChorus.Witness.X, (appended_bgs n y _ _).2 ⟨rfl, by simp only [nd_val]; omega,
        by simp only [nd_val]; omega⟩⟩
    · intro j y w
      rw [appended_bgs, appended_bgs]
      have := j.isLt
      simp only [Fin.ext_iff, nd_val]
      by_cases hw : w = QChorus.Witness.X
      · simp only [hw, true_and, and_true]; omega
      · simp only [hw, false_and, and_false, or_false]
  · -- Everywhere else: the gate's step (an opening, the end-of-plateau
    -- tick, or a tick in place, validator 3's positions included).
    have hns : ∀ y, ¬ StepOf y n := fun y hy => by unfold StepOf TickOf at hy; omega
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨bclbl n, bclbl_not_complete (by omega), bgate_tr n⟩ rfl (bsc_frame hns)
      (bappended_frame (by omega))

/-! ## The run -/

/-- The gate's initial state. -/
theorem bgate_init :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).init thO (bgate 0) := by
  simp only [Gate.relationalTransitionSystem, Gate.Init, Gate.initializer.ext.tr]
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, bgate, thO]

/-- The composed configuration meets the glue's assumptions. -/
theorem bholds : (rts cW).assumptions bthG := by
  simp only [Glue.relationalTransitionSystem, Glue.Assumptions, Glue.orch_init, Glue.sc_init,
    Glue.sc_tag_init, instIsSubReaderOfRefl.readFrom_id]
  exact ⟨⟨Gate.assumptions_trivial, bgate_init⟩,
    fun s => ⟨(System.assumptions_iff _).mpr (scfg_valid s), bst_init⟩, fun _ => rfl⟩

/-- Index 0 is an initial state of the composed system. -/
theorem bstarts : (rts cW).init bthG (bgs 0) := by
  simp only [Glue.relationalTransitionSystem, Glue.Init, Glue.initializer.ext.tr]
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, bgs, bthG, bscAt, loc, nowOf]

/-- **The run with a Byzantine validator**: the states `bgs`, the labels
`bglbl`, the clock the plateau `n / 102`, GST `0`. -/
noncomputable def brun : TSysRun cW bthG :=
  plateauRun 102 (by decide) bgs bglbl bholds bstarts bsteps

@[simp] theorem brun_at' (n : ℕ) : brun.at' n = bgs n := rfl
@[simp] theorem brun_lbl (n : ℕ) : brun.lbl n = bglbl n := rfl
@[simp] theorem brun_clk (n : ℕ) : brun.clk n = n / 102 := rfl
@[simp] theorem brun_gst : brun.gst = 0 := rfl

end Composed.WitnessByz

/-! ## The pinned trust base -/

/--
info: 'Composed.WitnessByz.bgate_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.bgate_tr

/--
info: 'Composed.WitnessByz.brun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.brun
