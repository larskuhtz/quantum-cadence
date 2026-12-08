import QuantumCadence.Composed.WitnessBacklog.Run
import QuantumCadence.Composed.WitnessStall.Steps

/-! # Composed.Witness.Backlog.Steps — every step of the backlog witness is a transition

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R1.
The states and labels of [Run.lean](Run.lean) form a run of the composed
system:

* `bgate_tr` — the gate's state steps by the gate's label at every index;
* `slot_trB` — slot `y`'s instance steps by its label at each of its steps;
* `bsteps` — every composed step is a transition of the glue, its parts'
  steps included; with the initial state and the configuration's
  assumptions, `brun` is a timed run of the composed system, GST `36`.

The glue's actions are applied by their effects
([Witness/Actions.lean](../Witness/Actions.lean),
`Composed.Witness.Stall.tr_on_deadline`). -/

namespace Composed.Witness.Backlog

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness.Stall (dst dlbl participating_dst declined_dst halted_dst finalized_dst
  dlbl_decline dlbl_propose dlbl_participate dlbl_not_input tr_on_deadline)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000

-- One simp-lemma list reads the opening, completion and append indices of
-- every kind of slot, so a given use leaves some of its entries unused.
set_option linter.unusedSimpArgs false

/-! ## Reading the states -/

theorem sc_bgs (n y : ℕ) : (bgs n).sc_state y = scB n y := rfl

theorem scB_st {y : ℕ} (hy : y < 33) (n : ℕ) : scB n y = (y, qst (locSt y n) (nowSp y n)) := by
  unfold scB; rw [if_pos hy]

theorem scB_dc {y : ℕ} (hy1 : 33 ≤ y) (hy2 : y < 36) (n : ℕ) :
    scB n y = (y, dst (locDc y n) (nowSp y n)) := by
  unfold scB; rw [if_neg (by omega), if_pos hy2]

theorem scB_reg {y : ℕ} (hy : 36 ≤ y) (n : ℕ) : scB n y = scAt (n - 3468) y := by
  unfold scB; rw [if_neg (by omega), if_neg (by omega)]

theorem scB_reg' {y : ℕ} (hy : 36 ≤ y) (n : ℕ) :
    scB n y = (y, qst (loc y (n - 3468)) (nowOf y (n - 3468))) := by
  rw [scB_reg hy]; rfl

/-- Slot `y`'s state is tagged `y`. -/
theorem scB_fst (n y : ℕ) : (scB n y).1 = y := by
  unfold scB; split_ifs <;> rfl

/-- Slot `y`'s state, with its tag. -/
theorem scB_eta (n y : ℕ) : scB n y = (y, (scB n y).2) := by
  unfold scB; split_ifs <;> rfl

theorem opened_bgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).opened (bgs n).os i s ↔ openAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem completed_bgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).completed (bgs n).os i s ↔ doneAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem appended_bgs (n s : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (bgs n).local_appended i s v = true ↔ v = blkB s ∧ appAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem finalized_qst (k t : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (qst k t).local_finalized i v = true ↔ v = QChorus.Witness.X ∧ 60 + i.val < k := by
  simp [qst]

/-- Who participates in slot `y`. -/
theorem participating_bgs (n y : ℕ) (i : Fin 4) :
    (scOf cW).participating ((bgs n).sc_state y) i ↔
      (y < 33 ∧ i.val < locSt y n) ∨ (33 ≤ y ∧ y < 36 ∧ 72 + i.val < locDc y n) ∨
        (36 ≤ y ∧ i.val < loc y (n - 3468)) := by
  rw [sc_bgs]
  by_cases h1 : y < 33
  · rw [scB_st h1]; show Participating (qst _ _) i ↔ _
    rw [participating_qst]; omega
  by_cases h2 : y < 36
  · rw [scB_dc (by omega) h2]; show Participating (dst _ _) i ↔ _
    rw [participating_dst]; omega
  · rw [scB_reg (by omega)]; show Participating (qst _ _) i ↔ _
    rw [participating_qst]; omega

/-- Who has halted in slot `y`. -/
theorem halted_bgs (n y : ℕ) (i : Fin 4) :
    (scOf cW).halted ((bgs n).sc_state y) i ↔
      (y < 33 ∧ 80 + i.val < locSt y n) ∨ (33 ≤ y ∧ y < 36 ∧ 68 + i.val < locDc y n) ∨
        (36 ≤ y ∧ 80 + i.val < loc y (n - 3468)) := by
  rw [sc_bgs]
  by_cases h1 : y < 33
  · rw [scB_st h1]; show Halted (qst _ _) i ↔ _
    rw [halted_qst]; omega
  by_cases h2 : y < 36
  · rw [scB_dc (by omega) h2]; show Halted (dst _ _) i ↔ _
    rw [halted_dst]; omega
  · rw [scB_reg (by omega)]; show Halted (qst _ _) i ↔ _
    rw [halted_qst]; omega

/-- Who has declined slot `y`: the validators past their decline, in a
declined slot only. -/
theorem declined_bgs (n y : ℕ) (i : Fin 4) :
    (scOf cW).declined ((bgs n).sc_state y) i ↔ (33 ≤ y ∧ y < 36 ∧ i.val < locDc y n) := by
  rw [sc_bgs]
  by_cases h1 : y < 33
  · rw [scB_st h1]; show Declined (qst _ _) i ↔ _
    exact ⟨fun h => absurd h (declined_qst _ _ i), fun h => by omega⟩
  by_cases h2 : y < 36
  · rw [scB_dc (by omega) h2]; show Declined (dst _ _) i ↔ _
    rw [declined_dst]; omega
  · rw [scB_reg (by omega)]; show Declined (qst _ _) i ↔ _
    exact ⟨fun h => absurd h (declined_qst _ _ i), fun h => by omega⟩

/-- What a validator has finalized in slot `y`. -/
theorem finalized_bgs (n y : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (scOf cW).finalized ((bgs n).sc_state y) i v ↔
      (y < 33 ∧ v = QChorus.Witness.X ∧ 60 + i.val < locSt y n) ∨
        (33 ≤ y ∧ y < 36 ∧ v = WitnessDecline.X0 ∧ 48 + i.val < locDc y n) ∨
        (36 ≤ y ∧ v = QChorus.Witness.X ∧ 60 + i.val < loc y (n - 3468)) := by
  rw [sc_bgs]
  by_cases h1 : y < 33
  · rw [scB_st h1]; show (qst _ _).local_finalized i v = true ↔ _
    rw [finalized_qst]; constructor
    · rintro ⟨hv, hk⟩; exact Or.inl ⟨h1, hv, hk⟩
    · rintro (⟨-, hv, hk⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact ⟨hv, hk⟩
      · omega
      · omega
  by_cases h2 : y < 36
  · rw [scB_dc (by omega) h2]; show (dst _ _).local_finalized i v = true ↔ _
    rw [finalized_dst]; constructor
    · rintro ⟨hv, hk⟩; exact Or.inr (Or.inl ⟨by omega, h2, hv, hk⟩)
    · rintro (⟨h, -⟩ | ⟨-, -, hv, hk⟩ | ⟨h, -⟩)
      · omega
      · exact ⟨hv, hk⟩
      · omega
  · rw [scB_reg (by omega)]; show (qst _ _).local_finalized i v = true ↔ _
    rw [finalized_qst]; constructor
    · rintro ⟨hv, hk⟩; exact Or.inr (Or.inr ⟨by omega, hv, hk⟩)
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, hv, hk⟩)
      · omega
      · omega
      · exact ⟨hv, hk⟩

/-- A slot's instance's clock. -/
theorem now_bgs (n y : ℕ) :
    ((bgs n).sc_state y).2.now = if y < 36 then nowSp y n else nowOf y (n - 3468) := by
  rw [sc_bgs]
  by_cases h1 : y < 33
  · rw [scB_st h1, if_pos (by omega)]; exact now_qst _ _
  by_cases h2 : y < 36
  · rw [scB_dc (by omega) h2, if_pos h2]; exact Composed.Witness.Stall.now_dst _ _
  · rw [scB_reg (by omega), if_neg h2]; exact now_qst _ _

/-! ## Where the openings, completions and appends are -/

theorem openAt_pre {n : ℕ} (h1 : n < 3366) (h2 : 4 ≤ n % 102) (h3 : n % 102 ≤ 7) (x : ℕ) (j : Fin 4) :
    openAt x j = n ↔ j = nd (n % 102 - 4) ∧ x = n / 102 := by
  rw [Fin.ext_iff, nd_val]; unfold openAt; have := j.isLt
  split_ifs <;> constructor <;> intro <;> omega

theorem openAt_mid {n : ℕ} (h1 : 3774 ≤ n) (h2 : n < 4080) (h3 : 25 ≤ n % 102) (h4 : n % 102 ≤ 28)
    (x : ℕ) (j : Fin 4) : openAt x j = n ↔ j = nd (n % 102 - 25) ∧ x = n / 102 - 4 := by
  rw [Fin.ext_iff, nd_val]; unfold openAt; have := j.isLt
  split_ifs <;> constructor <;> intro <;> omega

theorem openAt_reg {n : ℕ} (h1 : 7140 ≤ n) (h3 : 4 ≤ n % 102) (h4 : n % 102 ≤ 7)
    (x : ℕ) (j : Fin 4) : openAt x j = n ↔ j = nd (n % 102 - 4) ∧ x = n / 102 - 34 := by
  rw [Fin.ext_iff, nd_val]; unfold openAt; have := j.isLt
  split_ifs <;> constructor <;> intro <;> omega

theorem doneAt_st {n : ℕ} (h1 : 3774 ≤ n) (h2 : n < 7140) (h3 : 21 ≤ n % 102) (h4 : n % 102 ≤ 24)
    (x : ℕ) (j : Fin 4) : doneAt x j = n ↔ j = nd (n % 102 - 21) ∧ x = n / 102 - 37 := by
  rw [Fin.ext_iff, nd_val]; unfold doneAt; have := j.isLt
  split_ifs <;> constructor <;> intro <;> omega

theorem doneAt_dc {n : ℕ} (h1 : 3774 ≤ n) (h2 : n < 4080) (h3 : 33 ≤ n % 102) (h4 : n % 102 ≤ 36)
    (x : ℕ) (j : Fin 4) : doneAt x j = n ↔ j = nd (n % 102 - 33) ∧ x = n / 102 - 4 := by
  rw [Fin.ext_iff, nd_val]; unfold doneAt; have := j.isLt
  split_ifs <;> constructor <;> intro <;> omega

theorem doneAt_reg {n : ℕ} (h1 : 7140 ≤ n) (h3 : 93 ≤ n % 102) (h4 : n % 102 ≤ 96)
    (x : ℕ) (j : Fin 4) : doneAt x j = n ↔ j = nd (n % 102 - 93) ∧ x = n / 102 - 34 := by
  rw [Fin.ext_iff, nd_val]; unfold doneAt; have := j.isLt
  split_ifs <;> constructor <;> intro <;> omega

/-- The openings are where the gate's label opens. -/
theorem openAt_ne {n : ℕ} (h1 : ¬ (n < 3366 ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7))
    (h2 : ¬ (3774 ≤ n ∧ n < 4080 ∧ 25 ≤ n % 102 ∧ n % 102 ≤ 28))
    (h3 : ¬ (7140 ≤ n ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7)) (x : ℕ) (j : Fin 4) : openAt x j ≠ n := by
  unfold openAt; have := j.isLt; split_ifs <;> omega

/-- The completions are where the gate's label completes. -/
theorem doneAt_ne {n : ℕ} (h1 : ¬ (3774 ≤ n ∧ n < 7140 ∧ 21 ≤ n % 102 ∧ n % 102 ≤ 24))
    (h2 : ¬ (3774 ≤ n ∧ n < 4080 ∧ 33 ≤ n % 102 ∧ n % 102 ≤ 36))
    (h3 : ¬ (7140 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96)) (x : ℕ) (j : Fin 4) : doneAt x j ≠ n := by
  unfold doneAt; have := j.isLt; split_ifs <;> omega

/-- The appends are at positions 97–100 of the blocks of the stalled, the
declined and the regular slots. -/
theorem appAt_ne {n : ℕ} (h1 : ¬ (n < 3366 ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100))
    (h2 : ¬ (3468 ≤ n ∧ n < 3774 ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100))
    (h3 : ¬ (7140 ≤ n ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100)) (x : ℕ) (j : Fin 4) : appAt x j ≠ n := by
  unfold appAt; have := j.isLt; split_ifs <;> omega

theorem opened_frame {n : ℕ} (h : ∀ x j, openAt x j ≠ n) :
    (bgate (n + 1)).local_opened = (bgate n).local_opened := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := h x j; omega

theorem completed_frame {n : ℕ} (h : ∀ x j, doneAt x j ≠ n) :
    (bgate (n + 1)).local_completed = (bgate n).local_completed := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := h x j; omega

/-- An opening's update of the gate's records. -/
theorem opened_update {n s : ℕ} {i : Fin 4} (h : ∀ x j, openAt x j = n ↔ j = i ∧ x = s) (j : Fin 4)
    (x : ℕ) :
    (bgate (n + 1)).local_opened j x = true ↔ (j = i ∧ x = s) ∨ (bgate n).local_opened j x = true := by
  show decide _ = true ↔ _ ∨ decide _ = true
  simp only [decide_eq_true_eq]; rw [← h x j]; omega

/-- A completion's update of the gate's records. -/
theorem completed_update {n s : ℕ} {i : Fin 4} (h : ∀ x j, doneAt x j = n ↔ j = i ∧ x = s) (j : Fin 4)
    (x : ℕ) :
    (bgate (n + 1)).local_completed j x = true ↔
      (j = i ∧ x = s) ∨ (bgate n).local_completed j x = true := by
  show decide _ = true ↔ _ ∨ decide _ = true
  simp only [decide_eq_true_eq]; rw [← h x j]; omega

/-- The clock does not move but at the last position of a block. -/
theorem bclk_const {n : ℕ} (h : n % 102 ≠ 101) : bclk (n + 1) = bclk n := by
  unfold bclk; split_ifs <;> omega

/-! ## The gate's steps -/

/-- **The gate steps by its label at every index.** -/
theorem bgate_tr (n : ℕ) :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thO (bgate n) (bclbl n)
      (bgate (n + 1)) := by
  unfold bclbl
  split_ifs with h1 h2 h3 h4 h5 h6
  · -- The openings of the stalled slots, at their starting times.
    refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ (bclk_const (by omega))
      (opened_update (openAt_pre h1.1 h1.2.1 h1.2.2))
      (completed_frame (doneAt_ne (by omega) (by omega) (by omega)))
    · show decide _ = false; simp only [openAt, nd_val, decide_eq_false_iff_not]; split_ifs <;> omega
    · show n / 102 ≤ bclk n; rw [bclk_pre (by omega)]
    · intro s' hs hne; have : s' ≤ n / 102 := hs; have : s' ≠ n / 102 := hne
      show decide _ = true; simp only [openAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
    · intro s' hb; have : s' + 33 ≤ n / 102 := by simpa [thO] using hb
      omega
  · -- The catch-up's openings of the declined slots.
    refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ (bclk_const (by omega))
      (opened_update (openAt_mid h2.1 h2.2.1 h2.2.2.1 h2.2.2.2))
      (completed_frame (doneAt_ne (by omega) (by omega) (by omega)))
    · show decide _ = false; simp only [openAt, nd_val, decide_eq_false_iff_not]; split_ifs <;> omega
    · show n / 102 - 4 ≤ bclk n; rw [bclk_mid (by omega) (by omega)]; omega
    · intro s' hs hne; have : s' ≤ n / 102 - 4 := hs; have : s' ≠ n / 102 - 4 := hne
      show decide _ = true; simp only [openAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
    · intro s' hb; have : s' + 33 ≤ n / 102 - 4 := by simpa [thO] using hb
      show decide _ = true; simp only [doneAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
  · -- The openings of the regular slots, at their starting times.
    refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ (bclk_const (by omega))
      (opened_update (openAt_reg h3.1 h3.2.1 h3.2.2))
      (completed_frame (doneAt_ne (by omega) (by omega) (by omega)))
    · show decide _ = false; simp only [openAt, nd_val, decide_eq_false_iff_not]; split_ifs <;> omega
    · show n / 102 - 34 ≤ bclk n; rw [bclk_reg h3.1]; omega
    · intro s' hs hne; have : s' ≤ n / 102 - 34 := hs; have : s' ≠ n / 102 - 34 := hne
      show decide _ = true; simp only [openAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
    · intro s' hb; have : s' + 33 ≤ n / 102 - 34 := by simpa [thO] using hb
      show decide _ = true; simp only [doneAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
  · -- The catch-up's completions of the stalled slots.
    refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ (bclk_const (by omega))
      (opened_frame (openAt_ne (by omega) (by omega) (by omega)))
      (completed_update (doneAt_st h4.1 h4.2.1 h4.2.2.1 h4.2.2.2))
    · show decide _ = true; simp only [openAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
    · show decide _ = false; simp only [doneAt, nd_val, decide_eq_false_iff_not]; split_ifs <;> omega
  · -- The catch-up's completions of the declined slots.
    refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ (bclk_const (by omega))
      (opened_frame (openAt_ne (by omega) (by omega) (by omega)))
      (completed_update (doneAt_dc h5.1 h5.2.1 h5.2.2.1 h5.2.2.2))
    · show decide _ = true; simp only [openAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
    · show decide _ = false; simp only [doneAt, nd_val, decide_eq_false_iff_not]; split_ifs <;> omega
  · -- The completions of the regular slots.
    refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ (bclk_const (by omega))
      (opened_frame (openAt_ne (by omega) (by omega) (by omega)))
      (completed_update (doneAt_reg h6.1 h6.2.1 h6.2.2))
    · show decide _ = true; simp only [openAt, nd_val, decide_eq_true_eq]; split_ifs <;> omega
    · show decide _ = false; simp only [doneAt, nd_val, decide_eq_false_iff_not]; split_ifs <;> omega
  · -- Everywhere else: a tick to the next index's clock.
    exact tr_tick (bclk_mono n) rfl (opened_frame (openAt_ne h1 h2 h3))
      (completed_frame (doneAt_ne h4 h5 h6))

/-- The gate's label is never the `complete(s)` input but at the
completions. -/
theorem bclbl_not_complete {n : ℕ} (h4 : ¬ (3774 ≤ n ∧ n < 7140 ∧ 21 ≤ n % 102 ∧ n % 102 ≤ 24))
    (h5 : ¬ (3774 ≤ n ∧ n < 4080 ∧ 33 ≤ n % 102 ∧ n % 102 ≤ 36))
    (h6 : ¬ (7140 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96)) : ¬ Gate.Label.isComplete (bclbl n) := by
  unfold bclbl
  split_ifs <;> exact id

/-! ## The instances' steps -/

/-- **Slot `y`'s instance steps by its label at each of its steps.** -/
theorem slot_trB {y n : ℕ} (h : StepS y n) :
    (qsys y).tr (qth y) (scB n y).2 (qlblB y n) (scB (n + 1) y).2 := by
  by_cases h1 : y < 33
  · have h' : TickSp y n ∨ TrajSp y n := by unfold StepS at h; rwa [if_pos (by omega)] at h
    rw [scB_st h1, scB_st h1]
    simp only [qlblB, if_pos h1]
    by_cases ht : TickSp y n
    · rw [if_pos ht, nowSp_tick ht,
        locSt_frame h1 (fun hj => not_tick_of_traj hj ht)]
      exact step_tick _ (le_trans (nowSp_le y n) (bclk_mono n))
    · have hj : TrajSp y n := h'.resolve_left ht
      rw [if_neg ht, (locSt_step h1 hj).1, nowSp_frame ht]
      obtain ⟨e1, -⟩ := nowSp_traj hj
      by_cases hk : locSt y n < 64
      · have hb : n / 102 = y := by unfold TrajSp at hj; unfold locSt at hk; omega
        refine step_slot _ (by omega) ?_
        rw [e1, bclk_pre (by omega)]; omega
      · exact step_late _ (by omega) (locSt_step h1 hj).2
  by_cases h2 : y < 36
  · have h' : TickSp y n ∨ TrajSp y n := by unfold StepS at h; rwa [if_pos h2] at h
    rw [scB_dc (by omega) h2, scB_dc (by omega) h2]
    simp only [qlblB, if_neg h1, if_pos h2]
    by_cases ht : TickSp y n
    · rw [if_pos ht, nowSp_tick ht,
        locDc_frame (by omega) h2 (fun hj => not_tick_of_traj hj ht)]
      exact step_dtickX _ (le_trans (nowSp_le y n) (bclk_mono n))
    · have hj : TrajSp y n := h'.resolve_left ht
      rw [if_neg ht, (locDc_step (by omega) h2 hj).1, nowSp_frame ht]
      obtain ⟨e1, -⟩ := nowSp_traj hj
      refine step_dslotX _ (locDc_step (by omega) h2 hj).2 ?_
      rw [e1]
      unfold TrajSp at hj
      unfold bclk; split_ifs <;> omega
  · have h' : StepOf y (n - 3468) := by unfold StepS at h; rwa [if_neg h2] at h
    have hn : 3468 ≤ n := by
      by_contra hlt
      rw [show n - 3468 = 0 by omega] at h'
      unfold StepOf TickOf at h'; omega
    rw [scB_reg (by omega), scB_reg (by omega), show n + 1 - 3468 = n - 3468 + 1 by omega]
    simp only [qlblB, if_neg h1, if_neg h2]
    exact slot_tr h'

/-- The instance's step is no input at a tick, and at a trajectory step past
the inputs. -/
theorem qlblB_not_input {y n : ℕ}
    (h : TickSp y n ∨ (y < 33 ∧ TrajSp y n ∧ 4 ≤ locSt y n) ∨
      (33 ≤ y ∧ y < 36 ∧ TrajSp y n ∧ 4 ≤ locDc y n ∧ locDc y n < 72) ∨
      (36 ≤ y ∧ (TickOf y (n - 3468) ∨ ((n - 3468) / 102 = y ∧ 13 ≤ (n - 3468) % 102 ∧
        (n - 3468) % 102 ≤ 92)))) :
    ¬ QChorus.Label.isInput (qlblB y n) := by
  rcases h with ht | ⟨hy, hj, hk⟩ | ⟨hy1, hy2, hj, hk1, hk2⟩ | ⟨hy, hr⟩
  · unfold qlblB
    by_cases h1 : y < 33
    · rw [if_pos h1, if_pos ht]; exact id
    by_cases h2 : y < 36
    · rw [if_neg h1, if_pos h2, if_pos ht]; exact id
    rw [if_neg h1, if_neg h2]
    refine qlbl_not_input (Or.inl ?_)
    unfold TickSp at ht
    rcases ht with h | h | h
    · omega
    · omega
    · exact h.2
  · unfold qlblB
    rw [if_pos hy, if_neg (not_tick_of_traj hj)]
    exact lblAt_not_input hk (locSt_step hy hj).2
  · unfold qlblB
    rw [if_neg (by omega), if_pos hy2, if_neg (not_tick_of_traj hj)]
    exact dlbl_not_input hk1 hk2
  · unfold qlblB
    rw [if_neg (by omega), if_neg (by omega)]
    exact qlbl_not_input hr

/-- The step of slot `y`'s instance by a label that is no input, as the
contract's `step`. -/
theorem sc_step_ofB {y n : ℕ} (hs : StepS y n) (hin : ¬ QChorus.Label.isInput (qlblB y n)) :
    (scOf cW).step (scB n y) (scB (n + 1) y) := by
  have h := slot_trB hs
  rw [scB_eta n y, scB_eta (n + 1) y]
  exact ⟨rfl, qlblB y n, hin, h⟩

/-! ## The composed steps -/

/-- The logs change only at the appends. -/
theorem bappended_frame {n : ℕ} (h1 : ¬ (n < 3366 ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100))
    (h2 : ¬ (3468 ≤ n ∧ n < 3774 ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100))
    (h3 : ¬ (7140 ≤ n ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100)) :
    (bgs (n + 1)).local_appended = (bgs n).local_appended := by
  funext i s v
  show decide _ = decide _
  simp only [decide_eq_decide]
  have := appAt_ne h1 h2 h3 s i
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- An append's update of the logs. -/
theorem appended_update {n s : ℕ} {i : Fin 4} {v : Block Unit Unit} (hv : v = blkB s)
    (h : ∀ x j, appAt x j = n ↔ j = i ∧ x = s) (j : Fin 4) (x : ℕ) (w : Block Unit Unit) :
    (bgs (n + 1)).local_appended j x w = true ↔
      (j = i ∧ x = s ∧ w = v) ∨ (bgs n).local_appended j x w = true := by
  rw [appended_bgs, appended_bgs]
  have := h x j
  constructor
  · rintro ⟨hw, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · exact Or.inr ⟨hw, hlt⟩
    · obtain ⟨rfl, rfl⟩ := this.mp heq
      exact Or.inl ⟨rfl, rfl, hw.trans hv.symm⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hw, hlt⟩)
    · exact ⟨hv, by have := this.mpr ⟨rfl, rfl⟩; omega⟩
    · exact ⟨hw, by omega⟩

/-- Where no instance steps, no instance's state changes. -/
theorem bsc_frame {n : ℕ} (h : ∀ y, ¬ StepS y n) : (bgs (n + 1)).sc_state = (bgs n).sc_state :=
  funext fun y => scB_frame (h y)

open Classical in
/-- Where slot `y`'s instance steps, every other instance's state stays. -/
theorem bsc_update {y n : ℕ} (hs : StepS y n) (z : ℕ) :
    (bgs (n + 1)).sc_state z =
      @ite _ (z = y) (Classical.propDecidable _) (scB (n + 1) y) ((bgs n).sc_state z) := by
  by_cases hz : z = y
  · subst hz; rw [if_pos rfl]; rfl
  · rw [if_neg hz]
    exact scB_frame (fun h => hz (stepS_unique h hs))

/-- An instance's tick or internal trajectory step, as a glue transition. -/
theorem steps_scB {y n : ℕ} (hs : StepS y n) (hin : ¬ QChorus.Label.isInput (qlblB y n))
    (hg : bgate (n + 1) = bgate n) (ha : ¬ (97 ≤ n % 102 ∧ n % 102 ≤ 100)) :
    (rts cW).tr thG (bgs n) (.sc_step y (scB (n + 1) y)) (bgs (n + 1)) :=
  tr_sc_step (orch := orchOf cW) (sc := scOf cW) (sc_step_ofB hs hin) hg (bsc_update hs)
    (bappended_frame (by omega) (by omega) (by omega))

/-- The gate's state does not change away from its openings, completions
and clock moves. -/
theorem bgate_const {n : ℕ} (h1 : ¬ (n < 3366 ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7))
    (h2 : ¬ (3774 ≤ n ∧ n < 4080 ∧ 25 ≤ n % 102 ∧ n % 102 ≤ 28))
    (h3 : ¬ (7140 ≤ n ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7))
    (h4 : ¬ (3774 ≤ n ∧ n < 7140 ∧ 21 ≤ n % 102 ∧ n % 102 ≤ 24))
    (h5 : ¬ (3774 ≤ n ∧ n < 4080 ∧ 33 ≤ n % 102 ∧ n % 102 ≤ 36))
    (h6 : ¬ (7140 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96)) (h7 : n % 102 ≠ 101) :
    bgate (n + 1) = bgate n :=
  bgate_frame (openAt_ne h1 h2 h3) (doneAt_ne h4 h5 h6) (bclk_const h7)

/-- The gate's label at a completion. -/
theorem bclbl_complete_st {n : ℕ} (h : 3774 ≤ n ∧ n < 7140 ∧ 21 ≤ n % 102 ∧ n % 102 ≤ 24) :
    bclbl n = .complete_slot (nd (n % 102 - 21)) (n / 102 - 37) := by
  unfold bclbl; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem bclbl_complete_dc {n : ℕ} (h : 3774 ≤ n ∧ n < 4080 ∧ 33 ≤ n % 102 ∧ n % 102 ≤ 36) :
    bclbl n = .complete_slot (nd (n % 102 - 33)) (n / 102 - 4) := by
  unfold bclbl; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos h]

theorem bclbl_complete_reg {n : ℕ} (h : 7140 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96) :
    bclbl n = .complete_slot (nd (n % 102 - 93)) (n / 102 - 34) := by
  unfold bclbl; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h]

/-- In the first region only the stalled and declined slots step, as
`TickSp` and `TrajSp` say. -/
theorem stepS_iff_lt {y n : ℕ} (h : n < 7140) :
    StepS y n ↔ y < 36 ∧ (TickSp y n ∨ TrajSp y n) := by
  constructor
  · intro hs
    have hy := lt_of_stepS h hs
    unfold StepS at hs; rw [if_pos hy] at hs
    exact ⟨hy, hs⟩
  · rintro ⟨hy, hs⟩
    unfold StepS; rw [if_pos hy]; exact hs

/-- **The steps before the catch-up**, blocks 0–36. -/
theorem steps_pre {n : ℕ} (hn : n < 3774) : (rts cW).tr thG (bgs n) (bglbl n) (bgs (n + 1)) := by
  have hstep : ∀ y, StepS y n ↔ y < 36 ∧ (TickSp y n ∨ TrajSp y n) := fun y => stepS_iff_lt (by omega)
  unfold bglbl
  rw [if_pos hn]
  split_ifs with hA hB hC hD hE hF hG hH hI
  · -- Positions 0–2: a slot ticks to its deadline.
    have ht : TickSp (n / 102 + n % 102 - 3) n := by unfold TickSp; left; omega
    have hs : StepS (n / 102 + n % 102 - 3) n := (hstep _).2 ⟨by omega, Or.inl ht⟩
    exact steps_scB hs (qlblB_not_input (Or.inl ht))
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega)
  · -- Position 8: a stalled slot ticks to its starting time.
    have ht : TickSp (n / 102) n := by unfold TickSp; left; omega
    have hs : StepS (n / 102) n := (hstep _).2 ⟨by omega, Or.inl ht⟩
    exact steps_scB hs (qlblB_not_input (Or.inl ht))
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega)
  · -- Position 9: validator 0 proposes in its stalled slot.
    have hj : TrajSp (n / 102) n := by unfold TrajSp; omega
    have hs : StepS (n / 102) n := (hstep _).2 ⟨by omega, Or.inr hj⟩
    have hl : locSt (n / 102) n = 0 := by unfold locSt; omega
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
      ((opened_bgate n _ 0).2 (by simp only [openAt]; split_ifs <;> simp <;> omega)) rfl ?_
      ⟨(scB_fst _ _).trans (scB_fst _ _).symm, (), ?_⟩
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (bsc_update hs) (bappended_frame (by omega) (by omega) (by omega))
    · rw [participating_bgs]; simp; omega
    · have := slot_trB hs
      simp only [qlblB, if_pos (show n / 102 < 33 by omega), if_neg (not_tick_of_traj hj), hl,
        QChorus.Witness.lbl_propose rfl] at this
      rw [sc_bgs, scB_eta n (n / 102)]
      exact this
  · -- Positions 10–12: validators 1–3 participate in their stalled slot.
    have hj : TrajSp (n / 102) n := by unfold TrajSp; omega
    have hs : StepS (n / 102) n := (hstep _).2 ⟨by omega, Or.inr hj⟩
    have hl : locSt (n / 102) n = n % 102 - 9 := by unfold locSt; omega
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_bgate n _ _).2 (by simp only [openAt, nd_val]; split_ifs <;> omega)) ?_ ?_
      ⟨(scB_fst _ _).trans (scB_fst _ _).symm, ?_⟩
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (bsc_update hs) (bappended_frame (by omega) (by omega) (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; simp; omega
    · rw [participating_bgs]; simp only [nd_val]; omega
    · have := slot_trB hs
      simp only [qlblB, if_pos (show n / 102 < 33 by omega), if_neg (not_tick_of_traj hj), hl,
        QChorus.Witness.lbl_participate (n := n % 102 - 9) (by omega) (by omega)] at this
      rw [sc_bgs, scB_eta n (n / 102), show nd (n % 102 - 9) = ⟨n % 102 - 9, by omega⟩ from
        Fin.ext (by simp only [nd_val]; omega)]
      exact this
  · -- Positions 13–72: the stalled slot's fast path up to its step 63.
    have hj : TrajSp (n / 102) n := by unfold TrajSp; omega
    have hs : StepS (n / 102) n := (hstep _).2 ⟨by omega, Or.inr hj⟩
    exact steps_scB hs (qlblB_not_input (Or.inr (Or.inl ⟨by omega, hj, by unfold locSt; omega⟩)))
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega)
  · -- Positions 97–100: each validator appends its stalled slot's `X`.
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (bsc_frame hns) (appended_update (by unfold blkB; rw [if_neg (by omega)]) (fun x j => ?_))
    · rw [finalized_bgs]; exact Or.inl ⟨by omega, rfl, by simp only [nd_val]; unfold locSt; omega⟩
    · intro v'; rw [← Bool.not_eq_true, appended_bgs]; rintro ⟨-, h⟩
      simp only [appAt, nd_val] at h; split_ifs at h <;> omega
    · intro y hy hne
      have h1 : y ≤ n / 102 := hy
      have h2 : y ≠ n / 102 := hne
      exact ⟨blkB y, (appended_bgs n y _ _).2 ⟨rfl, by simp only [appAt, nd_val]; split_ifs <;> omega⟩⟩
    · rw [Fin.ext_iff, nd_val]; unfold appAt; have := j.isLt
      split_ifs <;> constructor <;> intro <;> omega
  · -- Positions 4–7 of blocks 34–36: each validator declines the slot whose
    -- deadline has passed unopened.
    have hj : TrajSp (n / 102 - 1) n := by unfold TrajSp; omega
    have hs : StepS (n / 102 - 1) n := (hstep _).2 ⟨by omega, Or.inr hj⟩
    have hl : locDc (n / 102 - 1) n = n % 102 - 4 := by unfold locDc; omega
    obtain ⟨e1, -⟩ := nowSp_traj hj
    refine tr_on_deadline (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      ⟨(scB_fst _ _).trans (scB_fst _ _).symm, WitnessDecline.E0, ?_⟩
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (bsc_update hs) (bappended_frame (by omega) (by omega) (by omega))
    · rw [opened_bgate]; simp only [openAt, nd_val]; split_ifs <;> omega
    · rw [sc_bgs, scB_dc (by omega) (by omega)]
      show n / 102 - 1 + 1 ≤ nowSp (n / 102 - 1) n
      rw [e1]; unfold bclk; split_ifs <;> omega
    · rw [declined_bgs, hl, nd_val]; omega
    · have := slot_trB hs
      rw [scB_dc (by omega) (by omega)] at this
      simp only [qlblB, if_neg (show ¬ n / 102 - 1 < 33 by omega),
        if_pos (show n / 102 - 1 < 36 by omega), if_neg (not_tick_of_traj hj), hl,
        dlbl_decline (show n % 102 - 4 < 4 by omega)] at this
      rw [sc_bgs, scB_dc (by omega) (by omega), hl, show nd (n % 102 - 4) = ⟨n % 102 - 4, by omega⟩ from
        Fin.ext (by simp only [nd_val]; omega)]
      exact this
  · -- Positions 8–75 of blocks 34–36: the declined slot's empty outcome.
    have hj : TrajSp (n / 102 - 1) n := by unfold TrajSp; omega
    have hs : StepS (n / 102 - 1) n := (hstep _).2 ⟨by omega, Or.inr hj⟩
    exact steps_scB hs
      (qlblB_not_input (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hj, by unfold locDc; omega,
        by unfold locDc; omega⟩))))
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega)
  · -- Positions 97–100 of blocks 34–36: each validator appends the empty
    -- meta-block of the declined slot.
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (bsc_frame hns) (appended_update (by unfold blkB; rw [if_pos (by omega)]) (fun x j => ?_))
    · rw [finalized_bgs]; exact Or.inr (Or.inl ⟨by omega, by omega, rfl, by simp only [nd_val]; unfold locDc; omega⟩)
    · intro v'; rw [← Bool.not_eq_true, appended_bgs]; rintro ⟨-, h⟩
      simp only [appAt, nd_val] at h; split_ifs at h <;> omega
    · intro y hy hne
      have h1 : y ≤ n / 102 - 1 := hy
      have h2 : y ≠ n / 102 - 1 := hne
      exact ⟨blkB y, (appended_bgs n y _ _).2 ⟨rfl, by simp only [appAt, nd_val]; split_ifs <;> omega⟩⟩
    · rw [Fin.ext_iff, nd_val]; unfold appAt; have := j.isLt
      split_ifs <;> constructor <;> intro <;> omega
  · -- Everywhere else: the gate's step (an opening, a clock move, a tick in
    -- place).
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨bclbl n, bclbl_not_complete (by omega) (by omega) (by omega), bgate_tr n⟩ rfl (bsc_frame hns)
      (bappended_frame (by omega) (by omega) (by omega))

/-- **The steps of the catch-up**, blocks 37–69, at clock 36 = GST. -/
theorem steps_mid {n : ℕ} (hn1 : 3774 ≤ n) (hn2 : n < 7140) :
    (rts cW).tr thG (bgs n) (bglbl n) (bgs (n + 1)) := by
  have hstep : ∀ y, StepS y n ↔ y < 36 ∧ (TickSp y n ∨ TrajSp y n) := fun y => stepS_iff_lt hn2
  unfold bglbl
  rw [if_neg (by omega), if_pos hn2]
  split_ifs with hA hB hC hD hE
  · -- Positions 0–20: the stalled slot ticks to GST, every validator
    -- receives the `Finalized` messages and halts.
    by_cases h0 : n % 102 = 0
    · have ht : TickSp (n / 102 - 37) n := by unfold TickSp; right; left; omega
      exact steps_scB ((hstep _).2 ⟨by omega, Or.inl ht⟩) (qlblB_not_input (Or.inl ht))
        (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega)
    · have hj : TrajSp (n / 102 - 37) n := by unfold TrajSp; omega
      exact steps_scB ((hstep _).2 ⟨by omega, Or.inr hj⟩)
        (qlblB_not_input (Or.inr (Or.inl ⟨by omega, hj, by unfold locSt; omega⟩)))
        (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (by omega)
  · -- Positions 21–24: each validator completes the stalled slot.
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_bgate n _ _).2 (by simp only [openAt, nd_val]; split_ifs <;> omega)) ?_ ?_ ?_ rfl
      (bsc_frame hns) (bappended_frame (by omega) (by omega) (by omega))
    · rw [halted_bgs]; left; simp only [nd_val]; unfold locSt; omega
    · rw [completed_bgate]; simp only [doneAt, nd_val]; split_ifs <;> omega
    · have := bgate_tr n
      rwa [bclbl_complete_st ⟨hn1, hn2, hB⟩] at this
  · -- Position 29 of blocks 37–39: validator 0 proposes in the declined
    -- slot, halted.
    have hj : TrajSp (n / 102 - 4) n := by unfold TrajSp; omega
    have hs : StepS (n / 102 - 4) n := (hstep _).2 ⟨by omega, Or.inr hj⟩
    have hl : locDc (n / 102 - 4) n = 72 := by unfold locDc; omega
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
      ((opened_bgate n _ 0).2 (by simp only [openAt]; split_ifs <;> simp <;> omega)) rfl ?_
      ⟨(scB_fst _ _).trans (scB_fst _ _).symm, (), ?_⟩
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (bsc_update hs) (bappended_frame (by omega) (by omega) (by omega))
    · rw [participating_bgs]; simp; omega
    · have := slot_trB hs
      simp only [qlblB, if_neg (show ¬ n / 102 - 4 < 33 by omega),
        if_pos (show n / 102 - 4 < 36 by omega), if_neg (not_tick_of_traj hj), hl,
        dlbl_propose rfl] at this
      rw [sc_bgs, scB_eta n (n / 102 - 4)]
      exact this
  · -- Positions 30–32 of blocks 37–39: validators 1–3 participate in the
    -- declined slot, halted.
    have hj : TrajSp (n / 102 - 4) n := by unfold TrajSp; omega
    have hs : StepS (n / 102 - 4) n := (hstep _).2 ⟨by omega, Or.inr hj⟩
    have hl : locDc (n / 102 - 4) n = 72 + (n % 102 - 29) := by unfold locDc; omega
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_bgate n _ _).2 (by simp only [openAt, nd_val]; split_ifs <;> omega)) ?_ ?_
      ⟨(scB_fst _ _).trans (scB_fst _ _).symm, ?_⟩
      (bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (bsc_update hs) (bappended_frame (by omega) (by omega) (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; simp; omega
    · rw [participating_bgs]; simp only [nd_val]; omega
    · have := slot_trB hs
      simp only [qlblB, if_neg (show ¬ n / 102 - 4 < 33 by omega),
        if_pos (show n / 102 - 4 < 36 by omega), if_neg (not_tick_of_traj hj), hl,
        dlbl_participate (k := 72 + (n % 102 - 29)) (by omega) (by omega)] at this
      rw [sc_bgs, scB_eta n (n / 102 - 4), show nd (n % 102 - 29) = ⟨72 + (n % 102 - 29) - 72, by omega⟩
        from Fin.ext (by simp only [nd_val]; omega)]
      exact this
  · -- Positions 33–36 of blocks 37–39: each validator completes the
    -- declined slot.
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_bgate n _ _).2 (by simp only [openAt, nd_val]; split_ifs <;> omega)) ?_ ?_ ?_ rfl
      (bsc_frame hns) (bappended_frame (by omega) (by omega) (by omega))
    · rw [halted_bgs]; right; left; simp only [nd_val]; unfold locDc; omega
    · rw [completed_bgate]; simp only [doneAt, nd_val]; split_ifs <;> omega
    · have := bgate_tr n
      rwa [bclbl_complete_dc ⟨hn1, hE⟩] at this
  · -- Everywhere else: the gate's step (an opening of a declined slot, a
    -- tick in place).
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨bclbl n, bclbl_not_complete (by omega) (by omega) (by omega), bgate_tr n⟩ rfl (bsc_frame hns)
      (bappended_frame (by omega) (by omega) (by omega))

/-- **The steps from block 70 on**: the composed witness's, shifted by 34
blocks. -/
theorem steps_reg {n : ℕ} (hn : 7140 ≤ n) : (rts cW).tr thG (bgs n) (bglbl n) (bgs (n + 1)) := by
  have hst : ∀ y, StepS y n ↔ StepOf y (n - 3468) := fun y => stepS_iff_reg hn
  have ht : n / 102 - 34 = (n - 3468) / 102 := by omega
  have hj : n % 102 = (n - 3468) % 102 := by omega
  have hin : ∀ y, (TickOf y (n - 3468) ∨ ((n - 3468) / 102 = y ∧ 13 ≤ (n - 3468) % 102 ∧
      (n - 3468) % 102 ≤ 92)) → ¬ QChorus.Label.isInput (qlblB y n) := fun y h => by
    by_cases hy : y < 36
    · refine qlblB_not_input (Or.inl ?_)
      unfold TickSp; right; right; refine ⟨hn, ?_⟩
      rcases h with h | h
      · exact h
      · omega
    · exact qlblB_not_input (Or.inr (Or.inr (Or.inr ⟨by omega, h⟩)))
  have hg : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 7) → ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 96) → n % 102 ≠ 101 →
      bgate (n + 1) = bgate n := fun h1 h2 h3 =>
    bgate_const (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3
  unfold bglbl
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs with h0 h1 h2 h3 h8 h9 h10 h13 h93 h97
  · have h : TickOf (n / 102 - 37) (n - 3468) := Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    exact steps_scB ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega)
  · have h : TickOf (n / 102 - 36) (n - 3468) := Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    exact steps_scB ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega)
  · have h : TickOf (n / 102 - 35) (n - 3468) := Or.inr (Or.inl ⟨by omega, by omega⟩)
    exact steps_scB ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega)
  · have h : TickOf (dv (n / 102 - 34)) (n - 3468) :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ht], by rw [← ht]; exact h3.2⟩)))
    exact steps_scB ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega)
  · have h : TickOf (n / 102 - 34) (n - 3468) := Or.inl ⟨by omega, by omega⟩
    exact steps_scB ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega)
  · -- Position 9: validator 0 proposes.
    have hs' : StepOf (n / 102 - 34) (n - 3468) := Or.inr ⟨by omega, by omega, by omega⟩
    have hs : StepS (n / 102 - 34) n := (hst _).2 hs'
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
      ((opened_bgate n _ 0).2 (by simp only [openAt]; split_ifs <;> simp <;> omega)) rfl ?_
      ⟨(scB_fst _ _).trans (scB_fst _ _).symm, (), ?_⟩ (hg (by omega) (by omega) (by omega))
      (bsc_update hs) (bappended_frame (by omega) (by omega) (by omega))
    · rw [participating_bgs]; unfold loc; simp; omega
    · have := slot_trB hs
      rw [scB_reg (by omega), scB_reg (by omega)] at this
      simp only [qlblB, if_neg (show ¬ n / 102 - 34 < 33 by omega),
        if_neg (show ¬ n / 102 - 34 < 36 by omega)] at this
      rw [ht, qlbl_propose (by omega), ← ht] at this
      rw [sc_bgs, scB_eta n (n / 102 - 34), scB_reg (by omega), scB_reg (by omega)]
      exact this
  · -- Positions 10–12: validators 1–3 participate.
    have hs' : StepOf (n / 102 - 34) (n - 3468) := Or.inr ⟨by omega, by omega, by omega⟩
    have hs : StepS (n / 102 - 34) n := (hst _).2 hs'
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_bgate n _ _).2 (by simp only [openAt, nd_val]; split_ifs <;> omega)) ?_ ?_
      ⟨(scB_fst _ _).trans (scB_fst _ _).symm, ?_⟩
      (hg (by omega) (by omega) (by omega)) (bsc_update hs) (bappended_frame (by omega) (by omega) (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; simp; omega
    · rw [participating_bgs]; unfold loc; simp only [nd_val]; omega
    · have := slot_trB hs
      rw [scB_reg (by omega), scB_reg (by omega)] at this
      simp only [qlblB, if_neg (show ¬ n / 102 - 34 < 33 by omega),
        if_neg (show ¬ n / 102 - 34 < 36 by omega)] at this
      rw [ht, qlbl_participate (by omega) (by omega), ← ht, ← hj] at this
      rw [sc_bgs, scB_eta n (n / 102 - 34), scB_reg (by omega), scB_reg (by omega)]
      exact this
  · have h : (n - 3468) / 102 = n / 102 - 34 ∧ 13 ≤ (n - 3468) % 102 ∧ (n - 3468) % 102 ≤ 92 :=
      ⟨by omega, by omega, by omega⟩
    exact steps_scB ((hst _).2 (Or.inr ⟨h.1, by omega, h.2.2⟩)) (hin _ (Or.inr h))
      (hg (by omega) (by omega) (by omega)) (by omega)
  · -- Positions 93–96: each validator completes the slot at the gate.
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hst] at h; unfold StepOf TickOf at h; simp only [← ht] at h; omega
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_bgate n _ _).2 (by simp only [openAt, nd_val]; split_ifs <;> omega)) ?_ ?_ ?_ rfl
      (bsc_frame hns) (bappended_frame (by omega) (by omega) (by omega))
    · rw [halted_bgs]; right; right; unfold loc; simp only [nd_val]; omega
    · rw [completed_bgate]; simp only [doneAt, nd_val]; split_ifs <;> omega
    · have := bgate_tr n
      rwa [bclbl_complete_reg ⟨hn, h93⟩] at this
  · -- Positions 97–100: each validator appends the slot's meta-block.
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hst] at h; unfold StepOf TickOf at h; simp only [← ht] at h; omega
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (hg (by omega) (by omega) (by omega)) (bsc_frame hns)
      (appended_update (by unfold blkB; rw [if_neg (by omega)]) (fun x j => ?_))
    · rw [finalized_bgs]; exact Or.inr (Or.inr ⟨by omega, rfl, by unfold loc; simp only [nd_val]; omega⟩)
    · intro v'; rw [← Bool.not_eq_true, appended_bgs]; rintro ⟨-, h⟩
      simp only [appAt, nd_val] at h; split_ifs at h <;> omega
    · intro y hy hne
      have h1 : y ≤ n / 102 - 34 := hy
      have h2 : y ≠ n / 102 - 34 := hne
      exact ⟨blkB y, (appended_bgs n y _ _).2 ⟨rfl, by simp only [appAt, nd_val]; split_ifs <;> omega⟩⟩
    · rw [Fin.ext_iff, nd_val]; unfold appAt; have := j.isLt
      split_ifs <;> constructor <;> intro <;> omega
  · -- Everywhere else: the gate's step (an opening, the end-of-block clock
    -- move, a tick in place).
    have hns : ∀ y, ¬ StepS y n := fun y h => by
      rw [hst] at h; unfold StepOf TickOf at h; simp only [← ht] at h; omega
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨bclbl n, bclbl_not_complete (by omega) (by omega) (by omega), bgate_tr n⟩ rfl (bsc_frame hns)
      (bappended_frame (by omega) (by omega) (by omega))

/-- **Every composed step is a transition of the composed system.** -/
theorem bsteps (n : ℕ) : (rts cW).tr thG (bgs n) (bglbl n) (bgs (n + 1)) := by
  by_cases h1 : n < 3774
  · exact steps_pre h1
  by_cases h2 : n < 7140
  · exact steps_mid (by omega) h2
  · exact steps_reg (by omega)

/-! ## The run -/

/-- Index 0 is the composed witness's index 0. -/
theorem bgs_zero : bgs 0 = gs 0 := by
  have h1 : bgate 0 = gate 0 := by
    simp only [bgate, gate, Gate.State.mk.injEq]
    refine ⟨bclk_pre (by decide), ?_, ?_⟩ <;> funext i s <;> simp
  have h2 : ∀ y, scB 0 y = scAt 0 y := by
    intro y
    unfold scB scAt
    have hl : loc y 0 = 0 := by unfold loc; omega
    split_ifs
    · rw [show locSt y 0 = 0 by unfold locSt; omega, hl]; rfl
    · rw [show locDc y 0 = 0 by unfold locDc; omega, Composed.Witness.Stall.dst_zero, hl]; rfl
    · rfl
  unfold bgs gs
  congr 1
  · funext y; exact h2 y
  · funext i s v; simp

/-- Index 0 is an initial state of the composed system. -/
theorem bstarts : (rts cW).init thG (bgs 0) := by
  rw [bgs_zero]; exact starts

/-- **The backlog witness's run**: the states `bgs`, the labels `bglbl`, the
clock `bclk`, GST `36`. -/
noncomputable def brun : TSysRun cW thG where
  at' := bgs
  lbl := bglbl
  holds := holds
  starts := bstarts
  steps := bsteps
  clk := bclk
  clk_mono := bclk_mono
  clk_unbounded t := ⟨102 * t + 7140, by rw [bclk_reg (by omega)]; omega⟩
  gst := 36

@[simp] theorem brun_at' (n : ℕ) : brun.at' n = bgs n := rfl
@[simp] theorem brun_lbl (n : ℕ) : brun.lbl n = bglbl n := rfl
@[simp] theorem brun_clk (n : ℕ) : brun.clk n = bclk n := rfl
@[simp] theorem brun_gst : brun.gst = 36 := rfl

end Composed.Witness.Backlog

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Backlog.bgate_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.bgate_tr

/--
info: 'Composed.Witness.Backlog.brun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.brun
