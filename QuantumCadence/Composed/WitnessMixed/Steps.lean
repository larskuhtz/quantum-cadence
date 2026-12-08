import QuantumCadence.Composed.WitnessMixed.Run
import QuantumCadence.Composed.WitnessStall.Steps

/-! # Composed.Witness.Mixed.Steps — every step of the mixed witness is a transition

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R2.
The states and labels of [Run.lean](Run.lean) form a run of the composed
system:

* `mgate_tr` — the gate's state steps by the gate's label at every index;
* `slot_trM` — slot `y`'s instance steps by its label at each of its steps;
* `msteps` — every composed step is a transition of the glue, its parts'
  steps included; with the initial state and the configuration's
  assumptions, `mrun` is a timed run of the composed system, GST `4`. -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A E0 E1 F0 Xb Q3)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000

-- One simp-lemma list reads the opening, completion and append indices of
-- every slot, so a given use leaves some of its entries unused.
set_option linter.unusedSimpArgs false

/-! ## Reading the states -/

theorem sc_mgs (n y : ℕ) : (mgs n).sc_state y = scM n y := rfl

theorem scM_zero (n : ℕ) : scM n 0 = (0, xst (loc0 n) (now0 n)) := if_pos rfl

theorem scM_ne {y : ℕ} (hy : y ≠ 0) (n : ℕ) : scM n y = scAt (xm n) y := if_neg hy

theorem opened_mgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).opened (mgs n).os i s ↔ openAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem completed_mgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).completed (mgs n).os i s ↔ doneAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem appended_mgs (n s : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (mgs n).local_appended i s v = true ↔ v = blk s ∧ appAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem participating_mgs0 (n : ℕ) (i : Fin 4) :
    (scOf cW).participating ((mgs n).sc_state 0) i ↔
      ((i.val = 0 ∧ 0 < loc0 n) ∨ (i.val = 3 ∧ 1 < loc0 n) ∨ (i.val = 1 ∧ 8 < loc0 n) ∨
        (i.val = 2 ∧ 9 < loc0 n)) := by
  rw [sc_mgs, scM_zero]; exact participating_xst _ _ i

theorem declined_mgs0 (n : ℕ) (i : Fin 4) :
    (scOf cW).declined ((mgs n).sc_state 0) i ↔
      ((i.val = 1 ∧ 6 < loc0 n) ∨ (i.val = 2 ∧ 7 < loc0 n)) := by
  rw [sc_mgs, scM_zero]; exact declined_xst _ _ i

theorem halted_mgs0 (n : ℕ) (i : Fin 4) :
    (scOf cW).halted ((mgs n).sc_state 0) i ↔ 138 + i.val < loc0 n := by
  rw [sc_mgs, scM_zero]; exact halted_xst _ _ i

theorem finalized_mgs0 (n : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (scOf cW).finalized ((mgs n).sc_state 0) i v ↔ v = Xb ∧ 122 + i.val < loc0 n := by
  rw [sc_mgs, scM_zero]; exact finalized_xst _ _ i v

theorem participating_mgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) :
    (scOf cW).participating ((mgs n).sc_state y) i ↔ i.val < loc y (xm n) := by
  rw [sc_mgs, scM_ne hy]; exact participating_scAt _ y i

theorem declined_mgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) :
    ¬ (scOf cW).declined ((mgs n).sc_state y) i := by
  rw [sc_mgs, scM_ne hy]; exact declined_qst _ _ i

theorem halted_mgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) :
    (scOf cW).halted ((mgs n).sc_state y) i ↔ 80 + i.val < loc y (xm n) := by
  rw [sc_mgs, scM_ne hy]; exact halted_scAt _ y i

theorem finalized_mgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (scOf cW).finalized ((mgs n).sc_state y) i v ↔
      v = QChorus.Witness.X ∧ 60 + i.val < loc y (xm n) := by
  rw [sc_mgs, scM_ne hy]; exact finalized_scAt _ y i v

/-- Slot 0's instance's clock: `now0`. -/
theorem now_mgs0 (n : ℕ) : ((mgs n).sc_state 0).2.now = now0 n := by
  rw [sc_mgs, scM_zero]; rfl

/-- Slot `y`'s state is tagged `y`. -/
theorem scM_fst (n y : ℕ) : (scM n y).1 = y := by
  by_cases hy : y = 0
  · subst hy; rw [scM_zero]
  · rw [scM_ne hy]; rfl

/-- Slot `y`'s state, with its tag. -/
theorem scM_eta (n y : ℕ) : scM n y = (y, (scM n y).2) := by
  by_cases hy : y = 0
  · subst hy; rw [scM_zero]
  · rw [scM_ne hy]; rfl

/-! ## The gate's steps -/

/-- Unfolds the gate's index functions to linear arithmetic. -/
local macro "gidx" : tactic =>
  `(tactic| (simp only [openAt, doneAt, open0, sh, nd_val, Post] at *; split_ifs at * <;> omega))

/-- The openings do not change but at the openings. -/
theorem opened_frame {n : ℕ} (h1 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 12 ∧ n ≠ 13)
    (h2 : ¬ (Post n ∧ 4 ≤ xm n % 102 ∧ xm n % 102 ≤ 7)) :
    (mgate (n + 1)).local_opened = (mgate n).local_opened := by
  have hxc := xm_cases n
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt
  constructor
  · intro h; by_contra hc; apply h2; gidx
  · intro h; omega

/-- The completions do not change but at the completions. -/
theorem completed_frame {n : ℕ} (h1 : ¬ (427 ≤ n ∧ n ≤ 430))
    (h2 : ¬ (Post n ∧ 93 ≤ xm n % 102 ∧ xm n % 102 ≤ 96)) :
    (mgate (n + 1)).local_completed = (mgate n).local_completed := by
  have hxc := xm_cases n
  funext j x; show decide _ = decide _; simp only [decide_eq_decide]; have := j.isLt
  constructor
  · intro h; by_contra hc; apply h2; gidx
  · intro h; omega

/-- **The gate steps by its label at every index.** -/
theorem mgate_tr (n : ℕ) :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thO (mgate n) (mclbl n)
      (mgate (n + 1)) := by
  have hxc := xm_cases n
  unfold mclbl
  split_ifs with h0 h1 h12 h4 h5 h6
  · -- Index 0: validator 0 opens slot 0.
    subst h0
    refine tr_open_slot (QChorus.Witness.correct _) (by decide) (by decide) ?_ ?_ (by decide) ?_
      (completed_frame (by omega) (by unfold Post; omega))
    · intro s' hs hne; have : s' ≤ 0 := hs; omega
    · intro s' hb; have : s' + 33 ≤ 0 := by simpa only [thO, decide_eq_true_eq] using hb
      omega
    · intro j x; simp only [mgate, decide_eq_true_eq, Fin.ext_iff]; have := j.isLt; gidx
  · -- Index 1: validator 3 opens slot 0.
    subst h1
    refine tr_open_slot (QChorus.Witness.correct _) (by decide) (by decide) ?_ ?_ (by decide) ?_
      (completed_frame (by omega) (by unfold Post; omega))
    · intro s' hs hne; have : s' ≤ 0 := hs; omega
    · intro s' hb; have : s' + 33 ≤ 0 := by simpa only [thO, decide_eq_true_eq] using hb
      omega
    · intro j x; simp only [mgate, decide_eq_true_eq, Fin.ext_iff]; have := j.isLt; gidx
  · -- Indices 12, 13: the late openings of slot 0 at validators 1 and 2.
    refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ ?_ ?_
      (completed_frame (by omega) (by unfold Post; omega))
    · simp only [mgate, decide_eq_false_iff_not]; gidx
    · show (0 : ℕ) ≤ mclk n; exact Nat.zero_le _
    · intro s' hs hne; have : s' ≤ 0 := hs; omega
    · intro s' hb; have : s' + 33 ≤ 0 := by simpa only [thO, decide_eq_true_eq] using hb
      omega
    · show mclk (n + 1) = mclk n; unfold mclk; split_ifs <;> omega
    · intro j x; simp only [mgate, decide_eq_true_eq, Fin.ext_iff]; have := j.isLt; gidx
  · -- Indices 427–430: slot 0's completions.
    refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ ?_
      (opened_frame (by omega) (by unfold Post xm; split_ifs <;> omega)) ?_
    · simp only [mgate, decide_eq_true_eq]; gidx
    · simp only [mgate, decide_eq_false_iff_not]; gidx
    · show mclk (n + 1) = mclk n; unfold mclk; split_ifs <;> omega
    · intro j x; simp only [mgate, decide_eq_true_eq, Fin.ext_iff]; have := j.isLt; gidx
  · -- The openings at the starting times, in the composed witness's part.
    obtain ⟨hp, h51, h52⟩ := h5
    have hge := xm_ge hp
    refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ ?_ ?_
      (completed_frame (by unfold Post at hp; omega) (by omega))
    · simp only [mgate, decide_eq_false_iff_not]; gidx
    · show xm n / 102 ≤ mclk n; rw [mclk_of_post hp]
    · intro s' hs hne; simp only [mgate, decide_eq_true_eq]
      have : s' ≤ xm n / 102 := hs; have : s' ≠ xm n / 102 := hne
      gidx
    · intro s' hb; simp only [mgate, decide_eq_true_eq]
      have : s' + 33 ≤ xm n / 102 := by simpa [thO] using hb
      gidx
    · show mclk (n + 1) = mclk n; rw [mclk_succ_of_post hp, mclk_of_post hp]; omega
    · intro j x; simp only [mgate, decide_eq_true_eq, Fin.ext_iff]; have := j.isLt; gidx
  · -- The completions, in the composed witness's part.
    obtain ⟨hp, h61, h62⟩ := h6
    have hge := xm_ge hp
    refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ ?_
      (opened_frame (by unfold Post at hp; omega) (by omega)) ?_
    · simp only [mgate, decide_eq_true_eq]; gidx
    · simp only [mgate, decide_eq_false_iff_not]; gidx
    · show mclk (n + 1) = mclk n; rw [mclk_succ_of_post hp, mclk_of_post hp]; omega
    · intro j x; simp only [mgate, decide_eq_true_eq, Fin.ext_iff]; have := j.isLt; gidx
  · -- Everywhere else: a tick to the next index's clock.
    exact tr_tick (mclk_mono n) rfl (opened_frame (by omega) h5) (completed_frame h4 h6)

/-- The gate's label is never the `complete(s)` input but at the
completions. -/
theorem mclbl_not_complete {n : ℕ} (h3 : ¬ (427 ≤ n ∧ n ≤ 430))
    (h4 : ¬ (Post n ∧ 93 ≤ xm n % 102 ∧ xm n % 102 ≤ 96)) : ¬ Gate.Label.isComplete (mclbl n) := by
  unfold mclbl
  split_ifs <;> exact id

/-! ## The instances' steps -/

/-- At slot 0's trajectory steps, the clock meets the step's guard. -/
theorem xok_traj {n : ℕ} (h : Traj0 n) : XOk (loc0 n) (now0 n) := by
  unfold Traj0 at h; unfold XOk loc0 now0; split_ifs <;> omega

/-- **Slot `y`'s instance steps by its label at each of its steps.** -/
theorem slot_trM {y n : ℕ} (h : StepM y n) :
    (qsys y).tr (qth y) (scM n y).2 (qlblM y n) (scM (n + 1) y).2 := by
  by_cases hy : y = 0
  · subst hy
    have h0 : Step0 n := (stepM_zero n).1 h
    rw [scM_zero, scM_zero]
    simp only [qlblM, qlbl0, ↓reduceIte]
    by_cases ht : Tick0 n
    · rw [if_pos ht, loc0_frame (not_traj_of_tick ht)]
      exact step_xtick _ (now0_mono n)
    · rw [if_neg ht]
      have hs : Traj0 n := h0.resolve_left ht
      obtain ⟨hl1, hl2⟩ := loc0_step hs
      rw [hl1, now0_frame ht]
      exact step_xslot _ hl2 (xok_traj hs)
  · obtain ⟨hp, hs⟩ := (stepM_ne hy).1 h
    rw [scM_ne hy, scM_ne hy, xm_succ_of_post hp]
    simp only [qlblM, if_neg hy]
    exact slot_tr hs

/-- The instance's step is no input at a tick, and at the internal steps. -/
theorem qlblM_not_input {y n : ℕ} (h : StepM y n)
    (hin : (y = 0 → Tick0 n ∨ (4 ≤ n ∧ n ≤ 7) ∨ (16 ≤ n ∧ n ≤ 27) ∨ (307 ≤ n ∧ n ≤ 426)) ∧
      (y ≠ 0 → TickOf y (xm n) ∨ (xm n / 102 = y ∧ 13 ≤ xm n % 102 ∧ xm n % 102 ≤ 92))) :
    ¬ QChorus.Label.isInput (qlblM y n) := by
  by_cases hy : y = 0
  · subst hy
    simp only [qlblM, qlbl0, ↓reduceIte]
    rcases hin.1 rfl with ht | ht
    · rw [if_pos ht]; exact id
    · have hnt : ¬ Tick0 n := fun h' => not_traj_of_tick h' (by unfold Traj0; omega)
      rw [if_neg hnt]
      exact xlbl_not_input (by unfold loc0; split_ifs <;> omega)
  · simp only [qlblM, if_neg hy]
    exact qlbl_not_input (hin.2 hy)

/-- The step of slot `y`'s instance by a label that is no input, as the
contract's `step`. -/
theorem sc_step_ofM {y n : ℕ} (hs : StepM y n) (hin : ¬ QChorus.Label.isInput (qlblM y n)) :
    (scOf cW).step (scM n y) (scM (n + 1) y) := by
  have h := slot_trM hs
  rw [scM_eta n y, scM_eta (n + 1) y]
  exact ⟨rfl, qlblM y n, hin, h⟩

/-! ## The composed steps -/

/-- The logs change only at the appends. -/
theorem mappended_frame {n : ℕ} (h1 : ¬ (431 ≤ n ∧ n ≤ 442))
    (h2 : ¬ (510 ≤ n ∧ 97 ≤ xm n % 102 ∧ xm n % 102 ≤ 100)) :
    (mgs (n + 1)).local_appended = (mgs n).local_appended := by
  funext i s v
  show decide _ = decide _
  simp only [decide_eq_decide, appAt, sh, xm] at *
  have := i.isLt
  split_ifs at * <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Where no instance steps, no instance's state changes. -/
theorem msc_frame {n : ℕ} (h : ∀ y, ¬ StepM y n) : (mgs (n + 1)).sc_state = (mgs n).sc_state :=
  funext fun y => scM_frame (h y)

open Classical in
/-- Where slot `y`'s instance steps, every other instance's state stays. -/
theorem msc_update {y n : ℕ} (hs : StepM y n) (z : ℕ) :
    (mgs (n + 1)).sc_state z =
      @ite _ (z = y) (Classical.propDecidable _) (scM (n + 1) y) ((mgs n).sc_state z) := by
  by_cases hz : z = y
  · subst hz; rw [if_pos rfl]; rfl
  · rw [if_neg hz]
    exact scM_frame (fun h => hz (stepM_unique h hs))

/-- An instance's tick or internal trajectory step, as a glue transition. -/
theorem steps_scM {y n : ℕ} (hs : StepM y n) (hin : ¬ QChorus.Label.isInput (qlblM y n))
    (hg : mgate (n + 1) = mgate n) (ha1 : ¬ (431 ≤ n ∧ n ≤ 442))
    (ha2 : ¬ (510 ≤ n ∧ 97 ≤ xm n % 102 ∧ xm n % 102 ≤ 100)) :
    (rts cW).tr thG (mgs n) (.sc_step y (scM (n + 1) y)) (mgs (n + 1)) :=
  tr_sc_step (orch := orchOf cW) (sc := scOf cW) (sc_step_ofM hs hin)
    hg (msc_update hs) (mappended_frame ha1 ha2)

/-- Outside the composed witness's part, no slot but slot 0 steps. -/
theorem no_step_nonpost {n : ℕ} (hp : ¬ Post n) (h0 : ¬ Step0 n) : ∀ y, ¬ StepM y n := by
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0; exact h0 ((stepM_zero n).1 hy)
  · exact hp ((stepM_ne hy0).1 hy).1

/-- Slot 0's label at its trajectory step. -/
theorem qlblM0_traj {n : ℕ} (h : Traj0 n) : qlblM 0 n = xlbl (loc0 n) := by
  simp only [qlblM, ↓reduceIte, qlbl0]; rw [if_neg (fun ht => not_traj_of_tick ht h)]

/-- Index 2: validator 0 proposes in slot 0. -/
theorem stepA_propose : (rts cW).tr thG (mgs 2) (.on_propose 0 0 (some ()) (scM 3 0)) (mgs 3) := by
  have htr : Traj0 2 := by unfold Traj0; omega
  have hs : StepM 0 2 := (stepM_zero 2).2 (Or.inr htr)
  refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
    ((opened_mgate _ _ 0).2 (by decide)) rfl ?_ ⟨rfl, (), ?_⟩
    (mgate_frame (by omega) (by omega) (fun h => by unfold Post at h; omega)
      (fun h => by unfold Post at h; omega) (by unfold mclk; simp))
    (msc_update hs) (mappended_frame (by omega) (by omega))
  · rw [participating_mgs0]; decide
  · have := slot_trM hs
    rw [qlblM0_traj htr, show loc0 2 = 0 from rfl, xlbl_propose, scM_zero] at this
    rw [sc_mgs, scM_zero]
    exact this

/-- Indices 3, 14, 15: validators 3, 1, 2 participate in slot 0 (1 and 2
after declining). -/
theorem stepA_open (n : ℕ) (i : Fin 4) (h : (n = 3 ∧ i = 3) ∨ (n = 14 ∧ i = 1) ∨ (n = 15 ∧ i = 2)) :
    (rts cW).tr thG (mgs n) (.on_open i 0 (scM (n + 1) 0)) (mgs (n + 1)) := by
  have htr : Traj0 n := by unfold Traj0; omega
  have hs : StepM 0 n := (stepM_zero n).2 (Or.inr htr)
  have hl : xlbl (loc0 n) = .participate i := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
    ((opened_mgate _ _ _).2 ?_) ?_ ?_ ⟨rfl, ?_⟩
    (mgate_frame (by omega) (by omega) (fun h => by unfold Post at h; omega)
      (fun h => by unfold Post at h; omega) (by unfold mclk; split_ifs <;> omega))
    (msc_update hs) (mappended_frame (by omega) (by have := xm_cases n; omega))
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [participating_mgs0]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have := slot_trM hs
    rw [qlblM0_traj htr, hl, scM_zero] at this
    rw [sc_mgs, scM_zero]
    exact this

/-- Indices 10, 11: validators 1 and 2 decline slot 0, which they have not
opened, its deadline passed. -/
theorem stepA_decline (n : ℕ) (i : Fin 4) (h : (n = 10 ∧ i = 1) ∨ (n = 11 ∧ i = 2)) :
    (rts cW).tr thG (mgs n) (.on_deadline i 0 (scM (n + 1) 0)) (mgs (n + 1)) := by
  have htr : Traj0 n := by unfold Traj0; omega
  have hs : StepM 0 n := (stepM_zero n).2 (Or.inr htr)
  have hl : xlbl (loc0 n) = .decline i E0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine Composed.Witness.Stall.tr_on_deadline (orch := orchOf cW) (sc := scOf cW)
    (QChorus.Witness.correct _) ?_ ?_ ?_ ⟨rfl, E0, ?_⟩
    (mgate_frame (by omega) (by omega) (fun h => by unfold Post at h; omega)
      (fun h => by unfold Post at h; omega) (by unfold mclk; split_ifs <;> omega))
    (msc_update hs) (mappended_frame (by omega) (by have := xm_cases n; omega))
  · rw [opened_mgate]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · show 0 + 1 ≤ ((mgs n).sc_state 0).2.now
    rw [now_mgs0]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [declined_mgs0]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have := slot_trM hs
    rw [qlblM0_traj htr, hl, scM_zero] at this
    rw [sc_mgs, scM_zero]
    exact this

/-- **The steps of block A, indices 0–101.** -/
theorem steps_A {n : ℕ} (hn : n < 102) : (rts cW).tr thG (mgs n) (lblA n) (mgs (n + 1)) := by
  have hnp : ¬ Post n := by unfold Post; omega
  have hap := mappended_frame (n := n) (by omega) (by omega)
  unfold lblA
  split_ifs with h2 h3 h14 h10 hsc
  · subst h2; exact stepA_propose
  · subst h3; exact stepA_open 3 3 (Or.inl ⟨rfl, rfl⟩)
  · rcases h14 with rfl | rfl
    · exact stepA_open 14 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact stepA_open 15 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rcases h10 with rfl | rfl
    · exact stepA_decline 10 1 (Or.inl ⟨rfl, rfl⟩)
    · exact stepA_decline 11 2 (Or.inr ⟨rfl, rfl⟩)
  · -- Indices 4–7, 9, 16–27: slot 0's internal steps and its tick.
    have hs : StepM 0 n := (stepM_zero n).2 (by
      rcases hsc with h | h | h
      · exact Or.inr (by unfold Traj0; omega)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (by unfold Traj0; omega))
    refine steps_scM hs (qlblM_not_input hs ⟨fun _ => ?_, fun h => absurd rfl h⟩)
      (mgate_frame (by omega) (by omega) (fun h => hnp h.1) (fun h => hnp h.1)
        (by unfold mclk; split_ifs <;> omega)) (by omega) (by omega)
    rcases hsc with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · -- Everywhere else: the gate's step.
    have h0 : ¬ Step0 n := by
      rintro ((h | h | ⟨hp, -⟩) | h)
      · omega
      · omega
      · exact hnp hp
      · unfold Traj0 at h; omega
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨mclbl n, mclbl_not_complete (by omega) (fun h => hnp h.1), mgate_tr n⟩ rfl
      (msc_frame (no_step_nonpost hnp h0)) hap


/-- **The steps of block C, indices 306–509.** -/
theorem steps_C {n : ℕ} (h1 : 306 ≤ n) (h2 : n < 510) :
    (rts cW).tr thG (mgs n) (lblC n) (mgs (n + 1)) := by
  have hnp : ¬ Post n := by unfold Post; omega
  have hxm : xm n = 306 := by have := xm_cases n; omega
  have hc : mclk (n + 1) = mclk n := by unfold mclk; split_ifs <;> omega
  have hg : ¬ (427 ≤ n ∧ n ≤ 430) → mgate (n + 1) = mgate n :=
    fun h => mgate_frame (by omega) h (fun h => hnp h.1) (fun h => hnp h.1) hc
  have hap2 : ¬ (510 ≤ n ∧ 97 ≤ xm n % 102 ∧ xm n % 102 ≤ 100) := by omega
  have hl : 427 ≤ n → loc0 n = 142 := fun h => by unfold loc0; split_ifs <;> omega
  have h0 : 427 ≤ n → ¬ Step0 n := fun h => by
    rintro ((h' | h' | ⟨hp, -⟩) | h')
    · omega
    · omega
    · exact hnp hp
    · unfold Traj0 at h'; omega
  unfold lblC
  split_ifs with h3 h4 h5
  · -- 306–426: slot 0's tick to 3 and its trajectory's steps 22–141.
    have hs : StepM 0 n := (stepM_zero n).2 (by
      rcases (show n = 306 ∨ 307 ≤ n by omega) with rfl | h
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (by unfold Traj0; omega))
    refine steps_scM hs (qlblM_not_input hs ⟨fun _ => ?_, fun h => absurd rfl h⟩)
      (hg (by omega)) (by omega) hap2
    rcases (show n = 306 ∨ 307 ≤ n by omega) with rfl | h
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h3⟩))
  · -- 427–430: each validator completes slot 0 at the gate.
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_mgate _ _ _).2 ?_) ?_ ?_ ?_ rfl
      (msc_frame (no_step_nonpost hnp (h0 (by omega)))) (mappended_frame (by omega) hap2)
    · simp only [openAt, ↓reduceIte, open0]; split_ifs <;> omega
    · rw [halted_mgs0, hl (by omega), nd_val]; omega
    · rw [completed_mgate]; simp only [doneAt, ↓reduceIte, nd_val]; omega
    · have := mgate_tr n
      rwa [show mclbl n = .complete_slot (nd (n - 427)) 0 by
        unfold mclbl; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨by omega, h4⟩]] at this
  · -- 431–442: each validator appends slot 0's `Xb`, then slots 1, 2's `X`.
    have hsl : (n - 431) / 4 < 3 := by omega
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (hg (by omega)) (msc_frame (no_step_nonpost hnp (h0 (by omega)))) ?_
    · by_cases hs0 : (n - 431) / 4 = 0
      · rw [hs0, finalized_mgs0, hl (by omega), nd_val]
        exact ⟨by simp [blk], by omega⟩
      · rw [finalized_mgs hs0, hxm, nd_val]
        refine ⟨by simp [blk, hs0], ?_⟩
        unfold loc; omega
    · intro v'; show decide _ = false
      rw [decide_eq_false_iff_not]; rintro ⟨-, h⟩
      simp only [appAt, if_pos hsl, nd_val] at h; omega
    · intro y hy hne
      have h1 : y ≤ (n - 431) / 4 := hy
      refine ⟨blk y, (appended_mgs n y _ _).2 ⟨rfl, ?_⟩⟩
      simp only [appAt, if_pos (show y < 3 by omega), nd_val]; omega
    · intro j y w
      rw [appended_mgs, appended_mgs]
      have hj := j.isLt
      by_cases hyy : y = (n - 431) / 4 ∧ j.val = (n - 431) % 4
      · obtain ⟨rfl, hjv⟩ := hyy
        have he : appAt ((n - 431) / 4) j = n := by simp only [appAt, if_pos hsl]; omega
        rw [he]
        constructor
        · rintro ⟨hw, -⟩; exact Or.inl ⟨Fin.ext (by rw [nd_val]; omega), rfl, hw⟩
        · rintro (⟨-, -, hw⟩ | ⟨hw, h⟩)
          · exact ⟨hw, by omega⟩
          · exact ⟨hw, by omega⟩
      · have hne : appAt y j ≠ n := by
          simp only [appAt, sh]; split_ifs <;> omega
        constructor
        · rintro ⟨hw, h⟩; exact Or.inr ⟨hw, by omega⟩
        · rintro (⟨hj', hy', -⟩ | ⟨hw, h⟩)
          · exact absurd ⟨hy', by rw [hj', nd_val]⟩ hyy
          · exact ⟨hw, by omega⟩
  · -- 443–509: the gate's ticks in place.
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨mclbl n, mclbl_not_complete (by omega) (fun h => hnp h.1), mgate_tr n⟩ rfl
      (msc_frame (no_step_nonpost hnp (h0 (by omega)))) (mappended_frame (by omega) hap2)

/-- **The steps of the composed witness's part**: its steps at index
`xm n`, with slot 0 on its mixed trajectory and the appends of slots 1, 2
left out before block C. -/
theorem steps_P {n : ℕ} (hp : Post n) : (rts cW).tr thG (mgs n) (lblP n) (mgs (n + 1)) := by
  have hxc := xm_cases n
  have hm := xm_ge hp
  have hpn := hp
  unfold Post at hpn
  have hst : ∀ y, StepM y n ↔ StepOf y (xm n) := fun y => by
    by_cases hy : y = 0
    · subst hy; rw [stepM_zero]; exact step0_post hp
    · rw [stepM_ne hy]; exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  have hin : ∀ y, (TickOf y (xm n) ∨ (xm n / 102 = y ∧ 13 ≤ xm n % 102 ∧ xm n % 102 ≤ 92)) →
      ¬ QChorus.Label.isInput (qlblM y n) := fun y h => by
    have hs : StepM y n := (hst y).2 (h.imp id fun h => ⟨h.1, by omega, h.2.2⟩)
    refine qlblM_not_input hs ⟨fun hy => ?_, fun _ => h⟩
    subst hy
    rcases h with h | h
    · exact Or.inl (Or.inr (Or.inr ⟨hp, h⟩))
    · omega
  have hcl : xm n % 102 ≠ 101 → mclk (n + 1) = mclk n := fun h => by
    rw [mclk_succ_of_post hp, mclk_of_post hp]; omega
  have hg : ¬ (4 ≤ xm n % 102 ∧ xm n % 102 ≤ 7) → ¬ (93 ≤ xm n % 102 ∧ xm n % 102 ≤ 96) →
      xm n % 102 ≠ 101 → mgate (n + 1) = mgate n := fun h1 h2 h3 =>
    mgate_frame (by omega) (by omega) (fun h => h1 h.2) (fun h => h2 h.2) (hcl h3)
  have ha1 : ¬ (431 ≤ n ∧ n ≤ 442) := by omega
  have hnsj : ∀ y, ¬ (TickOf y (xm n) ∨ (xm n / 102 = y ∧ 9 ≤ xm n % 102 ∧ xm n % 102 ≤ 92)) →
      ¬ StepM y n := fun y h hs => h ((hst y).1 hs)
  unfold lblP
  dsimp only
  split_ifs with h0 h1 h2 h3 h8 h9 h10 h13 h93 h97
  · have h : TickOf (xm n / 102 - 3) (xm n) := Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, by omega⟩)))
    exact steps_scM ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      ha1 (by omega)
  · have h : TickOf (xm n / 102 - 2) (xm n) := Or.inr (Or.inr (Or.inl ⟨h1.1, by omega⟩))
    exact steps_scM ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      ha1 (by omega)
  · have h : TickOf (xm n / 102 - 1) (xm n) := Or.inr (Or.inl ⟨h2, by omega⟩)
    exact steps_scM ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      ha1 (by omega)
  · have h : TickOf (dv (xm n / 102)) (xm n) := Or.inr (Or.inr (Or.inr (Or.inr ⟨h3.1, rfl, h3.2⟩)))
    exact steps_scM ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      ha1 (by omega)
  · have h : TickOf (xm n / 102) (xm n) := Or.inl ⟨h8, rfl⟩
    exact steps_scM ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      ha1 (by omega)
  · -- Position 9: validator 0 proposes.
    have hy : xm n / 102 ≠ 0 := by omega
    have hs' : StepOf (xm n / 102) (xm n) := Or.inr ⟨rfl, by omega, by omega⟩
    have hs : StepM (xm n / 102) n := (hst _).2 hs'
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
      ((opened_mgate n _ 0).2 (by simp only [openAt, if_neg hy]; rw [sh_lt_iff]; simp; omega)) rfl ?_
      ⟨(scM_fst _ _).trans (scM_fst _ _).symm, (), ?_⟩ (hg (by omega) (by omega) (by omega))
      (msc_update hs) (mappended_frame ha1 (by omega))
    · rw [participating_mgs hy]; unfold loc; simp; omega
    · have := slot_trM hs
      simp only [qlblM, if_neg hy] at this
      rw [qlbl_propose h9] at this
      rw [sc_mgs, scM_eta n (xm n / 102)]
      exact this
  · -- Positions 10–12: validators 1–3 participate.
    have hy : xm n / 102 ≠ 0 := by omega
    have hs' : StepOf (xm n / 102) (xm n) := Or.inr ⟨rfl, by omega, by omega⟩
    have hs : StepM (xm n / 102) n := (hst _).2 hs'
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_mgate n _ _).2 (by simp only [openAt, if_neg hy, nd_val]; rw [sh_lt_iff]; omega)) ?_ ?_
      ⟨(scM_fst _ _).trans (scM_fst _ _).symm, ?_⟩
      (hg (by omega) (by omega) (by omega)) (msc_update hs)
      (mappended_frame ha1 (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; simp; omega
    · rw [participating_mgs hy]; unfold loc; simp only [nd_val]; omega
    · have := slot_trM hs
      simp only [qlblM, if_neg hy] at this
      rw [qlbl_participate h10.1 h10.2] at this
      rw [sc_mgs, scM_eta n (xm n / 102)]
      exact this
  · have h : xm n / 102 = xm n / 102 ∧ 13 ≤ xm n % 102 ∧ xm n % 102 ≤ 92 := ⟨rfl, h13.1, h13.2⟩
    exact steps_scM ((hst _).2 (Or.inr ⟨rfl, by omega, by omega⟩)) (hin _ (Or.inr h))
      (hg (by omega) (by omega) (by omega)) ha1 (by omega)
  · -- Positions 93–96: validators complete the slot at the gate.
    have hy : xm n / 102 ≠ 0 := by omega
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_mgate n _ _).2 (by simp only [openAt, if_neg hy, nd_val]; rw [sh_lt_iff]; omega)) ?_ ?_
      ?_ rfl (msc_frame fun y => hnsj y (by unfold TickOf; omega))
      (mappended_frame ha1 (by omega))
    · rw [halted_mgs hy]; unfold loc; simp only [nd_val]; omega
    · rw [completed_mgate]; simp only [doneAt, if_neg hy, nd_val]; rw [sh_lt_iff]; omega
    · have := mgate_tr n
      rwa [show mclbl n = .complete_slot (nd (xm n % 102 - 93)) (xm n / 102) by
        unfold mclbl; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos ⟨hp, h93⟩]] at this
  · -- Positions 97–100, after block C: validators append the slot's `X`.
    have hy : xm n / 102 ≠ 0 := by omega
    have hy3 : ¬ xm n / 102 < 3 := by omega
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (hg (by omega) (by omega) (by omega))
      (msc_frame fun y => hnsj y (by unfold TickOf; omega)) ?_
    · rw [finalized_mgs hy]; unfold loc; simp only [nd_val]; exact ⟨by trivial, by omega⟩
    · intro v'; show decide _ = false
      rw [decide_eq_false_iff_not]; rintro ⟨-, h⟩
      simp only [appAt, if_neg hy3, nd_val, sh_lt_iff] at h; omega
    · intro y hy' hne
      have h1 : y ≤ xm n / 102 := hy'
      have h2 : y ≠ xm n / 102 := hne
      refine ⟨blk y, (appended_mgs n y _ _).2 ⟨rfl, ?_⟩⟩
      simp only [appAt, nd_val]
      split_ifs
      · omega
      · rw [sh_lt_iff]; omega
    · intro j y w
      rw [appended_mgs, appended_mgs]
      have hj := j.isLt
      by_cases hyy : y = xm n / 102 ∧ j.val = (xm n % 102 - 97) % 4
      · obtain ⟨rfl, hjv⟩ := hyy
        have he : appAt (xm n / 102) j = n := by
          simp only [appAt, if_neg hy3, sh]; split_ifs <;> omega
        rw [he, show blk (xm n / 102) = QChorus.Witness.X from if_neg hy]
        constructor
        · rintro ⟨hw, -⟩; exact Or.inl ⟨Fin.ext (by rw [nd_val]; omega), rfl, hw⟩
        · rintro (⟨-, -, hw⟩ | ⟨hw, h⟩)
          · exact ⟨hw, by omega⟩
          · exact ⟨hw, by omega⟩
      · have hne : appAt y j ≠ n := by
          simp only [appAt, sh]; split_ifs <;> omega
        constructor
        · rintro ⟨hw, h⟩; exact Or.inr ⟨hw, by omega⟩
        · rintro (⟨hj', hy', -⟩ | ⟨hw, h⟩)
          · exact absurd ⟨hy', by rw [hj', nd_val]⟩ hyy
          · exact ⟨hw, by omega⟩
  · -- Everywhere else: the gate's step (an opening, the end-of-plateau
    -- tick, a tick in place, or a left-out append).
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨mclbl n, mclbl_not_complete (by omega) (fun h => h93 h.2), mgate_tr n⟩ rfl
      (msc_frame fun y => hnsj y (by unfold TickOf; omega)) (mappended_frame ha1 (by omega))

/-- **Every composed step is a transition of the composed system.** -/
theorem msteps (n : ℕ) : (rts cW).tr thG (mgs n) (mglbl n) (mgs (n + 1)) := by
  unfold mglbl
  split_ifs with h1 h2
  · exact steps_A h1
  · exact steps_P (by unfold Post; omega)
  · exact steps_C (by omega) (by omega)

/-! ## The run -/

/-- Index 0 is the composed witness's index 0. -/
theorem mgs_zero : mgs 0 = gs 0 := by
  have h1 : mgate 0 = gate 0 := by
    simp only [mgate, gate, Gate.State.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩ <;> funext i s <;> simp
  have h2 : ∀ y, scM 0 y = scAt 0 y := by
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [scM_zero, show loc0 0 = 0 from rfl, show now0 0 = 0 from rfl, xst_zero]
      rfl
    · rw [scM_ne hy]; rfl
  unfold mgs gs
  congr 1
  · funext y; exact h2 y
  · funext i s v; simp

/-- Index 0 is an initial state of the composed system. -/
theorem mstarts : (rts cW).init thG (mgs 0) := by
  rw [mgs_zero]; exact starts

/-- **The mixed witness's run**: the states `mgs`, the labels `mglbl`, the
clock `mclk`, GST `4`. -/
noncomputable def mrun : TSysRun cW thG where
  at' := mgs
  lbl := mglbl
  holds := holds
  starts := mstarts
  steps := msteps
  clk := mclk
  clk_mono := mclk_mono
  clk_unbounded t := ⟨(t + 3) * 102, by unfold mclk; split_ifs <;> omega⟩
  gst := 4

@[simp] theorem mrun_at' (n : ℕ) : mrun.at' n = mgs n := rfl
@[simp] theorem mrun_lbl (n : ℕ) : mrun.lbl n = mglbl n := rfl
@[simp] theorem mrun_clk (n : ℕ) : mrun.clk n = mclk n := rfl
@[simp] theorem mrun_gst : mrun.gst = 4 := rfl

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.mrun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.mrun
