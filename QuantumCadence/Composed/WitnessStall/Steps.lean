import QuantumCadence.Composed.WitnessStall.Run
import QuantumCadence.Composed.Witness.Steps

/-! # Composed.Witness.Stall.Steps — every step of the stall witness is a transition

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage W1.
The states and labels of [Run.lean](Run.lean) form a run of the composed
system:

* `sgate_tr` — the gate's state steps by the gate's label at every index;
* `slot_trS` — slot `y`'s instance steps by its label at each of its steps;
* `ssteps` — every composed step is a transition of the glue, its parts'
  steps included; with the initial state and the configuration's
  assumptions, `srun` is a timed run of the composed system, GST `2`.

The glue's `on_deadline` is the one handler the composed witness never
takes; `tr_on_deadline` states it by its effect, as
[Witness/Actions.lean](../Witness/Actions.lean) does the others. -/

namespace Composed.Witness.Stall

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

/-! ## The glue's `on_deadline`, by its effect -/

section Glue

open Classical

variable {node nodeset slot proposal mb time ostate scstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [orch : OrchestratorSafety node slot ostate time (fun n => nset.is_byz n)]
  [sc : SlotConsensusSafety slot node proposal mb scstate (fun n => nset.is_byz n)]
  {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
  {st st' : Glue.State (Glue.FieldAbstractType node nodeset slot proposal mb time ostate scstate)}

set_option hygiene false in
/-- The transition system of the glue. -/
local notation "GSys" => Glue.relationalTransitionSystem node nodeset slot proposal mb time ostate scstate

/-- Unfold a glue action's transition to its guards and update. -/
local macro "glue_mk" : tactic =>
  `(tactic| (simp only [Glue.relationalTransitionSystem, Glue.Next, Glue.NextAct, trSimp]
             simp +unfoldPartialApp [
               Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
               Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
               Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
               instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
               instIsSubReaderOfRefl.readFrom_id]))

set_option maxHeartbeats 2000000 in
/-- The deadline handler's `decline()`, as a glue transition. -/
theorem tr_on_deadline {i : node} {x : slot} {a : scstate} (hi : ¬ nset.is_byz i = true)
    (ho : ¬ orch.opened st.os i x) (hd : sc.deadline_passed (st.sc_state x))
    (hnd : ¬ sc.declined (st.sc_state x) i)
    (h : sc.decline (st.sc_state x) i a) (hos : st'.os = st.os)
    (hsc : ∀ y, st'.sc_state y = if y = x then a else st.sc_state y)
    (hap : st'.local_appended = st.local_appended) :
    (GSys).tr th st (.on_deadline i x a) st' := by
  obtain ⟨_, _, _⟩ := st'
  simp only at hos hsc hap
  subst hos hap
  glue_mk
  simp only [Bool.not_eq_true] at hi
  refine ⟨hi, ho, hd, hnd, h, ?_⟩
  intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]

end Glue

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000

-- One simp-lemma list reads the opening, completion and append indices
-- for slot 0 and for the other slots alike, so a given use leaves some of
-- its entries unused.
set_option linter.unusedSimpArgs false

/-! ## Reading the states -/

theorem sc_sgs (n y : ℕ) : (sgs n).sc_state y = scS n y := rfl

theorem scS_zero (n : ℕ) : scS n 0 = (0, dst (loc0 n) (now0 n)) := if_pos rfl

theorem scS_ne {y : ℕ} (hy : y ≠ 0) (n : ℕ) : scS n y = scAt n y := if_neg hy

theorem opened_sgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).opened (sgs n).os i s ↔ openAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem completed_sgate (n s : ℕ) (i : Fin 4) :
    (orchOf cW).completed (sgs n).os i s ↔ doneAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem appended_sgs (n s : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (sgs n).local_appended i s v = true ↔ v = blk s ∧ appAt s i < n := by
  show decide _ = true ↔ _
  simp

theorem participating_sgs0 (n : ℕ) (i : Fin 4) :
    (scOf cW).participating ((sgs n).sc_state 0) i ↔ 72 + i.val < loc0 n := by
  rw [sc_sgs, scS_zero]; exact participating_dst _ _ i

theorem declined_sgs0 (n : ℕ) (i : Fin 4) :
    (scOf cW).declined ((sgs n).sc_state 0) i ↔ i.val < loc0 n := by
  rw [sc_sgs, scS_zero]; exact declined_dst _ _ i

theorem halted_sgs0 (n : ℕ) (i : Fin 4) :
    (scOf cW).halted ((sgs n).sc_state 0) i ↔ 68 + i.val < loc0 n := by
  rw [sc_sgs, scS_zero]; exact halted_dst _ _ i

theorem finalized_sgs0 (n : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (scOf cW).finalized ((sgs n).sc_state 0) i v ↔ v = WitnessDecline.X0 ∧ 48 + i.val < loc0 n := by
  rw [sc_sgs, scS_zero]; exact finalized_dst _ _ i v

theorem participating_sgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) :
    (scOf cW).participating ((sgs n).sc_state y) i ↔ i.val < loc y n := by
  rw [sc_sgs, scS_ne hy]; exact participating_scAt n y i

theorem declined_sgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) :
    ¬ (scOf cW).declined ((sgs n).sc_state y) i := by
  rw [sc_sgs, scS_ne hy]; exact declined_qst _ _ i

theorem halted_sgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) :
    (scOf cW).halted ((sgs n).sc_state y) i ↔ 80 + i.val < loc y n := by
  rw [sc_sgs, scS_ne hy]; exact halted_scAt n y i

theorem finalized_sgs {y : ℕ} (hy : y ≠ 0) (n : ℕ) (i : Fin 4) (v : Block Unit Unit) :
    (scOf cW).finalized ((sgs n).sc_state y) i v ↔ v = QChorus.Witness.X ∧ 60 + i.val < loc y n := by
  rw [sc_sgs, scS_ne hy]; exact finalized_scAt n y i v

/-- Slot 0's instance's clock: `now0`. -/
theorem now_sgs0 (n : ℕ) : ((sgs n).sc_state 0).2.now = now0 n := by
  rw [sc_sgs, scS_zero]; rfl


/-- Slot `y`'s state is tagged `y`. -/
theorem scS_fst (n y : ℕ) : (scS n y).1 = y := by
  by_cases hy : y = 0
  · subst hy; rw [scS_zero]
  · rw [scS_ne hy]; rfl

/-- Slot `y`'s state, with its tag. -/
theorem scS_eta (n y : ℕ) : scS n y = (y, (scS n y).2) := by
  by_cases hy : y = 0
  · subst hy; rw [scS_zero]
  · rw [scS_ne hy]; rfl


/-! ## The gate's steps -/

/-- The openings do not change but at the openings. -/
theorem opened_frame {n : ℕ} (h1 : ¬ (74 ≤ n ∧ n ≤ 77)) (h2 : ¬ (102 ≤ n ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7)) :
    (sgate (n + 1)).local_opened = (sgate n).local_opened := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide, openAt]; have := j.isLt
  split_ifs <;> omega

/-- The completions do not change but at the completions. -/
theorem completed_frame {n : ℕ} (h1 : ¬ (82 ≤ n ∧ n ≤ 85))
    (h2 : ¬ (102 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96)) :
    (sgate (n + 1)).local_completed = (sgate n).local_completed := by
  funext j x; show decide _ = decide _; simp only [decide_eq_decide, doneAt]; have := j.isLt
  split_ifs <;> omega

/-- **The gate steps by its label at every index.** -/
theorem sgate_tr (n : ℕ) :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thO (sgate n) (sclbl n)
      (sgate (n + 1)) := by
  unfold sclbl
  split_ifs with h1 h2 h3 h4
  · -- Indices 74–77: the late openings of slot 0.
    refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ ?_ ?_
      (completed_frame (by omega) (by omega))
    · show decide _ = false; simp only [openAt, ↓reduceIte, ite_true, nd_val, decide_eq_false_iff_not]; omega
    · show (0 : ℕ) ≤ sclk n; exact Nat.zero_le _
    · intro s' hs hne; have : s' ≤ 0 := hs; have : s' ≠ 0 := hne; omega
    · intro s' hb; have : s' + 33 ≤ 0 := by simpa only [thO, decide_eq_true_eq] using hb
      omega
    · show sclk (n + 1) = sclk n; rw [sclk_pos (by omega) (by omega), sclk_pos (by omega) (by omega)]
    · intro j x; show decide _ = true ↔ _ ∨ decide _ = true
      simp only [decide_eq_true_eq, Fin.ext_iff, nd_val, openAt]
      have := j.isLt; split_ifs <;> omega
  · -- The openings at the starting times, from plateau 1 on.
    refine tr_open_slot (QChorus.Witness.correct _) ?_ ?_ ?_ ?_ ?_ ?_
      (completed_frame (by omega) (by omega))
    · show decide _ = false; simp only [openAt, ↓reduceIte, ite_true, nd_val, decide_eq_false_iff_not]
      split_ifs <;> omega
    · show n / 102 ≤ sclk n; rw [sclk_of_ge h2.1]
    · intro s' hs hne; show decide _ = true; simp only [openAt, ↓reduceIte, ite_true, nd_val, decide_eq_true_eq]
      have : s' ≤ n / 102 := hs; have : s' ≠ n / 102 := hne
      split_ifs <;> omega
    · intro s' hb; show decide _ = true; simp only [doneAt, ↓reduceIte, ite_true, nd_val, decide_eq_true_eq]
      have : s' + 33 ≤ n / 102 := by simpa [thO] using hb
      split_ifs <;> omega
    · show sclk (n + 1) = sclk n; rw [sclk_of_ge (by omega), sclk_of_ge h2.1]; omega
    · intro j x; show decide _ = true ↔ _ ∨ decide _ = true
      simp only [decide_eq_true_eq, Fin.ext_iff, nd_val, openAt]
      have := j.isLt; split_ifs <;> omega
  · -- Indices 82–85: slot 0's completions.
    refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ ?_ (opened_frame (by omega) (by omega)) ?_
    · show decide _ = true; simp only [openAt, ↓reduceIte, ite_true, nd_val, decide_eq_true_eq]; omega
    · show decide _ = false; simp only [doneAt, ↓reduceIte, ite_true, nd_val, decide_eq_false_iff_not]; omega
    · show sclk (n + 1) = sclk n; rw [sclk_pos (by omega) (by omega), sclk_pos (by omega) (by omega)]
    · intro j x; show decide _ = true ↔ _ ∨ decide _ = true
      simp only [decide_eq_true_eq, Fin.ext_iff, nd_val, doneAt]
      have := j.isLt; split_ifs <;> omega
  · -- The completions from plateau 1 on.
    refine tr_complete_slot (QChorus.Witness.correct _) ?_ ?_ ?_ (opened_frame (by omega) (by omega)) ?_
    · show decide _ = true; simp only [openAt, ↓reduceIte, ite_true, nd_val, decide_eq_true_eq]; split_ifs <;> omega
    · show decide _ = false; simp only [doneAt, ↓reduceIte, ite_true, nd_val, decide_eq_false_iff_not]
      split_ifs <;> omega
    · show sclk (n + 1) = sclk n; rw [sclk_of_ge (by omega), sclk_of_ge h4.1]; omega
    · intro j x; show decide _ = true ↔ _ ∨ decide _ = true
      simp only [decide_eq_true_eq, Fin.ext_iff, nd_val, doneAt]
      have := j.isLt; split_ifs <;> omega
  · -- Everywhere else: a tick to the next index's clock.
    exact tr_tick (sclk_mono n) rfl (opened_frame h1 h2) (completed_frame h3 h4)

/-- The gate's label is never the `complete(s)` input but at the
completions. -/
theorem sclbl_not_complete {n : ℕ} (h3 : ¬ (82 ≤ n ∧ n ≤ 85))
    (h4 : ¬ (102 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96)) : ¬ Gate.Label.isComplete (sclbl n) := by
  unfold sclbl
  split_ifs <;> exact id

/-! ## The instances' steps -/

/-- **Slot `y`'s instance steps by its label at each of its steps.** -/
theorem slot_trS {y n : ℕ} (h : StepS y n) :
    (qsys y).tr (qth y) (scS n y).2 (qlblS y n) (scS (n + 1) y).2 := by
  by_cases hy : y = 0
  · subst hy
    have h0 : Step0 n := by unfold StepS at h; simpa using h
    rw [scS_zero, scS_zero]
    simp only [qlblS, qlbl0]
    by_cases ht : Tick0 n
    · rw [if_pos ht]
      have hl : loc0 (n + 1) = loc0 n := loc0_frame (by unfold Tick0 TickOf at ht; omega)
      rw [hl]
      exact step_dtick _ (now0_mono n)
    · rw [if_neg ht]
      have hs : (2 ≤ n ∧ n ≤ 73) ∨ (78 ≤ n ∧ n ≤ 81) := h0.resolve_left ht
      obtain ⟨hl1, hl2⟩ := loc0_step hs
      rw [hl1, now0_frame ht]
      have : 1 ≤ now0 n := by unfold now0; rw [if_neg (by omega)]; exact le_max_left _ _
      exact step_dslot _ hl2 this
  · have h' : StepOf y n := by unfold StepS at h; simpa [hy] using h
    rw [scS_ne hy, scS_ne hy]
    simp only [qlblS, if_neg hy]
    exact slot_tr h'

/-- The instance's step is no input at a tick, and between the inputs. -/
theorem qlblS_not_input {y n : ℕ} (h : StepS y n)
    (hin : (y = 0 → Tick0 n ∨ (6 ≤ n ∧ n ≤ 73)) ∧
      (y ≠ 0 → TickOf y n ∨ (n / 102 = y ∧ 13 ≤ n % 102 ∧ n % 102 ≤ 92))) :
    ¬ QChorus.Label.isInput (qlblS y n) := by
  by_cases hy : y = 0
  · subst hy
    simp only [qlblS, qlbl0]
    rcases hin.1 rfl with ht | ht
    · rw [if_pos ht]; exact id
    · have hnt : ¬ Tick0 n := by unfold Tick0; omega
      rw [if_neg hnt]
      have : loc0 n = n - 2 := by unfold loc0; rw [if_pos (by omega)]
      rw [this]
      exact dlbl_not_input (by omega) (by omega)
  · simp only [qlblS, if_neg hy]
    exact qlbl_not_input (hin.2 hy)

/-- The step of slot `y`'s instance by a label that is no input, as the
contract's `step`. -/
theorem sc_step_ofS {y n : ℕ} (hs : StepS y n) (hin : ¬ QChorus.Label.isInput (qlblS y n)) :
    (scOf cW).step (scS n y) (scS (n + 1) y) := by
  have h := slot_trS hs
  rw [scS_eta n y, scS_eta (n + 1) y]
  exact ⟨rfl, qlblS y n, hin, h⟩

/-! ## The composed steps -/

/-- The logs change only at the appends. -/
theorem sappended_frame {n : ℕ} (h1 : ¬ (86 ≤ n ∧ n ≤ 89))
    (h2 : ¬ (102 ≤ n ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100)) :
    (sgs (n + 1)).local_appended = (sgs n).local_appended := by
  funext i s v
  show decide _ = decide _
  simp only [decide_eq_decide, appAt]
  have := i.isLt
  split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Where no instance steps, no instance's state changes. -/
theorem ssc_frame {n : ℕ} (h : ∀ y, ¬ StepS y n) : (sgs (n + 1)).sc_state = (sgs n).sc_state :=
  funext fun y => scS_frame (h y)

open Classical in
/-- Where slot `y`'s instance steps, every other instance's state stays. -/
theorem ssc_update {y n : ℕ} (hs : StepS y n) (z : ℕ) :
    (sgs (n + 1)).sc_state z =
      @ite _ (z = y) (Classical.propDecidable _) (scS (n + 1) y) ((sgs n).sc_state z) := by
  by_cases hz : z = y
  · subst hz; rw [if_pos rfl]; rfl
  · rw [if_neg hz]
    exact scS_frame (fun h => hz (stepS_unique h hs))

/-- An instance's tick or internal trajectory step, as a glue transition. -/
theorem steps_scS {y n : ℕ} (hs : StepS y n) (hin : ¬ QChorus.Label.isInput (qlblS y n))
    (hg : sgate (n + 1) = sgate n) (ha1 : ¬ (86 ≤ n ∧ n ≤ 89))
    (ha2 : ¬ (102 ≤ n ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100)) :
    (rts cW).tr thG (sgs n) (.sc_step y (scS (n + 1) y)) (sgs (n + 1)) :=
  tr_sc_step (orch := orchOf cW) (sc := scOf cW) (sc_step_ofS hs hin)
    hg (ssc_update hs) (sappended_frame ha1 ha2)

/-- No instance steps at the gate's positions of the first block. -/
theorem no_step_pre {n : ℕ} (hn : n < 102) (h : ¬ (n = 1 ∨ (2 ≤ n ∧ n ≤ 73) ∨ (78 ≤ n ∧ n ≤ 81))) :
    ∀ y, ¬ StepS y n := by
  intro y hy
  unfold StepS at hy
  split_ifs at hy with h0
  · unfold Step0 Tick0 at hy; omega
  · exact absurd (stepOf_ge h0 hy) (by omega)

/-- **The steps of the first block, indices 0–101.** -/
theorem steps_pre {n : ℕ} (hn : n < 102) : (rts cW).tr thG (sgs n) (sglbl n) (sgs (n + 1)) := by
  have hc : 1 ≤ n → sclk (n + 1) = sclk n := fun h1 => by
    rw [sclk_pos (by omega) (by omega), sclk_pos h1 (by omega)]
  have hg : 1 ≤ n → ¬ (74 ≤ n ∧ n ≤ 77) → ¬ (82 ≤ n ∧ n ≤ 85) → sgate (n + 1) = sgate n :=
    fun h1 h2 h3 => sgate_frame h2 h3 (by omega) (by omega) (hc h1)
  unfold sglbl
  rw [if_pos hn]
  split_ifs with h1 h2 h3 h4 h5 h6
  · -- Index 1: slot 0 ticks; indices 6–73: slot 0's empty outcome.
    have hs : StepS 0 n := by
      show Step0 n; unfold Step0 Tick0; omega
    refine steps_scS hs (qlblS_not_input hs ⟨fun _ => ?_, fun h => absurd rfl h⟩)
      (hg (by omega) (by omega) (by omega)) (by omega) (by omega)
    rcases h1 with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1
  · -- Indices 2–5: each validator declines slot 0, which it has not opened.
    have hs : StepS 0 n := by show Step0 n; unfold Step0; omega
    have hl : loc0 n = n - 2 := by unfold loc0; rw [if_pos (by omega)]
    refine tr_on_deadline (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      ⟨rfl, WitnessDecline.E0, ?_⟩ (hg (by omega) (by omega) (by omega)) (ssc_update hs)
      (sappended_frame (by omega) (by omega))
    · rw [opened_sgate]; simp only [openAt, ↓reduceIte, ite_true, nd_val]; omega
    · show 0 + 1 ≤ ((sgs n).sc_state 0).2.now
      rw [now_sgs0]; unfold now0; rw [if_neg (by omega)]; exact le_max_left _ _
    · rw [declined_sgs0, hl, nd_val]; omega
    · have := slot_trS hs
      rw [scS_zero] at this
      simp only [qlblS, qlbl0, ↓reduceIte, ite_true, if_neg (show ¬ Tick0 n by unfold Tick0; omega), hl,
        dlbl_decline (show n - 2 < 4 by omega)] at this
      rw [sc_sgs, scS_zero, hl, show nd (n - 2) = ⟨n - 2, by omega⟩ from
        Fin.ext (by show (n - 2) % 4 = n - 2; omega)]
      exact this
  · -- Index 78: validator 0 proposes in slot 0, halted.
    subst h3
    have hs : StepS 0 78 := by show Step0 78; unfold Step0; omega
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
      ((opened_sgate _ _ 0).2 (by simp [openAt])) rfl ?_ ⟨rfl, (), ?_⟩
      (hg (by omega) (by omega) (by omega)) (ssc_update hs)
      (sappended_frame (by omega) (by omega))
    · rw [participating_sgs0]; simp [loc0]
    · have := slot_trS hs
      rw [scS_zero] at this
      simp only [qlblS, qlbl0, ↓reduceIte, ite_true, if_neg (show ¬ Tick0 78 by unfold Tick0; omega),
        show loc0 78 = 72 by simp [loc0], dlbl_propose rfl] at this
      rw [sc_sgs, scS_zero]
      exact this
  · -- Indices 79–81: validators 1–3 participate in slot 0, halted.
    have hs : StepS 0 n := by show Step0 n; unfold Step0; omega
    have hl : loc0 n = n - 6 := by unfold loc0; rw [if_neg (by omega), if_neg (by omega)]; omega
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_sgate _ _ _).2 (by simp only [openAt, ↓reduceIte, ite_true, nd_val]; omega)) ?_ ?_ ⟨rfl, ?_⟩
      (hg (by omega) (by omega) (by omega)) (ssc_update hs)
      (sappended_frame (by omega) (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; omega
    · rw [participating_sgs0, hl, nd_val]; omega
    · have := slot_trS hs
      rw [scS_zero] at this
      simp only [qlblS, qlbl0, ↓reduceIte, ite_true, if_neg (show ¬ Tick0 n by unfold Tick0; omega), hl,
        dlbl_participate (show 72 < n - 6 by omega) (show n - 6 < 76 by omega)] at this
      rw [sc_sgs, scS_zero, hl, show nd (n - 78) = ⟨n - 6 - 72, by omega⟩ from
        Fin.ext (by show (n - 78) % 4 = n - 6 - 72; omega)]
      exact this
  · -- Indices 82–85: each validator completes slot 0 at the gate.
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_sgate _ _ _).2 (by simp only [openAt, ↓reduceIte, ite_true, nd_val]; omega)) ?_ ?_ ?_ rfl
      (ssc_frame (no_step_pre hn (by omega))) (sappended_frame (by omega) (by omega))
    · have hl : loc0 n = 76 := by unfold loc0; rw [if_neg (by omega), if_neg (by omega)]; omega
      rw [halted_sgs0, hl, nd_val]; omega
    · rw [completed_sgate]; simp only [doneAt, ↓reduceIte, ite_true, nd_val]; omega
    · have := sgate_tr n
      rwa [show sclbl n = .complete_slot (nd (n - 82)) 0 by
        unfold sclbl; rw [if_neg (by omega), if_neg (by omega), if_pos h5]] at this
  · -- Indices 86–89: each validator appends slot 0's empty meta-block.
    have hl : loc0 n = 76 := by unfold loc0; rw [if_neg (by omega), if_neg (by omega)]; omega
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (hg (by omega) (by omega) (by omega)) (ssc_frame (no_step_pre hn (by omega))) ?_
    · rw [finalized_sgs0, hl, nd_val]; exact ⟨rfl, by omega⟩
    · intro v'; show decide _ = false; simp only [appAt, ↓reduceIte, ite_true, nd_val, decide_eq_false_iff_not]; simp
      omega
    · intro y hy hne
      have h1 : y ≤ 0 := hy
      exact absurd (by omega : y = 0) hne
    · intro j y w
      rw [appended_sgs, appended_sgs]
      have := j.isLt
      simp only [Fin.ext_iff, nd_val, appAt, blk]
      split_ifs with hy
      · subst hy
        by_cases hw : w = WitnessDecline.X0
        · simp only [hw, true_and, and_true]; omega
        · simp only [hw, false_and, and_false, or_false]
      · constructor
        · rintro ⟨hw, h⟩; right; exact ⟨hw, by omega⟩
        · rintro (⟨-, h, -⟩ | ⟨hw, h⟩)
          · exact absurd h hy
          · exact ⟨hw, by omega⟩
  · -- Everywhere else: the gate's step (index 0's tick to 1, the openings,
    -- the ticks in place).
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨sclbl n, sclbl_not_complete (by omega) (by omega), sgate_tr n⟩ rfl
      (ssc_frame (no_step_pre hn (by omega))) (sappended_frame (by omega) (by omega))

/-- **The steps from index 102 on**: the composed witness's, with slot 0's
instance in its declined trajectory. -/
theorem steps_post {n : ℕ} (hn : 102 ≤ n) : (rts cW).tr thG (sgs n) (sglbl n) (sgs (n + 1)) := by
  have hst : ∀ y, StepS y n ↔ StepOf y n := fun y => stepS_iff_of_ge hn
  have hin : ∀ y, (TickOf y n ∨ (n / 102 = y ∧ 13 ≤ n % 102 ∧ n % 102 ≤ 92)) →
      ¬ QChorus.Label.isInput (qlblS y n) := fun y h => by
    have hs : StepS y n := (hst y).2 (h.imp id fun h => ⟨h.1, by omega, h.2.2⟩)
    refine qlblS_not_input hs ⟨fun hy => ?_, fun _ => h⟩
    subst hy
    left; right; refine ⟨hn, ?_⟩
    unfold TickOf at h ⊢; omega
  have hcl : n % 102 ≠ 101 → sclk (n + 1) = sclk n := fun h => by
    rw [sclk_of_ge (by omega), sclk_of_ge hn]; omega
  have hg : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 7) → ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 96) → n % 102 ≠ 101 →
      sgate (n + 1) = sgate n := fun h1 h2 h3 =>
    sgate_frame (by omega) (by omega) (by omega) (by omega) (hcl h3)
  have hnt : 1 ≤ n / 102 := by omega
  unfold sglbl
  rw [if_neg (by omega)]
  split_ifs with h0 h1 h2 h3 h8 h9 h10 h13 h93 h97
  · have h : TickOf (n / 102 - 3) n := Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, by omega⟩)))
    exact steps_scS ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega) (by omega)
  · have h : TickOf (n / 102 - 2) n := Or.inr (Or.inr (Or.inl ⟨h1.1, by omega⟩))
    exact steps_scS ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega) (by omega)
  · have h : TickOf (n / 102 - 1) n := Or.inr (Or.inl ⟨h2, by omega⟩)
    exact steps_scS ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega) (by omega)
  · have h : TickOf (dv (n / 102)) n := Or.inr (Or.inr (Or.inr (Or.inr ⟨h3.1, rfl, h3.2⟩)))
    exact steps_scS ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega) (by omega)
  · have h : TickOf (n / 102) n := Or.inl ⟨h8, rfl⟩
    exact steps_scS ((hst _).2 (Or.inl h)) (hin _ (Or.inl h)) (hg (by omega) (by omega) (by omega))
      (by omega) (by omega)
  · -- Position 9: validator 0 proposes.
    have hy : n / 102 ≠ 0 := by omega
    have hs' : StepOf (n / 102) n := Or.inr ⟨rfl, by omega, by omega⟩
    have hs : StepS (n / 102) n := (hst _).2 hs'
    refine tr_on_propose (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct 0)
      ((opened_sgate n _ 0).2 (by simp only [openAt, if_neg hy]; omega)) rfl ?_
      ⟨(scS_fst _ _).trans (scS_fst _ _).symm, (), ?_⟩ (hg (by omega) (by omega) (by omega))
      (ssc_update hs)
      (sappended_frame (by omega) (by omega))
    · rw [participating_sgs hy]; unfold loc; omega
    · have := slot_trS hs
      simp only [qlblS, if_neg hy] at this
      rw [qlbl_propose h9] at this
      rw [sc_sgs, scS_eta n (n / 102)]
      exact this
  · -- Positions 10–12: validators 1–3 participate.
    have hy : n / 102 ≠ 0 := by omega
    have hs' : StepOf (n / 102) n := Or.inr ⟨rfl, by omega, by omega⟩
    have hs : StepS (n / 102) n := (hst _).2 hs'
    refine tr_on_open (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_sgate n _ _).2 (by simp only [openAt, if_neg hy, nd_val]; omega)) ?_ ?_
      ⟨(scS_fst _ _).trans (scS_fst _ _).symm, ?_⟩
      (hg (by omega) (by omega) (by omega)) (ssc_update hs)
      (sappended_frame (by omega) (by omega))
    · show ¬ decide _ = true; simp only [decide_eq_true_eq, Fin.ext_iff, nd_val]; omega
    · rw [participating_sgs hy]; unfold loc; simp only [nd_val]; omega
    · have := slot_trS hs
      simp only [qlblS, if_neg hy] at this
      rw [qlbl_participate h10.1 h10.2] at this
      rw [sc_sgs, scS_eta n (n / 102)]
      exact this
  · have h : n / 102 = n / 102 ∧ 13 ≤ n % 102 ∧ n % 102 ≤ 92 := ⟨rfl, h13.1, h13.2⟩
    exact steps_scS ((hst _).2 (Or.inr ⟨rfl, by omega, by omega⟩)) (hin _ (Or.inr h))
      (hg (by omega) (by omega) (by omega)) (by omega) (by omega)
  · -- Positions 93–96: validators complete the slot at the gate.
    have hy : n / 102 ≠ 0 := by omega
    refine tr_on_halt (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _)
      ((opened_sgate n _ _).2 (by simp only [openAt, if_neg hy, nd_val]; omega)) ?_ ?_ ?_ rfl
      (ssc_frame fun y h => by rw [hst] at h; unfold StepOf TickOf at h; omega)
      (sappended_frame (by omega) (by omega))
    · rw [halted_sgs hy]; unfold loc; simp only [nd_val]; omega
    · rw [completed_sgate]; simp only [doneAt, if_neg hy, nd_val]; omega
    · have := sgate_tr n
      rwa [show sclbl n = .complete_slot (nd (n % 102 - 93)) (n / 102) by
        unfold sclbl; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos ⟨hn, h93⟩]] at this
  · -- Positions 97–100: validators append the slot's meta-block.
    have hy : n / 102 ≠ 0 := by omega
    refine tr_append (orch := orchOf cW) (sc := scOf cW) (QChorus.Witness.correct _) ?_ ?_ ?_
      (hg (by omega) (by omega) (by omega))
      (ssc_frame fun y h => by rw [hst] at h; unfold StepOf TickOf at h; omega) ?_
    · rw [finalized_sgs hy]; unfold loc; simp only [nd_val]; exact ⟨by trivial, by omega⟩
    · intro v'; show decide _ = false; simp only [appAt, if_neg hy, nd_val, decide_eq_false_iff_not]
      omega
    · intro y hy' hne
      have h1 : y ≤ n / 102 := hy'
      have h2 : y ≠ n / 102 := hne
      exact ⟨blk y, (appended_sgs n y _ _).2 ⟨rfl, by simp only [appAt, ↓reduceIte, ite_true, nd_val]; split_ifs <;> omega⟩⟩
    · intro j y w
      rw [appended_sgs, appended_sgs]
      have := j.isLt
      simp only [Fin.ext_iff, nd_val, appAt, blk]
      split_ifs with hy0
      · subst hy0
        constructor
        · rintro ⟨hw, h⟩; right; exact ⟨hw, by omega⟩
        · rintro (⟨-, h, -⟩ | ⟨hw, h⟩)
          · omega
          · exact ⟨hw, by omega⟩
      · by_cases hw : w = QChorus.Witness.X
        · simp only [hw, true_and, and_true]; omega
        · simp only [hw, false_and, and_false, or_false]
  · -- Everywhere else: the gate's step (an opening, the end-of-plateau
    -- tick, or a tick in place).
    have hns : ∀ y, ¬ StepS y n := fun y h => by rw [hst] at h; unfold StepOf TickOf at h; omega
    exact tr_orch_step (orch := orchOf cW) (sc := scOf cW)
      ⟨sclbl n, sclbl_not_complete (by omega) (by omega), sgate_tr n⟩ rfl (ssc_frame hns)
      (sappended_frame (by omega) (by omega))

/-- **Every composed step is a transition of the composed system.** -/
theorem ssteps (n : ℕ) : (rts cW).tr thG (sgs n) (sglbl n) (sgs (n + 1)) := by
  by_cases hn : n < 102
  · exact steps_pre hn
  · exact steps_post (by omega)

/-! ## The run -/

/-- Index 0 is the composed witness's index 0. -/
theorem sgs_zero : sgs 0 = gs 0 := by
  have h1 : sgate 0 = gate 0 := by
    simp only [sgate, gate, Gate.State.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩ <;> funext i s <;> simp
  have h2 : ∀ y, scS 0 y = scAt 0 y := by
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [scS_zero, show loc0 0 = 0 from rfl, show now0 0 = 0 from rfl, dst_zero]
      rfl
    · exact scS_ne hy 0
  unfold sgs gs
  congr 1
  · funext y; exact h2 y
  · funext i s v; simp

/-- Index 0 is an initial state of the composed system. -/
theorem sstarts : (rts cW).init thG (sgs 0) := by
  rw [sgs_zero]; exact starts

/-- **The stall witness's run**: the states `sgs`, the labels `sglbl`, the
clock `sclk`, GST `2`. -/
noncomputable def srun : TSysRun cW thG where
  at' := sgs
  lbl := sglbl
  holds := holds
  starts := sstarts
  steps := ssteps
  clk := sclk
  clk_mono := sclk_mono
  clk_unbounded t := ⟨(t + 1) * 102, by rw [sclk_of_ge (by omega)]; omega⟩
  gst := 2

@[simp] theorem srun_at' (n : ℕ) : srun.at' n = sgs n := rfl
@[simp] theorem srun_lbl (n : ℕ) : srun.lbl n = sglbl n := rfl
@[simp] theorem srun_clk (n : ℕ) : srun.clk n = sclk n := rfl
@[simp] theorem srun_gst : srun.gst = 2 := rfl

end Composed.Witness.Stall

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Stall.tr_on_deadline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.tr_on_deadline

/--
info: 'Composed.Witness.Stall.srun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.srun
