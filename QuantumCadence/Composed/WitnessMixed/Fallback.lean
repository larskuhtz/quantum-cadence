import QuantumCadence.Composed.WitnessMixed.Slots
import QuantumCadence.Composed.Witness

/-! # Composed.Witness.Mixed.Fallback — Coda's part of the mixed slot is admissible for the bound

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R2.
The one non-vacuous fallback part of the composed premises on this run:
slot 0's instance inputs to Coda, so `SlotAdmissible` asks that Coda's part
of slot 0's run be admissible with (T-bounded) (`CodaBounded`). This file
builds the labelled Coda run `cR` over the projection of slot 0's run onto
Coda (`fbPart`, read at every step of slot 0's run: the stutter lift), and
proves it admissible at `Δ = 1` with the rotation window `k = 2`, and
(T-bounded):

* every step of slot 0's run is a Coda transition: its own action at the
  inputs and Coda's steps, `crash 0` before any message is received (which
  changes nothing), `expire_timer 0 0` after validator 0's timer has expired
  ([Coda.lean](Coda.lean));
* **(N-delivery)**: every message is held by every validator from slot 0's
  step at clock 4 on (the composed witness's plateau 4, its dovetail);
* **(L-eager)**: the clock moves past GST only once every validator has
  stopped, where no rule of Coda is enabled;
* **(C-none)**: `crash 0` is taken only before Coda's step 66, at clock 3,
  before GST `= 4`;
* **(T-punctual)** and **(T-bounded)**: every view is entered at clock 3,
  before GST; every timer expires at clock 3. -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A E0 E1 F0 Xb Q3)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-! ## Slot 0's positions along its run -/

/-- Between two trajectory steps slot 0's position does not move. -/
theorem loc0_const {a b : ℕ} (hab : a ≤ b) (h : ∀ j, a ≤ j → j < b → ¬ Traj0 j) :
    loc0 b = loc0 a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [loc0_frame (h b hab (by omega)), ih (fun j h1 h2 => h j h1 (by omega))]

/-- Slot 0's position at the entry of its projected state `k` is its
position at its `k`-th step. -/
theorem loc0_sent (k : ℕ) : loc0 (sidxM 0 k) = loc0 (sentM 0 k) :=
  loc0_const ((projM 0).entry_le_idx k) fun j h1 h2 ht => by
    have : sidxM 0 k ≤ j :=
      idx_le_of_isSub (projM 0) ((slotLabel_iffM 0 j).2 ((stepM_zero j).2 (Or.inr ht))) h1
    omega

/-- At a tick slot 0's position is before Coda or past it. -/
theorem loc0_tick {n : ℕ} (h : Tick0 n) : loc0 n ≤ 22 ∨ loc0 n = 142 := by
  have := xm_cases n
  unfold Tick0 Post TickOf at h
  unfold loc0
  split_ifs <;> omega

/-- Slot 0's position moves by at most one per step of its run. -/
theorem loc0_succ_le (n : ℕ) : loc0 (n + 1) ≤ loc0 n + 1 := by
  unfold loc0; split_ifs <;> omega

/-- At a clock reading of `4` or later, slot 0 is past its trajectory. -/
theorem loc0_of_clk {n : ℕ} (h : 4 ≤ mclk n) : loc0 n = 142 := by
  unfold mclk at h; unfold loc0; split_ifs at h ⊢ <;> omega

/-! ## Coda's labelled run -/

/-- **Coda's label at slot 0's `k`-th step**: the stutter at a tick, Coda's
label of the trajectory's step otherwise. -/
noncomputable def cLbl (k : ℕ) : XCL :=
  if Tick0 (sidxM 0 k) then xstl (loc0 (sidxM 0 k)) else xcl (loc0 (sidxM 0 k))

/-- Every step of slot 0's run is a Coda transition. -/
theorem c_steps (k : ℕ) :
    xcsys.tr xcth (xc (loc0 (sentM 0 k))) (cLbl k) (xc (loc0 (sentM 0 (k + 1)))) := by
  rw [← loc0_sent k, show sentM 0 (k + 1) = sidxM 0 k + 1 from rfl]
  unfold cLbl
  by_cases ht : Tick0 (sidxM 0 k)
  · rw [if_pos ht, loc0_frame (not_traj_of_tick ht)]
    exact xc_stutter _ (by rcases loc0_tick ht with h | h <;> omega)
  · rw [if_neg ht]
    have hs : Traj0 (sidxM 0 k) := ((stepM_zero _).1 (isStepM 0 k)).resolve_left ht
    rw [(loc0_step hs).1]
    exact xc_steps _

/-- **Coda's timed run inside slot 0**: its states along slot 0's run, the
labels `cLbl`, slot 0's run's clock, GST `4`. -/
noncomputable def cR : Coda.TCodaRun xcth ℕ where
  at' k := xc (loc0 (sentM 0 k))
  lbl := cLbl
  holds := ((System.fb_init_iff (scfg 0)).mpr (scfg_valid 0).leaders).1
  starts := by
    show (xcsys).init xcth (xc (loc0 0))
    rw [show loc0 0 = 0 from rfl, xc_zero]; exact System.codaStart_init (scfg 0)
  steps := c_steps
  clk k := mclk (sentM 0 k)
  clk_mono k := (qrunM 0).clk_mono k
  clk_unbounded := (qrunM 0).clk_unbounded
  gst := 4

@[simp] theorem cR_at' (k : ℕ) : cR.at' k = xc (loc0 (sentM 0 k)) := rfl
@[simp] theorem cR_clk (k : ℕ) : cR.clk k = mclk (sentM 0 k) := rfl

/-! ## Coda's premises on `cR` -/

/-- Evaluate an observation of Coda's state at `xc`. -/
local macro "cobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, xc])

/-- Evaluate an observation of Coda's state at `xc`, in a hypothesis. -/
local macro "cobs_at" h:ident : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, xc]
      at $h:ident)

/-- The state of `cR` at clock 4, slot 0's step in the composed witness's
plateau 4. -/
noncomputable abbrev n4 : ℕ := (slotC cW thG 0).cover mrun.toLRun 615 + 1

theorem clk_n4 : cR.clk n4 = 4 := by
  have hk : sidxM 0 ((slotC cW thG 0).cover mrun.toLRun 615) = 615 :=
    Component.Scheduled.idx_cover_of_isSub ((slotLabel_iffM 0 _).2 (dIdx_step (x := 0) (by omega)))
  show mclk (sidxM 0 _ + 1) = 4
  rw [hk]; rfl

/-- **Delivery** at `Δ = 1`: every message a validator sends is held by every
validator from the state at clock 4 on. -/
theorem c_delivery : Coda.Delivery 1 cR := by
  intro s i msg m hs hi halive
  have hsent := (halive m le_rfl (by show _ ≤ max _ 4 + 1; omega)).1
  have h4 := clk_n4
  obtain ⟨n, hmn, hc1, hc2⟩ : ∃ n, m ≤ n ∧ cR.ref m ≤ cR.clk n ∧ cR.clk n ≤ cR.ref m + 1 ∧ 4 ≤ cR.clk n := by
    rcases le_total m n4 with h | h
    · have hm : cR.clk m ≤ 4 := by have := cR.clk_le_of_le h; omega
      refine ⟨n4, h, ?_, ?_, by omega⟩
      · show max _ 4 ≤ _; omega
      · show _ ≤ max _ 4 + 1; omega
    · have hm : 4 ≤ cR.clk m := by have := cR.clk_le_of_le h; omega
      refine ⟨m, le_rfl, ?_, ?_, hm⟩
      · show max _ 4 ≤ _; omega
      · show _ ≤ max _ 4 + 1; omega
  refine ⟨n, hmn, hc1, hc2.1, Or.inl ?_⟩
  have hl : loc0 (sentM 0 n) = 142 := loc0_of_clk hc2.2
  have hlm : loc0 (sentM 0 m) ≤ 142 := by unfold loc0; split_ifs <;> omega
  simp only [cR_at'] at hsent ⊢
  rw [hl]
  cases msg <;> cobs_at hsent <;> cobs <;> grind

/-- Unfold an enabledness witness of a Coda transition at `xc`. -/
local macro "cunfold" h:ident : tactic =>
  `(tactic| (
    simp only [xcsys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp] at $h:ident
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.justified, Coda.sent_vote2,
      Coda.lock_set, Coda.none_set, Coda.guards_share,
      Veil.FieldRepresentation.get, xc, xcth, System.codaTheory, scfg, leaderW,
      QChorus.Witness.byz_w] at $h:ident))

/-- After the stops no rule of Coda is enabled: every validator has
stopped. -/
theorem xcquiet {p : ℕ} (hp : 142 ≤ p) {l : XCL} (hl : l.IsRule) : ¬ Enabled xcsys xcth (xc p) l := by
  rintro ⟨s', htr⟩
  cases l
  all_goals first | (simp [Coda.Label.IsRule] at hl; done) | skip
  all_goals cunfold htr
  all_goals grind

/-- **Eagerness**: within slot 0's trajectory the next step is at clock 3
at most; past it no rule is enabled. -/
theorem c_eager : Coda.Eager cR := by
  rintro n ⟨l, hl, -, hen⟩
  show mclk (sentM 0 (n + 1)) ≤ max (mclk (sentM 0 n)) 4
  by_cases h142 : 142 ≤ loc0 (sentM 0 n)
  · exact absurd hen (xcquiet h142 hl)
  have hr : sentM 0 n ≤ 426 := by unfold loc0 at h142; split_ifs at h142 <;> omega
  have hst : StepM 0 (max (sentM 0 n) 306) := (stepM_zero _).2 (by
    by_cases h : sentM 0 n ≤ 306
    · rw [max_eq_right h]; exact Or.inl (Or.inr (Or.inl rfl))
    · rw [max_eq_left (by omega)]; exact Or.inr (by unfold Traj0; unfold loc0 at h142; split_ifs at h142 <;> omega))
  have h1 : sidxM 0 n ≤ max (sentM 0 n) 306 :=
    idx_le_of_isSub (projM 0) ((slotLabel_iffM 0 _).2 hst) (le_max_left _ _)
  have := mclk_le_of_le (show sidxM 0 n + 1 ≤ 427 by omega)
  have h427 : mclk 427 = 3 := rfl
  show mclk (sidxM 0 n + 1) ≤ _
  omega

/-- A position before Coda's receipts is at index 351 or before. -/
theorem idx_of_loc0_le {n : ℕ} (h : loc0 n ≤ 66) : n ≤ 351 := by
  unfold loc0 at h; split_ifs at h <;> omega

/-- **No crash after GST**: `crash 0` is taken before Coda's receipts, at
clock 3 at most. -/
theorem c_noCrash : Coda.NoCrashAfterGst cR := by
  intro n i _ h
  have hp : loc0 (sidxM 0 n) ≤ 66 := by
    change cLbl n = _ at h
    unfold cLbl at h
    split_ifs at h
    · exact (xstl_crash_eq h).2
    · exact (xcl_crash_eq h).2
  have := mclk_le_of_le (show sidxM 0 n + 1 ≤ 352 by have := idx_of_loc0_le hp; omega)
  have h352 : mclk 352 = 3 := rfl
  show mclk (sidxM 0 n + 1) < 4
  omega

/-- **Every view is entered before GST**, at clock 3 at most: entering it
at a state at clock 4 or later would mean having entered it at the state
before. -/
theorem entersAt_clk {i : Fin 4} {V : ℕ} {m : ℕ} (h : Coda.EntersAt cR i V m) :
    cR.clk m ≤ 3 ∧ V = 0 := by
  obtain ⟨he, hbef⟩ := h
  simp only [cR_at'] at he hbef
  cobs_at he
  refine ⟨?_, he.1⟩
  by_contra hc
  have h4 : 4 ≤ mclk (sentM 0 m) := by simp only [cR_clk] at hc; omega
  have hl := loc0_of_clk h4
  cases m with
  | zero => rw [show sentM 0 0 = 0 from rfl] at hl; exact absurd hl (by decide)
  | succ m =>
    apply hbef m (Nat.lt_succ_self m)
    have h1 := loc0_succ_le (sidxM 0 m)
    rw [show sentM 0 (m + 1) = sidxM 0 m + 1 from rfl] at hl
    rw [loc0_sent] at h1
    cobs
    have := i.isLt
    omega

/-- The step of slot 0's run at which `i`'s timer of view 0 expires. -/
noncomputable abbrev expK (i : Fin 4) : ℕ := (slotC cW thG 0).cover mrun.toLRun (403 + i.val)

theorem expK_idx (i : Fin 4) : sidxM 0 (expK i) = 403 + i.val :=
  Component.Scheduled.idx_cover_of_isSub ((slotLabel_iffM 0 _).2
    ((stepM_zero _).2 (Or.inr (by unfold Traj0; have := i.isLt; omega))))

theorem expK_lbl (i : Fin 4) : cR.lbl (expK i) = .expire_timer i 0 := by
  show cLbl (expK i) = _
  unfold cLbl
  rw [expK_idx, if_neg (fun ht => not_traj_of_tick ht (by unfold Traj0; have := i.isLt; omega)),
    show loc0 (403 + i.val) = 118 + i.val by unfold loc0; have := i.isLt; split_ifs <;> omega]
  unfold xcl
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_neg (by omega), dif_neg (by omega), dif_pos (by have := i.isLt; omega)]
  congr 1
  exact Fin.ext (by simp)

theorem expK_clk (i : Fin 4) : cR.clk (expK i + 1) = 3 := by
  show mclk (sidxM 0 (expK i) + 1) = 3
  rw [expK_idx]; unfold mclk; have := i.isLt; split_ifs <;> omega

/-- **Punctual timers** at `Δ = 1`: every view is entered before GST, and
every timer of a view entered expires. -/
theorem c_punctual : Coda.TimerPunctual 1 cR where
  notEarly m i V _ hent hg := absurd hg (by have := (entersAt_clk hent).1; show ¬ 4 ≤ _; omega)
  onTime m i V _ hent hg := absurd hg (by have := (entersAt_clk hent).1; show ¬ 4 ≤ _; omega)
  beforeGst m i V _ hent _ := by
    obtain ⟨-, rfl⟩ := entersAt_clk hent
    exact ⟨expK i, expK_lbl i⟩

/-- **(T-bounded)**: every timer of a view entered before GST has expired by
clock 3. -/
theorem c_bounded : Coda.TimerBounded 1 cR := by
  intro m i V _ hent _
  obtain ⟨-, rfl⟩ := entersAt_clk hent
  exact ⟨expK i, expK_lbl i, by rw [expK_clk]; show 3 ≤ 4 + 5 • 1; decide⟩

/-- **Coda's run inside slot 0 meets every premise of Coda's timed results**
at `Δ = 1`, with (L-rotation) at `k = 2`. -/
theorem cR_admissible : Coda.Admissible 1 cR :=
  ⟨c_delivery, c_eager, c_noCrash, c_punctual, ⟨2, Composed.Witness.rotation⟩⟩

/-! ## The fallback part of slot 0 -/

/-- Slot 0's run is related to Coda's at every step. -/
theorem fb_all (k : ℕ) :
    (fbOf cW).trans (fbPart ((qrunM 0).at' k)) (fbPart ((qrunM 0).at' (k + 1))) := by
  rw [qrunM_at'0, qrunM_at'0]
  exact ⟨cLbl k, c_steps k⟩

/-- **The fallback part of slot 0's run is admissible for the bound**: Coda's
part of slot 0's run is `cR`, admissible with (T-bounded). -/
theorem qrunM_fallback0 : FbBoundedAdmissible (fb := fbOf cW) (CodaBounded (c := cW) 1) (qrunM 0) := by
  intro _
  refine ⟨projOfAll fb_all, cR, fun n => ?_, fun n => ?_, rfl, cR_admissible, c_bounded⟩
  · rw [partRun_at'_of_all fb_all]
    show ((qrunM 0).at' n).fb_st = _
    rw [qrunM_at'0]; rfl
  · rw [partRun_clk_of_all fb_all]; rfl

/-- **The guard is met**: validator 0 inputs `A` to Coda in slot 0, so the
fallback part is not admissible vacuously. -/
theorem slot0_input : ∃ n i a, Correct i ∧ (fbOf cW).hasInput (fbPart ((qrunM 0).at' n)) i a := by
  refine ⟨n4, 0, A, QChorus.Witness.correct 0, ?_⟩
  rw [qrunM_at'0, loc0_of_clk (by have := clk_n4; simp only [cR_clk] at this; omega)]
  simp +instances [System.fbOf, Coda.fallbackConsensusSafety, Coda.HasInput, fbPart, xst, xc,
    Veil.FieldRepresentation.get]

/-! ## Every slot -/

/-- **Every slot's instance meets its timing model on the mixed witness**,
with Coda's part admissible for the bound: non-vacuously for slot 0, where
every validator inputs to Coda; vacuously for every other slot. -/
theorem slotAdmissibleM : SlotAdmissible 1 mrun := fun x _ => by
  refine ⟨projM x, x, qrunM x, contract_eqM x,
    ⟨qrunM_delivery x, qrunM_eager x, qrunM_clock x, ?_⟩⟩
  by_cases hx : x = 0
  · subst hx; exact qrunM_fallback0
  · exact qrunM_fallback_ne hx _

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.cR_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.cR_admissible

/--
info: 'Composed.Witness.Mixed.slotAdmissibleM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.slotAdmissibleM
