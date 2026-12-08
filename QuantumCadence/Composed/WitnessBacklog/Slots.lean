import QuantumCadence.Composed.WitnessBacklog.Steps
import QuantumCadence.Composed.Witness.Slots

/-! # Composed.Witness.Backlog.Slots — every slot's instance meets its timing model on the backlog witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R1.
`SlotAdmissible` and `LInstantTimely` ([Composed/Schedule.lean](../Schedule.lean))
on the run of [Steps.lean](Steps.lean). Slot `x`'s instance is read at its
own steps (`slotRun`); its labelled run is `qrunB x`, GST `36`. It meets:

* **(S-clock)**: after each of its steps the instance's clock is the run's
  (`nowB_after_step`), and it steps at each of its deadlines
  (`exists_step_beforeB`): a stalled or declined slot at positions 0–2 of
  the block of each deadline, or in the shifted composed witness's run when
  the deadline is after GST; a regular slot as in the composed witness;
* **(L-eager)**: the clock moves between two of an instance's steps only
  before its trajectory starts, after every validator has halted, or — for
  a stalled slot — while it is interrupted, and then only up to GST: a
  stalled slot's next step after its interruption is its tick at the
  catch-up, at clock `36 = GST`;
* **(N-delivery)** and **(L-instant)** at `Δ = 1`, measured from
  `max(τ, GST)`: every message of a stalled or a declined slot is owed a
  delivery step in `[36, 37]`, and gets it at the catch-up, at clock 36,
  after every validator has halted in the slot (the receipt is then
  disabled); every message of a regular slot `x` is sent at clock `x ≥ 36`
  and every validator has halted in it by the end of its block;
* **the fallback part**: nobody inputs to Coda, so the premise asks
  nothing. -/

namespace Composed.Witness.Backlog

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness.Stall (dst dlbl participating_dst declined_dst halted_dst dhalted_end
  dsent_pos dno_input)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000

/-! ## The instances' steps in the composed run -/

/-- **Every composed label is a step of the one instance it names, or of
none**: at an index, either the label is an instance's step (internal or
input) and that instance steps there, or the label is no instance's and no
instance steps. -/
theorem bglbl_cases (n : ℕ) :
    (∃ y, Glue.SlotLabel y (bglbl n) ∧ StepS y n) ∨ (∀ y, ¬ Glue.SlotLabel y (bglbl n) ∧ ¬ StepS y n) := by
  by_cases h1 : n < 3774
  · have hstep : ∀ y, StepS y n ↔ y < 36 ∧ (TickSp y n ∨ TrajSp y n) := fun y => stepS_iff_lt (by omega)
    unfold bglbl
    rw [if_pos h1]
    split_ifs with hA hB hC hD hE hF hG hH hI
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inl (by unfold TickSp; left; omega)⟩⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inl (by unfold TickSp; left; omega)⟩⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inr fun y => ⟨id, fun h => by rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inr fun y => ⟨id, fun h => by rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega⟩
    · exact Or.inr fun y => ⟨id, fun h => by rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega⟩
  by_cases h2 : n < 7140
  · have hstep : ∀ y, StepS y n ↔ y < 36 ∧ (TickSp y n ∨ TrajSp y n) := fun y => stepS_iff_lt h2
    unfold bglbl
    rw [if_neg h1, if_pos h2]
    split_ifs with hA hB hC hD hE
    · by_cases h0 : n % 102 = 0
      · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inl (by unfold TickSp; right; left; omega)⟩⟩
      · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inr fun y => ⟨id, fun h => by rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inl ⟨_, rfl, (hstep _).2 ⟨by omega, Or.inr (by unfold TrajSp; omega)⟩⟩
    · exact Or.inr fun y => ⟨id, fun h => by rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega⟩
    · exact Or.inr fun y => ⟨id, fun h => by rw [hstep] at h; unfold TickSp TrajSp TickOf at h; omega⟩
  · have hst : ∀ y, StepS y n ↔ StepOf y (n - 3468) := fun y => stepS_iff_reg (by omega)
    have ht : n / 102 - 34 = (n - 3468) / 102 := by omega
    generalize hL : bglbl n = L
    have hL' := hL
    unfold bglbl at hL'
    rw [if_neg h1, if_neg h2] at hL'
    split_ifs at hL' with h0 h1' h2' h3 h8 h9 h10 h13 h93 h97 <;> subst hL'
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))⟩
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))⟩
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by omega, by rw [ht], by rw [← ht]; exact h3.2⟩)))))⟩
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inl (Or.inl ⟨by omega, by omega⟩))⟩
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact Or.inl ⟨_, rfl, (hst _).2 (Or.inr ⟨by omega, by omega, by omega⟩)⟩
    · exact Or.inr fun y => ⟨id, fun h => by
        rw [hst] at h; unfold StepOf TickOf at h; simp only [← ht] at h; omega⟩
    · exact Or.inr fun y => ⟨id, fun h => by
        rw [hst] at h; unfold StepOf TickOf at h; simp only [← ht] at h; omega⟩
    · exact Or.inr fun y => ⟨id, fun h => by
        rw [hst] at h; unfold StepOf TickOf at h; simp only [← ht] at h; omega⟩

/-- A label is a step of at most one instance. -/
theorem slotLabel_functional {x y : ℕ} {l : GL} (hx : Glue.SlotLabel x l) (hy : Glue.SlotLabel y l) :
    x = y := by
  cases l <;> simp only [Glue.SlotLabel] at hx hy <;> exact hx.symm.trans hy

/-- **Slot `x`'s instance moves exactly at its steps.** -/
theorem slotLabel_iffB (x n : ℕ) : Glue.SlotLabel x (bglbl n) ↔ StepS x n := by
  rcases bglbl_cases n with ⟨y, hl, hs⟩ | h
  · constructor
    · intro hx; rw [slotLabel_functional hx hl]; exact hs
    · intro hx; rw [stepS_unique hx hs]; exact hl
  · exact ⟨fun hx => absurd hx (h x).1, fun hx => absurd hx (h x).2⟩

/-- Every instance is stepped infinitely often: at the blocks whose
dovetail it is. -/
theorem schedB (x : ℕ) : (slotC cW thG x).Scheduled brun.toLRun := fun N => by
  obtain ⟨t, ht, hdv⟩ := dv_infinite x (N + x + 40)
  have hs : StepOf x (102 * t + 3) := Or.inl (by
    unfold TickOf; rw [show (102 * t + 3) / 102 = t by omega, hdv]; omega)
  have hm : 102 * t + 3471 - 3468 = 102 * t + 3 := by omega
  exact ⟨102 * t + 3471, by omega,
    (slotLabel_iffB x _).2 ((stepS_iff_reg (by omega)).2 (by rw [hm]; exact hs))⟩

/-- Slot `x`'s projection: any labelling. -/
noncomputable def projB (x : ℕ) : (slotC cW thG x).Projection brun.toLRun :=
  Component.Projection.ofScheduled _ _ (schedB x)

/-- The composed index of slot `x`'s `k`-th step. -/
noncomputable abbrev sidxB (x k : ℕ) : ℕ := (slotC cW thG x).idx brun.toLRun k

/-- The composed index at which slot `x`'s projected state `k` was entered. -/
noncomputable abbrev sentB (x k : ℕ) : ℕ := (projB x).entry k

theorem isStepB (x k : ℕ) : StepS x (sidxB x k) :=
  (slotLabel_iffB x _).1 ((schedB x).isSub_idx k)

theorem at_entryB (x k : ℕ) : (projB x).run.at' k = scB (sentB x k) x :=
  (projB x).run_at'_entry k

/-- Every instance starts where the composed witness's does. -/
theorem scB_zero (y : ℕ) : scB 0 y = scAt 0 y := by
  have hl : loc y 0 = 0 := by unfold loc; omega
  unfold scB scAt
  split_ifs
  · rw [show locSt y 0 = 0 by unfold locSt; omega, hl]; rfl
  · rw [show locDc y 0 = 0 by unfold locDc; omega, Composed.Witness.Stall.dst_zero, hl]; rfl
  · rfl

/-- Slot `x`'s instance starts in an initial state. -/
theorem init_scB (x : ℕ) : (qsys x).init (qth x) (scB 0 x).2 := by
  rw [scB_zero]
  show (qsys x).init (qth x) (qst (loc x 0) (nowOf x 0))
  rw [show loc x 0 = 0 by unfold loc; omega, show nowOf x 0 = 0 from rfl]
  exact qst_init

/-! ## The instance's labelled run -/

/-- **Slot `x`'s labelled run**: its projected states, its labels at its
steps, the clock of the index at which each state was entered, GST `36`. -/
noncomputable def qrunB (x : ℕ) : QChorus.QRun (fb := fbOf cW) (System.qtheory (cW.slotCfg x)) where
  at' k := ((projB x).run.at' k).2
  lbl k := qlblB x (sidxB x k)
  holds := (System.assumptions_iff _).mpr (scfg_valid x)
  starts := by
    show (qsys x).init (qth x) ((projB x).run.at' 0).2
    rw [at_entryB]
    exact init_scB x
  steps k := by
    have h := slot_trB (isStepB x k)
    have he : (projB x).run.at' (k + 1) = scB (sidxB x k + 1) x := (schedB x).proj_idx_succ k
    rw [he]
    exact h
  clk k := brun.clk (sentB x k)
  clk_mono k := (projB x).timed.clk_mono k
  clk_unbounded := (projB x).timed.clk_unbounded
  gst := 36

theorem qrunB_clk (x k : ℕ) : (qrunB x).clk k = bclk (sentB x k) := rfl
theorem qrunB_gst (x : ℕ) : (qrunB x).gst = 36 := rfl

/-- Slot `x`'s projected state `k` is its state at the index at which it
was entered. -/
theorem qrunB_at' (x k : ℕ) : (qrunB x).at' k = (scB (sentB x k) x).2 := by
  show ((projB x).run.at' k).2 = _
  rw [at_entryB]

/-- **Slot `x`'s part of the run is its labelled run**, read as a run of the
slot-consensus contract. -/
theorem contract_eqB (x : ℕ) :
    QChorus.contractRun (fb := fbOf cW) (fun s => System.qtheory (cW.slotCfg s)) x (qrunB x) =
      slotRun (projB x) :=
  timedRun_ext (fun k => (scB_eta (sidxB x k) x).symm) (fun _ => rfl) rfl

/-! ## (S-clock) -/

/-- After a step of an instance, its clock is the run's. -/
theorem nowB_after_step {x n : ℕ} (h : StepS x n) : Now (scB (n + 1) x).2 = bclk (n + 1) := by
  by_cases h1 : x < 33
  · rw [scB_st h1]
    exact nowSp_after_step (by unfold StepS at h; rwa [if_pos (by omega)] at h)
  by_cases h2 : x < 36
  · rw [scB_dc (by omega) h2]
    exact nowSp_after_step (by unfold StepS at h; rwa [if_pos h2] at h)
  · have h' : StepOf x (n - 3468) := by unfold StepS at h; rwa [if_neg h2] at h
    have hp := stepOf_pos h'
    have hpl := stepOf_plateau h'
    have hn : 7140 ≤ n := by
      by_contra hlt
      have : n - 3468 < 3672 := by omega
      omega
    rw [scB_reg' (by omega), show n + 1 - 3468 = n - 3468 + 1 by omega]
    have e1 := nowOf_after_step h'
    have e2 := bclk_reg (n := n + 1) (by omega)
    rw [e2]
    generalize hm : n - 3468 + 1 = m at e1 ⊢
    show nowOf x m = _
    rw [e1]; omega

/-- **At its deadlines an instance takes a step**: from any index before
one of them, its next step is at it or before. -/
theorem exists_step_beforeB (x e d : ℕ) (hd1 : x + 1 ≤ d) (hd2 : d ≤ x + 3) (h : bclk e < d) :
    ∃ m, StepS x m ∧ e ≤ m ∧ bclk (m + 1) ≤ d := by
  have hb := bclk_bounds e
  by_cases hx : x < 36
  · by_cases hd : d ≤ 36
    · -- The tick at position `x + 3 − d` of block `d`.
      have he : e < 102 * d := by
        by_contra hge
        have : bclk e = e / 102 ∨ 36 ≤ bclk e := by unfold bclk; split_ifs <;> omega
        omega
      obtain ⟨j, hj1, hj2⟩ : ∃ j, j ≤ 2 ∧ d + j = x + 3 := ⟨x + 3 - d, by omega, by omega⟩
      have hm1 : (102 * d + j) % 102 = j := by omega
      have hm2 : (102 * d + j) / 102 = d := by omega
      refine ⟨102 * d + j, ?_, by omega, ?_⟩
      · unfold StepS; rw [if_pos hx]; left; unfold TickSp; left
        refine ⟨by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [hm1, hm2]; omega
      · unfold bclk; split_ifs <;> omega
    · -- The composed witness's tick of `x` in its plateau `d`, shifted.
      have he : e < 102 * d + 3468 := by
        by_contra hge
        rw [bclk_reg (by omega)] at h
        omega
      obtain ⟨j, hj1, hj2⟩ : ∃ j, j ≤ 2 ∧ d + j = x + 3 := ⟨x + 3 - d, by omega, by omega⟩
      have hm0 : 102 * d + 3468 + j - 3468 = 102 * d + j := by omega
      have hm1 : (102 * d + j) % 102 = j := by omega
      have hm2 : (102 * d + j) / 102 = d := by omega
      refine ⟨102 * d + 3468 + j, ?_, by omega, ?_⟩
      · unfold StepS; rw [if_pos hx]; left; unfold TickSp; right; right
        refine ⟨by omega, ?_⟩
        rw [hm0]; unfold TickOf; rw [hm1, hm2]; omega
      · have e2 := bclk_reg (n := 102 * d + 3468 + j + 1) (by omega)
        rw [e2]; omega
  · have he : (e - 3468) / 102 < d := by
      by_cases hge : 7140 ≤ e
      · rw [bclk_reg hge] at h; exact h
      · omega
    obtain ⟨m, hm, hem, hmd⟩ := exists_step_before x (e - 3468) d hd1 hd2 he
    have hp := stepOf_pos hm
    have hpl := stepOf_plateau hm
    refine ⟨m + 3468, ?_, by omega, ?_⟩
    · unfold StepS; rw [if_neg hx, show m + 3468 - 3468 = m by omega]; exact hm
    · have e2 := bclk_reg (n := m + 3468 + 1) (by omega)
      rw [e2]; omega

/-- **(S-clock)** on slot `x`'s run. -/
theorem qrunB_clock (x : ℕ) : SClock (qrunB x) where
  clock_is_now k := by
    rw [qrunB_at', qrunB_clk]
    cases k with
    | zero =>
      show bclk 0 = Now (scB 0 x).2
      rw [scB_zero, bclk_pre (by decide)]; rfl
    | succ k => exact (nowB_after_step (isStepB x k)).symm
  stops_at_deadlines k d hd h := by
    have e1 : (System.qtheory (cW.slotCfg x)).t_dead = x + 1 := rfl
    have e2 : (System.qtheory (cW.slotCfg x)).t_path = x + 2 := rfl
    have e3 : (System.qtheory (cW.slotCfg x)).t_adopt = x + 3 := rfl
    have hd' : x + 1 ≤ d ∧ d ≤ x + 3 := by
      rcases hd with hd | hd | hd <;> rw [hd] <;> omega
    rw [qrunB_clk] at h ⊢
    obtain ⟨m, hm, hem, hmd⟩ := exists_step_beforeB x _ d hd'.1 hd'.2 h
    have hle : sidxB x k ≤ m := idx_le_of_isSub (projB x) ((slotLabel_iffB x m).2 hm) hem
    show bclk (sidxB x k + 1) ≤ d
    exact le_trans (bclk_le_of_le (by omega)) hmd

/-! ## (L-eager) -/

/-- The instance's next step after an index is no later than any of its
steps at or after it. -/
theorem sidx_le_of_step {x k m : ℕ} (hm : StepS x m) (hle : sentB x k ≤ m) : sidxB x k ≤ m :=
  idx_le_of_isSub (projB x) ((slotLabel_iffB x m).2 hm) hle

/-- An index that is itself a step of the instance is its next step. -/
theorem sidx_eq_of_step {x k : ℕ} (h : StepS x (sentB x k)) : sidxB x k = sentB x k :=
  le_antisymm (idx_le_of_isSub (projB x) ((slotLabel_iffB x _).2 h) le_rfl) ((projB x).entry_le_idx k)

/-- **(L-eager)** on slot `x`'s run: the clock moves between two of its
steps only before its trajectory starts, after every validator has halted,
or while a stalled slot is interrupted — and then to a time no later than
GST. -/
theorem qrunB_eager (x : ℕ) : LEager (qrunB x) := by
  intro k ⟨i, l, _, hl, ha, he⟩ hclk
  have h2 : sentB x k ≤ sidxB x k := (projB x).entry_le_idx k
  have hsucc : sentB x (k + 1) = sidxB x k + 1 := rfl
  rw [qrunB_clk, qrunB_clk, hsucc] at hclk
  rw [qrunB_at'] at he
  show bclk (sidxB x k + 1) ≤ 36
  -- A trajectory step at the entry index: no clock move there.
  have htraj : TrajSp x (sentB x k) → False := fun hj => by
    have hs : StepS x (sentB x k) := by
      unfold StepS; rw [if_pos (by unfold TrajSp at hj; omega)]; exact Or.inr hj
    rw [sidx_eq_of_step hs] at hclk
    obtain ⟨-, e2⟩ := nowSp_traj hj
    omega
  by_cases h1 : x < 33
  · rw [scB_st h1] at he
    by_cases h0 : locSt x (sentB x k) = 0
    · rw [h0] at he; exact absurd he (rule_disabled_start hl ha _)
    by_cases h84 : 84 ≤ locSt x (sentB x k)
    · exact absurd he (rule_disabled_end hl ha h84 _)
    by_cases h64 : locSt x (sentB x k) = 64
    · -- Interrupted: the next step is no later than the catch-up's first.
      have hle : sidxB x k ≤ 102 * x + 3775 := by
        by_cases hlt : sentB x k ≤ 102 * x + 3774
        · have hm : StepS x (102 * x + 3774) := by
            unfold StepS; rw [if_pos (by omega)]; left; unfold TickSp; right; left; omega
          exact le_trans (sidx_le_of_step hm hlt) (by omega)
        · have hm : StepS x (102 * x + 3775) := by
            unfold StepS; rw [if_pos (by omega)]; right; unfold TrajSp; omega
          have : sentB x k ≤ 102 * x + 3775 := by unfold locSt at h64; omega
          exact sidx_le_of_step hm this
      exact le_trans (bclk_le_of_le (show sidxB x k + 1 ≤ 102 * x + 3776 by omega))
        (by rw [bclk_mid (by omega) (by omega)])
    · exact (htraj (by unfold TrajSp; unfold locSt at h0 h84 h64; omega)).elim
  by_cases h2' : x < 36
  · rw [scB_dc (by omega) h2'] at he
    by_cases h0 : locDc x (sentB x k) = 0
    · rw [h0] at he; exact absurd he (drule_disabled_startX hl ha _)
    by_cases h72 : 72 ≤ locDc x (sentB x k)
    · exact absurd he (drule_disabled_endX hl ha h72 _)
    · exact (htraj (by unfold TrajSp; unfold locDc at h0 h72; omega)).elim
  · rw [scB_reg' (by omega)] at he
    by_cases h0 : loc x (sentB x k - 3468) = 0
    · rw [h0] at he; exact absurd he (rule_disabled_start hl ha _)
    by_cases h84 : 84 ≤ loc x (sentB x k - 3468)
    · exact absurd he (rule_disabled_end hl ha h84 _)
    exfalso
    have hst' : StepOf x (sentB x k - 3468) := Or.inr (by unfold loc at h0 h84; omega)
    have hs : StepS x (sentB x k) := by unfold StepS; rw [if_neg h2']; exact hst'
    rw [sidx_eq_of_step hs] at hclk
    have hp := stepOf_pos hst'
    have hpl := stepOf_plateau hst'
    rw [bclk_const (by omega)] at hclk
    omega

/-! ## (N-delivery) and (L-instant) -/

/-- **A message is delivered**, or its receipt disabled, within `Δ = 1` of
`max(τ, GST)`, at an index that comes before every index whose clock reads
`max(τ, GST) + 1` or later. The witness: a step `m` of the instance after
which every validator has halted, at a clock `c ≥ GST` such that a message
sent at clock `τ ≤ c` has `max(τ, GST) = c`. -/
theorem deliverB (x N m : ℕ) (hm : StepS x m) (hh : ∀ i, Halted (scB (m + 1) x).2 i)
    (hc : 36 ≤ bclk (m + 1))
    (hN : bclk (sentB x N) ≤ bclk (m + 1) → max (bclk (sentB x N)) 36 = bclk (m + 1))
    (held : S → Prop) (recv : L)
    (hoff : ∀ st, (∀ i, Halted st i) → ¬ Enabled (System.rts (cW.slotCfg x))
      (System.qtheory (cW.slotCfg x)) st recv) :
    ∃ n, DeliveryStep 1 (qrunB x) N held recv n ∧
      ∀ m', (qrunB x).ref N + 1 ≤ (qrunB x).clk m' → n ≤ m' := by
  set K := (slotC cW thG x).cover brun.toLRun m + 1 with hK
  have hidx : sidxB x (K - 1) = m := by
    rw [hK, Nat.add_sub_cancel]
    exact Component.Scheduled.idx_cover_of_isSub ((slotLabel_iffB x _).2 hm)
  have hent : sentB x K = m + 1 := by
    rw [show K = K - 1 + 1 by omega]
    show sidxB x (K - 1) + 1 = m + 1
    rw [hidx]
  have hKclk : (qrunB x).clk K = bclk (m + 1) := by rw [qrunB_clk, hent]
  have hhalt : ∀ n, K ≤ n → ∀ i, Halted ((qrunB x).at' n) i := by
    refine (qrunB x).toLRun.mono (P := fun st => ∀ i, Halted st i)
      (fun n h i => QChorus.local_halted.mono ((qrunB x).steps n) i (h i)) ?_
    intro i
    show Halted ((qrunB x).at' K) i
    rw [qrunB_at', hent]; exact hh i
  have href : (qrunB x).ref N = max ((qrunB x).clk N) 36 := rfl
  have hfin : ∀ n, (qrunB x).clk n = (qrunB x).ref N → ∀ m', (qrunB x).ref N + 1 ≤ (qrunB x).clk m' →
      n ≤ m' := fun n hn m' hm' => by
    by_contra hlt
    have := (qrunB x).clk_le_of_le (le_of_lt (not_le.mp hlt))
    omega
  by_cases hNK : N ≤ K
  · have hcN : (qrunB x).clk N ≤ (qrunB x).clk K := (qrunB x).clk_le_of_le hNK
    rw [hKclk, qrunB_clk] at hcN
    have hr : (qrunB x).ref N = bclk (m + 1) := by rw [href, qrunB_clk]; exact hN hcN
    refine ⟨K, ⟨hNK, by rw [hr, hKclk], by rw [hr, hKclk]; omega,
      Or.inr (hoff _ (hhalt K le_rfl))⟩, hfin K (by rw [hKclk, hr])⟩
  · have hcN : (qrunB x).clk K ≤ (qrunB x).clk N := (qrunB x).clk_le_of_le (by omega)
    have hr : (qrunB x).ref N = (qrunB x).clk N := by rw [href]; rw [hKclk] at hcN; omega
    refine ⟨N, ⟨le_rfl, by rw [hr], by rw [hr]; omega,
      Or.inr (hoff _ (hhalt N (by omega)))⟩, hfin N hr.symm⟩

/-- A message of a regular slot `x` is sent at clock `x` or later. -/
theorem sent_clkB {x N : ℕ} (hx : 36 ≤ x)
    (h : (∃ p R v, SentChunk ((qrunB x).at' N) p R v) ∨ (∃ s e, SentVote ((qrunB x).at' N) s e) ∨
      (∃ s f, SentPathVote ((qrunB x).at' N) s f) ∨ (∃ s y, SentFinalized ((qrunB x).at' N) s y)) :
    x ≤ bclk (sentB x N) := by
  rw [qrunB_at', scB_reg' hx] at h
  have h0 := sent_pos h
  unfold loc at h0
  have e2 := bclk_reg (n := sentB x N) (by omega)
  rw [e2]; omega

/-- **The delivery of a message of slot `x`**, at the step after which every
validator has halted: the last halt of a stalled slot at the catch-up, the
late proposal in a declined slot at the catch-up, the last halt of a
regular slot in its block. -/
theorem deliverB' (x N : ℕ)
    (hsent : (∃ p R v, SentChunk ((qrunB x).at' N) p R v) ∨ (∃ s e, SentVote ((qrunB x).at' N) s e) ∨
      (∃ s f, SentPathVote ((qrunB x).at' N) s f) ∨ (∃ s y, SentFinalized ((qrunB x).at' N) s y))
    (held : S → Prop) (recv : L)
    (hoff : ∀ st, (∀ i, Halted st i) → ¬ Enabled (System.rts (cW.slotCfg x))
      (System.qtheory (cW.slotCfg x)) st recv) :
    ∃ n, DeliveryStep 1 (qrunB x) N held recv n ∧
      ∀ m', (qrunB x).ref N + 1 ≤ (qrunB x).clk m' → n ≤ m' := by
  by_cases h1 : x < 33
  · refine deliverB x N (102 * x + 3794) ?_ (fun i => ?_) ?_ (fun hle => ?_) held recv hoff
    · unfold StepS; rw [if_pos (by omega)]; right; unfold TrajSp; omega
    · rw [scB_st h1]; rw [halted_qst]; unfold locSt; have := i.isLt; omega
    · rw [bclk_mid (n := 102 * x + 3794 + 1) (by omega) (by omega)]
    · rw [bclk_mid (n := 102 * x + 3794 + 1) (by omega) (by omega)] at hle ⊢; omega
  by_cases h2 : x < 36
  · refine deliverB x N (102 * x + 437) ?_ (fun i => ?_) ?_ (fun hle => ?_) held recv hoff
    · unfold StepS; rw [if_pos h2]; right; unfold TrajSp; omega
    · rw [scB_dc (by omega) h2]; rw [halted_dst]; unfold locDc; have := i.isLt; omega
    · rw [bclk_mid (n := 102 * x + 437 + 1) (by omega) (by omega)]
    · rw [bclk_mid (n := 102 * x + 437 + 1) (by omega) (by omega)] at hle ⊢; omega
  · have hx := sent_clkB (by omega) hsent
    refine deliverB x N (102 * x + 3560) ?_ (fun i => ?_) ?_ (fun hle => ?_) held recv hoff
    · unfold StepS; rw [if_neg h2, show 102 * x + 3560 - 3468 = 102 * x + 92 by omega]
      right; omega
    · rw [scB_reg' (by omega), show 102 * x + 3560 + 1 - 3468 = 102 * x + 93 by omega]
      rw [halted_qst]; unfold loc; have := i.isLt; omega
    · have e2 := bclk_reg (n := 102 * x + 3560 + 1) (by omega)
      rw [e2]; omega
    · have e2 := bclk_reg (n := 102 * x + 3560 + 1) (by omega)
      rw [e2] at hle ⊢; omega

/-- **(N-delivery)** on slot `x`'s run, at `Δ = 1`. -/
theorem qrunB_delivery (x : ℕ) : NDelivery 1 (qrunB x) where
  chunk N p i v _ _ h := (deliverB' x N (Or.inl ⟨p, i, v, h⟩) _ _ fun _ hh he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  vote N s e i _ _ h := (deliverB' x N (Or.inr (Or.inl ⟨s, e, h⟩)) _ _ fun _ hh he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  pathvote N s f i _ _ h := (deliverB' x N (Or.inr (Or.inr (Or.inl ⟨s, f, h⟩))) _ _
    fun _ hh he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  finalized N s y i _ _ h := (deliverB' x N (Or.inr (Or.inr (Or.inr ⟨s, y, h⟩))) _ _
    fun _ hh he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1

/-- **(L-instant)** on slot `x`'s run, at `Δ = 1`: the delivery step comes
before every step at clock `max(τ, GST) + 1` or later. -/
theorem qrunB_instant (x : ℕ) : LInstant 1 (qrunB x) where
  chunk_before_vote N p i v _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliverB' x N (Or.inl ⟨p, i, v, h⟩) _ _ fun _ hh he =>
      (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ _ hm => hle m hm⟩
  vote_before_entry N s e i _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliverB' x N (Or.inr (Or.inl ⟨s, e, h⟩)) _ _
      fun _ hh he => (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ hm => hle m hm⟩

/-! ## The fallback part, and the premises -/

/-- **The fallback part** on slot `x`'s run, for every set of fallback runs:
nobody inputs to Coda, so the premise asks nothing. -/
theorem qrunB_fallback (x : ℕ) (Adm : TimedRun (System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) ℕ
    (fbOf cW).init (fbOf cW).trans → Prop) : FbBoundedAdmissible (fb := fbOf cW) Adm (qrunB x) := by
  rintro ⟨n, i, a, -, hin⟩
  rw [qrunB_at'] at hin
  by_cases h1 : x < 33
  · rw [scB_st h1] at hin; exact absurd hin (no_input _ _ i a)
  by_cases h2 : x < 36
  · rw [scB_dc (by omega) h2] at hin; exact absurd hin (dno_input _ _ i a)
  · rw [scB_reg' (by omega)] at hin; exact absurd hin (no_input _ _ i a)

/-- **Every slot's instance meets its timing model on the backlog witness**,
the stalled and the declined slots included, with Coda's part admissible
for the bound (vacuously: Coda never receives an input). -/
theorem slotAdmissibleB : SlotAdmissible 1 brun := fun x _ =>
  ⟨projB x, x, qrunB x, contract_eqB x,
    ⟨qrunB_delivery x, qrunB_eager x, qrunB_clock x, qrunB_fallback x _⟩⟩

/-- **(L-instant) on every slot's instance**, timely or not. -/
theorem lInstantTimelyB : LInstantTimely 1 brun := fun s _ _ =>
  ⟨projB s, s, qrunB s, contract_eqB s, qrunB_instant s⟩

end Composed.Witness.Backlog

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Backlog.slotAdmissibleB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.slotAdmissibleB

/--
info: 'Composed.Witness.Backlog.lInstantTimelyB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.lInstantTimelyB
