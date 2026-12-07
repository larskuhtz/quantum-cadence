import QuantumCadence.Composed.WitnessStall.Slot0
import QuantumCadence.Composed.Witness.Run

/-! # Composed.Witness.Stall.Run — the stall witness's schedule, states and labels

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage W1.
One run of the whole composed system (the glue at the gate and, for every
slot, Quantum Chorus over Coda) with a stall before GST in which every
correct validator declines a slot.

## The configuration

The composed witness's ([Witness/Run.lean](../Witness/Run.lean)): `cW` and
`thG`. Four validators, nobody Byzantine (the concrete quorum system at
`f = 1`); validator 0 proposes in every slot; `Δ = τ = 1`; slot `s` starts
at `s`, its deadline `D_s` is `s + 1`; the gate is `B = 33` slots wide,
`Λ = 32`. **GST is `2`.**

## The run

The run's clock (`sclk`) reads `0` at index `0`, `1` on indices `1–203`,
and `t` on the plateau `t ≥ 2` (indices `102t … 102t + 101`).

* **The stall, index 0 (clock 0).** Slot 0 starts at time `0`, and every
  validator's opening of it is enabled; the gate opens nothing, and the
  clock moves to `1`. Before GST that is allowed ((O-eager), (G-eager)).
* **The decline and the catch-up, indices 1–101 (clock 1).**
  * `1` — slot 0's instance ticks to `1`: its deadline `D_0 = 1` has passed;
  * `2–5` — each validator's handler `on_deadline` declines slot 0, which it
    has not opened, at `D_0 = 1 < GST`;
  * `6–73` — slot 0's empty outcome ([Slot0.lean](Slot0.lean)): every
    validator receives the decline votes, finalizes the empty meta-block on
    the fast path, and halts while it has only declined;
  * `74–77` — the gate opens slot 0 at each validator (late);
  * `78` — validator 0's `on_propose`: it proposes in slot 0, halted;
    `79–81` — validators 1–3's `on_open`: they participate, halted;
  * `82–85` — each validator completes slot 0 at the gate (`on_halt`);
  * `86–89` — each validator appends slot 0's empty meta-block to its log;
  * `90–101` — the gate's `tick` in place.
* **From index 102 on**, the composed witness's run, index for index
  ([Witness/Run.lean](../Witness/Run.lean)): plateau `t` opens slot `t` at
  its starting time and runs its fast path, the earlier slots' instances
  tick at their deadlines and the dovetailed one ticks. Only slot 0's
  instance differs: it is in the declined trajectory's final state, and its
  ticks (at its deadlines `2`, `3` and at the dovetail) move only its
  clock.

Slots from 1 on are those of the composed witness, unchanged: their
schedule (`StepOf`, `TickOf`), clocks (`nowOf`), positions (`loc`) and
states (`scAt`) are reused. -/

namespace Composed.Witness.Stall

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Witness.nsetW := rfl

/-! ## The clock -/

/-- **The run's clock at index `n`**: `0` at index 0, `1` on indices
`1–203`, the plateau `n / 102` from index 204 on. -/
def sclk (n : ℕ) : ℕ := if n = 0 then 0 else max 1 (n / 102)

theorem sclk_zero : sclk 0 = 0 := rfl

theorem sclk_pos {n : ℕ} (h : 1 ≤ n) (h2 : n < 204) : sclk n = 1 := by
  unfold sclk; rw [if_neg (by omega)]; omega

theorem sclk_of_ge {n : ℕ} (h : 102 ≤ n) : sclk n = n / 102 := by
  unfold sclk; rw [if_neg (by omega)]; omega

theorem sclk_le_of_le {m n : ℕ} (h : m ≤ n) : sclk m ≤ sclk n := by
  unfold sclk
  by_cases hm : m = 0
  · rw [if_pos hm]; exact Nat.zero_le _
  · rw [if_neg hm, if_neg (by omega)]
    exact max_le_max le_rfl (Nat.div_le_div_right h)

theorem sclk_mono (n : ℕ) : sclk n ≤ sclk (n + 1) := sclk_le_of_le (Nat.le_succ n)

/-- The clock moves by at most one per step. -/
theorem sclk_succ_le (n : ℕ) : sclk (n + 1) ≤ sclk n + 1 := by
  unfold sclk
  have : (n + 1) / 102 ≤ n / 102 + 1 := by omega
  by_cases hn : n = 0
  · subst hn; decide
  · rw [if_neg (by omega), if_neg hn]
    exact max_le (by omega) (le_trans this (Nat.add_le_add_right (le_max_right _ _) 1))

/-- The clock moves only at index 0 and at the last position of a plateau
from plateau 1 on. -/
theorem sclk_move {n : ℕ} (h : sclk n < sclk (n + 1)) : n = 0 ∨ (102 ≤ n ∧ n % 102 = 101) := by
  by_cases hn : n = 0
  · exact Or.inl hn
  · right
    have e1 : sclk n = max 1 (n / 102) := by unfold sclk; rw [if_neg hn]
    have e2 : sclk (n + 1) = max 1 ((n + 1) / 102) := by unfold sclk; rw [if_neg (by omega)]
    rw [e1, e2] at h
    have h0 := le_max_left 1 (n / 102)
    have h1 := le_max_right 1 (n / 102)
    rcases le_total 1 ((n + 1) / 102) with h3 | h3
    · rw [max_eq_right h3] at h; omega
    · rw [max_eq_left h3] at h; omega

/-! ## Slot 0's schedule -/

/-- **Slot 0's instance ticks at index `n`**: at index 1, to its deadline
`1`, and from index 102 on where the composed witness ticks slot 0. -/
def Tick0 (n : ℕ) : Prop := n = 1 ∨ (102 ≤ n ∧ TickOf 0 n)

instance (n : ℕ) : Decidable (Tick0 n) := by unfold Tick0; infer_instance

/-- **Slot 0's instance steps at index `n`**: a tick, or a step of its
trajectory (indices 2–73 and 78–81). -/
def Step0 (n : ℕ) : Prop := Tick0 n ∨ (2 ≤ n ∧ n ≤ 73) ∨ (78 ≤ n ∧ n ≤ 81)

instance (n : ℕ) : Decidable (Step0 n) := by unfold Step0; infer_instance

/-- **Slot `y`'s instance steps at index `n`**: slot 0's schedule, or the
composed witness's for every other slot. -/
def StepS (y n : ℕ) : Prop := if y = 0 then Step0 n else StepOf y n

instance (y n : ℕ) : Decidable (StepS y n) := by unfold StepS; infer_instance

/-- **Slot 0's clock at index `n`**: `0` up to its first tick, `1` from it,
then the composed witness's clock of slot 0 once that passes `1`. -/
def now0 (n : ℕ) : ℕ := if n ≤ 1 then 0 else max 1 (nowOf 0 n)

/-- **Slot 0's position in its trajectory at index `n`**: the number of
its trajectory's steps before `n`. -/
def loc0 (n : ℕ) : ℕ := if n ≤ 74 then n - 2 else if n ≤ 78 then 72 else min 76 (n - 6)

/-! ## The states -/

/-- The composed system's slot states. -/
abbrev SC := SCState (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ

/-- **Slot `y`'s instance at index `n`**: slot 0 on its declined trajectory,
every other slot as in the composed witness. -/
def scS (n y : ℕ) : SC := if y = 0 then (0, dst (loc0 n) (now0 n)) else scAt n y

/-- The index after which `i` has opened slot `s`. -/
def openAt (s : ℕ) (i : Fin 4) : ℕ := if s = 0 then 74 + i.val else s * 102 + 4 + i.val

/-- The index after which `i` has completed slot `s`. -/
def doneAt (s : ℕ) (i : Fin 4) : ℕ := if s = 0 then 82 + i.val else s * 102 + 93 + i.val

/-- The index after which `i` has appended slot `s`. -/
def appAt (s : ℕ) (i : Fin 4) : ℕ := if s = 0 then 86 + i.val else s * 102 + 97 + i.val

/-- Slot `s`'s meta-block: empty for slot 0, `X` for every other slot. -/
def blk (s : ℕ) : Block Unit Unit := if s = 0 then WitnessDecline.X0 else QChorus.Witness.X

/-- **The gate's state at index `n`.** -/
def sgate (n : ℕ) : OS where
  now := sclk n
  local_opened i s := decide (openAt s i < n)
  local_completed i s := decide (doneAt s i < n)

/-- **The composed state at index `n`.** -/
def sgs (n : ℕ) : GS where
  os := sgate n
  sc_state y := scS n y
  local_appended i s v := decide (v = blk s ∧ appAt s i < n)

/-! ## The labels -/

/-- **The gate's label at index `n`**: the openings, the completions, and a
`tick` to the next index's clock everywhere else. -/
def sclbl (n : ℕ) : OL :=
  if 74 ≤ n ∧ n ≤ 77 then .open_slot (nd (n - 74)) 0
  else if 102 ≤ n ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7 then .open_slot (nd (n % 102 - 4)) (n / 102)
  else if 82 ≤ n ∧ n ≤ 85 then .complete_slot (nd (n - 82)) 0
  else if 102 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96 then .complete_slot (nd (n % 102 - 93)) (n / 102)
  else .tick (sclk (n + 1))

/-- **Slot 0's label at index `n`**, at its steps: a `tick`, or its
trajectory's step. -/
def qlbl0 (n : ℕ) : L := if Tick0 n then .tick (now0 (n + 1)) else dlbl (loc0 n)

/-- **Slot `y`'s label at index `n`**, at its steps. -/
def qlblS (y n : ℕ) : L := if y = 0 then qlbl0 n else qlbl y n

/-- **The composed label at index `n`.** -/
def sglbl (n : ℕ) : GL :=
  if n < 102 then
    if n = 1 ∨ (6 ≤ n ∧ n ≤ 73) then .sc_step 0 (scS (n + 1) 0)
    else if 2 ≤ n ∧ n ≤ 5 then .on_deadline (nd (n - 2)) 0 (scS (n + 1) 0)
    else if n = 78 then .on_propose 0 0 (some ()) (scS (n + 1) 0)
    else if 79 ≤ n ∧ n ≤ 81 then .on_open (nd (n - 78)) 0 (scS (n + 1) 0)
    else if 82 ≤ n ∧ n ≤ 85 then .on_halt (nd (n - 82)) 0 (sgate (n + 1))
    else if 86 ≤ n ∧ n ≤ 89 then .append (nd (n - 86)) 0 WitnessDecline.X0
    else .orch_step (sgate (n + 1))
  else
    if n % 102 = 0 ∧ 3 ≤ n / 102 then .sc_step (n / 102 - 3) (scS (n + 1) (n / 102 - 3))
    else if n % 102 = 1 ∧ 2 ≤ n / 102 then .sc_step (n / 102 - 2) (scS (n + 1) (n / 102 - 2))
    else if n % 102 = 2 then .sc_step (n / 102 - 1) (scS (n + 1) (n / 102 - 1))
    else if n % 102 = 3 ∧ dv (n / 102) + 4 ≤ n / 102 then
      .sc_step (dv (n / 102)) (scS (n + 1) (dv (n / 102)))
    else if n % 102 = 8 then .sc_step (n / 102) (scS (n + 1) (n / 102))
    else if n % 102 = 9 then .on_propose 0 (n / 102) (some ()) (scS (n + 1) (n / 102))
    else if 10 ≤ n % 102 ∧ n % 102 ≤ 12 then
      .on_open (nd (n % 102 - 9)) (n / 102) (scS (n + 1) (n / 102))
    else if 13 ≤ n % 102 ∧ n % 102 ≤ 92 then .sc_step (n / 102) (scS (n + 1) (n / 102))
    else if 93 ≤ n % 102 ∧ n % 102 ≤ 96 then .on_halt (nd (n % 102 - 93)) (n / 102) (sgate (n + 1))
    else if 97 ≤ n % 102 ∧ n % 102 ≤ 100 then
      .append (nd (n % 102 - 97)) (n / 102) QChorus.Witness.X
    else .orch_step (sgate (n + 1))

/-! ## Arithmetic of the schedule -/

/-- Slot 0's schedule from index 102 on is the composed witness's. -/
theorem step0_iff_of_ge {n : ℕ} (h : 102 ≤ n) : Step0 n ↔ StepOf 0 n := by
  unfold Step0 Tick0 StepOf TickOf; omega

/-- Before index 102 no slot but slot 0 steps. -/
theorem stepOf_ge {y n : ℕ} (hy : y ≠ 0) (h : StepOf y n) : 102 ≤ n := by
  unfold StepOf TickOf at h; omega

/-- From index 102 on, the schedule is the composed witness's. -/
theorem stepS_iff_of_ge {y n : ℕ} (h : 102 ≤ n) : StepS y n ↔ StepOf y n := by
  unfold StepS
  split_ifs with hy
  · subst hy; exact step0_iff_of_ge h
  · exact Iff.rfl

/-- At most one instance steps at an index. -/
theorem stepS_unique {y z n : ℕ} (hy : StepS y n) (hz : StepS z n) : y = z := by
  by_cases hn : 102 ≤ n
  · exact stepOf_unique ((stepS_iff_of_ge hn).1 hy) ((stepS_iff_of_ge hn).1 hz)
  · unfold StepS at hy hz
    split_ifs at hy hz with h1 h2 h2
    · rw [h1, h2]
    · exact absurd (stepOf_ge h2 hz) hn
    · exact absurd (stepOf_ge h1 hy) hn
    · exact absurd (stepOf_ge h1 hy) hn

/-- No instance steps at the last position of a plateau, nor at index 0. -/
theorem stepS_pos {y n : ℕ} (h : StepS y n) : 1 ≤ n ∧ n % 102 ≤ 92 := by
  unfold StepS at h
  split_ifs at h with hy
  · unfold Step0 Tick0 TickOf at h; omega
  · unfold StepOf TickOf at h; omega

theorem now0_le (n : ℕ) : now0 n ≤ sclk n := by
  unfold now0 sclk
  have := nowOf_le 0 n
  split_ifs <;> omega

/-- **After a step of slot 0's instance, its clock is the run's.** -/
theorem now0_after_step {n : ℕ} (h : Step0 n) : now0 (n + 1) = sclk (n + 1) := by
  have hle := nowOf_le 0 (n + 1)
  by_cases hn : 102 ≤ n
  · have hs : StepOf 0 n := (step0_iff_of_ge hn).1 h
    have := nowOf_after_step hs
    have hp := stepOf_pos hs
    unfold now0; rw [if_neg (by omega), sclk_of_ge (by omega), this]; omega
  · unfold Step0 Tick0 at h
    unfold now0; rw [if_neg (by omega), sclk_pos (by omega) (by omega)]
    omega

/-- Where slot 0's instance does not tick, its clock does not move. -/
theorem now0_frame {n : ℕ} (h : ¬ Tick0 n) : now0 (n + 1) = now0 n := by
  by_cases hn : 102 ≤ n
  · have ht : ¬ TickOf 0 n := fun ht => h (Or.inr ⟨hn, ht⟩)
    unfold now0
    rw [if_neg (by omega), if_neg (by omega), nowOf_succ, if_neg ht]
  · have h1 : n ≠ 1 := fun e => h (Or.inl e)
    have hle := nowOf_le 0 (n + 1)
    have hle' := nowOf_le 0 n
    unfold now0
    split_ifs <;> omega

/-- Slot 0's clock never decreases. -/
theorem now0_mono (n : ℕ) : now0 n ≤ now0 (n + 1) := by
  by_cases ht : Tick0 n
  · rw [now0_after_step (Or.inl ht)]
    exact le_trans (now0_le n) (sclk_mono n)
  · rw [now0_frame ht]

/-- Where slot 0's instance takes no trajectory step, its position does not
move. -/
theorem loc0_frame {n : ℕ} (h : ¬ ((2 ≤ n ∧ n ≤ 73) ∨ (78 ≤ n ∧ n ≤ 81))) :
    loc0 (n + 1) = loc0 n := by
  unfold loc0; split_ifs <;> omega

/-- At a trajectory step slot 0's position moves by one. -/
theorem loc0_step {n : ℕ} (h : (2 ≤ n ∧ n ≤ 73) ∨ (78 ≤ n ∧ n ≤ 81)) :
    loc0 (n + 1) = loc0 n + 1 ∧ loc0 n < 76 := by
  unfold loc0; split_ifs <;> omega

/-- Where an instance does not step, its state does not change. -/
theorem scS_frame {y n : ℕ} (h : ¬ StepS y n) : scS (n + 1) y = scS n y := by
  unfold StepS at h
  unfold scS
  split_ifs at h ⊢ with hy
  · have h1 : ¬ Tick0 n := fun ht => h (Or.inl ht)
    have h2 : ¬ ((2 ≤ n ∧ n ≤ 73) ∨ (78 ≤ n ∧ n ≤ 81)) := fun ht => h (Or.inr ht)
    rw [now0_frame h1, loc0_frame h2]
  · exact scAt_frame h

/-- The gate's state changes only at the openings, completions and clock
moves. -/
theorem sgate_frame {n : ℕ} (h1 : ¬ (74 ≤ n ∧ n ≤ 77)) (h2 : ¬ (82 ≤ n ∧ n ≤ 85))
    (h3 : ¬ (102 ≤ n ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7)) (h4 : ¬ (102 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96))
    (h5 : sclk (n + 1) = sclk n) : sgate (n + 1) = sgate n := by
  simp only [sgate, Gate.State.mk.injEq]
  refine ⟨h5, ?_, ?_⟩ <;>
    (funext i s; simp only [decide_eq_decide, openAt, doneAt]; have := i.isLt; split_ifs <;> omega)

end Composed.Witness.Stall

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Stall.now0_after_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.now0_after_step
