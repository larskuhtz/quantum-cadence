import QuantumCadence.Composed.WitnessBacklog.Trajectories
import QuantumCadence.Composed.Witness.Run

/-! # Composed.Witness.Backlog.Run — the backlog witness's schedule, states and labels

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R1.
One run of the whole composed system (the glue at the gate and, for every
slot, Quantum Chorus over Coda) in which the gate stalls before GST over its
full width, so that the slots beyond it are declined, and opens the backlog
at GST.

## The configuration

The composed witness's ([Witness/Run.lean](../Witness/Run.lean)): `cW` and
`thG`. Four validators, nobody Byzantine (the concrete quorum system at
`f = 1`); validator 0 proposes in every slot; `Δ = τ = 1`; slot `s` starts
at `s`, its deadline `D_s` is `s + 1`; the gate is `B = 33` slots wide,
`Λ = 32`. **GST is `36`.**

## The run

The indices fall into blocks of 102. The run's clock (`bclk`) reads `b` on
block `b ≤ 36`, `36` on blocks `36–69`, and `b − 34` on block `b ≥ 69`.

* **Blocks 0–32, clocks 0–32: the stalled slots.** In block `y` the
  validators open slot `y` at its starting time, and its instance runs the
  composed witness's fast path up to its step 63 (positions 8–72): every
  validator has fast-finalized `X` and sent its `Finalized` message; each
  validator appends `X` to its log (97–100). No `Finalized` message is
  received before GST, so nobody halts, and the gate is never told that
  slot `y` is complete. Positions 0–2 tick the slots whose deadlines
  `D, D + Δ, D + 2Δ` the clock reaches.
* **Block 33, clock 33: the gate's width blocks.** Slot 33 starts, but
  every validator has 33 opened and uncompleted slots, slot 0 among them,
  which is 33 slots behind slot 33: the opening is disabled.
* **Blocks 34–36, clocks 34–36: the declines.** In block `s + 1` the
  deadline `D_s = s + 1` of slot `s ∈ {33, 34, 35}` has passed with `s` not
  opened: each validator's `on_deadline` declines it (positions 4–7), the
  instance runs the stall witness's empty outcome (8–75: decline votes, fast
  path for `⊥`, `Finalized`, every validator halts while it has only
  declined) and each validator appends the empty meta-block (97–100).
  Slots 33 and 34 are declined before GST, slot 35 at GST.
* **Blocks 37–69, clock 36: the catch-up.** Block `37 + y` resumes the
  stalled slot `y`: its instance ticks to `36` (position 0), every
  validator receives the `Finalized` messages and halts (1–20), and each
  validator completes `y` at the gate (21–24). In blocks 37–39, slot
  `s = y + 33`, now no longer held behind the gate, is opened by each
  validator (25–28), the halted declined instance gets its late `propose`
  and `participate` (29–32), and each validator completes it (33–36).
* **From block 70 on, clock `≥ 36`: the composed witness's run**, shifted
  by 34 blocks (`3468` indices): composed index `n` is the composed
  witness's index `n − 3468`, so block `b` is its plateau `b − 34`, from
  plateau 36 on. Slot `t ≥ 36` is opened at its starting time `t` and
  finalized on the fast path within it; the stalled and the declined slots
  only tick (at their remaining deadlines and at the dovetail).

The regular slots `y ≥ 36` reuse the composed witness's schedule
(`StepOf`, `TickOf`), clock (`nowOf`), position (`loc`) and states
(`scAt`) at the shifted index. -/

namespace Composed.Witness.Backlog

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness.Stall (dst dlbl)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Witness.nsetW := rfl

/-! ## The clock -/

/-- **The run's clock at index `n`**: the block on blocks 0–35, `36 = GST`
on blocks 36–69, the shifted plateau `(n − 3468) / 102` from block 69 on.
Irreducible: its value at an index is read through `bclk_pre`, `bclk_mid`,
`bclk_reg`, never by unfolding it during unification. -/
@[irreducible] def bclk (n : ℕ) : ℕ := if n < 3672 then n / 102 else if n < 7140 then 36 else (n - 3468) / 102

theorem bclk_pre {n : ℕ} (h : n < 3672) : bclk n = n / 102 := by unfold bclk; rw [if_pos h]

theorem bclk_mid {n : ℕ} (h1 : 3672 ≤ n) (h2 : n < 7140) : bclk n = 36 := by
  unfold bclk; rw [if_neg (by omega), if_pos h2]

theorem bclk_reg {n : ℕ} (h : 7140 ≤ n) : bclk n = (n - 3468) / 102 := by
  unfold bclk; rw [if_neg (by omega), if_neg (by omega)]

/-- The clock reads at most the block, and at least the block less 34. -/
theorem bclk_bounds (n : ℕ) : n / 102 - 34 ≤ bclk n ∧ bclk n ≤ n / 102 := by
  unfold bclk; split_ifs <;> omega

theorem bclk_le_of_le {m n : ℕ} (h : m ≤ n) : bclk m ≤ bclk n := by
  unfold bclk; split_ifs <;> omega

theorem bclk_mono (n : ℕ) : bclk n ≤ bclk (n + 1) := bclk_le_of_le (Nat.le_succ n)

/-- The clock moves by at most one per step. -/
theorem bclk_succ_le (n : ℕ) : bclk (n + 1) ≤ bclk n + 1 := by
  unfold bclk; split_ifs <;> omega

/-- The clock moves only at the last position of a block, before block 36
or from block 69 on. -/
theorem bclk_move {n : ℕ} (h : bclk n < bclk (n + 1)) :
    n % 102 = 101 ∧ (n < 3672 ∨ 7140 ≤ n) := by
  unfold bclk at h; split_ifs at h <;> omega

/-- Before index 3672 the clock is before GST. -/
theorem bclk_lt_gst {n : ℕ} (h : n < 3672) : bclk n < 36 := by
  rw [bclk_pre h]; omega

/-! ## The schedule of the stalled and the declined slots -/

/-- **A stalled or declined slot `y < 36` ticks at index `n`**: before the
catch-up, at positions 0–2 of the block whose clock is one of its
deadlines, and a stalled slot at position 8 of its starting block; in the
catch-up, a stalled slot at position 0 of its block; from block 69 on,
where the composed witness ticks it. -/
def TickSp (y n : ℕ) : Prop :=
  (n < 3774 ∧ ((n % 102 ≤ 2 ∧ y + 3 = n / 102 + n % 102) ∨ (n % 102 = 8 ∧ y = n / 102 ∧ y < 33))) ∨
    (3774 ≤ n ∧ n < 7140 ∧ n % 102 = 0 ∧ y + 37 = n / 102) ∨
    (7140 ≤ n ∧ TickOf y (n - 3468))

instance (y n : ℕ) : Decidable (TickSp y n) := by unfold TickSp; infer_instance

/-- **A stalled or declined slot `y` takes a step of its trajectory at
index `n`**: a stalled slot at positions 9–72 of its starting block and
1–20 of its catch-up block; a declined slot at positions 4–75 of the block
of its deadline and 29–32 of its catch-up block. -/
def TrajSp (y n : ℕ) : Prop :=
  (y < 33 ∧ n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 72) ∨
    (33 ≤ y ∧ y < 36 ∧ n / 102 = y + 1 ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 75) ∨
    (y < 33 ∧ n / 102 = y + 37 ∧ 1 ≤ n % 102 ∧ n % 102 ≤ 20) ∨
    (33 ≤ y ∧ y < 36 ∧ n / 102 = y + 4 ∧ 29 ≤ n % 102 ∧ n % 102 ≤ 32)

instance (y n : ℕ) : Decidable (TrajSp y n) := by unfold TrajSp; infer_instance

/-- **Slot `y`'s instance steps at index `n`**: for a stalled or declined
slot a tick or a trajectory step; for a regular slot `y ≥ 36` the composed
witness's schedule at the shifted index. -/
def StepS (y n : ℕ) : Prop := if y < 36 then TickSp y n ∨ TrajSp y n else StepOf y (n - 3468)

instance (y n : ℕ) : Decidable (StepS y n) := by unfold StepS; infer_instance

/-- **A stalled or declined slot's clock at index `n`**: the run's clock
after its last tick before `n`, `0` before its first. -/
def nowSp (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if TickSp y n then bclk (n + 1) else nowSp y n

/-- **A stalled slot's position in its trajectory at index `n`**: steps
0–63 in its starting block, 64–83 in its catch-up block. -/
def locSt (y n : ℕ) : ℕ := min 64 (n - (102 * y + 9)) + min 20 (n - (102 * y + 3775))

/-- **A declined slot's position in its trajectory at index `n`**: steps
0–71 in the block of its deadline, 72–75 in its catch-up block. -/
def locDc (y n : ℕ) : ℕ := min 72 (n - (102 * y + 106)) + min 4 (n - (102 * y + 437))

/-! ## The states -/

/-- The composed system's slot states. -/
abbrev SC := SCState (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ

/-- **Slot `y`'s instance at index `n`**: a stalled slot on the interrupted
fast path, a declined slot on the declined trajectory, a regular slot as in
the composed witness at the shifted index. -/
def scB (n y : ℕ) : SC :=
  if y < 33 then (y, qst (locSt y n) (nowSp y n))
  else if y < 36 then (y, dst (locDc y n) (nowSp y n))
  else scAt (n - 3468) y

/-- The index after which `i` has opened slot `s`. -/
def openAt (s : ℕ) (i : Fin 4) : ℕ :=
  if s < 33 then 102 * s + 4 + i.val else if s < 36 then 102 * s + 433 + i.val
  else 102 * s + 3472 + i.val

/-- The index after which `i` has completed slot `s`. -/
def doneAt (s : ℕ) (i : Fin 4) : ℕ :=
  if s < 33 then 102 * s + 3795 + i.val else if s < 36 then 102 * s + 441 + i.val
  else 102 * s + 3561 + i.val

/-- The index after which `i` has appended slot `s`. -/
def appAt (s : ℕ) (i : Fin 4) : ℕ :=
  if s < 33 then 102 * s + 97 + i.val else if s < 36 then 102 * s + 199 + i.val
  else 102 * s + 3565 + i.val

/-- Slot `s`'s meta-block: empty for the declined slots 33–35, `X` for
every other slot. -/
def blkB (s : ℕ) : Block Unit Unit :=
  if 33 ≤ s ∧ s < 36 then WitnessDecline.X0 else QChorus.Witness.X

/-- **The gate's state at index `n`.** -/
def bgate (n : ℕ) : OS where
  now := bclk n
  local_opened i s := decide (openAt s i < n)
  local_completed i s := decide (doneAt s i < n)

/-- **The composed state at index `n`.** -/
def bgs (n : ℕ) : GS where
  os := bgate n
  sc_state y := scB n y
  local_appended i s v := decide (v = blkB s ∧ appAt s i < n)

/-! ## The labels -/

/-- **The gate's label at index `n`**: the openings, the completions, and a
`tick` to the next index's clock everywhere else. Irreducible, like `bclk`:
it is read by unfolding it in proofs, never during unification. -/
@[irreducible] def bclbl (n : ℕ) : OL :=
  if n < 3366 ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7 then .open_slot (nd (n % 102 - 4)) (n / 102)
  else if 3774 ≤ n ∧ n < 4080 ∧ 25 ≤ n % 102 ∧ n % 102 ≤ 28 then
    .open_slot (nd (n % 102 - 25)) (n / 102 - 4)
  else if 7140 ≤ n ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7 then .open_slot (nd (n % 102 - 4)) (n / 102 - 34)
  else if 3774 ≤ n ∧ n < 7140 ∧ 21 ≤ n % 102 ∧ n % 102 ≤ 24 then
    .complete_slot (nd (n % 102 - 21)) (n / 102 - 37)
  else if 3774 ≤ n ∧ n < 4080 ∧ 33 ≤ n % 102 ∧ n % 102 ≤ 36 then
    .complete_slot (nd (n % 102 - 33)) (n / 102 - 4)
  else if 7140 ≤ n ∧ 93 ≤ n % 102 ∧ n % 102 ≤ 96 then
    .complete_slot (nd (n % 102 - 93)) (n / 102 - 34)
  else .tick (bclk (n + 1))

/-- **Slot `y`'s label at index `n`**, at its steps: a `tick`, or its
trajectory's step. -/
def qlblB (y n : ℕ) : L :=
  if y < 33 then (if TickSp y n then .tick (bclk (n + 1)) else QChorus.Witness.lblAt (locSt y n))
  else if y < 36 then (if TickSp y n then .tick (bclk (n + 1)) else dlbl (locDc y n))
  else qlbl y (n - 3468)

/-- **The composed label at index `n`.** Irreducible, like `bclk`. -/
@[irreducible] def bglbl (n : ℕ) : GL :=
  if n < 3774 then
    if n % 102 ≤ 2 ∧ 3 ≤ n / 102 + n % 102 then
      .sc_step (n / 102 + n % 102 - 3) (scB (n + 1) (n / 102 + n % 102 - 3))
    else if n < 3366 ∧ n % 102 = 8 then .sc_step (n / 102) (scB (n + 1) (n / 102))
    else if n < 3366 ∧ n % 102 = 9 then .on_propose 0 (n / 102) (some ()) (scB (n + 1) (n / 102))
    else if n < 3366 ∧ 10 ≤ n % 102 ∧ n % 102 ≤ 12 then
      .on_open (nd (n % 102 - 9)) (n / 102) (scB (n + 1) (n / 102))
    else if n < 3366 ∧ 13 ≤ n % 102 ∧ n % 102 ≤ 72 then .sc_step (n / 102) (scB (n + 1) (n / 102))
    else if n < 3366 ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100 then
      .append (nd (n % 102 - 97)) (n / 102) QChorus.Witness.X
    else if 3468 ≤ n ∧ 4 ≤ n % 102 ∧ n % 102 ≤ 7 then
      .on_deadline (nd (n % 102 - 4)) (n / 102 - 1) (scB (n + 1) (n / 102 - 1))
    else if 3468 ≤ n ∧ 8 ≤ n % 102 ∧ n % 102 ≤ 75 then
      .sc_step (n / 102 - 1) (scB (n + 1) (n / 102 - 1))
    else if 3468 ≤ n ∧ 97 ≤ n % 102 ∧ n % 102 ≤ 100 then
      .append (nd (n % 102 - 97)) (n / 102 - 1) WitnessDecline.X0
    else .orch_step (bgate (n + 1))
  else if n < 7140 then
    if n % 102 ≤ 20 then .sc_step (n / 102 - 37) (scB (n + 1) (n / 102 - 37))
    else if 21 ≤ n % 102 ∧ n % 102 ≤ 24 then
      .on_halt (nd (n % 102 - 21)) (n / 102 - 37) (bgate (n + 1))
    else if n < 4080 ∧ n % 102 = 29 then
      .on_propose 0 (n / 102 - 4) (some ()) (scB (n + 1) (n / 102 - 4))
    else if n < 4080 ∧ 30 ≤ n % 102 ∧ n % 102 ≤ 32 then
      .on_open (nd (n % 102 - 29)) (n / 102 - 4) (scB (n + 1) (n / 102 - 4))
    else if n < 4080 ∧ 33 ≤ n % 102 ∧ n % 102 ≤ 36 then
      .on_halt (nd (n % 102 - 33)) (n / 102 - 4) (bgate (n + 1))
    else .orch_step (bgate (n + 1))
  else
    if n % 102 = 0 then .sc_step (n / 102 - 37) (scB (n + 1) (n / 102 - 37))
    else if n % 102 = 1 then .sc_step (n / 102 - 36) (scB (n + 1) (n / 102 - 36))
    else if n % 102 = 2 then .sc_step (n / 102 - 35) (scB (n + 1) (n / 102 - 35))
    else if n % 102 = 3 ∧ dv (n / 102 - 34) + 4 ≤ n / 102 - 34 then
      .sc_step (dv (n / 102 - 34)) (scB (n + 1) (dv (n / 102 - 34)))
    else if n % 102 = 8 then .sc_step (n / 102 - 34) (scB (n + 1) (n / 102 - 34))
    else if n % 102 = 9 then .on_propose 0 (n / 102 - 34) (some ()) (scB (n + 1) (n / 102 - 34))
    else if 10 ≤ n % 102 ∧ n % 102 ≤ 12 then
      .on_open (nd (n % 102 - 9)) (n / 102 - 34) (scB (n + 1) (n / 102 - 34))
    else if 13 ≤ n % 102 ∧ n % 102 ≤ 92 then .sc_step (n / 102 - 34) (scB (n + 1) (n / 102 - 34))
    else if 93 ≤ n % 102 ∧ n % 102 ≤ 96 then
      .on_halt (nd (n % 102 - 93)) (n / 102 - 34) (bgate (n + 1))
    else if 97 ≤ n % 102 ∧ n % 102 ≤ 100 then
      .append (nd (n % 102 - 97)) (n / 102 - 34) QChorus.Witness.X
    else .orch_step (bgate (n + 1))

/-! ## Arithmetic of the schedule -/

/-- From block 70 on, every slot steps where the composed witness steps it
at the shifted index. -/
theorem stepS_iff_reg {y n : ℕ} (h : 7140 ≤ n) : StepS y n ↔ StepOf y (n - 3468) := by
  unfold StepS
  split_ifs with hy
  · unfold TickSp TrajSp StepOf TickOf; constructor
    · intro h'; left; omega
    · intro h'; left; right; right; refine ⟨h, ?_⟩; omega
  · exact Iff.rfl

/-- Before block 70 only the stalled and the declined slots step. -/
theorem lt_of_stepS {y n : ℕ} (h : n < 7140) (hs : StepS y n) : y < 36 := by
  unfold StepS at hs
  split_ifs at hs with hy
  · exact hy
  · unfold StepOf TickOf at hs; omega

/-- At most one instance steps at an index. -/
theorem stepS_unique {y z n : ℕ} (hy : StepS y n) (hz : StepS z n) : y = z := by
  by_cases hn : 7140 ≤ n
  · exact stepOf_unique ((stepS_iff_reg hn).1 hy) ((stepS_iff_reg hn).1 hz)
  · have h1 := lt_of_stepS (by omega) hy
    have h2 := lt_of_stepS (by omega) hz
    unfold StepS at hy hz
    rw [if_pos h1] at hy
    rw [if_pos h2] at hz
    unfold TickSp TrajSp at hy hz
    omega

/-- No instance steps at the last position of a block, nor at index 0. -/
theorem stepS_pos {y n : ℕ} (h : StepS y n) : 1 ≤ n ∧ n % 102 ≤ 92 := by
  unfold StepS at h
  split_ifs at h with hy
  · unfold TickSp TrajSp TickOf at h; omega
  · unfold StepOf TickOf at h; omega

/-- A trajectory step is no tick. -/
theorem not_tick_of_traj {y n : ℕ} (h : TrajSp y n) : ¬ TickSp y n := by
  unfold TrajSp at h; unfold TickSp TickOf; omega

theorem nowSp_succ (y n : ℕ) : nowSp y (n + 1) = if TickSp y n then bclk (n + 1) else nowSp y n := rfl

/-- A stalled or declined slot's clock is never ahead of the run's. -/
theorem nowSp_le (y n : ℕ) : nowSp y n ≤ bclk n := by
  induction n with
  | zero => simp [nowSp]
  | succ n ih =>
    rw [nowSp_succ]
    have := bclk_mono n
    split_ifs <;> omega

/-- Where a stalled or declined slot does not tick, its clock does not
move. -/
theorem nowSp_frame {y n : ℕ} (h : ¬ TickSp y n) : nowSp y (n + 1) = nowSp y n := by
  rw [nowSp_succ, if_neg h]

theorem nowSp_mono (y n : ℕ) : nowSp y n ≤ nowSp y (n + 1) := by
  rw [nowSp_succ]
  have := nowSp_le y n
  have := bclk_mono n
  split_ifs <;> omega

/-- A slot's clock is constant over an interval without its ticks. -/
theorem nowSp_const {y a n : ℕ} (han : a ≤ n) (h : ∀ k, a ≤ k → k < n → ¬ TickSp y k) :
    nowSp y n = nowSp y a := by
  induction n with
  | zero => have : a = 0 := by omega
            subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n a with hlt | hge
    · have : a = n + 1 := by omega
      subst this; rfl
    · rw [nowSp_frame (h n hge (by omega)), ih hge (fun k h1 h2 => h k h1 (by omega))]

/-- After a tick, the slot's clock is the run's. -/
theorem nowSp_tick {y a : ℕ} (h : TickSp y a) : nowSp y (a + 1) = bclk (a + 1) := by
  rw [nowSp_succ, if_pos h]

/-- **At a trajectory step a slot's clock is the run's, and the clock does
not move at it.** -/
theorem nowSp_traj {y n : ℕ} (h : TrajSp y n) : nowSp y n = bclk n ∧ bclk (n + 1) = bclk n := by
  have hpre : n < 3672 → bclk (n + 1) = bclk n ∧ bclk n = n / 102 := fun h1 => by
    unfold TrajSp at h; rw [bclk_pre h1, bclk_pre (by omega)]; omega
  have hmid : 3672 ≤ n → n < 7139 → bclk (n + 1) = bclk n ∧ bclk n = 36 := fun h1 h2 => by
    rw [bclk_mid h1 (by omega), bclk_mid (by omega) (by omega)]; omega
  unfold TrajSp at h
  rcases h with h | h | h | h
  · -- A stalled slot in its starting block: its tick at position 8.
    have ht : TickSp y (102 * y + 8) := by unfold TickSp; left; omega
    have hc := nowSp_const (y := y) (a := 102 * y + 9) (n := n) (by omega) (fun k h1 h2 => by
      unfold TickSp TickOf; omega)
    rw [hc, nowSp_tick ht, bclk_pre (by omega)]
    obtain ⟨e1, e2⟩ := hpre (by omega)
    omega
  · -- A declined slot in the block of its deadline: its tick at position 2.
    have ht : TickSp y (102 * y + 104) := by unfold TickSp; left; omega
    have hc := nowSp_const (y := y) (a := 102 * y + 105) (n := n) (by omega) (fun k h1 h2 => by
      unfold TickSp TickOf; omega)
    rw [hc, nowSp_tick ht]
    by_cases h36 : n < 3672
    · rw [bclk_pre (by omega)]; obtain ⟨e1, e2⟩ := hpre h36; omega
    · rw [bclk_mid (by omega) (by omega)]; obtain ⟨e1, e2⟩ := hmid (by omega) (by omega); omega
  · -- A stalled slot in its catch-up block: its tick at position 0.
    have ht : TickSp y (102 * y + 3774) := by unfold TickSp; right; left; omega
    have hc := nowSp_const (y := y) (a := 102 * y + 3775) (n := n) (by omega) (fun k h1 h2 => by
      unfold TickSp TickOf; omega)
    rw [hc, nowSp_tick ht, bclk_mid (by omega) (by omega)]
    obtain ⟨e1, e2⟩ := hmid (by omega) (by omega)
    omega
  · -- A declined slot in its catch-up block: its tick in block 36.
    have ht : TickSp y (3639 + y) := by unfold TickSp; left; omega
    have hc := nowSp_const (y := y) (a := 3640 + y) (n := n) (by omega) (fun k h1 h2 => by
      unfold TickSp TickOf; omega)
    rw [hc, show 3640 + y = 3639 + y + 1 by omega, nowSp_tick ht, bclk_mid (by omega) (by omega)]
    obtain ⟨e1, e2⟩ := hmid (by omega) (by omega)
    omega

/-- **After a step of a stalled or declined slot, its clock is the run's.** -/
theorem nowSp_after_step {y n : ℕ} (h : TickSp y n ∨ TrajSp y n) : nowSp y (n + 1) = bclk (n + 1) := by
  rcases h with h | h
  · exact nowSp_tick h
  · rw [nowSp_frame (not_tick_of_traj h)]
    obtain ⟨e1, e2⟩ := nowSp_traj h
    omega

theorem locSt_frame {y n : ℕ} (hy : y < 33) (h : ¬ TrajSp y n) : locSt y (n + 1) = locSt y n := by
  unfold TrajSp at h; unfold locSt; omega

theorem locDc_frame {y n : ℕ} (hy1 : 33 ≤ y) (hy2 : y < 36) (h : ¬ TrajSp y n) :
    locDc y (n + 1) = locDc y n := by
  unfold TrajSp at h; unfold locDc; omega

/-- At a trajectory step a stalled slot's position moves by one. -/
theorem locSt_step {y n : ℕ} (hy : y < 33) (h : TrajSp y n) :
    locSt y (n + 1) = locSt y n + 1 ∧ locSt y n < 84 := by
  unfold TrajSp at h; unfold locSt; omega

/-- At a trajectory step a declined slot's position moves by one. -/
theorem locDc_step {y n : ℕ} (hy1 : 33 ≤ y) (hy2 : y < 36) (h : TrajSp y n) :
    locDc y (n + 1) = locDc y n + 1 ∧ locDc y n < 76 := by
  unfold TrajSp at h; unfold locDc; omega

/-- Where an instance does not step, its state does not change. -/
theorem scB_frame {y n : ℕ} (h : ¬ StepS y n) : scB (n + 1) y = scB n y := by
  unfold StepS at h
  unfold scB
  by_cases h1 : y < 33
  · rw [if_pos (by omega)] at h
    have ht : ¬ TickSp y n := fun ht => h (Or.inl ht)
    have hj : ¬ TrajSp y n := fun hj => h (Or.inr hj)
    rw [if_pos h1, if_pos h1, nowSp_frame ht, locSt_frame h1 hj]
  by_cases h2 : y < 36
  · rw [if_pos h2] at h
    have ht : ¬ TickSp y n := fun ht => h (Or.inl ht)
    have hj : ¬ TrajSp y n := fun hj => h (Or.inr hj)
    rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, nowSp_frame ht, locDc_frame (by omega) h2 hj]
  rw [if_neg h2] at h
  rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
  by_cases hn : 3468 ≤ n
  · rw [show n + 1 - 3468 = n - 3468 + 1 by omega]; exact scAt_frame h
  · rw [show n + 1 - 3468 = n - 3468 by omega]

/-- The gate's state changes only at the openings, completions and clock
moves. -/
theorem bgate_frame {n : ℕ} (hop : ∀ s i, openAt s i ≠ n) (hdn : ∀ s i, doneAt s i ≠ n)
    (hc : bclk (n + 1) = bclk n) : bgate (n + 1) = bgate n := by
  simp only [bgate, Gate.State.mk.injEq]
  refine ⟨hc, ?_, ?_⟩ <;> funext i s <;> simp only [decide_eq_decide]
  · have := hop s i; omega
  · have := hdn s i; omega

end Composed.Witness.Backlog

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Backlog.nowSp_after_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.nowSp_after_step
