import QuantumCadence.Composed.Witness.Slot
import QuantumCadence.Composed.Witness.Actions

/-! # Composed.Witness.Run — the composed witness's configuration, states and labels

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3. One model
of the whole composed system on a fixed schedule: the glue
([Glue.lean](../../Glue.lean)) with the gate ([Gate.lean](../../Gate.lean))
as its orchestrator and, for every slot, Quantum Chorus over Coda
([System.lean](../../System.lean)) as its slot consensus, on one clock.

## The configuration

* `Fin 4`, nobody Byzantine: the concrete quorum system at `n = 4 = 3f + 1`,
  `f = 1`, `QChorus.Witness.nsetW`, passed as a local instance and checked
  to be the one in scope.
* Validator 0 is the one proposer of every slot; roots are `Unit`, every
  root passes the check; slots, views and time are `ℕ`; `Δ = τ = 1`.
* The gate is `B = 33` slots wide; slot `s` starts at time `s`, its
  deadline `D_s` is `s + 1`, and `D_s + Δ`, `D_s + 2Δ` are `s + 2`, `s + 3`;
  the run begins at time `0`. Coda's leader schedule: view 0 has no leader,
  validator 0 leads every later view, so (L-rotation) holds at `k = 2`, and
  `Λ = 9Δ + (9k + 5)Δ = 32`; `Δ + Λ = 33 = B·τ`.

## The run

Every clock reading `t` is a block of `L = 102` steps (a **plateau**); the
clock moves only at its last step, by the gate's `tick` to `t + 1`. Its
positions:

* `0`, `1`, `2` — slots `t − 3`, `t − 2`, `t − 1` tick to `t`, so that each
  instance takes a step at each of its three deadlines;
* `3` — slot `dv t` ticks to `t` (when `dv t + 4 ≤ t`), where `dv` hits
  every slot infinitely often: every instance is stepped infinitely often;
* `4–7` — each validator opens slot `t` at the gate, at its starting time;
* `8` — slot `t`'s instance ticks to `t`; `9` — validator 0 proposes;
  `10–12` — validators 1–3 participate;
* `13–92` — the rest of slot `t`'s fast path, as in the Quantum Chorus
  witness: chunks, votes, fast entries, path votes, speculation, fast
  finalization, `Finalized` messages, halting;
* `93–96` — each validator completes `t` at the gate; `97–100` — each
  appends slot `t`'s meta-block `X` to its log;
* `101` — the clock's `tick` to `t + 1`.

A position whose slot does not exist is the gate's `tick` in place, a
stutter. GST is `0`. Every handler fires in the plateau in which it becomes
enabled, so nothing is pending when the clock moves; every slot is opened
before its deadline, so no validator declines one. -/

namespace Composed.Witness

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Witness.nsetW := rfl

/-! ## The configuration -/

/-- **The gate's configuration**: slot `s` starts at `s`, the gate is `33`
slots wide, and the run begins at time `0`. -/
def thO : Gate.Theory (Fin 4) (ByzNSet 4) ℕ ℕ where
  start_time s := s
  behind s' s := decide (s' + 33 ≤ s)
  genesis_time := 0

/-- **The composed configuration**: the gate's, and slot `s`'s instance at
`scfg s`. -/
def cW : Config (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ where
  gate := thO
  pnode _ _ := 0
  goodRoot _ := true
  t_dead s := s + 1
  t_path s := s + 2
  t_adopt s := s + 3
  leader := leaderW

/-- Slot `s`'s instance runs at `scfg s`. -/
theorem slotCfg_eq (s : ℕ) : cW.slotCfg s = scfg s := rfl

/-- The composed system's state. -/
abbrev GS := State (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ

/-- The gate's state. -/
abbrev OS := OState (Fin 4) (ByzNSet 4) ℕ ℕ

/-- The composed system's labels. -/
abbrev GL := Glue.Label (Fin 4) (ByzNSet 4) ℕ (Val Unit) (Block Unit Unit) ℕ OS
  (SCState (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ)

/-- The gate's labels. -/
abbrev OL := Gate.Label (Fin 4) (ByzNSet 4) ℕ ℕ

/-! ## The schedule of steps -/

/-- The validator a position acts for. -/
def nd (k : ℕ) : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by decide)⟩

/-- **The dovetail**: the slot whose instance ticks at position 3 of
plateau `t`. Every slot is `dv t` for infinitely many `t`. -/
def dv (t : ℕ) : ℕ := (Nat.unpair t).1

theorem dv_le (t : ℕ) : dv t ≤ t := Nat.unpair_left_le t

/-- Every slot is the dovetail of some plateau after any given one. -/
theorem dv_infinite (y N : ℕ) : ∃ t, N ≤ t ∧ dv t = y :=
  ⟨Nat.pair y N, Nat.right_le_pair y N, by simp [dv]⟩

/-- **Slot `y`'s instance ticks at index `n`**: position 8 of plateau `y`,
positions 2, 1, 0 of plateaus `y + 1`, `y + 2`, `y + 3`, and position 3 of a
plateau `t ≥ y + 4` whose dovetail is `y`. -/
def TickOf (y n : ℕ) : Prop :=
  (n % 102 = 8 ∧ n / 102 = y) ∨ (n % 102 = 2 ∧ n / 102 = y + 1) ∨ (n % 102 = 1 ∧ n / 102 = y + 2) ∨
    (n % 102 = 0 ∧ n / 102 = y + 3) ∨ (n % 102 = 3 ∧ dv (n / 102) = y ∧ y + 4 ≤ n / 102)

instance (y n : ℕ) : Decidable (TickOf y n) := by unfold TickOf; infer_instance

/-- **Slot `y`'s instance steps at index `n`**: a tick, or a step of its
trajectory (positions 9–92 of plateau `y`). -/
def StepOf (y n : ℕ) : Prop := TickOf y n ∨ (n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 92)

instance (y n : ℕ) : Decidable (StepOf y n) := by unfold StepOf; infer_instance

/-- **Slot `y`'s clock at index `n`**: the plateau of its last tick before
`n`, `0` before its first. -/
def nowOf (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if TickOf y n then n / 102 else nowOf y n

/-- **Slot `y`'s position in its trajectory at index `n`**: the number of
its trajectory's steps before `n`. -/
def loc (y n : ℕ) : ℕ := min 84 (n - (y * 102 + 9))

/-! ## The states -/

/-- **The gate's state at index `n`.** The clock reads the plateau; slot `s`
is opened by `i` at index `102s + 4 + i` and completed at `102s + 93 + i`. -/
def gate (n : ℕ) : OS where
  now := (n / 102 : ℕ)
  local_opened i s := decide (s * 102 + 4 + i.val < n)
  local_completed i s := decide (s * 102 + 93 + i.val < n)

/-- **Slot `y`'s instance at index `n`**: its trajectory's state at its
position, with its clock. -/
def scAt (n y : ℕ) : SCState (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ :=
  (y, qst (loc y n) (nowOf y n))

/-- **The composed state at index `n`.** Validator `i` appends slot `s`'s
meta-block `X` at index `102s + 97 + i`. -/
def gs (n : ℕ) : GS where
  os := gate n
  sc_state y := scAt n y
  local_appended i s y := decide (y = QChorus.Witness.X ∧ s * 102 + 97 + i.val < n)

/-- **The configuration of the glue**: validator 0 proposes in every slot;
the gate and every slot start at index 0's states. -/
def thG : GTheory (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ where
  is_proposer i _ := decide (i = 0)
  orch_init_state := gate 0
  sc_init_state y := (y, qst 0 0)

/-! ## The labels -/

/-- **The gate's label at index `n`** (plateau `t`, position `j`): the
openings, the completions, the end-of-plateau `tick`; a `tick` in place
everywhere else. -/
def clbl (n : ℕ) : OL :=
  if 4 ≤ n % 102 ∧ n % 102 ≤ 7 then .open_slot (nd (n % 102 - 4)) (n / 102)
  else if 93 ≤ n % 102 ∧ n % 102 ≤ 96 then .complete_slot (nd (n % 102 - 93)) (n / 102)
  else if n % 102 = 101 then .tick (n / 102 + 1)
  else .tick (n / 102)

/-- **Slot `y`'s label at index `n`**, at its steps: a `tick` to the
plateau, or its trajectory's step. -/
def qlbl (y n : ℕ) : QChorus.Witness.L :=
  if TickOf y n then .tick (n / 102) else QChorus.Witness.lblAt (n % 102 - 9)

/-- **The composed label at index `n`.** -/
def glbl (n : ℕ) : GL :=
  let t := n / 102
  let j := n % 102
  if j = 0 ∧ 3 ≤ t then .sc_step (t - 3) (scAt (n + 1) (t - 3))
  else if j = 1 ∧ 2 ≤ t then .sc_step (t - 2) (scAt (n + 1) (t - 2))
  else if j = 2 ∧ 1 ≤ t then .sc_step (t - 1) (scAt (n + 1) (t - 1))
  else if j = 3 ∧ dv t + 4 ≤ t then .sc_step (dv t) (scAt (n + 1) (dv t))
  else if j = 8 then .sc_step t (scAt (n + 1) t)
  else if j = 9 then .on_propose 0 t (some ()) (scAt (n + 1) t)
  else if 10 ≤ j ∧ j ≤ 12 then .on_open (nd (j - 9)) t (scAt (n + 1) t)
  else if 13 ≤ j ∧ j ≤ 92 then .sc_step t (scAt (n + 1) t)
  else if 93 ≤ j ∧ j ≤ 96 then .on_halt (nd (j - 93)) t (gate (n + 1))
  else if 97 ≤ j ∧ j ≤ 100 then .append (nd (j - 97)) t QChorus.Witness.X
  else .orch_step (gate (n + 1))

/-! ## Arithmetic of the schedule -/

/-- At most one instance steps at an index. -/
theorem stepOf_unique {y z n : ℕ} (hy : StepOf y n) (hz : StepOf z n) : y = z := by
  unfold StepOf TickOf at hy hz
  omega

/-- A tick is a step. -/
theorem TickOf.stepOf {y n : ℕ} (h : TickOf y n) : StepOf y n := Or.inl h

/-- No instance steps at the last position of a plateau. -/
theorem stepOf_pos {y n : ℕ} (h : StepOf y n) : n % 102 ≤ 92 := by
  unfold StepOf TickOf at h
  omega

/-- Steps of slot `y` happen at plateau `y` or later. -/
theorem stepOf_plateau {y n : ℕ} (h : StepOf y n) : y ≤ n / 102 := by
  unfold StepOf TickOf at h
  omega

theorem nowOf_succ (y n : ℕ) : nowOf y (n + 1) = if TickOf y n then n / 102 else nowOf y n := rfl

/-- An instance's clock is never ahead of the plateau. -/
theorem nowOf_le (y n : ℕ) : nowOf y n ≤ n / 102 := by
  induction n with
  | zero => simp [nowOf]
  | succ n ih =>
    rw [nowOf_succ]
    have : n / 102 ≤ (n + 1) / 102 := Nat.div_le_div_right (Nat.le_succ n)
    split_ifs <;> omega

/-- Before its first tick an instance's clock reads `0`. -/
theorem nowOf_before {y n : ℕ} (h : n ≤ y * 102 + 8) : nowOf y n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nowOf_succ, if_neg, ih (by omega)]
    unfold TickOf; omega

/-- During its trajectory an instance's clock reads its own plateau `y`. -/
theorem nowOf_during {y n : ℕ} (h1 : y * 102 + 9 ≤ n) (h2 : n ≤ y * 102 + 101) : nowOf y n = y := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [nowOf_succ]
    by_cases hn : n = y * 102 + 8
    · rw [if_pos (by unfold TickOf; omega)]; omega
    · rw [if_neg (by unfold TickOf; omega)]; exact ih (by omega) (by omega)

/-- **After a step of an instance, its clock is the plateau.** -/
theorem nowOf_after_step {y n : ℕ} (h : StepOf y n) : nowOf y (n + 1) = (n + 1) / 102 := by
  have hp := stepOf_pos h
  have hd : (n + 1) / 102 = n / 102 := by omega
  rw [hd]
  by_cases ht : TickOf y n
  · rw [nowOf_succ, if_pos ht]
  · rw [nowOf_succ, if_neg ht]
    have h' : n / 102 = y ∧ 9 ≤ n % 102 ∧ n % 102 ≤ 92 := h.resolve_left ht
    rw [nowOf_during (by omega) (by omega)]
    omega

/-- Where an instance does not step, its clock does not move. -/
theorem nowOf_frame {y n : ℕ} (h : ¬ StepOf y n) : nowOf y (n + 1) = nowOf y n := by
  rw [nowOf_succ, if_neg (fun ht => h ht.stepOf)]

/-- Where an instance does not step, its position does not move. -/
theorem loc_frame {y n : ℕ} (h : ¬ StepOf y n) : loc y (n + 1) = loc y n := by
  unfold StepOf TickOf at h
  unfold loc
  omega

/-- Where an instance does not step, its state does not change. -/
theorem scAt_frame {y n : ℕ} (h : ¬ StepOf y n) : scAt (n + 1) y = scAt n y := by
  simp only [scAt, nowOf_frame h, loc_frame h]

/-- The gate's state changes only at the openings, completions and the
end-of-plateau tick. -/
theorem gate_frame {n : ℕ} (h : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 7) ∧ ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 96) ∧
    n % 102 ≠ 101) : gate (n + 1) = gate n := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [gate, Gate.State.mk.injEq]
  and_intros <;> first | exact (by omega : (n + 1) / 102 = n / 102) |
    (funext i s; simp only [decide_eq_decide]; have := i.isLt; omega)

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.nowOf_after_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.nowOf_after_step
