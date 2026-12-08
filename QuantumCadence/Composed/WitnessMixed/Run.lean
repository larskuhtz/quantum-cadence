import QuantumCadence.Composed.WitnessMixed.Slot0
import QuantumCadence.Composed.Witness.Run

/-! # Composed.Witness.Mixed.Run — the mixed witness's schedule, states and labels

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R2.
One run of the whole composed system (the glue at the gate and, for every
slot, Quantum Chorus over Coda) in which slot 0 is a mixed slot: two
correct validators participate, two decline, and the slot ends through Coda.

## The configuration

The composed witness's ([Witness/Run.lean](../Witness/Run.lean)): `cW` and
`thG`. Four validators, nobody Byzantine (the concrete quorum system at
`f = 1`); validator 0 proposes in every slot; `Δ = τ = 1`; slot `s` starts
at `s`, its deadline `D_s` is `s + 1`; the gate is `B = 33` slots wide,
`Λ = 32`. **GST is `4`.**

## The run

The composed witness's run, with its plateau 0 replaced by block A, its
appends of slots 1 and 2 left out, and a block C of 204 indices inserted
before its plateau 3. The clock (`mclk`): `0` on indices `0–8`, `1` on
`9–203`, `2` on `204–305`, `3` on `306–509`, and the composed witness's
plateau of index `n − 204` from `510` on.

* **Block A, indices 0–101 (clocks 0 and 1).**
  * `0`, `1` — the gate opens slot 0 at validators 0 and 3; validators 1
    and 2 are not opened (the gate stalls before GST);
  * `2` — validator 0's `on_propose`; `3` — validator 3's `on_open`;
    `4–7` — both receive their chunk and vote `E1` (slot 0's steps 0–5);
  * `8` — the clock moves to `1` with the openings at 1 and 2 enabled;
  * `9` — slot 0 ticks to its deadline `D_0 = 1`;
  * `10`, `11` — validators 1 and 2's `on_deadline`: they **decline**
    slot 0, which they have not opened;
  * `12`, `13` — the gate opens slot 0 at validators 1 and 2 (late);
    `14`, `15` — their `on_open`: they participate, having declined;
  * `16–27` — the vote receipts (steps 10–21); `28–101` — ticks in place.
* **Indices 102–305 (clocks 1, 2)**: the composed witness's plateaus 1 and
  2 (slots 1 and 2 opened, run on the fast path, completed), but no
  validator appends slots 1, 2: slot 0 is not appended yet. Slot 0 ticks at
  `104` and `205` (to its deadlines).
* **Block C, indices 306–509 (clock 3).**
  * `306` — slot 0 ticks to `D_0 + 2Δ = 3`;
  * `307–426` — slot 0's steps 22–141: fallback entries, path votes,
    clean sets, adoptions, inputs to Coda, Coda's view, fallback
    finalizations, `Finalized` messages, halts;
  * `427–430` — each validator completes slot 0 at the gate (`on_halt`);
  * `431–442` — each validator appends slot 0's empty meta-block `Xb`, then
    slots 1 and 2's `X`; `443–509` — ticks in place.
* **From index 510 on**, the composed witness's run at index `n − 204`:
  plateau `t` opens slot `t`, runs its fast path and appends it. Slot 0's
  instance is in its final state and only ticks. -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A E0 E1 F0 Xb Q3)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Witness.nsetW := rfl

/-! ## The clock and the index map -/

/-- **The run's clock at index `n`.** -/
def mclk (n : ℕ) : ℕ :=
  if n ≤ 8 then 0 else if n < 204 then 1 else if n < 306 then 2 else if n < 510 then 3
  else (n - 204) / 102

/-- **The composed witness's index of index `n`**: `n` up to block C, `306`
in it, `n − 204` after it. -/
def xm (n : ℕ) : ℕ := if n < 306 then n else if n < 510 then 306 else n - 204

/-- **The index of the composed witness's index `m`** in this run. -/
def sh (m : ℕ) : ℕ := if m < 306 then m else m + 204

/-- An index outside blocks A and C: the composed witness's run there. -/
def Post (n : ℕ) : Prop := (102 ≤ n ∧ n < 306) ∨ 510 ≤ n

instance (n : ℕ) : Decidable (Post n) := by unfold Post; infer_instance

/-- `xm` by cases. -/
theorem xm_cases (n : ℕ) : (n < 306 ∧ xm n = n) ∨ (306 ≤ n ∧ n < 510 ∧ xm n = 306) ∨
    (510 ≤ n ∧ xm n = n - 204) := by
  unfold xm; split_ifs <;> omega

theorem sh_lt_iff (m n : ℕ) : sh m < n ↔ m < xm n := by
  have := xm_cases n; unfold sh; split_ifs <;> omega

theorem xm_succ_of_post {n : ℕ} (h : Post n) : xm (n + 1) = xm n + 1 := by
  unfold Post at h; unfold xm; split_ifs <;> omega

theorem xm_succ_of_C {n : ℕ} (h1 : 306 ≤ n) (h2 : n < 510) : xm (n + 1) = xm n := by
  unfold xm; split_ifs <;> omega

theorem xm_of_A {n : ℕ} (h : n < 306) : xm n = n := by unfold xm; rw [if_pos h]

theorem xm_ge {n : ℕ} (h : Post n) : 102 ≤ xm n := by unfold Post at h; unfold xm; split_ifs <;> omega

theorem mclk_of_post {n : ℕ} (h : Post n) : mclk n = xm n / 102 := by
  unfold Post at h; unfold mclk xm; split_ifs <;> omega

theorem mclk_succ_of_post {n : ℕ} (h : Post n) : mclk (n + 1) = (xm n + 1) / 102 := by
  unfold Post at h; unfold mclk xm; split_ifs <;> omega

theorem mclk_le_of_le {m n : ℕ} (h : m ≤ n) : mclk m ≤ mclk n := by
  unfold mclk; split_ifs <;> omega

theorem mclk_mono (n : ℕ) : mclk n ≤ mclk (n + 1) := mclk_le_of_le (Nat.le_succ n)

/-- The clock moves by at most one per step. -/
theorem mclk_succ_le (n : ℕ) : mclk (n + 1) ≤ mclk n + 1 := by
  unfold mclk; split_ifs <;> omega

/-- The clock moves at index 8 and at the last position of a plateau of
the composed witness's part. -/
theorem mclk_move {n : ℕ} (h : mclk n < mclk (n + 1)) : n = 8 ∨ (Post n ∧ xm n % 102 = 101) := by
  unfold mclk at h; unfold Post xm; split_ifs at h ⊢ <;> omega

/-- The plateau of the composed witness is at most the clock. -/
theorem div_le_mclk (n : ℕ) : xm n / 102 ≤ mclk n := by
  unfold mclk xm; split_ifs <;> omega

/-! ## Slot 0's schedule -/

/-- **Slot 0's instance ticks at index `n`**: at `9` (to `D_0 = 1`), at `306`
(to `3`), and in the composed witness's part where it ticks slot 0. -/
def Tick0 (n : ℕ) : Prop := n = 9 ∨ n = 306 ∨ (Post n ∧ TickOf 0 (xm n))

instance (n : ℕ) : Decidable (Tick0 n) := by unfold Tick0; infer_instance

/-- **Slot 0's trajectory steps**: indices 2–7, 10–11, 14–27, 307–426. -/
def Traj0 (n : ℕ) : Prop :=
  (2 ≤ n ∧ n ≤ 7) ∨ (10 ≤ n ∧ n ≤ 11) ∨ (14 ≤ n ∧ n ≤ 27) ∨ (307 ≤ n ∧ n ≤ 426)

instance (n : ℕ) : Decidable (Traj0 n) := by unfold Traj0; infer_instance

/-- **Slot 0's instance steps at index `n`.** -/
def Step0 (n : ℕ) : Prop := Tick0 n ∨ Traj0 n

instance (n : ℕ) : Decidable (Step0 n) := by unfold Step0; infer_instance

/-- **Slot `y`'s instance steps at index `n`**: slot 0's schedule, or the
composed witness's for every other slot, outside block C. -/
def StepM (y n : ℕ) : Prop := if y = 0 then Step0 n else Post n ∧ StepOf y (xm n)

instance (y n : ℕ) : Decidable (StepM y n) := by unfold StepM; infer_instance

/-- **Slot 0's clock at index `n`.** -/
def now0 (n : ℕ) : ℕ :=
  if n ≤ 9 then 0 else if n ≤ 205 then 1 else if n ≤ 306 then 2 else if n ≤ 510 then 3
  else nowOf 0 (n - 204)

/-- **Slot 0's position in its trajectory at index `n`**: the number of its
trajectory's steps before `n`. -/
def loc0 (n : ℕ) : ℕ :=
  if n ≤ 2 then 0 else if n ≤ 8 then n - 2 else if n ≤ 10 then 6 else if n ≤ 12 then n - 4
  else if n ≤ 14 then 8 else if n ≤ 28 then n - 6 else if n ≤ 307 then 22 else min 142 (n - 285)

/-! ## The states -/

/-- The composed system's slot states. -/
abbrev SC := SCState (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ

/-- **Slot `y`'s instance at index `n`**: slot 0 on its mixed trajectory,
every other slot as in the composed witness at index `xm n`. -/
noncomputable def scM (n y : ℕ) : SC := if y = 0 then (0, xst (loc0 n) (now0 n)) else scAt (xm n) y

/-- The index after which `i` has opened slot 0. -/
def open0 (i : Fin 4) : ℕ := if i.val = 0 then 0 else if i.val = 3 then 1 else 11 + i.val

/-- The index after which `i` has opened slot `s`. -/
def openAt (s : ℕ) (i : Fin 4) : ℕ := if s = 0 then open0 i else sh (s * 102 + 4 + i.val)

/-- The index after which `i` has completed slot `s`. -/
def doneAt (s : ℕ) (i : Fin 4) : ℕ := if s = 0 then 427 + i.val else sh (s * 102 + 93 + i.val)

/-- The index after which `i` has appended slot `s`. -/
def appAt (s : ℕ) (i : Fin 4) : ℕ := if s < 3 then 431 + 4 * s + i.val else sh (s * 102 + 97 + i.val)

/-- Slot `s`'s meta-block: the empty `Xb` for slot 0, `X` for every other
slot. -/
def blk (s : ℕ) : Block Unit Unit := if s = 0 then Xb else QChorus.Witness.X

/-- **The gate's state at index `n`.** -/
def mgate (n : ℕ) : OS where
  now := mclk n
  local_opened i s := decide (openAt s i < n)
  local_completed i s := decide (doneAt s i < n)

/-- **The composed state at index `n`.** -/
noncomputable def mgs (n : ℕ) : GS where
  os := mgate n
  sc_state y := scM n y
  local_appended i s v := decide (v = blk s ∧ appAt s i < n)

/-! ## The labels -/

/-- **The gate's label at index `n`**: the openings, the completions, and a
`tick` to the next index's clock everywhere else. -/
def mclbl (n : ℕ) : OL :=
  if n = 0 then .open_slot 0 0
  else if n = 1 then .open_slot 3 0
  else if n = 12 ∨ n = 13 then .open_slot (nd (n - 11)) 0
  else if 427 ≤ n ∧ n ≤ 430 then .complete_slot (nd (n - 427)) 0
  else if Post n ∧ 4 ≤ xm n % 102 ∧ xm n % 102 ≤ 7 then .open_slot (nd (xm n % 102 - 4)) (xm n / 102)
  else if Post n ∧ 93 ≤ xm n % 102 ∧ xm n % 102 ≤ 96 then
    .complete_slot (nd (xm n % 102 - 93)) (xm n / 102)
  else .tick (mclk (n + 1))

/-- **Slot 0's label at index `n`**, at its steps. -/
noncomputable def qlbl0 (n : ℕ) : L := if Tick0 n then .tick (now0 (n + 1)) else xlbl (loc0 n)

/-- **Slot `y`'s label at index `n`**, at its steps. -/
noncomputable def qlblM (y n : ℕ) : L := if y = 0 then qlbl0 n else qlbl y (xm n)

/-- **The composed label of block A.** -/
noncomputable def lblA (n : ℕ) : GL :=
  if n = 2 then .on_propose 0 0 (some ()) (scM (n + 1) 0)
  else if n = 3 then .on_open 3 0 (scM (n + 1) 0)
  else if n = 14 ∨ n = 15 then .on_open (nd (n - 13)) 0 (scM (n + 1) 0)
  else if n = 10 ∨ n = 11 then .on_deadline (nd (n - 9)) 0 (scM (n + 1) 0)
  else if (4 ≤ n ∧ n ≤ 7) ∨ n = 9 ∨ (16 ≤ n ∧ n ≤ 27) then .sc_step 0 (scM (n + 1) 0)
  else .orch_step (mgate (n + 1))

/-- **The composed label of block C.** -/
noncomputable def lblC (n : ℕ) : GL :=
  if n ≤ 426 then .sc_step 0 (scM (n + 1) 0)
  else if n ≤ 430 then .on_halt (nd (n - 427)) 0 (mgate (n + 1))
  else if n ≤ 442 then .append (nd (n - 431)) ((n - 431) / 4) (blk ((n - 431) / 4))
  else .orch_step (mgate (n + 1))

/-- **The composed label of the composed witness's part**, at its index
`m = xm n`: the composed witness's, with the appends left out before
block C. -/
noncomputable def lblP (n : ℕ) : GL :=
  let m := xm n
  let t := m / 102
  let j := m % 102
  if j = 0 ∧ 3 ≤ t then .sc_step (t - 3) (scM (n + 1) (t - 3))
  else if j = 1 ∧ 2 ≤ t then .sc_step (t - 2) (scM (n + 1) (t - 2))
  else if j = 2 then .sc_step (t - 1) (scM (n + 1) (t - 1))
  else if j = 3 ∧ dv t + 4 ≤ t then .sc_step (dv t) (scM (n + 1) (dv t))
  else if j = 8 then .sc_step t (scM (n + 1) t)
  else if j = 9 then .on_propose 0 t (some ()) (scM (n + 1) t)
  else if 10 ≤ j ∧ j ≤ 12 then .on_open (nd (j - 9)) t (scM (n + 1) t)
  else if 13 ≤ j ∧ j ≤ 92 then .sc_step t (scM (n + 1) t)
  else if 93 ≤ j ∧ j ≤ 96 then .on_halt (nd (j - 93)) t (mgate (n + 1))
  else if 97 ≤ j ∧ j ≤ 100 ∧ 510 ≤ n then .append (nd (j - 97)) t QChorus.Witness.X
  else .orch_step (mgate (n + 1))

/-- **The composed label at index `n`.** -/
noncomputable def mglbl (n : ℕ) : GL := if n < 102 then lblA n else if n < 306 ∨ 510 ≤ n then lblP n else lblC n

/-! ## Arithmetic of the schedule -/

/-- Slot `y ≥ 1` steps only in the composed witness's part. -/
theorem stepOf_ge {y m : ℕ} (hy : y ≠ 0) (h : StepOf y m) : 102 ≤ m := by
  unfold StepOf TickOf at h; omega

theorem stepM_ne {y n : ℕ} (hy : y ≠ 0) : StepM y n ↔ Post n ∧ StepOf y (xm n) := by
  unfold StepM; rw [if_neg hy]

theorem stepM_zero (n : ℕ) : StepM 0 n ↔ Step0 n := by unfold StepM; rw [if_pos rfl]

/-- In the composed witness's part slot 0 steps where the composed witness
steps it, past its trajectory. -/
theorem step0_post {n : ℕ} (hp : Post n) : Step0 n ↔ StepOf 0 (xm n) := by
  have := xm_cases n
  unfold Step0 Tick0 Traj0 StepOf; unfold Post at hp ⊢
  constructor
  · rintro ((h | h | ⟨-, h⟩) | h)
    · omega
    · omega
    · exact Or.inl h
    · omega
  · rintro (h | h)
    · exact Or.inl (Or.inr (Or.inr ⟨hp, h⟩))
    · omega

/-- At most one instance steps at an index. -/
theorem stepM_unique {y z n : ℕ} (hy : StepM y n) (hz : StepM z n) : y = z := by
  by_cases hp : Post n
  · have h1 : StepOf y (xm n) := by
      by_cases h0 : y = 0
      · subst h0; exact (step0_post hp).1 ((stepM_zero n).1 hy)
      · exact ((stepM_ne h0).1 hy).2
    have h2 : StepOf z (xm n) := by
      by_cases h0 : z = 0
      · subst h0; exact (step0_post hp).1 ((stepM_zero n).1 hz)
      · exact ((stepM_ne h0).1 hz).2
    exact stepOf_unique h1 h2
  · by_cases h0 : y = 0
    · by_cases h0' : z = 0
      · rw [h0, h0']
      · exact absurd ((stepM_ne h0').1 hz).1 hp
    · exact absurd ((stepM_ne h0).1 hy).1 hp

/-- No instance steps at the last position of a plateau of the composed
witness's part, nor at index 8. -/
theorem stepM_pos {y n : ℕ} (h : StepM y n) : n ≠ 8 ∧ (Post n → xm n % 102 ≤ 92) := by
  by_cases hy : y = 0
  · subst hy
    have h0 := (stepM_zero n).1 h
    refine ⟨by unfold Step0 Tick0 Traj0 Post at h0; omega, fun hp => ?_⟩
    exact stepOf_pos ((step0_post hp).1 h0)
  · obtain ⟨hp, hs⟩ := (stepM_ne hy).1 h
    exact ⟨by unfold Post at hp; omega, fun _ => stepOf_pos hs⟩

theorem now0_le (n : ℕ) : now0 n ≤ mclk n := by
  unfold now0 mclk
  have := nowOf_le 0 (n - 204)
  split_ifs <;> omega

/-- **After a step of slot 0's instance, its clock is the run's.** -/
theorem now0_after_step {n : ℕ} (h : Step0 n) : now0 (n + 1) = mclk (n + 1) := by
  by_cases hp : 510 ≤ n
  · have hpost : Post n := Or.inr hp
    have hs : StepOf 0 (xm n) := (step0_post hpost).1 h
    have h1 := nowOf_after_step hs
    have hx : xm n = n - 204 := by unfold xm; rw [if_neg (by omega), if_neg (by omega)]
    rw [hx] at h1
    unfold now0 mclk
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show n + 1 - 204 = n - 204 + 1 by omega, h1]
  · have := xm_cases n
    unfold Step0 Tick0 Traj0 Post TickOf at h
    unfold now0 mclk
    split_ifs <;> omega

/-- Where slot 0's instance does not tick, its clock does not move. -/
theorem now0_frame {n : ℕ} (h : ¬ Tick0 n) : now0 (n + 1) = now0 n := by
  unfold Tick0 at h
  by_cases hp : 510 ≤ n
  · have ht : ¬ TickOf 0 (n - 204) := by
      intro ht; apply h; right; right
      exact ⟨Or.inr hp, by unfold xm; rw [if_neg (by omega), if_neg (by omega)]; exact ht⟩
    unfold now0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show n + 1 - 204 = n - 204 + 1 by omega, nowOf_succ, if_neg ht]
    by_cases h510 : n = 510
    · exfalso; apply ht; subst h510; unfold TickOf; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have hx : ¬ (n = 104 ∨ n = 205) := by
      rintro (rfl | rfl)
      · exact h (Or.inr (Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by unfold xm TickOf; simp⟩))
      · exact h (Or.inr (Or.inr ⟨Or.inl ⟨by omega, by omega⟩, by unfold xm TickOf; simp⟩))
    unfold now0
    split_ifs <;> omega

/-- Slot 0's clock never decreases. -/
theorem now0_mono (n : ℕ) : now0 n ≤ now0 (n + 1) := by
  by_cases ht : Tick0 n
  · rw [now0_after_step (Or.inl ht)]
    exact le_trans (now0_le n) (mclk_mono n)
  · rw [now0_frame ht]

/-- Where slot 0's instance takes no trajectory step, its position does not
move. -/
theorem loc0_frame {n : ℕ} (h : ¬ Traj0 n) : loc0 (n + 1) = loc0 n := by
  unfold Traj0 at h; unfold loc0; split_ifs <;> omega

/-- At a trajectory step slot 0's position moves by one. -/
theorem loc0_step {n : ℕ} (h : Traj0 n) : loc0 (n + 1) = loc0 n + 1 ∧ loc0 n < 142 := by
  unfold Traj0 at h; unfold loc0; split_ifs <;> omega

/-- A tick is no trajectory step. -/
theorem not_traj_of_tick {n : ℕ} (h : Tick0 n) : ¬ Traj0 n := by
  unfold Tick0 at h; unfold Traj0
  rcases h with rfl | rfl | ⟨hp, ht⟩
  · omega
  · omega
  · have := xm_cases n; unfold Post at hp; unfold TickOf at ht; omega

/-- Where an instance does not step, its state does not change. -/
theorem scM_frame {y n : ℕ} (h : ¬ StepM y n) : scM (n + 1) y = scM n y := by
  unfold scM
  by_cases hy : y = 0
  · subst hy
    rw [stepM_zero] at h
    rw [if_pos rfl, if_pos rfl]
    have h1 : ¬ Tick0 n := fun ht => h (Or.inl ht)
    have h2 : ¬ Traj0 n := fun ht => h (Or.inr ht)
    rw [now0_frame h1, loc0_frame h2]
  · rw [if_neg hy, if_neg hy]
    rw [stepM_ne hy] at h
    by_cases hp : Post n
    · rw [xm_succ_of_post hp]
      exact scAt_frame (fun hs => h ⟨hp, hs⟩)
    · unfold Post at hp
      by_cases hA : n < 102
      · rw [xm_of_A (by omega), xm_of_A (by omega)]
        exact scAt_frame (fun hs => absurd (stepOf_ge hy hs) (by omega))
      · rw [xm_succ_of_C (by omega) (by omega)]

/-- The gate's state changes only at the openings, completions and clock
moves. -/
theorem mgate_frame {n : ℕ} (h1 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 12 ∧ n ≠ 13) (h2 : ¬ (427 ≤ n ∧ n ≤ 430))
    (h3 : ¬ (Post n ∧ 4 ≤ xm n % 102 ∧ xm n % 102 ≤ 7))
    (h4 : ¬ (Post n ∧ 93 ≤ xm n % 102 ∧ xm n % 102 ≤ 96))
    (h5 : mclk (n + 1) = mclk n) : mgate (n + 1) = mgate n := by
  simp only [mgate, Gate.State.mk.injEq]
  have := xm_cases n
  unfold Post at h3 h4
  refine ⟨h5, ?_, ?_⟩ <;>
    (funext i s; simp only [decide_eq_decide, openAt, doneAt, open0, sh]
     have := i.isLt; split_ifs <;> omega)

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.now0_after_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.now0_after_step
