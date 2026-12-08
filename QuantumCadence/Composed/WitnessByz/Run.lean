import QuantumCadence.Composed.WitnessByz.Slot
import QuantumCadence.Composed.Witness.Run

/-! # Composed.WitnessByz.Run — the configuration, states and labels of the run with a Byzantine validator

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R5. One
run of the whole composed system — the glue with the gate as its
orchestrator and, for every slot, Quantum Chorus over Coda — at the quorum
system `System.witnessQuorums`, in which validator 3 is Byzantine.

## The configuration

The composed witness's ([Witness/Run.lean](../Witness/Run.lean)): `cW` and
the gate's `thO` (`B = 33`, slot `s` starts at `s`, `D_s = s + 1`, `Δ = τ = 1`,
validator 0 the one proposer, `k = 2`, `Λ = 32`). The configuration does not
mention the quorum system; the transition systems are elaborated here at
`System.witnessQuorums`.

## The run

The composed witness's plateaus of `102` steps, with the composed witness's
schedule (`TickOf`, `StepOf`, `nowOf`, `loc`, `dv`, `nd` are reused as they
are). Where that run has validator 3 act, this one does not, since every
action of a validator in the gate, the glue and Quantum Chorus requires a
correct actor:

* positions `4–6` — validators 0–2 open slot `t` at the gate; position `7`
  is the gate's `tick` in place;
* positions `9–11` — validator 0 proposes, validators 1 and 2 participate;
  position `12` is the instance's stutter (`bLbl 3`);
* positions `13–92` — slot `t`'s trajectory `bst`, in which the correct
  validators receive validator 3's vote, path vote and `Finalized` message
  through `is_byz`, and validator 3's own steps are stutters;
* positions `93–95` — validators 0–2 complete `t` at the gate; `97–99` —
  they append `X`; positions `96` and `100` are the gate's `tick` in place;
* everything else as in the composed witness.

GST is `0`. -/

namespace Composed.WitnessByz

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness (cW thO scfg nd dv TickOf StepOf nowOf loc GS OS GL OL)

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
  Gate.natSlotOrder fbB
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `System.witnessQuorums`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = System.witnessQuorums := rfl

/-! ## The states -/

/-- **The gate's state at index `n`.** The clock reads the plateau; slot `s`
is opened by correct `i` at index `102s + 4 + i` and completed at
`102s + 93 + i`; validator 3's rows stay empty. -/
def bgate (n : ℕ) : OS where
  now := (n / 102 : ℕ)
  local_opened i s := decide (i.val < 3 ∧ s * 102 + 4 + i.val < n)
  local_completed i s := decide (i.val < 3 ∧ s * 102 + 93 + i.val < n)

/-- **Slot `y`'s instance at index `n`**: its trajectory's state at its
position, with its clock. -/
def bscAt (n y : ℕ) : SCState (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ :=
  (y, bst (loc y n) (nowOf y n))

/-- **The composed state at index `n`.** Correct validator `i` appends slot
`s`'s meta-block `X` at index `102s + 97 + i`. -/
def bgs (n : ℕ) : GS where
  os := bgate n
  sc_state y := bscAt n y
  local_appended i s y := decide (y = QChorus.Witness.X ∧ i.val < 3 ∧ s * 102 + 97 + i.val < n)

/-- **The configuration of the glue**: validator 0 proposes in every slot;
the gate and every slot start at index 0's states. -/
def bthG : GTheory (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ where
  is_proposer i _ := decide (i = 0)
  orch_init_state := bgate 0
  sc_init_state y := (y, bst 0 0)

/-! ## The labels -/

/-- **The gate's label at index `n`**: the correct validators' openings and
completions, the end-of-plateau `tick`; a `tick` in place everywhere
else. -/
def bclbl (n : ℕ) : OL :=
  if 4 ≤ n % 102 ∧ n % 102 ≤ 6 then .open_slot (nd (n % 102 - 4)) (n / 102)
  else if 93 ≤ n % 102 ∧ n % 102 ≤ 95 then .complete_slot (nd (n % 102 - 93)) (n / 102)
  else if n % 102 = 101 then .tick (n / 102 + 1)
  else .tick (n / 102)

/-- **Slot `y`'s label at index `n`**, at its steps: a `tick` to the
plateau, or its trajectory's step. -/
def bqlbl (y n : ℕ) : QChorus.Witness.L :=
  if TickOf y n then .tick (n / 102) else bLbl (n % 102 - 9) (n / 102)

/-- **The composed label at index `n`.** -/
def bglbl (n : ℕ) : GL :=
  let t := n / 102
  let j := n % 102
  if j = 0 ∧ 3 ≤ t then .sc_step (t - 3) (bscAt (n + 1) (t - 3))
  else if j = 1 ∧ 2 ≤ t then .sc_step (t - 2) (bscAt (n + 1) (t - 2))
  else if j = 2 ∧ 1 ≤ t then .sc_step (t - 1) (bscAt (n + 1) (t - 1))
  else if j = 3 ∧ dv t + 4 ≤ t then .sc_step (dv t) (bscAt (n + 1) (dv t))
  else if j = 8 then .sc_step t (bscAt (n + 1) t)
  else if j = 9 then .on_propose 0 t (some ()) (bscAt (n + 1) t)
  else if 10 ≤ j ∧ j ≤ 11 then .on_open (nd (j - 9)) t (bscAt (n + 1) t)
  else if 12 ≤ j ∧ j ≤ 92 then .sc_step t (bscAt (n + 1) t)
  else if 93 ≤ j ∧ j ≤ 95 then .on_halt (nd (j - 93)) t (bgate (n + 1))
  else if 97 ≤ j ∧ j ≤ 99 then .append (nd (j - 97)) t QChorus.Witness.X
  else .orch_step (bgate (n + 1))

/-! ## Frames -/

/-- Where an instance does not step, its state does not change. -/
theorem bscAt_frame {y n : ℕ} (h : ¬ StepOf y n) : bscAt (n + 1) y = bscAt n y := by
  simp only [bscAt, Composed.Witness.nowOf_frame h, Composed.Witness.loc_frame h]

/-- The gate's state changes only at the correct validators' openings and
completions and at the end-of-plateau tick. -/
theorem bgate_frame {n : ℕ} (h : ¬ (4 ≤ n % 102 ∧ n % 102 ≤ 6) ∧ ¬ (93 ≤ n % 102 ∧ n % 102 ≤ 95) ∧
    n % 102 ≠ 101) : bgate (n + 1) = bgate n := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [bgate, Gate.State.mk.injEq]
  and_intros <;> first | exact (by omega : (n + 1) / 102 = n / 102) |
    (funext i s; simp only [decide_eq_decide]; have := i.isLt; omega)

end Composed.WitnessByz
