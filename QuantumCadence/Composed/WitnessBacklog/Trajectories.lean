import QuantumCadence.Composed.WitnessStall.Slot0

/-! # Composed.Witness.Backlog.Trajectories — the stalled and the declined instance, at every slot

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R1.
The backlog witness ([WitnessBacklog.lean](../WitnessBacklog.lean)) runs
three kinds of instance of Quantum Chorus over Coda; this file gives the
transitions of the two that the composed witness and the stall witness do
not give at every slot:

* **the stalled instance**: the composed witness's fast path
  ([Witness/Slot.lean](../Witness/Slot.lean), `qst k t`), interrupted after
  its step 63 (every validator has fast-finalized and sent its `Finalized`
  message, nobody has received one) and resumed later. Its steps 64–83
  (the receipts of the `Finalized` messages and the halts) are transitions
  at **every** clock reading (`step_late`): only the receipt of a chunk
  reads the clock;
* **the declined instance** of the stall witness
  ([WitnessStall/Slot0.lean](../WitnessStall/Slot0.lean), `dst k t`), there
  at slot 0 only, here at slot `x`'s configuration `scfg x`: each of its 76
  steps is a transition at every clock reading `t ≥ D = x + 1`
  (`step_dslotX`), and its rules are disabled before it starts and after
  every validator has halted (`drule_disabled_startX`,
  `drule_disabled_endX`). The states are the stall witness's: they do not
  depend on the slot. -/

namespace Composed.Witness.Backlog

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness.Stall (dst dlbl fbD participating_dst declined_dst halted_dst dhalted_end)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited
attribute [local instance] fbS

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step, so a given step leaves some of its
-- entries unused.
set_option linter.unusedSimpArgs false

/-! ## The stalled instance, resumed -/

/-- **The stalled instance's steps 64–83 are transitions at every clock
reading**: the receipts of the `Finalized` messages and the halts read no
deadline. -/
theorem step_late {x t : ℕ} (k : Nat) (h1 : 64 ≤ k) (h2 : k < 84) :
    (qsys x).tr (qth x) (qst k t) (QChorus.Witness.lblAt k) (qst (k + 1) t) := by
  open QChorus.Witness in
  rcases (show (64 ≤ k ∧ k < 80) ∨ (80 ≤ k ∧ k < 84) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lbl_recv_finalized h1 h2]; exact step_recv_finalized k _ _ (by dsimp only; omega)
  · rw [lbl_halt h1 h2]; exact step_halt k _ (by dsimp only; omega)

/-! ## The declined instance at slot `x` -/

-- Exposes a Quantum Chorus transition between two `dst` states at slot
-- `x`'s configuration as a conjunction over the step count and the clock.
local macro "dexpose" : tactic =>
  `(tactic| (
    simp only [qsys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, dst, qth, System.qtheory, scfg, QChorus.State.mk.injEq,
      fbD, Coda.State.mk.injEq, WitnessDecline.E0_apply, WitnessDecline.F0_apply,
      WitnessDecline.X0_apply, System.good, QChorus.Witness.byz_w, QChorus.Witness.member_w,
      QChorus.Witness.supermajority_w, QChorus.Witness.gtt_w, -Fin.val_fin_lt, -Fin.val_fin_le,
      -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- The same for the Coda transition inside `halt` (its `stop`).
local macro "dcoda" : tactic =>
  `(tactic| (
    simp +instances only [System.fbOf, Coda.fallbackConsensusSafety,
      Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, Coda.State.mk.injEq, QChorus.Witness.byz_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- Closes one conjunct: arithmetic over the step count, an equation between
-- vectors, or a quorum existential (all four validators).
local macro "dclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2, 3], by decide, by decide, ?_⟩; intro S hS; clear hS; grind)))

-- Closes every conjunct.
local macro "dclose" : tactic => `(tactic| (and_intros <;> dclose1))

variable {x t : ℕ}

/-- Steps 0–3: validator `i` declines, voting `⊥`, once the deadline
`D = x + 1` has passed. -/
theorem step_declineX (k : Nat) (i : Fin 4) (h : k = i.val) (ht : x + 1 ≤ t) :
    (qsys x).tr (qth x) (dst k t) (.decline i WitnessDecline.E0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 4–19: validator `i` receives the decline vote of `s`. -/
theorem step_recv_voteX (k : Nat) (i s : Fin 4) (h : k = 4 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (dst k t) (.recv_vote i s WitnessDecline.E0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 20–23: validator `i` forms the fast entry for `⊥`. -/
theorem step_entry_fastX (k : Nat) (i : Fin 4) (h : k = 20 + i.val) :
    (qsys x).tr (qth x) (dst k t) (.entry_fast i () none) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 24–27: validator `i` sends its path vote, fast for `⊥`. -/
theorem step_pathvoteX (k : Nat) (i : Fin 4) (h : k = 24 + i.val) :
    (qsys x).tr (qth x) (dst k t) (.pathvote i WitnessDecline.F0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 28–43: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvoteX (k : Nat) (i s : Fin 4) (h : k = 28 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (dst k t) (.recv_pathvote i s WitnessDecline.F0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 44–47: validator `i` sees the fast-path threshold for `⊥`. -/
theorem step_note_fastX (k : Nat) (i : Fin 4) (h : k = 44 + i.val) :
    (qsys x).tr (qth x) (dst k t) (.note_fast i () none) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 48–51: validator `i` finalizes the empty meta-block on the fast
path. -/
theorem step_fast_finalizeX (k : Nat) (i : Fin 4) (h : k = 48 + i.val) :
    (qsys x).tr (qth x) (dst k t) (.fast_finalize i WitnessDecline.X0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 52–67: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalizedX (k : Nat) (i s : Fin 4) (h : k = 52 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (dst k t) (.recv_finalized i s WitnessDecline.X0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 68–71: validator `i` halts, having only declined, and stops Coda. -/
theorem step_haltX (k : Nat) (i : Fin 4) (h : k = 68 + i.val) :
    (qsys x).tr (qth x) (dst k t) (.halt i WitnessDecline.X0) (dst (k + 1) t) := by
  subst h; dexpose; and_intros <;> first | dclose1 | (dcoda; dclose)

/-- Step 72: validator 0, halted, proposes the value `()`: it starts
participating and sends its chunks, which nobody records. -/
theorem step_proposeX (k : Nat) (h : k = 72) :
    (qsys x).tr (qth x) (dst k t) (.propose 0 () (some ())) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 73–75: validator `i ≠ 0`, halted, starts participating. -/
theorem step_participateX (k : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (h : k = 72 + i.val) :
    (qsys x).tr (qth x) (dst k t) (.participate i) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- **The clock moves forward**, nothing else changes. -/
theorem step_dtickX (k : Nat) {t' : Nat} (h : t ≤ t') :
    (qsys x).tr (qth x) (dst k t) (.tick t') (dst k t') := by
  dexpose; dclose

-- Reads the label of one phase.
local macro "dlb" : tactic =>
  `(tactic| (unfold Composed.Witness.Stall.dlbl; split_ifs <;> first | rfl | (exfalso; omega)))

/-- **Every step of the declined trajectory is a transition at slot `x`**,
at a clock reading at or after `D = x + 1`. -/
theorem step_dslotX (k : Nat) (hk : k < 76) (ht : x + 1 ≤ t) :
    (qsys x).tr (qth x) (dst k t) (dlbl k) (dst (k + 1) t) := by
  rcases (show k < 4 ∨ (4 ≤ k ∧ k < 20) ∨ (20 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 28) ∨
      (28 ≤ k ∧ k < 44) ∨ (44 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 52) ∨ (52 ≤ k ∧ k < 68) ∨
      (68 ≤ k ∧ k < 72) ∨ k = 72 ∨ (72 < k ∧ k < 76) by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | h | ⟨h1, h2⟩
  · rw [show dlbl k = .decline ⟨k, h⟩ WitnessDecline.E0 by dlb]
    exact step_declineX k _ rfl ht
  · rw [show dlbl k = .recv_vote ⟨(k - 4) / 4, by omega⟩ ⟨(k - 4) % 4, by omega⟩ WitnessDecline.E0
      by dlb]
    exact step_recv_voteX k _ _ (by dsimp only; omega)
  · rw [show dlbl k = .entry_fast ⟨k - 20, by omega⟩ () none by dlb]
    exact step_entry_fastX k _ (by dsimp only; omega)
  · rw [show dlbl k = .pathvote ⟨k - 24, by omega⟩ WitnessDecline.F0 by dlb]
    exact step_pathvoteX k _ (by dsimp only; omega)
  · rw [show dlbl k = .recv_pathvote ⟨(k - 28) / 4, by omega⟩ ⟨(k - 28) % 4, by omega⟩
      WitnessDecline.F0 by dlb]
    exact step_recv_pathvoteX k _ _ (by dsimp only; omega)
  · rw [show dlbl k = .note_fast ⟨k - 44, by omega⟩ () none by dlb]
    exact step_note_fastX k _ (by dsimp only; omega)
  · rw [show dlbl k = .fast_finalize ⟨k - 48, by omega⟩ WitnessDecline.X0 by dlb]
    exact step_fast_finalizeX k _ (by dsimp only; omega)
  · rw [show dlbl k = .recv_finalized ⟨(k - 52) / 4, by omega⟩ ⟨(k - 52) % 4, by omega⟩
      WitnessDecline.X0 by dlb]
    exact step_recv_finalizedX k _ _ (by dsimp only; omega)
  · rw [show dlbl k = .halt ⟨k - 68, by omega⟩ WitnessDecline.X0 by dlb]
    exact step_haltX k _ (by dsimp only; omega)
  · rw [show dlbl k = .propose 0 () (some ()) by dlb]
    exact step_proposeX k h
  · rw [show dlbl k = .participate ⟨k - 72, by omega⟩ by dlb]
    exact step_participateX k _ (by dsimp only; omega) (by dsimp only; omega)

/-- **Before the declined trajectory starts, no rule is enabled**: nobody
participates or has declined. -/
theorem drule_disabled_startX {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) (t : Nat) :
    ¬ Enabled (qsys x) (qth x) (dst 0 t) l := fun he => by
  obtain ⟨h, -⟩ := active_of_rule hl ha he
  rcases h with h | h
  · exact absurd ((participating_dst 0 t i).1 h) (by omega)
  · exact absurd ((declined_dst 0 t i).1 h) (by omega)

/-- **From step 72 on, no rule is enabled**: everybody has halted. -/
theorem drule_disabled_endX {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) {k : Nat}
    (hk : 72 ≤ k) (t : Nat) : ¬ Enabled (qsys x) (qth x) (dst k t) l := fun he =>
  (active_of_rule hl ha he).2 (dhalted_end hk t i)

end Composed.Witness.Backlog

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Backlog.step_late' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.step_late

/--
info: 'Composed.Witness.Backlog.step_dslotX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.step_dslotX
