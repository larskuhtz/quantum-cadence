import QuantumCadence.Composed.Witness.Slot
import QuantumCadence.QChorus.WitnessDecline

/-! # Composed.Witness.Stall.Slot0 — the declined slot's Quantum Chorus, as the stall witness runs it

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage W1.
The trajectory of slot 0's instance of Quantum Chorus over Coda in the
stall witness ([WitnessStall.lean](../WitnessStall.lean)): every validator
declines, the slot ends empty on the fast path, every validator halts while
it has only declined, and afterwards every validator starts participating
(the late `participate` and `propose` that the gate's catch-up gives it).
The configuration is slot 0's of the composed witness (`scfg 0`: `D = 1`,
`D + Δ = 2`, `D + 2Δ = 3`, validator 0 the one proposer); the model's clock
`now` is a parameter.

* `dst k t` is the instance's state after `k` steps of the trajectory
  (`0 ≤ k ≤ 76`), with `now = t`. Its labels (`dlbl k`): every validator
  declines, voting `⊥` (steps 0–3), receives every decline vote (4–19),
  forms the fast entry for `⊥` (20–23), sends its path vote fast for `⊥`
  (24–27), receives every path vote (28–43), sees the fast-path threshold
  for `⊥` (44–47), finalizes the empty meta-block on the fast path (48–51),
  receives every `Finalized` message (52–67) and halts (68–71); then
  validator 0 proposes (72), its chunks recorded by nobody since everybody
  has halted, and validators 1–3 start participating (73–75). Steps 0–67
  are those of `QChorus.WitnessDecline.Empty` at `D = 0`.
* `step_dslot`: each of the 76 steps is a transition at every clock reading
  `t ≥ D = 1` (declining needs the deadline passed); `step_dtick`: the clock
  moves forward without changing anything else.
* At `k = 0` no rule of any validator is enabled, since nobody participates
  or has declined; from `k = 72` on none is, and no message can be
  received, since everybody has halted. -/

namespace Composed.Witness.Stall

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited
attribute [local instance] fbS

/-! ## The states -/

/-- Coda's state after `k` steps of the trajectory: the initial state, with
validator `j` stopped once its `halt` (step `68 + j`) is past. -/
def fbD (k : Nat) : System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (68 + j.val < k) }

/-- **The declined instance's state after `k` steps, with `now = t`.** Each
record is set once the step that sets it is past. -/
def dst (k t : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 72 < k)
  msg_vote s e := decide (e = WitnessDecline.E0 ∧ s.val < k)
  msg_pathvote s f := decide (f = WitnessDecline.F0 ∧ 24 + s.val < k)
  msg_finalized s x := decide (x = WitnessDecline.X0 ∧ 48 + s.val < k)
  local_participating i := decide (72 + i.val < k)
  local_declined i := decide (i.val < k)
  local_halted i := decide (68 + i.val < k)
  rcv_chunk _ _ _ := false
  rcv_vote i s e := decide (e = WitnessDecline.E0 ∧ 4 + 4 * i.val + s.val < k)
  local_efast i _ v := decide (v = none ∧ 20 + i.val < k)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = WitnessDecline.F0 ∧ 28 + 4 * i.val + s.val < k)
  local_fastq i _ v := decide (v = none ∧ 44 + i.val < k)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = WitnessDecline.X0 ∧ 52 + 4 * i.val + s.val < k)
  local_spec _ _ := false
  local_finalized i x := decide (x = WitnessDecline.X0 ∧ 48 + i.val < k)
  now := t
  fb_st := fbD k
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = none ∧ 44 < k)
  aux_fin_fast x := decide (x = WitnessDecline.X0 ∧ 48 < k)
  aux_fin_fb _ := false
  aux_avail _ _ := false

/-- Before its first step the declined instance is in the regular
instance's initial state. -/
theorem dst_zero (t : Nat) : dst 0 t = qst 0 t := by
  simp only [dst, qst, fbD, Composed.Witness.fbAt, Nat.not_lt_zero, and_false, decide_false]

/-! ## The steps -/

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step, so a given step leaves some of its
-- entries unused.
set_option linter.unusedSimpArgs false

-- Exposes a Quantum Chorus transition between two `dst` states as a
-- conjunction over the step count and the clock.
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
-- vectors, or a quorum existential (all four validators; the membership
-- hypothesis is cleared, `grind` does not need it).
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

variable {t : ℕ}

/-- Steps 0–3: validator `i` declines, voting `⊥`, once the deadline
`D = 1` has passed. -/
theorem step_decline (k : Nat) (i : Fin 4) (h : k = i.val) (ht : 1 ≤ t) :
    (qsys 0).tr (qth 0) (dst k t) (.decline i WitnessDecline.E0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 4–19: validator `i` receives the decline vote of `s`. -/
theorem step_recv_vote (k : Nat) (i s : Fin 4) (h : k = 4 + 4 * i.val + s.val) :
    (qsys 0).tr (qth 0) (dst k t) (.recv_vote i s WitnessDecline.E0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 20–23: validator `i` forms the fast entry for `⊥`. -/
theorem step_entry_fast (k : Nat) (i : Fin 4) (h : k = 20 + i.val) :
    (qsys 0).tr (qth 0) (dst k t) (.entry_fast i () none) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 24–27: validator `i` sends its path vote, fast for `⊥`. -/
theorem step_pathvote (k : Nat) (i : Fin 4) (h : k = 24 + i.val) :
    (qsys 0).tr (qth 0) (dst k t) (.pathvote i WitnessDecline.F0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 28–43: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (k : Nat) (i s : Fin 4) (h : k = 28 + 4 * i.val + s.val) :
    (qsys 0).tr (qth 0) (dst k t) (.recv_pathvote i s WitnessDecline.F0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 44–47: validator `i` sees the fast-path threshold for `⊥`. -/
theorem step_note_fast (k : Nat) (i : Fin 4) (h : k = 44 + i.val) :
    (qsys 0).tr (qth 0) (dst k t) (.note_fast i () none) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 48–51: validator `i` finalizes the empty meta-block on the fast
path. -/
theorem step_fast_finalize (k : Nat) (i : Fin 4) (h : k = 48 + i.val) :
    (qsys 0).tr (qth 0) (dst k t) (.fast_finalize i WitnessDecline.X0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 52–67: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (k : Nat) (i s : Fin 4) (h : k = 52 + 4 * i.val + s.val) :
    (qsys 0).tr (qth 0) (dst k t) (.recv_finalized i s WitnessDecline.X0) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 68–71: validator `i` halts, having only declined, and stops Coda. -/
theorem step_halt (k : Nat) (i : Fin 4) (h : k = 68 + i.val) :
    (qsys 0).tr (qth 0) (dst k t) (.halt i WitnessDecline.X0) (dst (k + 1) t) := by
  subst h; dexpose; and_intros <;> first | dclose1 | (dcoda; dclose)

/-- Step 72: validator 0, halted, proposes the value `()`: it starts
participating and sends its chunks, which nobody records. -/
theorem step_propose (k : Nat) (h : k = 72) :
    (qsys 0).tr (qth 0) (dst k t) (.propose 0 () (some ())) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- Steps 73–75: validator `i ≠ 0`, halted, starts participating. -/
theorem step_participate (k : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (h : k = 72 + i.val) :
    (qsys 0).tr (qth 0) (dst k t) (.participate i) (dst (k + 1) t) := by
  subst h; dexpose; dclose

/-- **The clock moves forward**, nothing else changes. -/
theorem step_dtick (k : Nat) {t' : Nat} (h : t ≤ t') :
    (qsys 0).tr (qth 0) (dst k t) (.tick t') (dst k t') := by
  dexpose; dclose

/-! ## The labels -/

/-- **The label of the trajectory's step `k`.** -/
def dlbl (k : Nat) : L :=
  if h : k < 4 then .decline ⟨k, h⟩ WitnessDecline.E0
  else if h : k < 20 then .recv_vote ⟨(k - 4) / 4, by omega⟩ ⟨(k - 4) % 4, by omega⟩ WitnessDecline.E0
  else if h : k < 24 then .entry_fast ⟨k - 20, by omega⟩ () none
  else if h : k < 28 then .pathvote ⟨k - 24, by omega⟩ WitnessDecline.F0
  else if h : k < 44 then
    .recv_pathvote ⟨(k - 28) / 4, by omega⟩ ⟨(k - 28) % 4, by omega⟩ WitnessDecline.F0
  else if h : k < 48 then .note_fast ⟨k - 44, by omega⟩ () none
  else if h : k < 52 then .fast_finalize ⟨k - 48, by omega⟩ WitnessDecline.X0
  else if h : k < 68 then
    .recv_finalized ⟨(k - 52) / 4, by omega⟩ ⟨(k - 52) % 4, by omega⟩ WitnessDecline.X0
  else if h : k < 72 then .halt ⟨k - 68, by omega⟩ WitnessDecline.X0
  else if k = 72 then .propose 0 () (some ())
  else if h : k < 76 then .participate ⟨k - 72, by omega⟩
  else .tick 0

-- Reads the label of one phase.
local macro "dlb" : tactic => `(tactic| (unfold dlbl; split_ifs <;> first | rfl | (exfalso; omega)))

/-- **Every step of the trajectory is a transition**, at a clock reading at
or after `D = 1`. -/
theorem step_dslot (k : Nat) (hk : k < 76) (ht : 1 ≤ t) :
    (qsys 0).tr (qth 0) (dst k t) (dlbl k) (dst (k + 1) t) := by
  rcases (show k < 4 ∨ (4 ≤ k ∧ k < 20) ∨ (20 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 28) ∨
      (28 ≤ k ∧ k < 44) ∨ (44 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 52) ∨ (52 ≤ k ∧ k < 68) ∨
      (68 ≤ k ∧ k < 72) ∨ k = 72 ∨ (72 < k ∧ k < 76) by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | h | ⟨h1, h2⟩
  · rw [show dlbl k = .decline ⟨k, h⟩ WitnessDecline.E0 by dlb]
    exact step_decline k _ rfl ht
  · rw [show dlbl k = .recv_vote ⟨(k - 4) / 4, by omega⟩ ⟨(k - 4) % 4, by omega⟩ WitnessDecline.E0
      by dlb]
    exact step_recv_vote k _ _ (by dsimp only; omega)
  · rw [show dlbl k = .entry_fast ⟨k - 20, by omega⟩ () none by dlb]
    exact step_entry_fast k _ (by dsimp only; omega)
  · rw [show dlbl k = .pathvote ⟨k - 24, by omega⟩ WitnessDecline.F0 by dlb]
    exact step_pathvote k _ (by dsimp only; omega)
  · rw [show dlbl k = .recv_pathvote ⟨(k - 28) / 4, by omega⟩ ⟨(k - 28) % 4, by omega⟩
      WitnessDecline.F0 by dlb]
    exact step_recv_pathvote k _ _ (by dsimp only; omega)
  · rw [show dlbl k = .note_fast ⟨k - 44, by omega⟩ () none by dlb]
    exact step_note_fast k _ (by dsimp only; omega)
  · rw [show dlbl k = .fast_finalize ⟨k - 48, by omega⟩ WitnessDecline.X0 by dlb]
    exact step_fast_finalize k _ (by dsimp only; omega)
  · rw [show dlbl k = .recv_finalized ⟨(k - 52) / 4, by omega⟩ ⟨(k - 52) % 4, by omega⟩
      WitnessDecline.X0 by dlb]
    exact step_recv_finalized k _ _ (by dsimp only; omega)
  · rw [show dlbl k = .halt ⟨k - 68, by omega⟩ WitnessDecline.X0 by dlb]
    exact step_halt k _ (by dsimp only; omega)
  · rw [show dlbl k = .propose 0 () (some ()) by dlb]
    exact step_propose k h
  · rw [show dlbl k = .participate ⟨k - 72, by omega⟩ by dlb]
    exact step_participate k _ (by dsimp only; omega) (by dsimp only; omega)

/-- The trajectory's steps 0–3 are the declines. -/
theorem dlbl_decline {k : Nat} (h : k < 4) : dlbl k = .decline ⟨k, h⟩ WitnessDecline.E0 := by dlb

/-- The trajectory's step 72 is validator 0's proposal. -/
theorem dlbl_propose {k : Nat} (h : k = 72) : dlbl k = .propose 0 () (some ()) := by dlb

/-- The trajectory's steps 73–75 are the participations. -/
theorem dlbl_participate {k : Nat} (h1 : 72 < k) (h2 : k < 76) :
    dlbl k = .participate ⟨k - 72, by omega⟩ := by dlb

/-- The trajectory's labels are no inputs from step 4 through step 71. -/
theorem dlbl_not_input {k : Nat} (h1 : 4 ≤ k) (h2 : k < 72) :
    ¬ QChorus.Label.isInput (dlbl k) := by
  unfold dlbl
  split_ifs <;> first | exact id | (exfalso; omega)

/-! ## The states at which the clock moves -/

/-- Who participates after `k` steps. -/
theorem participating_dst (k t : Nat) (i : Fin 4) : Participating (dst k t) i ↔ 72 + i.val < k := by
  simp [Participating, dst]

/-- Who has declined after `k` steps. -/
theorem declined_dst (k t : Nat) (i : Fin 4) : Declined (dst k t) i ↔ i.val < k := by
  simp [Declined, dst]

/-- Who has halted after `k` steps. -/
theorem halted_dst (k t : Nat) (i : Fin 4) : Halted (dst k t) i ↔ 68 + i.val < k := by
  simp [Halted, dst]

/-- The instance's clock is `t`. -/
theorem now_dst (k t : Nat) : Now (dst k t) = t := rfl

/-- **Before the trajectory starts, no rule is enabled**: nobody
participates or has declined. -/
theorem drule_disabled_start {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) (t : Nat) :
    ¬ Enabled (qsys 0) (qth 0) (dst 0 t) l := fun he => by
  obtain ⟨h, -⟩ := active_of_rule hl ha he
  rcases h with h | h
  · exact absurd ((participating_dst 0 t i).1 h) (by omega)
  · exact absurd ((declined_dst 0 t i).1 h) (by omega)

/-- After step 71 every validator has halted. -/
theorem dhalted_end {k : Nat} (hk : 72 ≤ k) (t : Nat) (i : Fin 4) : Halted (dst k t) i :=
  (halted_dst k t i).2 (by have := i.isLt; omega)

/-- **From step 72 on, no rule is enabled**: everybody has halted. -/
theorem drule_disabled_end {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) {k : Nat}
    (hk : 72 ≤ k) (t : Nat) : ¬ Enabled (qsys 0) (qth 0) (dst k t) l := fun he =>
  (active_of_rule hl ha he).2 (dhalted_end hk t i)

/-- A message has been sent only once the trajectory has started. -/
theorem dsent_pos {k t : Nat} :
    ((∃ p R v, SentChunk (dst k t) p R v) ∨ (∃ s e, SentVote (dst k t) s e) ∨
      (∃ s f, SentPathVote (dst k t) s f) ∨ (∃ s y, SentFinalized (dst k t) s y)) → 0 < k := by
  rintro (⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
    simp [SentChunk, SentVote, SentPathVote, SentFinalized, dst] at h <;> omega

/-- Nobody ever inputs to Coda: Coda's state records no input. -/
theorem dno_input (k t : Nat) (i : Fin 4) (a : FbBlock Unit Unit) :
    ¬ fbS.hasInput (fbPart (dst k t)) i a := by
  simp +instances [fbS, System.fbOf, Coda.fallbackConsensusSafety, Coda.HasInput,
    fbPart, dst, fbD, System.codaStart, Veil.FieldRepresentation.get]

/-- What a validator has finalized after `k` steps: the empty meta-block,
from step `49 + i` on. -/
theorem finalized_dst (k t : Nat) (i : Fin 4) (v : Block Unit Unit) :
    (dst k t).local_finalized i v = true ↔ v = WitnessDecline.X0 ∧ 48 + i.val < k := by
  simp [dst]

end Composed.Witness.Stall

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Stall.step_dslot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.step_dslot

/--
info: 'Composed.Witness.Stall.drule_disabled_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.drule_disabled_end
