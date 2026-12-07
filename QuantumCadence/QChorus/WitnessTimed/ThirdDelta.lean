import QuantumCadence.QChorus.WitnessDecline

/-! # QChorus.WitnessTimed.ThirdDelta — the run that needs the third `Δ` of slot totality

`QChorus.slot_totality` bounds the halt of every correct validator by
`max(t, GST) + 3Δ` from any correct halt at `t`. The third `Δ` is needed
([FixedSchedule.md](../../../docs/FixedSchedule.md) §4.2, "The form the gate
uses"): `f + 1` correct validators open the slot on time and, with the
Byzantine ones, finalize on the fast path and halt before `D`; the other `f`
correct validators have not opened the slot and cannot decline it before
`D`. This file is that run, at `n = 4`, `f = 1`, and shows the bound reached:
validator 0 halts at clock 0, validator 3 at clock 3 and not before
(`run_third_delta_reached`). The premises of `slot_totality`, its caller
conditions included, hold (`premises_satisfiable`), and the theorem is
applied (`run_slot_totality`).

The run also exercises the weaker (N-delivery) of
[FixedSchedule.md](../../../docs/FixedSchedule.md) §5.1: the positive votes
and the path votes of validators 0 and 1 are never delivered to validator 3,
which has only declined; they are "not owed" to it (`VoteNotOwed`,
`PathVoteNotOwed`), at every index (`run_not_owed`).

## The configuration

Four validators, `Fin 4`, under the concrete quorum system `nsetB`
(`n = 4`, `f = 1`, validator 2 Byzantine), passed explicitly. The rest is
`Witness.cfg` ([Witness.lean](../Witness.lean)): one proposer at
validator 0, every root good, `Δ = 1`, time `ℕ`, deadlines `D = 1`,
`D + Δ = 2`, `D + 2Δ = 3`, so the starting time is `D − Δ = 0`. GST 0.

## The run, by clock reading

* clock 0 (`D − Δ`): validator 0 proposes, validator 1 starts participating;
  both receive their chunks and vote for the root; each receives the votes
  of 0, 1 and of the Byzantine validator 2 (a vote for the root), forms the
  fast entry, sends its path vote, receives the path votes of 0, 1 and 2,
  sees the fast-path threshold, finalizes the meta-block `X` on the fast
  path, receives the `Finalized` messages of 0, 1 and 2, and halts.
  Validator 3 has not opened the slot: it is not active, so every message
  sent to it is delivered in the sense of (N-delivery) by a disabled
  receipt.
* clock 1 (`D`): validator 3 declines, voting `⊥`, and receives its own
  vote.
* clock 2: validator 3 receives the `Finalized` messages of 0 and 1 (the
  last instant of their window counted from its decline), holds `f + 1` of
  them, and finalizes `X` through the echo rule of the halting gadget.
* clock 3: validator 3 receives its own `Finalized` message, holds `2f + 1`
  (from 0, 1 and itself), and halts. It never receives the Byzantine
  validator's `Finalized` message, which no premise owes it.
* then the clock advances by one at every step.

At every clock move no rule of a correct validator is enabled.

## How the proofs are arranged

As in [Empty.lean](Empty.lean): every state is a closed formula in its index
over an explicit clock reading (`stAt n c`), the clock a step function of
the index (`clkT`). -/

namespace QChorus.WitnessTimed.ThirdDelta

open QuantumCadence
open scoped QuantumCadence.Timed
open System
open Witness (S L thW cfg cfg_valid F X F_apply X_apply)

/-- Four validators, validator 2 Byzantine: the concrete family at `n = 4`,
`f = 1`. -/
@[implicit_reducible]
def nsetB : ByzNodeSet (Fin 4) (ByzNSet 4) :=
  byzNodeSetFinGen 4 1 (by decide) (fun i => i.val = 2) (by decide)

/-- The counting facts of the quorum system `nsetB`. -/
theorem cntB : ByzNodeSetCounting (Fin 4) (ByzNSet 4) nsetB :=
  byzNodeSetFinGen_counting 4 1 (by decide) (fun i => i.val = 2) (by decide)

attribute [local instance] nsetB cntB natViewOrder
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetB`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetB := rfl

/-- The composed transition system at `Witness.cfg`, under `nsetB`. -/
noncomputable abbrev sysB := System.rts cfg

/-- The fallback consensus of the composed system, Coda at `Witness.cfg`,
under `nsetB`. -/
@[implicit_reducible]
noncomputable def fbB : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => nsetB.is_byz n) :=
  System.fbOf cfg

/-- Validator 2 is the Byzantine one. -/
theorem byz_b (i : Fin 4) : nsetB.is_byz i = decide (i.val = 2) := rfl

/-- Membership of a validator set under `nsetB`. -/
theorem member_b (a : Fin 4) (q : ByzNSet 4) : nsetB.member a q = decide (a ∈ q.val) := rfl

/-- A supermajority under `nsetB` has at least three members. -/
theorem supermajority_b (q : ByzNSet 4) : nsetB.supermajority q ↔ 3 ≤ q.val.length := by
  dsimp +instances only [nsetB, byzNodeSetFinGen]; omega

/-- More than a third under `nsetB` is at least two members. -/
theorem gtt_b (q : ByzNSet 4) : nsetB.greater_than_third q ↔ 2 ≤ q.val.length := Iff.rfl

/-- A supermajority of correct validators exists under `nsetB`. -/
theorem cqeB : @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetB :=
  Concrete.correctQuorumExists_gen 4 1 (by decide) (fun i => i.val = 2) (by decide)

/-- Every validator but 2 is correct. -/
theorem correct {i : Fin 4} (h : i.val ≠ 2) : Correct i := by
  simp only [Correct, byz_b, decide_eq_true_eq]; exact h

/-- A correct validator is not validator 2. -/
theorem ne_two {i : Fin 4} (h : Correct i) : i.val ≠ 2 := fun h2 => h (by rw [byz_b]; simp [h2])

/-- The vote of validator `s`: for the root, except validator 3's, which is
the decline vote, `⊥` (validator 2's is the vote the Byzantine validator
sends to validators 0 and 1). -/
def Ev (s : Fin 4) : VoteVec Unit Unit := fun _ => if s.val = 3 then none else some ()

/-- `Ev s` read at the proposer. -/
theorem Ev_apply (s : Fin 4) (p : Unit) : Ev s p = if s.val = 3 then none else some () := rfl

/-- The clock reading at index `n`: 0 while validators 0 and 1 run the slot
(0–34); `D = 1` while validator 3 declines (35–37); 2 while it receives the
`Finalized` messages of 0 and 1 and echoes (38–41); 3 while it receives its
own and halts (42–44); then one more at every step. -/
def clkT (n : Nat) : Nat :=
  if n ≤ 34 then 0 else if n ≤ 37 then 1 else if n ≤ 41 then 2 else if n ≤ 44 then 3 else n - 41

/-- Coda's state at index `n`: the initial state, with a validator stopped
once its `halt` step is past (indices 32, 33 and 43). -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with
    local_stopped := fun j => decide ((j.val < 2 ∧ 32 + j.val < n) ∨ (j.val = 3 ∧ 43 < n)) }

/-- The state at index `n` with clock reading `c`. Validator 0 proposes (0),
validator 1 starts participating (1); both receive their chunks (2–3), vote
(4–5), receive the votes of 0, 1 and 2 (6–11), form fast entries (12–13),
send path votes (14–15), receive the path votes of 0, 1 and 2 (16–21), see
the fast-path threshold (22–23), finalize `X` (24–25), receive the
`Finalized` messages of 0, 1 and 2 (26–31) and halt (32–33). Validator 3
declines (35), receives its vote (36), receives the `Finalized` messages of
0 and 1 (38–39), echoes `X` (40), receives its own `Finalized` message (42)
and halts (43). Validator 2 takes no step. -/
def stAt (n c : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < n)
  msg_vote s e := decide (e = Ev s ∧ ((s.val < 2 ∧ 4 + s.val < n) ∨ (s.val = 3 ∧ 35 < n)))
  msg_pathvote s f := decide (f = F ∧ s.val < 2 ∧ 14 + s.val < n)
  msg_finalized s x := decide (x = X ∧ ((s.val < 2 ∧ 24 + s.val < n) ∨ (s.val = 3 ∧ 40 < n)))
  local_participating i := decide (i.val < 2 ∧ i.val < n)
  local_declined i := decide (i.val = 3 ∧ 35 < n)
  local_halted i := decide ((i.val < 2 ∧ 32 + i.val < n) ∨ (i.val = 3 ∧ 43 < n))
  rcv_chunk i _ v := decide (v = some () ∧ i.val < 2 ∧ 2 + i.val < n)
  rcv_vote i s e := decide (e = Ev s ∧ ((i.val < 2 ∧ s.val < 3 ∧ 6 + 3 * i.val + s.val < n) ∨
    (i.val = 3 ∧ s.val = 3 ∧ 36 < n)))
  local_efast i _ v := decide (v = some () ∧ i.val < 2 ∧ 12 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F ∧ i.val < 2 ∧ s.val < 3 ∧ 16 + 3 * i.val + s.val < n)
  local_fastq i _ v := decide (v = some () ∧ i.val < 2 ∧ 22 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X ∧ ((i.val < 2 ∧ s.val < 3 ∧ 26 + 3 * i.val + s.val < n) ∨
    (i.val = 3 ∧ s.val < 2 ∧ 38 + s.val < n) ∨ (i.val = 3 ∧ s.val = 3 ∧ 42 < n)))
  local_spec _ _ := false
  local_finalized i x := decide (x = X ∧ ((i.val < 2 ∧ 24 + i.val < n) ∨ (i.val = 3 ∧ 40 < n)))
  now := c
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 22 < n)
  aux_fin_fast x := decide (x = X ∧ 24 < n)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 22 < n)

/-- The state at index `n`. -/
def st (n : Nat) : S := stAt n (clkT n)

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of a run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

-- Exposes a Quantum Chorus transition between two `stAt` states as a
-- conjunction over the index.
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sysB, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, stAt, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, Ev_apply, F_apply, X_apply,
      System.good, byz_b, member_b, supermajority_b, gtt_b,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- The Coda transition inside `halt` (its `stop`); `+instances` reaches
-- through the fallback instance `System.fbOf`.
local macro "wcoda" : tactic =>
  `(tactic| (
    simp +instances only [System.fbOf, Coda.fallbackConsensusSafety,
      Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, Coda.State.mk.injEq, byz_b,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- Closes one conjunct: arithmetic over the index, an equation between
-- vectors, or a quorum existential (validators 0, 1, 2 for the participants;
-- 0, 1, 3 for the halt of validator 3; 0, 1 for its echo).
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2], by decide, by decide, ?_⟩; intro S hS; simp at hS; grind)
      | (refine ⟨[0, 1, 3], by decide, by decide, ?_⟩; intro S hS; simp at hS; grind)
      | (refine ⟨[0, 1], by decide, by decide, ?_⟩; intro S hS; simp at hS; grind)))

-- Closes every conjunct.
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

-- Evaluates the clock at an index given by linear constraints.
local macro "wclk" : tactic => `(tactic| (unfold clkT; (repeat' split) <;> omega))

/-- Fixes the clock readings of a step from `n` to `n + 1` at `c`, `c'`. -/
theorem st_step {n c c' : Nat} (h : clkT n = c) (h' : clkT (n + 1) = c') (l : L) :
    sysB.tr thW (stAt n c) l (stAt (n + 1) c') → sysB.tr thW (st n) l (st (n + 1)) := by
  unfold st; rw [h, h']; exact id

/-! ## The steps at clock 0: validators 0 and 1 run the slot -/

/-- Index 0: validator 0 proposes `()` and sends every validator its chunk. -/
theorem step_propose : sysB.tr thW (st 0) (.propose 0 () (some ())) (st 1) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Index 1: validator 1 starts participating. -/
theorem step_participate : sysB.tr thW (st 1) (.participate 1) (st 2) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Indices 2–3: validator `i` receives its chunk. -/
theorem step_recv_chunk (n : Nat) (i : Fin 4) (hi : i.val < 2) (h : n = 2 + i.val) :
    sysB.tr thW (st n) (.recv_chunk i () (some ())) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 4–5: validator `i` votes for the root. -/
theorem step_vote (n : Nat) (i : Fin 4) (hi : i.val < 2) (h : n = 4 + i.val) :
    sysB.tr thW (st n) (.vote i (Ev i)) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 6–11: validator `i` receives the vote of `s` (validator 2's is the
Byzantine validator's, a vote for the root). -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (hi : i.val < 2) (hs : s.val < 3)
    (h : n = 6 + 3 * i.val + s.val) :
    sysB.tr thW (st n) (.recv_vote i s (Ev s)) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 12–13: validator `i` forms the fast entry for the root. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (hi : i.val < 2) (h : n = 12 + i.val) :
    sysB.tr thW (st n) (.entry_fast i () (some ())) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 14–15: validator `i` sends its path vote. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (hi : i.val < 2) (h : n = 14 + i.val) :
    sysB.tr thW (st n) (.pathvote i F) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 16–21: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (hi : i.val < 2) (hs : s.val < 3)
    (h : n = 16 + 3 * i.val + s.val) :
    sysB.tr thW (st n) (.recv_pathvote i s F) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 22–23: validator `i` sees the fast-path threshold for the root. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (hi : i.val < 2) (h : n = 22 + i.val) :
    sysB.tr thW (st n) (.note_fast i () (some ())) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 24–25: validator `i` finalizes `X` on the fast path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (hi : i.val < 2) (h : n = 24 + i.val) :
    sysB.tr thW (st n) (.fast_finalize i X) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 26–31: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (hi : i.val < 2) (hs : s.val < 3)
    (h : n = 26 + 3 * i.val + s.val) :
    sysB.tr thW (st n) (.recv_finalized i s X) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 32–33: validator `i` halts, before `D`, and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (hi : i.val < 2) (h : n = 32 + i.val) :
    sysB.tr thW (st n) (.halt i X) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  obtain ⟨iv, hiv⟩ := i
  simp only at hi
  subst h
  rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;>
    (wexpose; and_intros <;> first | wclose1 | (wcoda; wclose))

/-! ## The steps from `D` on: validator 3 -/

/-- Index 35: validator 3 declines at `D = 1`, voting `⊥`. -/
theorem step_decline : sysB.tr thW (st 35) (.decline 3 (Ev 3)) (st 36) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Index 36: validator 3 receives its own vote. -/
theorem step_recv_vote3 : sysB.tr thW (st 36) (.recv_vote 3 3 (Ev 3)) (st 37) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Indices 38–39: validator 3 receives the `Finalized` message of `s`, at
`D + Δ`. -/
theorem step_recv_finalized3 (n : Nat) (s : Fin 4) (hs : s.val < 2) (h : n = 38 + s.val) :
    sysB.tr thW (st n) (.recv_finalized 3 s X) (st (n + 1)) := by
  refine st_step (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Index 40: validator 3, which has only declined, holds `f + 1`
`Finalized` messages for `X`, finalizes `X` and broadcasts its own (the echo
rule, Algorithm 1, line 74 (`ln:qv:echo`)). -/
theorem step_echo3 : sysB.tr thW (st 40) (.echo_finalize 3 X) (st 41) := by
  refine st_step (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Index 42: validator 3 receives its own `Finalized` message, at
`D + 2Δ`. -/
theorem step_recv_finalized33 : sysB.tr thW (st 42) (.recv_finalized 3 3 X) (st 43) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Index 43: validator 3 holds `2f + 1` `Finalized` messages for `X` (from 0,
1 and itself), halts and stops Coda (Algorithm 1, line 76 (`ln:qv:halt`)). -/
theorem step_halt3 : sysB.tr thW (st 43) (.halt 3 X) (st 44) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- Indices 34, 37, 41 and from 44 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : n = 34 ∨ n = 37 ∨ n = 41 ∨ 44 ≤ n) :
    sysB.tr thW (st n) (.tick (clkT (n + 1))) (st (n + 1)) := by
  refine st_step (c := clkT n) (c' := clkT (n + 1)) rfl rfl _ ?_
  have hle : clkT n ≤ clkT (n + 1) := by wclk
  revert hle
  generalize clkT n = c; generalize clkT (n + 1) = c'
  intro hle
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : L :=
  if n = 0 then .propose 0 () (some ())
  else if n = 1 then .participate 1
  else if h : n < 4 then .recv_chunk ⟨n - 2, by omega⟩ () (some ())
  else if h : n < 6 then .vote ⟨n - 4, by omega⟩ (Ev ⟨n - 4, by omega⟩)
  else if h : n < 12 then
    .recv_vote ⟨(n - 6) / 3, by omega⟩ ⟨(n - 6) % 3, by omega⟩ (Ev ⟨(n - 6) % 3, by omega⟩)
  else if h : n < 14 then .entry_fast ⟨n - 12, by omega⟩ () (some ())
  else if h : n < 16 then .pathvote ⟨n - 14, by omega⟩ F
  else if h : n < 22 then .recv_pathvote ⟨(n - 16) / 3, by omega⟩ ⟨(n - 16) % 3, by omega⟩ F
  else if h : n < 24 then .note_fast ⟨n - 22, by omega⟩ () (some ())
  else if h : n < 26 then .fast_finalize ⟨n - 24, by omega⟩ X
  else if h : n < 32 then .recv_finalized ⟨(n - 26) / 3, by omega⟩ ⟨(n - 26) % 3, by omega⟩ X
  else if h : n < 34 then .halt ⟨n - 32, by omega⟩ X
  else if n < 35 then .tick (clkT (n + 1))
  else if n < 36 then .decline 3 (Ev 3)
  else if n < 37 then .recv_vote 3 3 (Ev 3)
  else if n < 38 then .tick (clkT (n + 1))
  else if h : n < 40 then .recv_finalized 3 ⟨n - 38, by omega⟩ X
  else if n < 41 then .echo_finalize 3 X
  else if n < 42 then .tick (clkT (n + 1))
  else if n < 43 then .recv_finalized 3 3 X
  else if n < 44 then .halt 3 X
  else .tick (clkT (n + 1))

-- Reads the label of one phase.
local macro "wlbl" : tactic =>
  `(tactic| (simp (disch := omega) only [lblAt, if_pos, if_neg, dif_pos, dif_neg]))

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sysB.tr thW (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n < 4) ∨ (4 ≤ n ∧ n < 6) ∨ (6 ≤ n ∧ n < 12) ∨
      (12 ≤ n ∧ n < 14) ∨ (14 ≤ n ∧ n < 16) ∨ (16 ≤ n ∧ n < 22) ∨ (22 ≤ n ∧ n < 24) ∨
      (24 ≤ n ∧ n < 26) ∨ (26 ≤ n ∧ n < 32) ∨ (32 ≤ n ∧ n < 34) ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨
      n = 37 ∨ (38 ≤ n ∧ n < 40) ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ 44 ≤ n by omega)
    with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | ⟨h1, h2⟩ | h | h | h | h | h
  · subst h; exact step_propose
  · subst h; exact step_participate
  · rw [show lblAt n = .recv_chunk ⟨n - 2, by omega⟩ () (some ()) by wlbl]
    exact step_recv_chunk n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .vote ⟨n - 4, by omega⟩ (Ev ⟨n - 4, by omega⟩) by wlbl]
    exact step_vote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_vote ⟨(n - 6) / 3, by omega⟩ ⟨(n - 6) % 3, by omega⟩
      (Ev ⟨(n - 6) % 3, by omega⟩) by wlbl]
    exact step_recv_vote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .entry_fast ⟨n - 12, by omega⟩ () (some ()) by wlbl]
    exact step_entry_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .pathvote ⟨n - 14, by omega⟩ F by wlbl]
    exact step_pathvote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_pathvote ⟨(n - 16) / 3, by omega⟩ ⟨(n - 16) % 3, by omega⟩ F by wlbl]
    exact step_recv_pathvote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .note_fast ⟨n - 22, by omega⟩ () (some ()) by wlbl]
    exact step_note_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .fast_finalize ⟨n - 24, by omega⟩ X by wlbl]
    exact step_fast_finalize n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_finalized ⟨(n - 26) / 3, by omega⟩ ⟨(n - 26) % 3, by omega⟩ X by wlbl]
    exact step_recv_finalized n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .halt ⟨n - 32, by omega⟩ X by wlbl]
    exact step_halt n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkT (n + 1)) by wlbl]; exact step_tick n (by omega)
  · subst h; exact step_decline
  · subst h; exact step_recv_vote3
  · rw [show lblAt n = .tick (clkT (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .recv_finalized 3 ⟨n - 38, by omega⟩ X by wlbl]
    exact step_recv_finalized3 n _ (by dsimp only; omega) (by dsimp only; omega)
  · subst h; exact step_echo3
  · rw [show lblAt n = .tick (clkT (n + 1)) by wlbl]; exact step_tick n (by omega)
  · subst h; exact step_recv_finalized33
  · subst h; exact step_halt3
  · rw [show lblAt n = .tick (clkT (n + 1)) by wlbl]; exact step_tick n (by omega)

/-- Index 0 is an initial state. -/
theorem starts : sysB.init thW (st 0) := by
  simp only [sysB, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, stAt, clkT, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbB

/-! ## The run -/

/-- **The run**: indices 0–44 as above, the clock reading `clkT n` at index
`n`; GST 0. -/
noncomputable def run : QRun thW where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := starts
  steps := steps
  clk := clkT
  clk_mono n := by wclk
  clk_unbounded t := ⟨t + 45, by wclk⟩
  gst := 0

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = clkT n := rfl

/-- The reference time `max(clk N, GST)` of index `N`. -/
theorem ref_run (N : Nat) : run.ref N = clkT N := by
  simp only [TLRun.ref, clk_run]; show max (clkT N) 0 = clkT N; omega

/-! ## (N-delivery) -/

/-- **A delivery from the index `R` on**: a message held at every index from
`R` on, where the clock reads at most `τ + Δ`, has a delivery step for the
obligation at `N`. -/
theorem deliver_from {N R : Nat} {held : S → Prop} {recv : L}
    (hheld : ∀ n, R ≤ n → held (st n)) (hwin : clkT R ≤ clkT N + 1) :
    ∃ n, DeliveryStep 1 run N held recv n := by
  refine ⟨max N R, le_max_left _ _, ?_, ?_, Or.inl (hheld _ (le_max_right _ _))⟩ <;>
    rw [ref_run, clk_run]
  · exact run.clk_le_of_le (le_max_left _ _)
  · rcases le_total N R with h | h
    · rw [max_eq_right h]; exact hwin
    · rw [max_eq_left h]; exact Nat.le_succ _

/-- **A delivery at the index of the obligation itself**: the message is held
there, or its receipt is disabled. -/
theorem deliver_now {N : Nat} {held : S → Prop} {recv : L}
    (h : held (st N) ∨ ¬ Enabled sysB thW (st N) recv) :
    ∃ n, DeliveryStep 1 run N held recv n :=
  ⟨N, le_rfl, by rw [ref_run, clk_run], by rw [ref_run, clk_run]; exact Nat.le_succ _, h⟩

/-- Validator `i` has halted at index `n`. -/
theorem halted_iff (n : Nat) (i : Fin 4) :
    Halted (st n) i ↔ (i.val < 2 ∧ 32 + i.val < n) ∨ (i.val = 3 ∧ 43 < n) :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Validator 3 never participates. -/
theorem not_participating3 (n : Nat) {i : Fin 4} (h : i.val = 3) : ¬ Participating (st n) i :=
  fun hp => by have := of_decide_eq_true hp; omega

/-- The vote of a participant, for the root, is not owed to validator 3. -/
theorem vote_not_owed (n : Nat) {i s : Fin 4} (h : i.val = 3) (hs : s.val ≠ 3) :
    VoteNotOwed thW (st n) i (Ev s) :=
  ⟨not_participating3 n h, (), by show Ev s () ≠ none; simp [Ev_apply, hs]⟩

/-- The path vote of a participant is not owed to validator 3. -/
theorem pathvote_not_owed (n : Nat) {i : Fin 4} (h : i.val = 3) :
    PathVoteNotOwed thW (st n) i F :=
  ⟨not_participating3 n h, (), by decide⟩

/-- **(N-delivery)** at `Δ = 1`. Between validators 0 and 1 every message is
received at clock 0. To validator 3: chunks are never received (it never
participates); the votes and path votes of 0 and 1 are not owed to it; the
`Finalized` messages of 0 and 1 meet a disabled receipt while it is not
active and are received at `D + Δ`; its own vote and `Finalized` message
are received within `Δ`. Messages to a halted recipient meet a disabled
receipt. -/
theorem run_delivery : NDelivery 1 run where
  chunk N p i v _ hi h := by
    obtain ⟨rfl, -⟩ := of_decide_eq_true h
    have := i.isLt; have := ne_two hi
    by_cases hi2 : i.val < 2
    · exact deliver_from (R := 3 + i.val) (fun n hn => decide_eq_true ⟨rfl, hi2, by omega⟩)
        (by wclk)
    · exact deliver_now (Or.inr fun he =>
        not_participating3 N (by omega) (Liveness.enabled_recv_chunk_iff.mp he).1.2.1)
  vote N s e i _ hi h := by
    have := i.isLt; have := s.isLt; have := ne_two hi
    obtain ⟨rfl, ⟨hs, hN⟩ | ⟨hs, hN⟩⟩ := of_decide_eq_true h
    · by_cases hi2 : i.val < 2
      · exact deliver_from (R := 7 + 3 * i.val + s.val)
          (fun n hn => Or.inl (decide_eq_true ⟨rfl, Or.inl ⟨hi2, by omega, by omega⟩⟩)) (by wclk)
      · exact deliver_now (Or.inl (Or.inr (vote_not_owed N (by omega) (by omega))))
    · by_cases hi2 : i.val < 2
      · exact deliver_now (Or.inr fun he => (Liveness.enabled_recv_vote_iff.mp he).1.2.2
          ((halted_iff N i).mpr (Or.inl ⟨hi2, by omega⟩)))
      · exact deliver_from (R := 37)
          (fun n hn => Or.inl (decide_eq_true ⟨rfl, Or.inr ⟨by omega, hs, by omega⟩⟩)) (by wclk)
  pathvote N s f i _ hi h := by
    have := i.isLt; have := s.isLt; have := ne_two hi
    obtain ⟨rfl, hs, hN⟩ := of_decide_eq_true h
    by_cases hi2 : i.val < 2
    · exact deliver_from (R := 17 + 3 * i.val + s.val)
        (fun n hn => Or.inl (decide_eq_true ⟨rfl, hi2, by omega, by omega⟩)) (by wclk)
    · exact deliver_now (Or.inl (Or.inr (pathvote_not_owed N (by omega))))
  finalized N s x i _ hi h := by
    have := i.isLt; have := s.isLt; have := ne_two hi
    obtain ⟨rfl, ⟨hs, hN⟩ | ⟨hs, hN⟩⟩ := of_decide_eq_true h
    · by_cases hi2 : i.val < 2
      · exact deliver_from (R := 27 + 3 * i.val + s.val)
          (fun n hn => decide_eq_true ⟨rfl, Or.inl ⟨hi2, by omega, by omega⟩⟩) (by wclk)
      · by_cases hN' : N ≤ 35
        · refine deliver_now (Or.inr fun he => ?_)
          rcases (Liveness.enabled_recv_finalized_iff.mp he).1.2.1 with hp | hd
          · exact not_participating3 N (by omega) hp
          · have := of_decide_eq_true hd; omega
        · exact deliver_from (R := 39 + s.val)
            (fun n hn => decide_eq_true ⟨rfl, Or.inr (Or.inl ⟨by omega, hs, by omega⟩)⟩)
            (by revert hN'; wclk)
    · by_cases hi2 : i.val < 2
      · exact deliver_now (Or.inr fun he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2
          ((halted_iff N i).mpr (Or.inl ⟨hi2, by omega⟩)))
      · exact deliver_from (R := 43)
          (fun n hn => decide_eq_true ⟨rfl, Or.inr (Or.inr ⟨by omega, hs, by omega⟩)⟩)
          (by revert hN; wclk)

/-! ## (L-eager) -/

open Liveness in
/-- **An enabled rule's actor is correct, active and has not halted**: every
rule needs it, at any state. -/
theorem rule_active {s : S} {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i)
    (he : Enabled sysB thW s l) : Correct i ∧ Active s i ∧ ¬ Halted s i := by
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => have h := (enabled_vote_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case entry_fast =>
    have h := (enabled_entry_fast_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case entry_fb_root =>
    have h := (enabled_entry_fb_root_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case entry_fb_bot =>
    have h := (enabled_entry_fb_bot_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case pathvote =>
    have h := (enabled_pathvote_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case speculate => have h := (enabled_speculate_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case note_fast =>
    have h := (enabled_note_fast_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case fast_finalize =>
    have h := (enabled_fast_finalize_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case accept_fast =>
    have h := (enabled_accept_fast_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case accept_fb => have h := (enabled_accept_fb_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case fix_clean => have h := (enabled_fix_clean_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case adopt_fast =>
    have h := (enabled_adopt_fast_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case adopt_fb_root =>
    have h := (enabled_adopt_fb_root_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case adopt_fb_bot =>
    have h := (enabled_adopt_fb_bot_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case fb_input => have h := (enabled_fb_input_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case fallback_finalize =>
    have h := (enabled_fallback_finalize_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case echo_finalize => exact (enabled_echo_finalize_iff.mp he).1
  case halt => exact (enabled_halt_iff.mp he).1

/-- A supermajority under `nsetB` has a member. -/
theorem sm_member {q : ByzNSet 4} (hq : nsetB.supermajority q) : ∃ S, nsetB.member S q = true := by
  rw [supermajority_b] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [member_b, h]⟩

/-- More than a third under `nsetB` has a member. -/
theorem gtt_member {q : ByzNSet 4} (hq : nsetB.greater_than_third q) :
    ∃ S, nsetB.member S q = true := by
  rw [gtt_b] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [member_b, h]⟩

/-- **No supermajority within two validators**: a supermajority under `nsetB`
has three distinct members. -/
theorem sm_two {q : ByzNSet 4} (hq : nsetB.supermajority q) (a b : Nat)
    (h : ∀ S, nsetB.member S q = true → S.val = a ∨ S.val = b) : False := by
  have hlen := (supermajority_b q).mp hq
  have hnd : (q.val.map Fin.val).Nodup := (List.Pairwise.nodup q.property).map Fin.val_injective
  have hsub : (q.val.map Fin.val).toFinset ⊆ {a, b} := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    rcases h S (by simp [member_b, hS]) with h' | h' <;> simp [h']
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at h1
  have h2 : ({a, b} : Finset Nat).card ≤ 2 := Finset.card_le_two
  omega

/-- **Where validators 0 and 1 have halted and validator 3 is not active
(index 34), or everyone has halted (from index 44 on), no rule of a correct
validator is enabled.** -/
theorem quiet_all {n : Nat} (hn : n = 34 ∨ 44 ≤ n) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sysB thW (st n) l := by
  intro he
  obtain ⟨hc, hact, hnh⟩ := rule_active hl ha he
  have := i.isLt; have := ne_two hc
  have hnh' : ¬ ((i.val < 2 ∧ 32 + i.val < n) ∨ (i.val = 3 ∧ 43 < n)) :=
    fun h => hnh ((halted_iff n i).mpr h)
  rcases hact with h | h <;> have := of_decide_eq_true h <;> omega

open Liveness in
/-- **At indices 37 and 41, where the clock moves past `D` and `D + Δ`, no
rule of a correct validator is enabled.** Validators 0 and 1 have halted;
validator 3 has declined, holds only its own vote and, at index 41, the
`Finalized` messages of 0 and 1, and has finalized there. -/
theorem quiet3 {n : Nat} (hn : n = 37 ∨ n = 41) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sysB thW (st n) l := by
  intro he
  have hi3 : i.val = 3 := by
    obtain ⟨hc, hact, hnh⟩ := rule_active hl ha he
    have := i.isLt; have := ne_two hc
    have hnh' : ¬ ((i.val < 2 ∧ 32 + i.val < n) ∨ (i.val = 3 ∧ 43 < n)) :=
      fun h => hnh ((halted_iff n i).mpr h)
    rcases hact with h | h <;> have := of_decide_eq_true h <;> omega
  have hnp := not_participating3 n hi3
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => exact hnp (enabled_vote_iff.mp he).1.2.1
  case entry_fb_root => exact hnp (enabled_entry_fb_root_iff.mp he).1.2.1
  case entry_fb_bot => exact hnp (enabled_entry_fb_bot_iff.mp he).1.2.1
  case speculate => exact hnp (enabled_speculate_iff.mp he).1.2.1
  case accept_fast => exact hnp (enabled_accept_fast_iff.mp he).1.2.1
  case accept_fb => exact hnp (enabled_accept_fb_iff.mp he).1.2.1
  case fix_clean => exact hnp (enabled_fix_clean_iff.mp he).1.2.1
  case adopt_fast => exact hnp (enabled_adopt_fast_iff.mp he).1.2.1
  case adopt_fb_root => exact hnp (enabled_adopt_fb_root_iff.mp he).1.2.1
  case adopt_fb_bot => exact hnp (enabled_adopt_fb_bot_iff.mp he).1.2.1
  case fb_input => exact hnp (enabled_fb_input_iff.mp he).1.2.1
  case fallback_finalize => exact hnp (enabled_fallback_finalize_iff.mp he).1.2.1
  case entry_fast i p v =>
    obtain ⟨-, -, -, q, hq, hall⟩ := enabled_entry_fast_iff.mp he
    refine sm_two hq 3 3 fun S hS => ?_
    obtain ⟨E', hE, -⟩ := hall S hS
    obtain ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩⟩ := of_decide_eq_true hE
    · omega
    · exact Or.inl h
  case pathvote i f =>
    obtain ⟨-, -, hall⟩ := enabled_pathvote_iff.mp he
    rcases hall () with ⟨-, hP⟩ | ⟨-, hP⟩
    · have := (of_decide_eq_true hP).2.1; omega
    · exact Bool.false_ne_true hP
  case note_fast i p v =>
    obtain ⟨-, -, ⟨q, hq, hall⟩, -⟩ := enabled_note_fast_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    obtain ⟨F', hF, -⟩ := hall S hS
    have := (of_decide_eq_true hF).2.1; omega
  case fast_finalize i x =>
    obtain ⟨-, -, hall⟩ := enabled_fast_finalize_iff.mp he
    obtain ⟨v, hv, -⟩ := hall ()
    have := (of_decide_eq_true hv).2.1; omega
  case echo_finalize i x =>
    obtain ⟨-, hnone, q, hq, hall⟩ := enabled_echo_finalize_iff.mp he
    rcases hn with rfl | rfl
    · obtain ⟨S, hS⟩ := gtt_member hq
      have := (of_decide_eq_true (hall S hS)).2; omega
    · exact hnone X (decide_eq_true ⟨rfl, Or.inr ⟨hi3, by omega⟩⟩)
  case halt i x =>
    obtain ⟨-, ⟨q, hq, hall⟩, -⟩ := enabled_halt_iff.mp he
    refine sm_two hq 0 1 fun S hS => ?_
    have := S.isLt
    have := (of_decide_eq_true (hall S hS)).2
    omega

/-- **(L-eager)**: the clock moves at indices 34, 37, 41 and from 44 on, where
no rule of a correct validator is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [clk_run] at hclk
  have hn : n = 34 ∨ n = 37 ∨ n = 41 ∨ 44 ≤ n := by revert hclk; wclk
  rcases hn with h | h | h | h
  · exact absurd he (quiet_all (Or.inl h) hl ha)
  · exact absurd he (quiet3 (Or.inl h) hl ha)
  · exact absurd he (quiet3 (Or.inr h) hl ha)
  · exact absurd he (quiet_all (Or.inr h) hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock moves by at most one per
step, so it passes no deadline without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by
    simp only [clk_run] at h ⊢
    have : clkT (n + 1) ≤ clkT n + 1 := by wclk
    omega

/-! ## The caller conditions, the premises and the claim -/

/-- **No start before `D − Δ`**: validators 0 and 1 participate from clock 0,
the starting time; validator 3 never participates. -/
theorem run_noEarlyStart : NoEarlyStart 1 run := fun n i _ _ => by
  show 1 ≤ clkT n + 1; omega

/-- **Punctual activity**: every correct validator is active by
`max(GST, D) = 1`; validators 0 and 1 participate, validator 3 declines at
`D`. -/
theorem run_punctual : PunctualActivity run := fun i hi => ⟨36, by decide, by
  have := i.isLt; have := ne_two hi
  show (stAt 36 (clkT 36)).local_participating i = true ∨ (stAt 36 (clkT 36)).local_declined i = true
  simp only [stAt, decide_eq_true_eq]; omega⟩

/-- Validator 0 has halted by clock 0, before `D`. -/
theorem halted_by0 : HaltedBy run 0 0 := ⟨34, by decide, (halted_iff 34 0).mpr (Or.inl ⟨by decide, by decide⟩)⟩

/-- **The premises of `QChorus.slot_totality` are jointly satisfiable, with a
halt before `D`.** At `Witness.cfg` and `run`, with the quorum system `nsetB`
(validator 2 Byzantine) passed explicitly: the model's `assumption`s,
`0 < Δ`, finitely many validators, a correct supermajority, the fallback
accepting inputs and stops; (N-delivery), (L-eager), (S-clock); the caller
conditions `NoEarlyStart` and `PunctualActivity`; the starting time
`D − Δ = 0`; validator 0 has halted by clock 0, before `D = 1`. -/
theorem premises_satisfiable :
    cfg.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetB ∧
    QChorus.FbAcceptsInputs (nset := nsetB) (fb := fbB) ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧ NoEarlyStart 1 run ∧ PunctualActivity run ∧
    nsetB.is_byz 2 = true ∧ thW.t_dead = 0 + 1 ∧ HaltedBy run 0 0 ∧ (0 : ℕ) < thW.t_dead :=
  ⟨cfg_valid, one_pos, inferInstance, cqeB, System.fbAcceptsInputs cfg, run_delivery, run_eager,
    run_clock, run_noEarlyStart, run_punctual, rfl, rfl, halted_by0, by decide⟩

/-- **Slot totality, applied**: validator 0 has halted by `t = 0`, so every
correct validator has halted by `max(t, GST) + 3Δ = 3`. -/
theorem run_slot_totality (i : Fin 4) (hi : Correct i) : HaltedBy run i 3 :=
  QChorus.slot_totality thW 1 one_pos inferInstance cqeB (System.fbAcceptsInputs cfg) run
    run_delivery run_eager run_clock run_noEarlyStart run_punctual 0 0 (correct (by decide))
    halted_by0 i hi

/-- **The third `Δ` is reached**: validator 0 has halted by clock 0, and
validator 3 has not halted by `0 + 2Δ = 2`; it halts at `0 + 3Δ = 3`. -/
theorem run_third_delta_reached : HaltedBy run 0 0 ∧ ¬ HaltedBy run 3 2 ∧ HaltedBy run 3 3 := by
  refine ⟨halted_by0, ?_, ⟨44, by decide, (halted_iff 44 3).mpr (Or.inr ⟨rfl, by decide⟩)⟩⟩
  rintro ⟨n, hc, hh⟩
  have := (halted_iff n 3).mp hh
  revert hc; rw [clk_run]; wclk

/-- The state at index `n`. -/
theorem at_run (n : Nat) : run.at' n = st n := rfl

/-- **What the run does for validator 3**: it never participates, declines at
`D` (index 35, clock 1), finalizes the non-empty meta-block `X` through the
echo rule at clock 2 (index 40), and never holds a vote or a path vote of a
participant. -/
theorem run_validator3 :
    (∀ n, ¬ Participating (run.at' n) 3) ∧
    run.lbl 35 = .decline 3 (Ev 3) ∧ run.clk 35 = 1 ∧
    run.lbl 40 = .echo_finalize 3 X ∧ run.clk 40 = 2 ∧ X () ≠ none ∧
    (∀ n s e f, s.val < 2 → ¬ HoldsVote (run.at' n) 3 s e ∧ ¬ HoldsPathVote (run.at' n) 3 s f) := by
  refine ⟨fun n => not_participating3 n rfl, rfl, rfl, rfl, rfl, by decide,
    fun n s e f hs => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> rw [at_run] at h
  · have := (of_decide_eq_true h).2; omega
  · have := (of_decide_eq_true h).2.1; omega

/-- **The weaker (N-delivery) is exercised**: validator 0 has sent its vote
and its path vote, and at every index they are not owed to validator 3,
which has not participated. -/
theorem run_not_owed (n : Nat) :
    SentVote (run.at' 5) 0 (Ev 0) ∧ SentPathVote (run.at' 15) 0 F ∧
    VoteNotOwed thW (run.at' n) 3 (Ev 0) ∧ PathVoteNotOwed thW (run.at' n) 3 F := by
  rw [at_run, at_run, at_run]
  exact ⟨by simp [SentVote, st, stAt], by simp [SentPathVote, st, stAt],
    vote_not_owed n rfl (by decide), pathvote_not_owed n rfl⟩

end QChorus.WitnessTimed.ThirdDelta

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessTimed.ThirdDelta.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.premises_satisfiable

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_slot_totality

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_third_delta_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_third_delta_reached

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_validator3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_validator3

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_not_owed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_not_owed
