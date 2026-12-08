import QuantumCadence.QChorus.WitnessDecline

/-! # QChorus.WitnessExtra.ByzVote — a Byzantine positive vote in a declined slot

Every correct validator declines the slot; a Byzantine validator sends a
vote that is positive for the proposer's root, and every correct validator,
having declined, receives it. The positive vote changes nothing: a validator
that has declined and does not participate takes no step of the fallback
path (every such step needs participation), its fast entry is for `⊥`
(three correct `⊥` votes form a supermajority), and the slot ends empty on
the fast path within the bounds of empty termination.

The premises of `QChorus.empty_termination` hold (`premises_satisfiable`),
and it is applied (`run_empty_termination`), as is `QChorus.slot_totality`
(`run_slot_totality`). `run_byz_vote` states the reception of the positive
vote by a validator that has declined and not halted; `run_no_fallback`
states that no step of the fallback path is ever enabled for, or taken by,
any validator.

(N-delivery) owes nothing for the Byzantine vote: it speaks of correct
senders only. The run delivers it anyway, through the `is_byz` disjunct of
`recv_vote`, which is how a Byzantine validator's behaviour enters the
model.

## The configuration

`Witness.cfg` ([Witness.lean](../Witness.lean)): `Fin 4`, one proposer at
validator 0, every root good, `Δ = 1`, time `ℕ`, deadlines `D = 1`,
`D + Δ = 2`, `D + 2Δ = 3`. The quorum system is `nsetB3` below, the concrete
family at `n = 4`, `f = 1` with validator 3 Byzantine, passed explicitly.
GST 2.

## The run, by clock reading

* clock 0: nothing; nobody opens the slot.
* clock 1 (`D`): validators 0, 1 and 2 decline, voting `⊥` (before GST).
* clock 2 (GST): nothing delivered yet.
* clock 3: every correct validator receives the three decline votes and
  the Byzantine validator's vote, positive for the root `()`; forms the fast
  entry for `⊥` and sends its path vote, fast for `⊥`.
* clock 4: every correct validator receives the three path votes, sees the
  fast-path threshold for `⊥` and finalizes the empty meta-block.
* clock 5: every correct validator receives the three `Finalized` messages
  and halts.
* then the clock advances by one at every step.

The Byzantine validator takes no step: its whole behaviour is the vote the
correct validators receive. At every clock move after GST no rule of a
correct validator is enabled.

## How the proofs are arranged

As in [WitnessTimed/Empty.lean](../WitnessTimed/Empty.lean): every state is
a closed formula in its index over an explicit clock reading (`stAt n c`),
the clock a step function of the index (`clkE`). -/

namespace QChorus.WitnessExtra.ByzVote

open QuantumCadence
open scoped QuantumCadence.Timed
open System
open Witness (S L thW cfg cfg_valid)
open WitnessDecline (F0 X0 F0_apply X0_apply)

/-- Four validators, validator 3 Byzantine: the concrete family at `n = 4`,
`f = 1`. -/
@[implicit_reducible]
def nsetB3 : ByzNodeSet (Fin 4) (ByzNSet 4) :=
  byzNodeSetFinGen 4 1 (by decide) (fun i => i.val = 3) (by decide)

/-- The counting facts of the quorum system `nsetB3`. -/
theorem cntB3 : ByzNodeSetCounting (Fin 4) (ByzNSet 4) nsetB3 :=
  byzNodeSetFinGen_counting 4 1 (by decide) (fun i => i.val = 3) (by decide)

attribute [local instance] nsetB3 cntB3 natViewOrder
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetB3`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetB3 := rfl

/-- The composed transition system at `Witness.cfg`, under `nsetB3`. -/
noncomputable abbrev sysB := System.rts cfg

/-- The fallback consensus of the composed system, Coda at `Witness.cfg`,
under `nsetB3`. -/
@[implicit_reducible]
noncomputable def fbB : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => nsetB3.is_byz n) :=
  System.fbOf cfg

/-- Validator 3 is the Byzantine one. -/
theorem byz_b (i : Fin 4) : nsetB3.is_byz i = decide (i.val = 3) := rfl

/-- Membership of a validator set under `nsetB3`. -/
theorem member_b (a : Fin 4) (q : ByzNSet 4) : nsetB3.member a q = decide (a ∈ q.val) := rfl

/-- A supermajority under `nsetB3` has at least three members. -/
theorem supermajority_b (q : ByzNSet 4) : nsetB3.supermajority q ↔ 3 ≤ q.val.length := by
  dsimp +instances only [nsetB3, byzNodeSetFinGen]; omega

/-- More than a third under `nsetB3` is at least two members. -/
theorem gtt_b (q : ByzNSet 4) : nsetB3.greater_than_third q ↔ 2 ≤ q.val.length := Iff.rfl

/-- A supermajority of correct validators exists under `nsetB3`. -/
theorem cqeB3 : @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetB3 :=
  Concrete.correctQuorumExists_gen 4 1 (by decide) (fun i => i.val = 3) (by decide)

/-- Validators 0, 1 and 2 are correct. -/
theorem correct {i : Fin 4} (h : i.val < 3) : Correct i := by
  simp only [Correct, byz_b, decide_eq_true_eq]; omega

/-- A correct validator is one of 0, 1, 2. -/
theorem lt_three {i : Fin 4} (h : Correct i) : i.val < 3 := by
  have := i.isLt
  by_contra h3
  exact h (by rw [byz_b]; simp; omega)

/-- The vote of validator `s`: the decline vote, `⊥`, for validators 0–2;
for validator 3 the vote the Byzantine validator sends, positive for the
root `()`. -/
def Ev (s : Fin 4) : VoteVec Unit Unit := fun _ => if s.val = 3 then some () else none

/-- `Ev s` read at the proposer. -/
theorem Ev_apply (s : Fin 4) (p : Unit) : Ev s p = if s.val = 3 then some () else none := rfl

/-- The global stabilisation time of the run. -/
def gstE : ℕ := 2

/-- The clock reading at index `n`: 0 at index 0; `D = 1` while the
validators decline (1–4); GST 2 at index 5; 3 while the votes are received
and the path votes sent (6–24); 4 while the path votes are received and the
empty meta-block finalized (25–40); 5 while the `Finalized` messages are
received and the validators halt (41–53); then one more at every step. -/
def clkE (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 4 then 1 else if n = 5 then 2 else if n ≤ 24 then 3
  else if n ≤ 40 then 4 else if n ≤ 53 then 5 else n - 48

/-- Coda's state at index `n`: the initial state, with validator `j` stopped
once its `halt` step (index `50 + j`) is past. -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (j.val < 3 ∧ 50 + j.val < n) }

/-- The state at index `n` with clock reading `c`: validators 0–2 decline
(indices 1–3), receive each other's decline votes (6–14) and the Byzantine
validator's positive vote (15–17), form the fast entry for `⊥` (18–20), send
their path votes fast for `⊥` (21–23), receive each other's path votes
(25–33), see the fast-path threshold for `⊥` (34–36), finalize the empty
meta-block on the fast path (37–39), receive each other's `Finalized`
messages (41–49) and halt (50–52). Nobody participates; validator 3 takes no
step. -/
def stAt (n c : Nat) : S where
  msg_chunk _ _ _ := false
  msg_vote s e := decide (e = Ev s ∧ s.val < 3 ∧ 1 + s.val < n)
  msg_pathvote s f := decide (f = F0 ∧ s.val < 3 ∧ 21 + s.val < n)
  msg_finalized s x := decide (x = X0 ∧ s.val < 3 ∧ 37 + s.val < n)
  local_participating _ := false
  local_declined i := decide (i.val < 3 ∧ 1 + i.val < n)
  local_halted i := decide (i.val < 3 ∧ 50 + i.val < n)
  rcv_chunk _ _ _ := false
  rcv_vote i s e := decide (e = Ev s ∧ i.val < 3 ∧
    ((s.val < 3 ∧ 6 + 3 * i.val + s.val < n) ∨ (s.val = 3 ∧ 15 + i.val < n)))
  local_efast i _ v := decide (v = none ∧ i.val < 3 ∧ 18 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F0 ∧ i.val < 3 ∧ s.val < 3 ∧ 25 + 3 * i.val + s.val < n)
  local_fastq i _ v := decide (v = none ∧ i.val < 3 ∧ 34 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X0 ∧ i.val < 3 ∧ s.val < 3 ∧ 41 + 3 * i.val + s.val < n)
  local_spec _ _ := false
  local_finalized i x := decide (x = X0 ∧ i.val < 3 ∧ 37 + i.val < n)
  now := c
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = none ∧ 34 < n)
  aux_fin_fast x := decide (x = X0 ∧ 37 < n)
  aux_fin_fb _ := false
  aux_avail _ _ := false

/-- The state at index `n`. -/
def st (n : Nat) : S := stAt n (clkE n)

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
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, Ev_apply, F0_apply, X0_apply,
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
-- vectors, or a quorum existential (validators 0, 1, 2).
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2], by decide, by decide, ?_⟩; intro S hS; simp at hS; grind)))

-- Closes every conjunct.
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

-- Evaluates the clock at an index given by linear constraints.
local macro "wclk" : tactic => `(tactic| (unfold clkE; (repeat' split) <;> omega))

/-- Fixes the clock readings of a step from `n` to `n + 1` at `c`, `c'`. -/
theorem st_step {n c c' : Nat} (h : clkE n = c) (h' : clkE (n + 1) = c') (l : L) :
    sysB.tr thW (stAt n c) l (stAt (n + 1) c') → sysB.tr thW (st n) l (st (n + 1)) := by
  unfold st; rw [h, h']; exact id

/-! ## The steps -/

/-- Indices 1–3: validator `i` declines at `D = 1`, voting `⊥`. -/
theorem step_decline (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 1 + i.val) :
    sysB.tr thW (st n) (.decline i (Ev i)) (st (n + 1)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 6–14: validator `i` receives the decline vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 6 + 3 * i.val + s.val) :
    sysB.tr thW (st n) (.recv_vote i s (Ev s)) (st (n + 1)) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 15–17: validator `i`, which has declined, receives the Byzantine
validator's vote, positive for the root (through the `is_byz` disjunct of
`recv_vote`). -/
theorem step_recv_byz (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 15 + i.val) :
    sysB.tr thW (st n) (.recv_vote i 3 (Ev 3)) (st (n + 1)) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 18–20: validator `i` forms the fast entry for `⊥`. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 18 + i.val) :
    sysB.tr thW (st n) (.entry_fast i () none) (st (n + 1)) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 21–23: validator `i` sends its path vote, fast for `⊥`. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 21 + i.val) :
    sysB.tr thW (st n) (.pathvote i F0) (st (n + 1)) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 25–33: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 25 + 3 * i.val + s.val) :
    sysB.tr thW (st n) (.recv_pathvote i s F0) (st (n + 1)) := by
  refine st_step (c := 4) (c' := 4) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 34–36: validator `i` sees the fast-path threshold for `⊥`. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 34 + i.val) :
    sysB.tr thW (st n) (.note_fast i () none) (st (n + 1)) := by
  refine st_step (c := 4) (c' := 4) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 37–39: validator `i` finalizes the empty meta-block on the fast
path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 37 + i.val) :
    sysB.tr thW (st n) (.fast_finalize i X0) (st (n + 1)) := by
  refine st_step (c := 4) (c' := 4) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 41–49: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 41 + 3 * i.val + s.val) :
    sysB.tr thW (st n) (.recv_finalized i s X0) (st (n + 1)) := by
  refine st_step (c := 5) (c' := 5) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 50–52: validator `i` halts and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 50 + i.val) :
    sysB.tr thW (st n) (.halt i X0) (st (n + 1)) := by
  refine st_step (c := 5) (c' := 5) (by wclk) (by wclk) _ ?_
  obtain ⟨iv, hiv⟩ := i
  simp only at hi
  subst h
  rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
    (wexpose; and_intros <;> first | wclose1 | (wcoda; wclose))

/-- Indices 0, 4, 5, 24, 40 and from 53 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : n = 0 ∨ n = 4 ∨ n = 5 ∨ n = 24 ∨ n = 40 ∨ 53 ≤ n) :
    sysB.tr thW (st n) (.tick (clkE (n + 1))) (st (n + 1)) := by
  refine st_step (c := clkE n) (c' := clkE (n + 1)) rfl rfl _ ?_
  have hle : clkE n ≤ clkE (n + 1) := by wclk
  revert hle
  generalize clkE n = c; generalize clkE (n + 1) = c'
  intro hle
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : L :=
  if n = 0 then .tick (clkE (n + 1))
  else if h : n < 4 then .decline ⟨n - 1, by omega⟩ (Ev ⟨n - 1, by omega⟩)
  else if n < 6 then .tick (clkE (n + 1))
  else if h : n < 15 then
    .recv_vote ⟨(n - 6) / 3, by omega⟩ ⟨(n - 6) % 3, by omega⟩ (Ev ⟨(n - 6) % 3, by omega⟩)
  else if h : n < 18 then .recv_vote ⟨n - 15, by omega⟩ 3 (Ev 3)
  else if h : n < 21 then .entry_fast ⟨n - 18, by omega⟩ () none
  else if h : n < 24 then .pathvote ⟨n - 21, by omega⟩ F0
  else if n < 25 then .tick (clkE (n + 1))
  else if h : n < 34 then .recv_pathvote ⟨(n - 25) / 3, by omega⟩ ⟨(n - 25) % 3, by omega⟩ F0
  else if h : n < 37 then .note_fast ⟨n - 34, by omega⟩ () none
  else if h : n < 40 then .fast_finalize ⟨n - 37, by omega⟩ X0
  else if n < 41 then .tick (clkE (n + 1))
  else if h : n < 50 then .recv_finalized ⟨(n - 41) / 3, by omega⟩ ⟨(n - 41) % 3, by omega⟩ X0
  else if h : n < 53 then .halt ⟨n - 50, by omega⟩ X0
  else .tick (clkE (n + 1))

-- Reads the label of one phase.
local macro "wlbl" : tactic =>
  `(tactic| (simp (disch := omega) only [lblAt, if_pos, if_neg, dif_pos, dif_neg]))

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sysB.tr thW (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 4) ∨ n = 4 ∨ n = 5 ∨ (6 ≤ n ∧ n < 15) ∨ (15 ≤ n ∧ n < 18) ∨
      (18 ≤ n ∧ n < 21) ∨ (21 ≤ n ∧ n < 24) ∨ n = 24 ∨ (25 ≤ n ∧ n < 34) ∨ (34 ≤ n ∧ n < 37) ∨
      (37 ≤ n ∧ n < 40) ∨ n = 40 ∨ (41 ≤ n ∧ n < 50) ∨ (50 ≤ n ∧ n < 53) ∨ 53 ≤ n by omega)
    with h | ⟨h1, h2⟩ | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .decline ⟨n - 1, by omega⟩ (Ev ⟨n - 1, by omega⟩) by wlbl]
    exact step_decline n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .recv_vote ⟨(n - 6) / 3, by omega⟩ ⟨(n - 6) % 3, by omega⟩
      (Ev ⟨(n - 6) % 3, by omega⟩) by wlbl]
    exact step_recv_vote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .recv_vote ⟨n - 15, by omega⟩ 3 (Ev 3) by wlbl]
    exact step_recv_byz n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .entry_fast ⟨n - 18, by omega⟩ () none by wlbl]
    exact step_entry_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .pathvote ⟨n - 21, by omega⟩ F0 by wlbl]
    exact step_pathvote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .recv_pathvote ⟨(n - 25) / 3, by omega⟩ ⟨(n - 25) % 3, by omega⟩ F0 by wlbl]
    exact step_recv_pathvote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .note_fast ⟨n - 34, by omega⟩ () none by wlbl]
    exact step_note_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .fast_finalize ⟨n - 37, by omega⟩ X0 by wlbl]
    exact step_fast_finalize n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .recv_finalized ⟨(n - 41) / 3, by omega⟩ ⟨(n - 41) % 3, by omega⟩ X0 by wlbl]
    exact step_recv_finalized n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .halt ⟨n - 50, by omega⟩ X0 by wlbl]
    exact step_halt n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)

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
      instIsSubReaderOfRefl.readFrom_id, st, stAt, clkE, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbB

/-! ## The run -/

/-- **The run**: indices 0–53 as above, the clock reading `clkE n` at index
`n`; GST 2. -/
noncomputable def run : QRun thW where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := starts
  steps := steps
  clk := clkE
  clk_mono n := by wclk
  clk_unbounded t := ⟨t + 54, by wclk⟩
  gst := gstE

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = clkE n := rfl

/-- The run's GST. -/
theorem gst_run : run.gst = 2 := rfl

/-- The label at index `n`. -/
theorem lbl_run (n : Nat) : run.lbl n = lblAt n := rfl

/-- The state at index `n`. -/
theorem at_run (n : Nat) : run.at' n = stAt n (clkE n) := rfl

/-! ## (N-delivery) -/

/-- **A delivery from the index `R` on**: a message held at every index from
`R` on, where the clock reads at least GST and at most `max(τ, GST) + Δ`, has
a delivery step for the obligation at `N`. -/
theorem deliver_from {N R : Nat} {held : S → Prop} {recv : L}
    (hheld : ∀ n, R ≤ n → held (st n)) (hR : 2 ≤ clkE R) (hwin : clkE R ≤ max (clkE N) 2 + 1) :
    ∃ n, DeliveryStep 1 run N held recv n := by
  refine ⟨max N R, le_max_left _ _, ?_, ?_, Or.inl (hheld _ (le_max_right _ _))⟩ <;>
    simp only [TLRun.ref, clk_run, gst_run]
  · rcases le_total N R with h | h
    · rw [max_eq_right h]; exact max_le (run.clk_le_of_le h) hR
    · rw [max_eq_left h]; exact max_le le_rfl (le_trans hR (run.clk_le_of_le h))
  · rcases le_total N R with h | h
    · rw [max_eq_right h]; exact hwin
    · rw [max_eq_left h]; exact le_trans (le_max_left _ _) (Nat.le_succ _)

/-- **(N-delivery)** at `Δ = 1`: every decline vote is received at clock 3,
every path vote at clock 4, every `Finalized` message at clock 5, each by a
correct recipient that has declined and has not halted, at the last instant
of its window `[max(τ, GST), max(τ, GST) + Δ]`. No chunk is sent. The
Byzantine validator's vote is no obligation. -/
theorem run_delivery : NDelivery 1 run where
  chunk _ _ _ _ _ _ h := absurd h Bool.false_ne_true
  vote N s e i _ hi h := by
    obtain ⟨rfl, hs, hN⟩ := of_decide_eq_true h
    have hi3 := lt_three hi
    exact deliver_from (R := 7 + 3 * i.val + s.val)
      (fun n hn => Or.inl (decide_eq_true ⟨rfl, hi3, Or.inl ⟨hs, by omega⟩⟩)) (by wclk) (by wclk)
  pathvote N s f i _ hi h := by
    obtain ⟨rfl, hs, hN⟩ := of_decide_eq_true h
    have hi3 := lt_three hi
    exact deliver_from (R := 26 + 3 * i.val + s.val)
      (fun n hn => Or.inl (decide_eq_true ⟨rfl, hi3, hs, by omega⟩)) (by wclk) (by wclk)
  finalized N s x i _ hi h := by
    obtain ⟨rfl, hs, hN⟩ := of_decide_eq_true h
    have hi3 := lt_three hi
    exact deliver_from (R := 42 + 3 * i.val + s.val)
      (fun n hn => decide_eq_true ⟨rfl, hi3, hs, by omega⟩) (by wclk) (by wclk)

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

/-- A supermajority under `nsetB3` has a member. -/
theorem sm_member {q : ByzNSet 4} (hq : nsetB3.supermajority q) :
    ∃ S, nsetB3.member S q = true := by
  rw [supermajority_b] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [member_b, h]⟩

/-- More than a third under `nsetB3` has a member. -/
theorem gtt_member {q : ByzNSet 4} (hq : nsetB3.greater_than_third q) :
    ∃ S, nsetB3.member S q = true := by
  rw [gtt_b] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [member_b, h]⟩

/-- Nobody participates, so no rule that needs participation is enabled. -/
theorem not_running (n : Nat) (i : Fin 4) : ¬ Liveness.Running (st n) i :=
  fun h => Bool.false_ne_true h.2.1

open Liveness in
/-- **At the indices 5, 24 and 40, where the clock moves after GST, no rule of
any validator is enabled.** At index 5 the correct validators have declined
and hold nothing; at index 24 each has sent its path vote and holds no path
vote (it holds the Byzantine positive vote, and that enables nothing); at
index 40 each has finalized and holds no `Finalized` message. -/
theorem quiet {n : Nat} (hn : n = 5 ∨ n = 24 ∨ n = 40) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sysB thW (st n) l := by
  intro he
  have hi := lt_three (rule_active hl ha he).1
  have hnr := not_running n i
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => exact hnr (enabled_vote_iff.mp he).1
  case entry_fb_root => exact hnr (enabled_entry_fb_root_iff.mp he).1
  case entry_fb_bot => exact hnr (enabled_entry_fb_bot_iff.mp he).1
  case speculate => exact hnr (enabled_speculate_iff.mp he).1
  case accept_fast => exact hnr (enabled_accept_fast_iff.mp he).1
  case accept_fb => exact hnr (enabled_accept_fb_iff.mp he).1
  case fix_clean => exact hnr (enabled_fix_clean_iff.mp he).1
  case adopt_fast => exact hnr (enabled_adopt_fast_iff.mp he).1
  case adopt_fb_root => exact hnr (enabled_adopt_fb_root_iff.mp he).1
  case adopt_fb_bot => exact hnr (enabled_adopt_fb_bot_iff.mp he).1
  case fb_input => exact hnr (enabled_fb_input_iff.mp he).1
  case fallback_finalize => exact hnr (enabled_fallback_finalize_iff.mp he).1
  case entry_fast i p v =>
    obtain ⟨-, hnone, -, q, hq, hall⟩ := enabled_entry_fast_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    obtain ⟨E, hE, -⟩ := hall S hS
    have h1 : ¬ 18 + i.val < n := fun h => (hnone none).1 (decide_eq_true ⟨rfl, hi, h⟩)
    have h2 := (of_decide_eq_true hE).2.2
    omega
  case pathvote i f =>
    obtain ⟨-, hsent, hall⟩ := enabled_pathvote_iff.mp he
    have h1 : ¬ 21 + i.val < n := fun h => hsent F0 (decide_eq_true ⟨rfl, hi, h⟩)
    rcases hall () with ⟨-, hP⟩ | ⟨-, hP⟩
    · have h2 := (of_decide_eq_true hP).2.2; omega
    · exact Bool.false_ne_true hP
  case note_fast i p v =>
    obtain ⟨-, hnone, ⟨q, hq, hall⟩, -⟩ := enabled_note_fast_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    obtain ⟨F, hF, -⟩ := hall S hS
    have h1 : ¬ 34 + i.val < n := fun h => hnone none (decide_eq_true ⟨rfl, hi, h⟩)
    have h2 := (of_decide_eq_true hF).2.2.2
    omega
  case fast_finalize i x =>
    obtain ⟨-, hnone, hall⟩ := enabled_fast_finalize_iff.mp he
    obtain ⟨v, hv, -⟩ := hall ()
    have h1 : ¬ 37 + i.val < n := fun h => hnone X0 (decide_eq_true ⟨rfl, hi, h⟩)
    have h2 := (of_decide_eq_true hv).2.2
    omega
  case echo_finalize i x =>
    obtain ⟨-, -, q, hq, hall⟩ := enabled_echo_finalize_iff.mp he
    obtain ⟨S, hS⟩ := gtt_member hq
    have h2 := (of_decide_eq_true (hall S hS)).2.2.2
    omega
  case halt i x =>
    obtain ⟨-, ⟨q, hq, hall⟩, -⟩ := enabled_halt_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    have h2 := (of_decide_eq_true (hall S hS)).2.2.2
    omega

/-- From index 53 on, every correct validator has halted. -/
theorem halted_tail {n : Nat} (hn : 53 ≤ n) {i : Fin 4} (hi : i.val < 3) : Halted (st n) i := by
  simp only [Halted, st, stAt, decide_eq_true_eq]; omega

/-- From index 53 on, no rule of any validator is enabled: each needs a
correct actor that has not halted. -/
theorem rule_disabled {n : Nat} (hn : 53 ≤ n) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sysB thW (st n) l := fun he =>
  let ⟨hc, _, hnh⟩ := rule_active hl ha he
  hnh (halted_tail hn (lt_three hc))

/-- **(L-eager)**: the clock moves at indices 0 and 4 up to GST, and after
GST only at indices 5, 24, 40 and from 53 on, where no rule is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [clk_run, gst_run] at hclk ⊢
  have hn : n = 0 ∨ n = 4 ∨ n = 5 ∨ n = 24 ∨ n = 40 ∨ 53 ≤ n := by revert hclk; wclk
  rcases hn with h | h | h | h | h | h
  · subst h; decide
  · subst h; decide
  · exact absurd he (quiet (Or.inl h) hl ha)
  · exact absurd he (quiet (Or.inr (Or.inl h)) hl ha)
  · exact absurd he (quiet (Or.inr (Or.inr h)) hl ha)
  · exact absurd he (rule_disabled h hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock moves by at most one per
step, so it passes no deadline without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by
    simp only [clk_run] at h ⊢
    have : clkE (n + 1) ≤ clkE n + 1 := by wclk
    omega

/-! ## The premises and the claims -/

/-- `SConfig` at `Δ = 1`: `D + Δ` and `D + 2Δ` are the path and adoption
deadlines. -/
theorem sconfig : SConfig thW 1 := ⟨rfl, rfl⟩

/-- **Every correct validator has declined by `D = 1`**, before GST. -/
theorem declined_by {i : Fin 4} (hi : Correct i) : DeclinedBy run i 1 := ⟨4, by decide, by
  have := lt_three hi
  simp only [Declined, run, st, stAt, decide_eq_true_eq]; omega⟩

/-- **Nobody ever participates.** -/
theorem none_participates (u : ℕ) : NoneParticipatesBefore run u :=
  fun _ _ _ _ h => Bool.false_ne_true h

/-- **The premises of `QChorus.empty_termination` are jointly satisfiable,
with a Byzantine validator that sends a positive vote.** At `Witness.cfg`
and `run`, with the quorum system `nsetB3` (validator 3 Byzantine) passed
explicitly: the model's `assumption`s, `0 < Δ`, finitely many validators, a
correct supermajority, the vectors existing, the fallback accepting inputs
and stops, `SConfig`; (N-delivery), (L-eager), (S-clock); GST 2; validator 3
Byzantine; every correct validator has declined by clock 1, before GST, and
none participates before `max(1, GST) + 2Δ`. -/
theorem premises_satisfiable :
    cfg.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetB3 ∧
    QChorus.VectorsExist (fb := fbB) thW ∧
    QChorus.FbAcceptsInputs (nset := nsetB3) (fb := fbB) ∧
    SConfig thW 1 ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧
    run.gst = 2 ∧ nsetB3.is_byz 3 ∧
    (∀ i, Correct i → DeclinedBy run i 1) ∧ NoneParticipatesBefore run (max 1 run.gst + 2 • 1) :=
  ⟨cfg_valid, one_pos, inferInstance, cqeB3, System.vectorsExist cfg,
    System.fbAcceptsInputs cfg, sconfig, run_delivery, run_eager, run_clock, rfl, rfl,
    fun _ hi => declined_by hi, none_participates _⟩

/-- **Empty termination, applied**: with `t = 1` and GST 2, every correct
validator has finalized the empty meta-block by `max(t, GST) + 2Δ = 4` and
has halted by `max(t, GST) + 3Δ = 5`. -/
theorem run_empty_termination {i : Fin 4} (hi : Correct i) :
    FinalizedEmptyBy run i 4 ∧ HaltedBy run i 5 :=
  QChorus.empty_termination thW 1 one_pos inferInstance cqeB3 (System.vectorsExist cfg)
    (System.fbAcceptsInputs cfg) run run_delivery run_eager 1 (fun _ hj => declined_by hj)
    (none_participates _) i hi

/-- Every correct validator is active by `max(GST, D) = 2`: it has declined
at clock 1. -/
theorem run_punctual : PunctualActivity run := fun _ hi =>
  let ⟨n, hc, hd⟩ := declined_by hi
  ⟨n, le_trans hc (by decide), Or.inr hd⟩

/-- Validator 0 has halted by clock 5. -/
theorem halted_by0 : HaltedBy run 0 5 := ⟨53, by decide, halted_tail le_rfl (by decide)⟩

/-- **Slot totality, applied**: nobody participates, so `NoEarlyStart` holds
vacuously; every correct validator is active by `max(GST, D)`; validator 0
has halted by clock 5, so every correct validator has halted by
`max(5, GST) + 3Δ = 8`. -/
theorem run_slot_totality {i : Fin 4} (hi : Correct i) : HaltedBy run i 8 :=
  QChorus.slot_totality thW 1 one_pos inferInstance cqeB3 (System.fbAcceptsInputs cfg) run
    run_delivery run_eager run_clock (fun _ _ _ h => absurd h Bool.false_ne_true) run_punctual
    0 5 (correct (by decide)) halted_by0 i hi

/-- **The Byzantine positive vote is received by a validator that has
declined**: validator 3 is Byzantine and its vote is positive for the root;
correct validator `i` receives it at index `15 + i` (clock 3), having
declined and not halted, and holds it from then on; `i` never
participates. -/
theorem run_byz_vote {i : Fin 4} (hi : Correct i) :
    ¬ Correct (3 : Fin 4) ∧ Ev 3 () ≠ none ∧
    run.lbl (15 + i.val) = .recv_vote i 3 (Ev 3) ∧ run.clk (15 + i.val) = 3 ∧
    Declined (run.at' (15 + i.val)) i ∧ ¬ Halted (run.at' (15 + i.val)) i ∧
    (∀ n, 16 + i.val ≤ n → HoldsVote (run.at' n) i 3 (Ev 3)) ∧
    (∀ n, ¬ Participating (run.at' n) i) := by
  have hi3 := lt_three hi
  refine ⟨fun h => h (by rw [byz_b]; decide), by decide, ?_, by rw [clk_run]; wclk, ?_, ?_,
    fun n hn => ?_, fun n h => Bool.false_ne_true h⟩
  · simp (disch := omega) only [lbl_run, lblAt, if_pos, if_neg, dif_pos, dif_neg,
      QChorus.Label.recv_vote.injEq, Fin.ext_iff, and_true]
    omega
  · simp only [at_run, Declined, stAt, decide_eq_true_eq]; omega
  · simp only [at_run, Halted, stAt, decide_eq_true_eq]; omega
  · exact decide_eq_true ⟨rfl, hi3, Or.inr ⟨rfl, by omega⟩⟩

/-- **No step of the fallback path**: at no index is a fallback entry, an
input to the fallback consensus or a fallback finalization enabled for any
validator (each needs a correct, participating actor, and nobody
participates), and no validator ever has a fallback entry or has input to
the fallback consensus. -/
theorem run_no_fallback (n : Nat) (i : Fin 4) (p : Unit) (v : Val Unit)
    (a : FbBlock Unit Unit) (x : Block Unit Unit) :
    ¬ Enabled sysB thW (run.at' n) (.entry_fb_root i p v) ∧
    ¬ Enabled sysB thW (run.at' n) (.entry_fb_bot i p) ∧
    ¬ Enabled sysB thW (run.at' n) (.fb_input i a) ∧
    ¬ Enabled sysB thW (run.at' n) (.fallback_finalize i a x) ∧
    ¬ Liveness.EntryFb (run.at' n) i p v ∧ ¬ Liveness.InputGiven (run.at' n) i := by
  have hnr := not_running n i
  refine ⟨fun he => hnr (Liveness.enabled_entry_fb_root_iff.mp he).1,
    fun he => hnr (Liveness.enabled_entry_fb_bot_iff.mp he).1,
    fun he => hnr (Liveness.enabled_fb_input_iff.mp he).1,
    fun he => hnr (Liveness.enabled_fallback_finalize_iff.mp he).1,
    Bool.false_ne_true, Bool.false_ne_true⟩

end QChorus.WitnessExtra.ByzVote

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessExtra.ByzVote.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.premises_satisfiable

/--
info: 'QChorus.WitnessExtra.ByzVote.run_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_empty_termination

/--
info: 'QChorus.WitnessExtra.ByzVote.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_slot_totality

/--
info: 'QChorus.WitnessExtra.ByzVote.run_byz_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_byz_vote

/--
info: 'QChorus.WitnessExtra.ByzVote.run_no_fallback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_no_fallback
