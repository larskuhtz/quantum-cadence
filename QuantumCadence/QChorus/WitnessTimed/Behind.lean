import QuantumCadence.QChorus.WitnessDecline

/-! # QChorus.WitnessTimed.Behind — a validator declines, and participates later

The validator that is behind ([FixedSchedule.md](../../../docs/FixedSchedule.md)
§4.2): it has not opened the slot by its deadline, declines it at `D`, and
opens it later, when its gate reaches it. The run of
[WitnessBounded.lean](../WitnessBounded.lean) `DeclineParticipate` declines
and participates at one instant; here the validator participates one `Δ`
after `D`, receives the votes owed to it from then on, and halts through the
halting gadget with the meta-block the others finalized.

The premises of `QChorus.halting_totality` hold (`premises_satisfiable`),
and the result is applied (`run_halting_totality`): validator 0 has halted
by clock 0 and every validator is active by `D = 1`, so every validator has
halted by `max(1, 0, GST) + 2Δ = 3`. `QChorus.slot_totality` is applied as
well (`run_slot_totality`). `run_behind` states what validator 3 does.

## The configuration

`Witness.cfg` ([Witness.lean](../Witness.lean)): four validators, `Fin 4`,
all correct under the quorum system `Witness.nsetW` (passed explicitly), one
proposer at validator 0, every root good, `Δ = 1`, time `ℕ`, deadlines
`D = 1`, `D + Δ = 2`, `D + 2Δ = 3`, so the starting time is `D − Δ = 0`.
GST 0.

## The run, by clock reading

* clock 0 (`D − Δ`): validator 0 proposes, validators 1 and 2 start
  participating; the three run the fast path of the slot, finalize the
  meta-block `X` and halt. Validator 3 has not opened the slot: it is not
  active, so every message sent to it meets a disabled receipt.
* clock 1 (`D`): validator 3 declines, voting `⊥`, and receives its own
  vote. The votes and path votes of 0, 1 and 2 are not owed to it while it
  does not participate.
* clock 2 (`D + Δ`): validator 3 starts participating (its gate reaches the
  slot), receives the votes of 0, 1 and 2, now owed to it, and the
  `Finalized` messages of 0, 1 and 2, and halts, finalizing `X`. Its vote
  stays the decline vote.
* then the clock advances by one at every step.

At every clock move no rule of any validator is enabled.

## What the run does not exercise

Validator 3 halts at the instant it participates, so it takes no step of the
fast path or the fallback path as a participant; the path votes owed to it
from then on meet a disabled receipt because it has halted. Chunks are never
received by it: it participates after `D`.

## How the proofs are arranged

As in [Empty.lean](Empty.lean) and [ThirdDelta.lean](ThirdDelta.lean): every
state is a closed formula in its index over an explicit clock reading
(`stAt n c`), the clock a step function of the index (`clkB`). -/

namespace QChorus.WitnessTimed.Behind

open QuantumCadence
open scoped QuantumCadence.Timed
open System
open Witness (S L sys thW fbW nsetW cfg cfg_valid F X F_apply X_apply)

attribute [local instance] Witness.nsetW Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetW := rfl

/-- The vote of validator `s`: for the root, except validator 3's, which is
the decline vote, `⊥`. -/
def Ev (s : Fin 4) : VoteVec Unit Unit := fun _ => if s.val = 3 then none else some ()

/-- `Ev s` read at the proposer. -/
theorem Ev_apply (s : Fin 4) (p : Unit) : Ev s p = if s.val = 3 then none else some () := rfl

/-- The clock reading at index `n`: 0 while validators 0–2 run the slot
(0–51); `D = 1` while validator 3 declines (52–54); 2 while it participates,
receives and halts (55–63); then one more at every step. -/
def clkB (n : Nat) : Nat :=
  if n ≤ 51 then 0 else if n ≤ 54 then 1 else if n ≤ 63 then 2 else n - 61

/-- Coda's state at index `n`: the initial state, with a validator stopped
once its `halt` step is past (indices 48–50 and 62). -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with
    local_stopped := fun j => decide ((j.val < 3 ∧ 48 + j.val < n) ∨ (j.val = 3 ∧ 62 < n)) }

/-- The state at index `n` with clock reading `c`. Validator 0 proposes (0),
validators 1 and 2 start participating (1–2); validators 0–2 receive their
chunks (3–5), vote (6–8), receive each other's votes (9–17), form fast
entries (18–20), send path votes (21–23), receive each other's path votes
(24–32), see the fast-path threshold (33–35), finalize `X` (36–38), receive
each other's `Finalized` messages (39–47) and halt (48–50). Validator 3
declines (52), receives its vote (53), starts participating (55), receives
the votes of 0–2 (56–58) and their `Finalized` messages (59–61), and halts,
finalizing `X` (62). -/
def stAt (n c : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < n)
  msg_vote s e := decide (e = Ev s ∧ ((s.val < 3 ∧ 6 + s.val < n) ∨ (s.val = 3 ∧ 52 < n)))
  msg_pathvote s f := decide (f = F ∧ s.val < 3 ∧ 21 + s.val < n)
  msg_finalized s x := decide (x = X ∧ ((s.val < 3 ∧ 36 + s.val < n) ∨ (s.val = 3 ∧ 62 < n)))
  local_participating i := decide ((i.val < 3 ∧ i.val < n) ∨ (i.val = 3 ∧ 55 < n))
  local_declined i := decide (i.val = 3 ∧ 52 < n)
  local_halted i := decide ((i.val < 3 ∧ 48 + i.val < n) ∨ (i.val = 3 ∧ 62 < n))
  rcv_chunk i _ v := decide (v = some () ∧ i.val < 3 ∧ 3 + i.val < n)
  rcv_vote i s e := decide (e = Ev s ∧ ((i.val < 3 ∧ s.val < 3 ∧ 9 + 3 * i.val + s.val < n) ∨
    (i.val = 3 ∧ s.val = 3 ∧ 53 < n) ∨ (i.val = 3 ∧ s.val < 3 ∧ 56 + s.val < n)))
  local_efast i _ v := decide (v = some () ∧ i.val < 3 ∧ 18 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F ∧ i.val < 3 ∧ s.val < 3 ∧ 24 + 3 * i.val + s.val < n)
  local_fastq i _ v := decide (v = some () ∧ i.val < 3 ∧ 33 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X ∧ s.val < 3 ∧
    ((i.val < 3 ∧ 39 + 3 * i.val + s.val < n) ∨ (i.val = 3 ∧ 59 + s.val < n)))
  local_spec _ _ := false
  local_finalized i x := decide (x = X ∧ ((i.val < 3 ∧ 36 + i.val < n) ∨ (i.val = 3 ∧ 62 < n)))
  now := c
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 33 < n)
  aux_fin_fast x := decide (x = X ∧ 36 < n)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 33 < n)

/-- The state at index `n`. -/
def st (n : Nat) : S := stAt n (clkB n)

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of a run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

-- Exposes a Quantum Chorus transition between two `stAt` states as a
-- conjunction over the index.
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, stAt, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, Ev_apply, F_apply, X_apply,
      System.good, Witness.byz_w, Witness.member_w, Witness.supermajority_w, Witness.gtt_w,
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
      instIsSubReaderOfRefl.readFrom_id, Coda.State.mk.injEq, Witness.byz_w,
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
local macro "wclk" : tactic => `(tactic| (unfold clkB; (repeat' split) <;> omega))

/-- Fixes the clock readings of a step from `n` to `n + 1` at `c`, `c'`. -/
theorem st_step {n c c' : Nat} (h : clkB n = c) (h' : clkB (n + 1) = c') (l : L) :
    sys.tr thW (stAt n c) l (stAt (n + 1) c') → sys.tr thW (st n) l (st (n + 1)) := by
  unfold st; rw [h, h']; exact id

/-! ## The steps at clock 0: validators 0–2 run the slot -/

/-- Index 0: validator 0 proposes `()` and sends every validator its chunk. -/
theorem step_propose : sys.tr thW (st 0) (.propose 0 () (some ())) (st 1) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Indices 1–2: validator `i` starts participating. -/
theorem step_participate (n : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (hi : i.val < 3)
    (h : n = i.val) : sys.tr thW (st n) (.participate i) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 3–5: validator `i` receives its chunk. -/
theorem step_recv_chunk (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 3 + i.val) :
    sys.tr thW (st n) (.recv_chunk i () (some ())) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 6–8: validator `i` votes for the root. -/
theorem step_vote (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 6 + i.val) :
    sys.tr thW (st n) (.vote i (Ev i)) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 9–17: validator `i` receives the vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 9 + 3 * i.val + s.val) :
    sys.tr thW (st n) (.recv_vote i s (Ev s)) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 18–20: validator `i` forms the fast entry for the root. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 18 + i.val) :
    sys.tr thW (st n) (.entry_fast i () (some ())) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 21–23: validator `i` sends its path vote. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 21 + i.val) :
    sys.tr thW (st n) (.pathvote i F) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 24–32: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 24 + 3 * i.val + s.val) :
    sys.tr thW (st n) (.recv_pathvote i s F) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 33–35: validator `i` sees the fast-path threshold for the root. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 33 + i.val) :
    sys.tr thW (st n) (.note_fast i () (some ())) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 36–38: validator `i` finalizes `X` on the fast path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 36 + i.val) :
    sys.tr thW (st n) (.fast_finalize i X) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 39–47: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 39 + 3 * i.val + s.val) :
    sys.tr thW (st n) (.recv_finalized i s X) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 48–50: validator `i` halts and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 48 + i.val) :
    sys.tr thW (st n) (.halt i X) (st (n + 1)) := by
  refine st_step (c := 0) (c' := 0) (by wclk) (by wclk) _ ?_
  obtain ⟨iv, hiv⟩ := i
  simp only at hi
  subst h
  rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
    (wexpose; and_intros <;> first | wclose1 | (wcoda; wclose))

/-! ## The steps from `D` on: validator 3 -/

/-- Index 52: validator 3 declines at `D = 1`, voting `⊥`. -/
theorem step_decline : sys.tr thW (st 52) (.decline 3 (Ev 3)) (st 53) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Index 53: validator 3 receives its own vote. -/
theorem step_recv_vote3 : sys.tr thW (st 53) (.recv_vote 3 3 (Ev 3)) (st 54) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Index 55: validator 3 starts participating, at `D + Δ`, after it has
declined. -/
theorem step_participate3 : sys.tr thW (st 55) (.participate 3) (st 56) := by
  refine st_step (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Indices 56–58: validator 3, now participating, receives the vote of
`s`. -/
theorem step_recv_vote3s (n : Nat) (s : Fin 4) (hs : s.val < 3) (h : n = 56 + s.val) :
    sys.tr thW (st n) (.recv_vote 3 s (Ev s)) (st (n + 1)) := by
  refine st_step (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 59–61: validator 3 receives the `Finalized` message of `s`. -/
theorem step_recv_finalized3 (n : Nat) (s : Fin 4) (hs : s.val < 3) (h : n = 59 + s.val) :
    sys.tr thW (st n) (.recv_finalized 3 s X) (st (n + 1)) := by
  refine st_step (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Index 62: validator 3 holds `2f + 1` `Finalized` messages for `X`,
finalizes `X`, broadcasts it, halts and stops Coda (Algorithm 1, line 76
(`ln:qv:halt`)). -/
theorem step_halt3 : sys.tr thW (st 62) (.halt 3 X) (st 63) := by
  refine st_step (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- Indices 51, 54 and from 63 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : n = 51 ∨ n = 54 ∨ 63 ≤ n) :
    sys.tr thW (st n) (.tick (clkB (n + 1))) (st (n + 1)) := by
  refine st_step (c := clkB n) (c' := clkB (n + 1)) rfl rfl _ ?_
  have hle : clkB n ≤ clkB (n + 1) := by wclk
  revert hle
  generalize clkB n = c; generalize clkB (n + 1) = c'
  intro hle
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : L :=
  if n = 0 then .propose 0 () (some ())
  else if h : n < 3 then .participate ⟨n, by omega⟩
  else if h : n < 6 then .recv_chunk ⟨n - 3, by omega⟩ () (some ())
  else if h : n < 9 then .vote ⟨n - 6, by omega⟩ (Ev ⟨n - 6, by omega⟩)
  else if h : n < 18 then
    .recv_vote ⟨(n - 9) / 3, by omega⟩ ⟨(n - 9) % 3, by omega⟩ (Ev ⟨(n - 9) % 3, by omega⟩)
  else if h : n < 21 then .entry_fast ⟨n - 18, by omega⟩ () (some ())
  else if h : n < 24 then .pathvote ⟨n - 21, by omega⟩ F
  else if h : n < 33 then .recv_pathvote ⟨(n - 24) / 3, by omega⟩ ⟨(n - 24) % 3, by omega⟩ F
  else if h : n < 36 then .note_fast ⟨n - 33, by omega⟩ () (some ())
  else if h : n < 39 then .fast_finalize ⟨n - 36, by omega⟩ X
  else if h : n < 48 then .recv_finalized ⟨(n - 39) / 3, by omega⟩ ⟨(n - 39) % 3, by omega⟩ X
  else if h : n < 51 then .halt ⟨n - 48, by omega⟩ X
  else if n < 52 then .tick (clkB (n + 1))
  else if n < 53 then .decline 3 (Ev 3)
  else if n < 54 then .recv_vote 3 3 (Ev 3)
  else if n < 55 then .tick (clkB (n + 1))
  else if n < 56 then .participate 3
  else if h : n < 59 then .recv_vote 3 ⟨n - 56, by omega⟩ (Ev ⟨n - 56, by omega⟩)
  else if h : n < 62 then .recv_finalized 3 ⟨n - 59, by omega⟩ X
  else if n < 63 then .halt 3 X
  else .tick (clkB (n + 1))

-- Reads the label of one phase.
local macro "wlbl" : tactic =>
  `(tactic| (simp (disch := omega) only [lblAt, if_pos, if_neg, dif_pos, dif_neg]))

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sys.tr thW (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 3) ∨ (3 ≤ n ∧ n < 6) ∨ (6 ≤ n ∧ n < 9) ∨ (9 ≤ n ∧ n < 18) ∨
      (18 ≤ n ∧ n < 21) ∨ (21 ≤ n ∧ n < 24) ∨ (24 ≤ n ∧ n < 33) ∨ (33 ≤ n ∧ n < 36) ∨
      (36 ≤ n ∧ n < 39) ∨ (39 ≤ n ∧ n < 48) ∨ (48 ≤ n ∧ n < 51) ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨
      n = 54 ∨ n = 55 ∨ (56 ≤ n ∧ n < 59) ∨ (59 ≤ n ∧ n < 62) ∨ n = 62 ∨ 63 ≤ n by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      h | h
  · subst h; exact step_propose
  · rw [show lblAt n = .participate ⟨n, by omega⟩ by wlbl]
    exact step_participate n _ (by dsimp only; omega) (by dsimp only; omega) rfl
  · rw [show lblAt n = .recv_chunk ⟨n - 3, by omega⟩ () (some ()) by wlbl]
    exact step_recv_chunk n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .vote ⟨n - 6, by omega⟩ (Ev ⟨n - 6, by omega⟩) by wlbl]
    exact step_vote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_vote ⟨(n - 9) / 3, by omega⟩ ⟨(n - 9) % 3, by omega⟩
      (Ev ⟨(n - 9) % 3, by omega⟩) by wlbl]
    exact step_recv_vote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .entry_fast ⟨n - 18, by omega⟩ () (some ()) by wlbl]
    exact step_entry_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .pathvote ⟨n - 21, by omega⟩ F by wlbl]
    exact step_pathvote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_pathvote ⟨(n - 24) / 3, by omega⟩ ⟨(n - 24) % 3, by omega⟩ F by wlbl]
    exact step_recv_pathvote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .note_fast ⟨n - 33, by omega⟩ () (some ()) by wlbl]
    exact step_note_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .fast_finalize ⟨n - 36, by omega⟩ X by wlbl]
    exact step_fast_finalize n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_finalized ⟨(n - 39) / 3, by omega⟩ ⟨(n - 39) % 3, by omega⟩ X by wlbl]
    exact step_recv_finalized n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .halt ⟨n - 48, by omega⟩ X by wlbl]
    exact step_halt n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkB (n + 1)) by wlbl]; exact step_tick n (by omega)
  · subst h; exact step_decline
  · subst h; exact step_recv_vote3
  · rw [show lblAt n = .tick (clkB (n + 1)) by wlbl]; exact step_tick n (by omega)
  · subst h; exact step_participate3
  · rw [show lblAt n = .recv_vote 3 ⟨n - 56, by omega⟩ (Ev ⟨n - 56, by omega⟩) by wlbl]
    exact step_recv_vote3s n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_finalized 3 ⟨n - 59, by omega⟩ X by wlbl]
    exact step_recv_finalized3 n _ (by dsimp only; omega) (by dsimp only; omega)
  · subst h; exact step_halt3
  · rw [show lblAt n = .tick (clkB (n + 1)) by wlbl]; exact step_tick n (by omega)

/-- Index 0 is an initial state. -/
theorem starts : sys.init thW (st 0) := by
  simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, stAt, clkB, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbW

/-! ## The run -/

/-- **The run**: indices 0–63 as above, the clock reading `clkB n` at index
`n`; GST 0. -/
noncomputable def run : QRun thW where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := starts
  steps := steps
  clk := clkB
  clk_mono n := by wclk
  clk_unbounded t := ⟨t + 64, by wclk⟩
  gst := 0

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = clkB n := rfl

/-- The state at index `n`. -/
theorem at_run (n : Nat) : run.at' n = st n := rfl

/-- The reference time `max(clk N, GST)` of index `N`. -/
theorem ref_run (N : Nat) : run.ref N = clkB N := by
  simp only [TLRun.ref, clk_run]; show max (clkB N) 0 = clkB N; omega

/-- Every validator is correct. -/
theorem correct (i : Fin 4) : Correct i := Witness.correct i

/-! ## (N-delivery) -/

/-- **A delivery from the index `R` on**: a message held, or with a disabled
receipt, at every index from `R` on, where the clock reads at most `τ + Δ`,
has a delivery step for the obligation at `N`. -/
theorem deliver_from {N R : Nat} {held : S → Prop} {recv : L}
    (hheld : ∀ n, R ≤ n → held (st n) ∨ ¬ Enabled sys thW (st n) recv)
    (hwin : clkB R ≤ clkB N + 1) :
    ∃ n, DeliveryStep 1 run N held recv n := by
  refine ⟨max N R, le_max_left _ _, ?_, ?_, hheld _ (le_max_right _ _)⟩ <;>
    rw [ref_run, clk_run]
  · exact run.clk_le_of_le (le_max_left _ _)
  · rcases le_total N R with h | h
    · rw [max_eq_right h]; exact hwin
    · rw [max_eq_left h]; exact Nat.le_succ _

/-- **A delivery at the index of the obligation itself**: the message is held
there, or its receipt is disabled. -/
theorem deliver_now {N : Nat} {held : S → Prop} {recv : L}
    (h : held (st N) ∨ ¬ Enabled sys thW (st N) recv) :
    ∃ n, DeliveryStep 1 run N held recv n :=
  ⟨N, le_rfl, by rw [ref_run, clk_run], by rw [ref_run, clk_run]; exact Nat.le_succ _, h⟩

/-- Validator `i` has halted at index `n`. -/
theorem halted_iff (n : Nat) (i : Fin 4) :
    Halted (st n) i ↔ (i.val < 3 ∧ 48 + i.val < n) ∨ (i.val = 3 ∧ 62 < n) :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Validator `i` participates at index `n`. -/
theorem participating_iff (n : Nat) (i : Fin 4) :
    Participating (st n) i ↔ (i.val < 3 ∧ i.val < n) ∨ (i.val = 3 ∧ 55 < n) :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Validator 3 does not participate before index 56. -/
theorem not_participating3 {n : Nat} (hn : n ≤ 55) {i : Fin 4} (h : i.val = 3) :
    ¬ Participating (st n) i :=
  fun hp => by have := (participating_iff n i).mp hp; omega

/-- A message to validator 0, 1 or 2 sent after it has halted meets a
disabled receipt: it is not listening. -/
theorem not_listening {n : Nat} {i : Fin 4} (hi : i.val < 3) (hn : 48 + i.val < n) :
    ¬ Liveness.Listening (st n) i :=
  fun h => h.2.2 ((halted_iff n i).mpr (Or.inl ⟨hi, hn⟩))

/-- Validator 3 is not active before index 53. -/
theorem not_listening3 {n : Nat} (hn : n ≤ 52) {i : Fin 4} (h : i.val = 3) :
    ¬ Liveness.Listening (st n) i := by
  rintro ⟨-, hp | hd, -⟩
  · exact not_participating3 (by omega) h hp
  · have := of_decide_eq_true hd; omega

/-- **(N-delivery)** at `Δ = 1`. Among validators 0–2 every message is
received at clock 0. To validator 3: chunks are never received (it
participates after `D`); the votes and path votes of 0–2 are not owed to it
until it participates, then the votes are received within `Δ` and the path
votes meet a disabled receipt because it has halted; the `Finalized`
messages of 0–2 meet a disabled receipt until it declines and are received
at `D + Δ`; its own vote is received at once. Messages to a halted recipient
meet a disabled receipt. -/
theorem run_delivery : NDelivery 1 run where
  chunk N p i v _ _ h := by
    obtain ⟨rfl, -⟩ := of_decide_eq_true h
    have := i.isLt
    by_cases hi3 : i.val < 3
    · exact deliver_from (R := 4 + i.val)
        (fun n hn => Or.inl (decide_eq_true ⟨rfl, hi3, by omega⟩)) (by wclk)
    · refine deliver_now (Or.inr fun he => ?_)
      have h := Liveness.enabled_recv_chunk_iff.mp he
      by_cases hN : N ≤ 55
      · exact not_participating3 hN (by omega) h.1.2.1
      · have h' : clkB N ≤ 1 := h.2.2.2.2
        revert h' hN; wclk
  vote N s e i _ _ h := by
    have := i.isLt; have := s.isLt
    obtain ⟨rfl, ⟨hs, hN⟩ | ⟨hs, hN⟩⟩ := of_decide_eq_true h
    · by_cases hi3 : i.val < 3
      · exact deliver_from (R := 10 + 3 * i.val + s.val)
          (fun n hn => Or.inl (Or.inl (decide_eq_true ⟨rfl, Or.inl ⟨hi3, hs, by omega⟩⟩)))
          (by wclk)
      · by_cases hN' : N ≤ 55
        · exact deliver_now (Or.inl (Or.inr ⟨not_participating3 hN' (by omega), (),
            by show Ev s () ≠ none; rw [Ev_apply, if_neg (by omega)]; decide⟩))
        · exact deliver_from (R := 57 + s.val)
            (fun n hn => Or.inl (Or.inl
              (decide_eq_true ⟨rfl, Or.inr (Or.inr ⟨by omega, hs, by omega⟩)⟩)))
            (by revert hN'; wclk)
    · by_cases hi3 : i.val < 3
      · exact deliver_now (Or.inr fun he =>
          not_listening hi3 (by omega) (Liveness.enabled_recv_vote_iff.mp he).1)
      · exact deliver_from (R := 54)
          (fun n hn => Or.inl (Or.inl (decide_eq_true ⟨rfl, Or.inr (Or.inl ⟨by omega, hs, by omega⟩)⟩)))
          (by wclk)
  pathvote N s f i _ _ h := by
    have := i.isLt; have := s.isLt
    obtain ⟨rfl, hs, hN⟩ := of_decide_eq_true h
    by_cases hi3 : i.val < 3
    · exact deliver_from (R := 25 + 3 * i.val + s.val)
        (fun n hn => Or.inl (Or.inl (decide_eq_true ⟨rfl, hi3, hs, by omega⟩))) (by wclk)
    · by_cases hN' : N ≤ 55
      · exact deliver_now (Or.inl (Or.inr ⟨not_participating3 hN' (by omega), (), by decide⟩))
      · exact deliver_from (R := 63)
          (fun n hn => Or.inr fun he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2
            ((halted_iff n i).mpr (Or.inr ⟨by omega, by omega⟩)))
          (by revert hN'; wclk)
  finalized N s x i _ _ h := by
    have := i.isLt; have := s.isLt
    obtain ⟨rfl, ⟨hs, hN⟩ | ⟨hs, hN⟩⟩ := of_decide_eq_true h
    · by_cases hi3 : i.val < 3
      · exact deliver_from (R := 40 + 3 * i.val + s.val)
          (fun n hn => Or.inl (decide_eq_true ⟨rfl, hs, Or.inl ⟨hi3, by omega⟩⟩)) (by wclk)
      · by_cases hN' : N ≤ 52
        · exact deliver_now (Or.inr fun he =>
            not_listening3 hN' (by omega) (Liveness.enabled_recv_finalized_iff.mp he).1)
        · exact deliver_from (R := 60 + s.val)
            (fun n hn => Or.inl (decide_eq_true ⟨rfl, hs, Or.inr ⟨by omega, by omega⟩⟩))
            (by revert hN'; wclk)
    · refine deliver_now (Or.inr fun he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 ?_)
      by_cases hi3 : i.val < 3
      · exact (halted_iff N i).mpr (Or.inl ⟨hi3, by omega⟩)
      · exact (halted_iff N i).mpr (Or.inr ⟨by omega, by omega⟩)

/-! ## (L-eager) -/

open Liveness in
/-- **An enabled rule's actor is correct, active and has not halted**: every
rule needs it, at any state. -/
theorem rule_active {s : S} {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i)
    (he : Enabled sys thW s l) : Correct i ∧ Active s i ∧ ¬ Halted s i := by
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

/-- A supermajority under `nsetW` has a member. -/
theorem sm_member {q : ByzNSet 4} (hq : nsetW.supermajority q) : ∃ S, nsetW.member S q = true := by
  rw [Witness.supermajority_w] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [Witness.member_w, h]⟩

/-- More than a third under `nsetW` has a member. -/
theorem gtt_member {q : ByzNSet 4} (hq : nsetW.greater_than_third q) :
    ∃ S, nsetW.member S q = true := by
  rw [Witness.gtt_w] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [Witness.member_w, h]⟩

/-- **No supermajority within two validators**: a supermajority under `nsetW`
has three distinct members. -/
theorem sm_two {q : ByzNSet 4} (hq : nsetW.supermajority q) (a b : Nat)
    (h : ∀ S, nsetW.member S q = true → S.val = a ∨ S.val = b) : False := by
  have hlen := (Witness.supermajority_w q).mp hq
  have hnd : (q.val.map Fin.val).Nodup := (List.Pairwise.nodup q.property).map Fin.val_injective
  have hsub : (q.val.map Fin.val).toFinset ⊆ {a, b} := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    rcases h S (by simp [Witness.member_w, hS]) with h' | h' <;> simp [h']
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at h1
  have h2 : ({a, b} : Finset Nat).card ≤ 2 := Finset.card_le_two
  omega

/-- **Where validators 0–2 have halted and validator 3 is not active
(index 51), or everyone has halted (from index 63 on), no rule is
enabled.** -/
theorem quiet_all {n : Nat} (hn : n = 51 ∨ 63 ≤ n) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sys thW (st n) l := by
  intro he
  obtain ⟨-, hact, hnh⟩ := rule_active hl ha he
  have := i.isLt
  have hnh' : ¬ ((i.val < 3 ∧ 48 + i.val < n) ∨ (i.val = 3 ∧ 62 < n)) :=
    fun h => hnh ((halted_iff n i).mpr h)
  rcases hact with h | h <;> have := of_decide_eq_true h <;> omega

open Liveness in
/-- **At index 54, where the clock moves past `D`, no rule is enabled.**
Validators 0–2 have halted; validator 3 has declined, does not participate,
and holds only its own vote. -/
theorem quiet54 {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (st 54) l := by
  intro he
  have hi3 : i.val = 3 := by
    obtain ⟨-, hact, hnh⟩ := rule_active hl ha he
    have := i.isLt
    have hnh' : ¬ ((i.val < 3 ∧ 48 + i.val < 54) ∨ (i.val = 3 ∧ 62 < 54)) :=
      fun h => hnh ((halted_iff 54 i).mpr h)
    rcases hact with h | h <;> have := of_decide_eq_true h <;> omega
  have hnp := not_participating3 (n := 54) (by decide) hi3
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
    obtain ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩⟩ := of_decide_eq_true hE
    · omega
    · exact Or.inl h
    · omega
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
    obtain ⟨-, -, q, hq, hall⟩ := enabled_echo_finalize_iff.mp he
    obtain ⟨S, hS⟩ := gtt_member hq
    have := (of_decide_eq_true (hall S hS)).2.2; omega
  case halt i x =>
    obtain ⟨-, ⟨q, hq, hall⟩, -⟩ := enabled_halt_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    have := (of_decide_eq_true (hall S hS)).2.2; omega

/-- **(L-eager)**: the clock moves at indices 51, 54 and from 63 on, where no
rule is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [clk_run] at hclk
  have hn : n = 51 ∨ n = 54 ∨ 63 ≤ n := by revert hclk; wclk
  rcases hn with h | h | h
  · exact absurd he (quiet_all (Or.inl h) hl ha)
  · subst h; exact absurd he (quiet54 hl ha)
  · exact absurd he (quiet_all (Or.inr h) hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock moves by at most one per
step, so it passes no deadline without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by
    simp only [clk_run] at h ⊢
    have : clkB (n + 1) ≤ clkB n + 1 := by wclk
    omega

/-! ## The premises and the claims -/

/-- Every validator is active by `D = 1`: validators 0–2 participate from
clock 0, validator 3 declines at clock 1. -/
theorem active_by (i : Fin 4) : ActiveBy run i 1 := ⟨54, by decide, by
  have := i.isLt
  rw [at_run]
  show (stAt 54 (clkB 54)).local_participating i = true ∨ (stAt 54 (clkB 54)).local_declined i = true
  simp only [stAt, decide_eq_true_eq]; omega⟩

/-- Validator 0 has halted by clock 0. -/
theorem halted_by0 : HaltedBy run 0 0 :=
  ⟨51, by decide, (halted_iff 51 0).mpr (Or.inl ⟨by decide, by decide⟩)⟩

/-- **No start before `D − Δ`**: every participation is at clock 0, the
starting time, or later. -/
theorem run_noEarlyStart : NoEarlyStart 1 run := fun n i _ _ => by
  show 1 ≤ clkB n + 1; omega

/-- **Punctual activity**: every validator is active by `max(GST, D) = 1`. -/
theorem run_punctual : PunctualActivity run := fun i _ => active_by i

/-- **The premises of `QChorus.halting_totality` and `QChorus.slot_totality`
are jointly satisfiable, with a validator that declines and participates
later.** At `Witness.cfg` and `run`, with the quorum system `Witness.nsetW`
passed explicitly: the model's `assumption`s, `0 < Δ`, finitely many
validators, a correct supermajority, the fallback accepting inputs and
stops; (N-delivery), (L-eager), (S-clock); the caller conditions
`NoEarlyStart` and `PunctualActivity`; every validator active by `D = 1`;
validator 0 halted by clock 0. -/
theorem premises_satisfiable :
    cfg.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetW ∧
    QChorus.FbAcceptsInputs (nset := nsetW) (fb := fbW) ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧ NoEarlyStart 1 run ∧ PunctualActivity run ∧
    (∀ i, Correct i → ActiveBy run i 1) ∧ HaltedBy run 0 0 :=
  ⟨cfg_valid, one_pos, inferInstance, Witness.cqe, System.fbAcceptsInputs cfg, run_delivery,
    run_eager, run_clock, run_noEarlyStart, run_punctual, fun i _ => active_by i, halted_by0⟩

/-- **Halting totality, applied**: validator 0 has halted by clock 0 and every
validator is active by 1, so every validator has halted by
`max(1, 0, GST) + 2Δ = 3`. -/
theorem run_halting_totality (i : Fin 4) : HaltedBy run i 3 :=
  QChorus.halting_totality thW 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfg) run
    run_delivery run_eager 0 0 (correct 0) halted_by0 1 (fun j _ => active_by j) i (correct i)

/-- **Slot totality, applied**: validator 0 has halted by clock 0, so every
validator has halted by `max(0, GST) + 3Δ = 3`. -/
theorem run_slot_totality (i : Fin 4) : HaltedBy run i 3 :=
  QChorus.slot_totality thW 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfg) run
    run_delivery run_eager run_clock run_noEarlyStart run_punctual 0 0 (correct 0) halted_by0 i
    (correct i)

/-- **What validator 3 does**: it has declined by `D = 1` and does not
participate by then; it starts participating at clock 2 (index 55), one `Δ`
after `D`; every vote it ever sends is its decline vote, `⊥`; it receives
the vote for the root of validator 0 as a participant, and by clock 2 it has
finalized the non-empty meta-block `X` and halted. -/
theorem run_behind :
    DeclinedBy run 3 1 ∧ ¬ ParticipatesBy run 3 1 ∧
    run.lbl 55 = .participate 3 ∧ run.clk 55 = 2 ∧
    (∀ n e, SentVote (run.at' n) 3 e → ∀ p, e p = none) ∧
    Participating (run.at' 57) 3 ∧ HoldsVote (run.at' 57) 3 0 (Ev 0) ∧ Ev 0 () ≠ none ∧
    FinalizedAs (run.at' 63) 3 X ∧ X () ≠ none ∧ Halted (run.at' 63) 3 ∧ run.clk 63 = 2 := by
  simp only [at_run]
  refine ⟨⟨54, by decide, ?_⟩, ?_, rfl, rfl, fun n e h p => ?_, ?_, ?_, by decide, ?_, by decide,
    ?_, rfl⟩
  · rw [at_run]; simp [Declined, st, stAt]
  · rintro ⟨n, hc, hp⟩
    rw [at_run] at hp
    have := (participating_iff n 3).mp hp
    revert hc; rw [clk_run]; wclk
  · obtain ⟨rfl, ⟨h1, -⟩ | -⟩ := of_decide_eq_true h
    · exact absurd h1 (by decide)
    · rfl
  · exact (participating_iff 57 3).mpr (Or.inr ⟨rfl, by decide⟩)
  · simp [HoldsVote, st, stAt]
  · simp [FinalizedAs, st, stAt]
  · exact (halted_iff 63 3).mpr (Or.inr ⟨rfl, by decide⟩)

end QChorus.WitnessTimed.Behind

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessTimed.Behind.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.premises_satisfiable

/--
info: 'QChorus.WitnessTimed.Behind.run_halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.run_halting_totality

/--
info: 'QChorus.WitnessTimed.Behind.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.run_slot_totality

/--
info: 'QChorus.WitnessTimed.Behind.run_behind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.run_behind
