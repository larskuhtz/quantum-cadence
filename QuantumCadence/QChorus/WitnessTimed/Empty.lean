import QuantumCadence.QChorus.WitnessDecline

/-! # QChorus.WitnessTimed.Empty — every correct validator declines, and time passes

The run of [WitnessDecline.lean](../WitnessDecline.lean) `Empty` happens at
one instant, with `D = 0` and GST 0, and meets (N-delivery) only at steps at
which the recipient has halted. This run spreads the same outcome over time:
the deadline is `D = 1`, so the starting time `D − Δ = 0` exists; nobody
opens the slot; every validator declines at `D`, before GST; GST is 2; every
message is delivered after GST, at the last instant its window allows, to a
recipient that is active and has not halted.

The premises of `QChorus.empty_termination` hold (`premises_satisfiable`), and
the result is applied (`run_empty_termination`): with `t = 1` and GST 2,
every validator has finalized the empty meta-block by `max(t, GST) + 2Δ = 4`
and halted by `max(t, GST) + 3Δ = 5`. The run reaches both bounds: nobody
has finalized by clock 3 or halted by clock 4 (`run_bounds_reached`).
`QChorus.slot_totality` is applied as well (`run_slot_totality`).

## The configuration

`Witness.cfg` ([Witness.lean](../Witness.lean)): four validators, `Fin 4`,
all correct under the quorum system `Witness.nsetW` (passed explicitly), one
proposer at validator 0, every root good, `Δ = 1`, time `ℕ`, deadlines
`D = 1`, `D + Δ = 2`, `D + 2Δ = 3`. GST is 2.

## The run, by clock reading

* clock 0: nothing; nobody opens the slot (allowed before GST).
* clock 1 (`D`): every validator declines, voting `⊥`.
* clock 2 (GST): nothing is delivered yet; no rule is enabled.
* clock 3: every validator receives every decline vote (the last instant of
  the window `[max(1, GST), max(1, GST) + Δ]`), forms the fast entry for `⊥`
  and sends its path vote, fast for `⊥`.
* clock 4: every validator receives every path vote, sees the fast-path
  threshold for `⊥` and finalizes the empty meta-block on the fast path.
* clock 5: every validator receives every `Finalized` message and halts.
* then the clock advances by one at every step.

The clock moves at a step at which a rule is enabled only up to GST; after
GST it moves only at the indices 6, 31, 56 and from 77 on, where no rule of
any validator is enabled (`quiet`, `rule_disabled`).

## What the run does not exercise

The weaker (N-delivery) of [FixedSchedule.md](../../../docs/FixedSchedule.md)
§5.1 (`VoteNotOwed`, `PathVoteNotOwed`) is not used here, and cannot be in
any run of this kind: when every correct validator declines before it
participates, every correct vote is the decline vote (`⊥` at every
proposer), and every correct path vote is fast for `⊥`, so no message of a
correct validator is one that is "not owed". The disjunct is exercised in
[ThirdDelta.lean](ThirdDelta.lean).

## How the proofs are arranged

As in [WitnessDecline.lean](../WitnessDecline.lean): every state is a closed
formula in its index, and each step lemma unfolds one transition and closes
it by arithmetic. The clock is a step function of the index (`clkE`); the
state is written over an explicit clock reading (`stAt n c`), so that a step
lemma first fixes the two readings and then unfolds the transition. -/

namespace QChorus.WitnessTimed.Empty

open QuantumCadence
open scoped QuantumCadence.Timed
open System
open Witness (S L sys thW fbW nsetW cfg cfg_valid)
open WitnessDecline (E0 F0 X0 E0_apply F0_apply X0_apply)

attribute [local instance] Witness.nsetW Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetW := rfl

/-- The global stabilisation time of the run. -/
def gstE : ℕ := 2

/-- The clock reading at index `n`: 0 at index 0; `D = 1` while the
validators decline (1–5); GST 2 at index 6; 3 while the decline votes are
received and the path votes sent (7–31); 4 while the path votes are received
and the empty meta-block finalized (32–56); 5 while the `Finalized` messages
are received and the validators halt (57–77); then one more at every step. -/
def clkE (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 5 then 1 else if n = 6 then 2 else if n ≤ 31 then 3
  else if n ≤ 56 then 4 else if n ≤ 77 then 5 else n - 72

/-- Coda's state at index `n`: the initial state, with validator `j` stopped
once its `halt` step (index `73 + j`) is past. -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (73 + j.val < n) }

/-- The state at index `n` with clock reading `c`: every validator declines
(indices 1–4), receives every decline vote (7–22), forms the fast entry for
`⊥` (23–26), sends its path vote fast for `⊥` (27–30), receives every path
vote (32–47), sees the fast-path threshold for `⊥` (48–51), finalizes the
empty meta-block on the fast path (52–55), receives every `Finalized`
message (57–72) and halts (73–76). Nobody participates. -/
def stAt (n c : Nat) : S where
  msg_chunk _ _ _ := false
  msg_vote s e := decide (e = E0 ∧ 1 + s.val < n)
  msg_pathvote s f := decide (f = F0 ∧ 27 + s.val < n)
  msg_finalized s x := decide (x = X0 ∧ 52 + s.val < n)
  local_participating _ := false
  local_declined i := decide (1 + i.val < n)
  local_halted i := decide (73 + i.val < n)
  rcv_chunk _ _ _ := false
  rcv_vote i s e := decide (e = E0 ∧ 7 + 4 * i.val + s.val < n)
  local_efast i _ v := decide (v = none ∧ 23 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F0 ∧ 32 + 4 * i.val + s.val < n)
  local_fastq i _ v := decide (v = none ∧ 48 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X0 ∧ 57 + 4 * i.val + s.val < n)
  local_spec _ _ := false
  local_finalized i x := decide (x = X0 ∧ 52 + i.val < n)
  now := c
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = none ∧ 48 < n)
  aux_fin_fast x := decide (x = X0 ∧ 52 < n)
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
    simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, stAt, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, E0_apply, F0_apply, X0_apply,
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
-- vectors, or a quorum existential (all four validators; the membership
-- hypothesis is cleared, `grind` does not need it).
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2, 3], by decide, by decide, ?_⟩; intro S hS; clear hS; grind)))

-- Closes every conjunct.
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

-- Evaluates the clock at an index given by linear constraints.
local macro "wclk" : tactic => `(tactic| (unfold clkE; (repeat' split) <;> omega))

-- Fixes the clock readings of a step from `n` to `n + 1` at `c`, `c'`.
theorem st_step {n c c' : Nat} (h : clkE n = c) (h' : clkE (n + 1) = c') (l : L) :
    sys.tr thW (stAt n c) l (stAt (n + 1) c') → sys.tr thW (st n) l (st (n + 1)) := by
  unfold st; rw [h, h']; exact id

/-! ## The steps -/

/-- Indices 1–4: validator `i` declines at `D = 1`, voting `⊥`. -/
theorem step_decline (n : Nat) (i : Fin 4) (h : n = 1 + i.val) :
    sys.tr thW (st n) (.decline i E0) (st (n + 1)) := by
  have := i.isLt
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 7–22: validator `i` receives the decline vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (h : n = 7 + 4 * i.val + s.val) :
    sys.tr thW (st n) (.recv_vote i s E0) (st (n + 1)) := by
  have := i.isLt; have := s.isLt
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 23–26: validator `i` forms the fast entry for `⊥`. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (h : n = 23 + i.val) :
    sys.tr thW (st n) (.entry_fast i () none) (st (n + 1)) := by
  have := i.isLt
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 27–30: validator `i` sends its path vote, fast for `⊥`. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (h : n = 27 + i.val) :
    sys.tr thW (st n) (.pathvote i F0) (st (n + 1)) := by
  have := i.isLt
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 32–47: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (h : n = 32 + 4 * i.val + s.val) :
    sys.tr thW (st n) (.recv_pathvote i s F0) (st (n + 1)) := by
  have := i.isLt; have := s.isLt
  refine st_step (c := 4) (c' := 4) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 48–51: validator `i` sees the fast-path threshold for `⊥`. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (h : n = 48 + i.val) :
    sys.tr thW (st n) (.note_fast i () none) (st (n + 1)) := by
  have := i.isLt
  refine st_step (c := 4) (c' := 4) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 52–55: validator `i` finalizes the empty meta-block on the fast
path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (h : n = 52 + i.val) :
    sys.tr thW (st n) (.fast_finalize i X0) (st (n + 1)) := by
  have := i.isLt
  refine st_step (c := 4) (c' := 4) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 57–72: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (h : n = 57 + 4 * i.val + s.val) :
    sys.tr thW (st n) (.recv_finalized i s X0) (st (n + 1)) := by
  have := i.isLt; have := s.isLt
  refine st_step (c := 5) (c' := 5) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Indices 73–76: validator `i` halts and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (h : n = 73 + i.val) :
    sys.tr thW (st n) (.halt i X0) (st (n + 1)) := by
  have := i.isLt
  refine st_step (c := 5) (c' := 5) (by wclk) (by wclk) _ ?_
  subst h; wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- Indices 0, 5, 6, 31, 56 and from 77 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 31 ∨ n = 56 ∨ 77 ≤ n) :
    sys.tr thW (st n) (.tick (clkE (n + 1))) (st (n + 1)) := by
  refine st_step (c := clkE n) (c' := clkE (n + 1)) rfl rfl _ ?_
  have hle : clkE n ≤ clkE (n + 1) := by wclk
  revert hle
  generalize clkE n = c; generalize clkE (n + 1) = c'
  intro hle
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : L :=
  if n = 0 then .tick (clkE (n + 1))
  else if h : n < 5 then .decline ⟨n - 1, by omega⟩ E0
  else if n < 7 then .tick (clkE (n + 1))
  else if h : n < 23 then .recv_vote ⟨(n - 7) / 4, by omega⟩ ⟨(n - 7) % 4, by omega⟩ E0
  else if h : n < 27 then .entry_fast ⟨n - 23, by omega⟩ () none
  else if h : n < 31 then .pathvote ⟨n - 27, by omega⟩ F0
  else if n < 32 then .tick (clkE (n + 1))
  else if h : n < 48 then .recv_pathvote ⟨(n - 32) / 4, by omega⟩ ⟨(n - 32) % 4, by omega⟩ F0
  else if h : n < 52 then .note_fast ⟨n - 48, by omega⟩ () none
  else if h : n < 56 then .fast_finalize ⟨n - 52, by omega⟩ X0
  else if n < 57 then .tick (clkE (n + 1))
  else if h : n < 73 then .recv_finalized ⟨(n - 57) / 4, by omega⟩ ⟨(n - 57) % 4, by omega⟩ X0
  else if h : n < 77 then .halt ⟨n - 73, by omega⟩ X0
  else .tick (clkE (n + 1))

-- Reads the label of one phase.
local macro "wlbl" : tactic =>
  `(tactic| (simp (disch := omega) only [lblAt, if_pos, if_neg, dif_pos, dif_neg]))

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sys.tr thW (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 5) ∨ n = 5 ∨ n = 6 ∨ (7 ≤ n ∧ n < 23) ∨ (23 ≤ n ∧ n < 27) ∨
      (27 ≤ n ∧ n < 31) ∨ n = 31 ∨ (32 ≤ n ∧ n < 48) ∨ (48 ≤ n ∧ n < 52) ∨
      (52 ≤ n ∧ n < 56) ∨ n = 56 ∨ (57 ≤ n ∧ n < 73) ∨ (73 ≤ n ∧ n < 77) ∨ 77 ≤ n by omega)
    with h | ⟨h1, h2⟩ | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .decline ⟨n - 1, by omega⟩ E0 by wlbl]
    exact step_decline n _ (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .recv_vote ⟨(n - 7) / 4, by omega⟩ ⟨(n - 7) % 4, by omega⟩ E0 by wlbl]
    exact step_recv_vote n _ _ (by dsimp only; omega)
  · rw [show lblAt n = .entry_fast ⟨n - 23, by omega⟩ () none by wlbl]
    exact step_entry_fast n _ (by dsimp only; omega)
  · rw [show lblAt n = .pathvote ⟨n - 27, by omega⟩ F0 by wlbl]
    exact step_pathvote n _ (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .recv_pathvote ⟨(n - 32) / 4, by omega⟩ ⟨(n - 32) % 4, by omega⟩ F0 by wlbl]
    exact step_recv_pathvote n _ _ (by dsimp only; omega)
  · rw [show lblAt n = .note_fast ⟨n - 48, by omega⟩ () none by wlbl]
    exact step_note_fast n _ (by dsimp only; omega)
  · rw [show lblAt n = .fast_finalize ⟨n - 52, by omega⟩ X0 by wlbl]
    exact step_fast_finalize n _ (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)
  · rw [show lblAt n = .recv_finalized ⟨(n - 57) / 4, by omega⟩ ⟨(n - 57) % 4, by omega⟩ X0 by wlbl]
    exact step_recv_finalized n _ _ (by dsimp only; omega)
  · rw [show lblAt n = .halt ⟨n - 73, by omega⟩ X0 by wlbl]
    exact step_halt n _ (by dsimp only; omega)
  · rw [show lblAt n = .tick (clkE (n + 1)) by wlbl]; exact step_tick n (by omega)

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
      instIsSubReaderOfRefl.readFrom_id, st, stAt, clkE, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbW

/-! ## The run -/

/-- **The run**: indices 0–77 as above, the clock reading `clkE n` at index
`n`; GST 2. -/
noncomputable def run : QRun thW where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := starts
  steps := steps
  clk := clkE
  clk_mono n := by wclk
  clk_unbounded t := ⟨t + 78, by wclk⟩
  gst := gstE

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = clkE n := rfl

/-- The run's GST. -/
theorem gst_run : run.gst = 2 := rfl

/-- The label at index `n`. -/
theorem lbl_run (n : Nat) : run.lbl n = lblAt n := rfl

/-- The state at index `n`. -/
theorem at_run (n : Nat) : run.at' n = stAt n (clkE n) := rfl

/-- Every validator is correct. -/
theorem correct (i : Fin 4) : Correct i := Witness.correct i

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
recipient that has declined and has not halted, at the last instant of its
window `[max(τ, GST), max(τ, GST) + Δ]`. No chunk is sent. -/
theorem run_delivery : NDelivery 1 run where
  chunk _ _ _ _ _ _ h := absurd h Bool.false_ne_true
  vote N s e i _ _ h := by
    obtain ⟨rfl, hN⟩ := of_decide_eq_true h
    have := i.isLt; have := s.isLt
    exact deliver_from (R := 8 + 4 * i.val + s.val)
      (fun n hn => Or.inl (decide_eq_true ⟨rfl, by omega⟩)) (by wclk) (by wclk)
  pathvote N s f i _ _ h := by
    obtain ⟨rfl, hN⟩ := of_decide_eq_true h
    have := i.isLt; have := s.isLt
    exact deliver_from (R := 33 + 4 * i.val + s.val)
      (fun n hn => Or.inl (decide_eq_true ⟨rfl, by omega⟩)) (by wclk) (by wclk)
  finalized N s x i _ _ h := by
    obtain ⟨rfl, hN⟩ := of_decide_eq_true h
    have := i.isLt; have := s.isLt
    exact deliver_from (R := 58 + 4 * i.val + s.val)
      (fun n hn => decide_eq_true ⟨rfl, by omega⟩) (by wclk) (by wclk)

/-! ## (L-eager) -/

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

/-- Nobody participates, so no rule that needs participation is enabled. -/
theorem not_running (n : Nat) (i : Fin 4) : ¬ Liveness.Running (st n) i :=
  fun h => Bool.false_ne_true h.2.1

open Liveness in
/-- **At the indices 6, 31 and 56, where the clock moves after GST, no rule of
any validator is enabled.** At index 6 every validator has declined and
holds nothing; at index 31 each has sent its path vote and holds no path
vote; at index 56 each has finalized and holds no `Finalized` message. -/
theorem quiet {n : Nat} (hn : n = 6 ∨ n = 31 ∨ n = 56) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sys thW (st n) l := by
  intro he
  have := i.isLt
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
    have h1 : ¬ 23 + i.val < n := fun h => (hnone none).1 (decide_eq_true ⟨rfl, h⟩)
    have h2 := (of_decide_eq_true hE).2
    have := S.isLt
    omega
  case pathvote i f =>
    obtain ⟨-, hsent, hall⟩ := enabled_pathvote_iff.mp he
    have h1 : ¬ 27 + i.val < n := fun h => hsent F0 (decide_eq_true ⟨rfl, h⟩)
    rcases hall () with ⟨-, hP⟩ | ⟨-, hP⟩
    · have h2 := (of_decide_eq_true hP).2; omega
    · exact Bool.false_ne_true hP
  case note_fast i p v =>
    obtain ⟨-, hnone, ⟨q, hq, hall⟩, -⟩ := enabled_note_fast_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    obtain ⟨F, hF, -⟩ := hall S hS
    have h1 : ¬ 48 + i.val < n := fun h => hnone none (decide_eq_true ⟨rfl, h⟩)
    have h2 := (of_decide_eq_true hF).2
    have := S.isLt
    omega
  case fast_finalize i x =>
    obtain ⟨-, hnone, hall⟩ := enabled_fast_finalize_iff.mp he
    obtain ⟨v, hv, -⟩ := hall ()
    have h1 : ¬ 52 + i.val < n := fun h => hnone X0 (decide_eq_true ⟨rfl, h⟩)
    have h2 := (of_decide_eq_true hv).2
    omega
  case echo_finalize i x =>
    obtain ⟨-, hnone, q, hq, hall⟩ := enabled_echo_finalize_iff.mp he
    obtain ⟨S, hS⟩ := gtt_member hq
    have h1 : ¬ 52 + i.val < n := fun h => hnone X0 (decide_eq_true ⟨rfl, h⟩)
    have h2 := (of_decide_eq_true (hall S hS)).2
    have := S.isLt
    omega
  case halt i x =>
    obtain ⟨-, ⟨q, hq, hall⟩, -⟩ := enabled_halt_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    have h2 := (of_decide_eq_true (hall S hS)).2
    have := S.isLt
    omega

/-- From index 77 on, every validator has halted. -/
theorem halted_tail {n : Nat} (hn : 77 ≤ n) (i : Fin 4) : Halted (st n) i := by
  have := i.isLt
  simp only [Halted, st, stAt, decide_eq_true_eq]; omega

open Liveness in
/-- From index 77 on, no rule of any validator is enabled: each needs its
actor not to have halted. -/
theorem rule_disabled {n : Nat} (hn : 77 ≤ n) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sys thW (st n) l := by
  intro he
  have hh := halted_tail hn i
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => exact (enabled_vote_iff.mp he).1.2.2 hh
  case entry_fast => exact (enabled_entry_fast_iff.mp he).1.2.2 hh
  case entry_fb_root => exact (enabled_entry_fb_root_iff.mp he).1.2.2 hh
  case entry_fb_bot => exact (enabled_entry_fb_bot_iff.mp he).1.2.2 hh
  case pathvote => exact (enabled_pathvote_iff.mp he).1.2.2 hh
  case speculate => exact (enabled_speculate_iff.mp he).1.2.2 hh
  case note_fast => exact (enabled_note_fast_iff.mp he).1.2.2 hh
  case fast_finalize => exact (enabled_fast_finalize_iff.mp he).1.2.2 hh
  case accept_fast => exact (enabled_accept_fast_iff.mp he).1.2.2 hh
  case accept_fb => exact (enabled_accept_fb_iff.mp he).1.2.2 hh
  case fix_clean => exact (enabled_fix_clean_iff.mp he).1.2.2 hh
  case adopt_fast => exact (enabled_adopt_fast_iff.mp he).1.2.2 hh
  case adopt_fb_root => exact (enabled_adopt_fb_root_iff.mp he).1.2.2 hh
  case adopt_fb_bot => exact (enabled_adopt_fb_bot_iff.mp he).1.2.2 hh
  case fb_input => exact (enabled_fb_input_iff.mp he).1.2.2 hh
  case fallback_finalize => exact (enabled_fallback_finalize_iff.mp he).1.2.2 hh
  case echo_finalize => exact (enabled_echo_finalize_iff.mp he).1.2.2 hh
  case halt => exact (enabled_halt_iff.mp he).1.2.2 hh

/-- **(L-eager)**: the clock moves at indices 0 and 5 up to GST, and after
GST only at indices 6, 31, 56 and from 77 on, where no rule is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [clk_run, gst_run] at hclk ⊢
  have hn : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 31 ∨ n = 56 ∨ 77 ≤ n := by revert hclk; wclk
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

/-- **Every validator has declined by `D = 1`**, before GST. -/
theorem declined_by (i : Fin 4) : DeclinedBy run i 1 := ⟨5, by decide, by
  have := i.isLt
  simp only [Declined, run, st, stAt, decide_eq_true_eq]; omega⟩

/-- **Nobody ever participates.** -/
theorem none_participates (u : ℕ) : NoneParticipatesBefore run u :=
  fun _ _ _ _ h => Bool.false_ne_true h

/-- **The premises of `QChorus.empty_termination` are jointly satisfiable**,
with time passing. At `Witness.cfg` and `run`, with the quorum system
`Witness.nsetW` passed explicitly: the model's `assumption`s, `0 < Δ`,
finitely many validators, a correct supermajority, the vectors existing, the
fallback accepting inputs and stops, `SConfig`; (N-delivery), (L-eager),
(S-clock); GST 2, the starting time `D − Δ = 0`; every correct validator has
declined by clock 1, before GST, and none participates before
`max(1, GST) + 2Δ`. -/
theorem premises_satisfiable :
    cfg.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetW ∧
    QChorus.VectorsExist (fb := fbW) thW ∧
    QChorus.FbAcceptsInputs (nset := nsetW) (fb := fbW) ∧
    SConfig thW 1 ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧
    run.gst = 2 ∧ thW.t_dead = 0 + 1 ∧
    (∀ i, Correct i → DeclinedBy run i 1) ∧ NoneParticipatesBefore run (max 1 run.gst + 2 • 1) :=
  ⟨cfg_valid, one_pos, inferInstance, Witness.cqe, System.vectorsExist cfg,
    System.fbAcceptsInputs cfg, Witness.sconfig, run_delivery, run_eager, run_clock, rfl, rfl,
    fun i _ => declined_by i, none_participates _⟩

/-- **Empty termination, applied**: with `t = 1` and GST 2, every validator
has finalized the empty meta-block by `max(t, GST) + 2Δ = 4` and has halted
by `max(t, GST) + 3Δ = 5`. -/
theorem run_empty_termination (i : Fin 4) : FinalizedEmptyBy run i 4 ∧ HaltedBy run i 5 :=
  QChorus.empty_termination thW 1 one_pos inferInstance Witness.cqe (System.vectorsExist cfg)
    (System.fbAcceptsInputs cfg) run run_delivery run_eager 1 (fun i _ => declined_by i)
    (none_participates _) i (correct i)

/-- **The run reaches both bounds**: no validator has finalized by clock 3 or
halted by clock 4. -/
theorem run_bounds_reached (i : Fin 4) : ¬ FinalizedBy run i 3 ∧ ¬ HaltedBy run i 4 := by
  have := i.isLt
  constructor
  · rintro ⟨n, hc, x, hx⟩
    have h := (of_decide_eq_true hx).2
    revert hc; rw [clk_run]; wclk
  · rintro ⟨n, hc, hh⟩
    have h := of_decide_eq_true hh
    revert hc; rw [clk_run]; wclk

/-- **What the run does**: every message is received by a recipient that has
declined and not halted, after GST. The decline vote of `s` at index
`7 + 4i + s` (clock 3), the path vote at `32 + 4i + s` (clock 4), the
`Finalized` message at `57 + 4i + s` (clock 5). -/
theorem run_receives_live (i s : Fin 4) :
    (run.lbl (7 + 4 * i.val + s.val) = .recv_vote i s E0 ∧
      run.clk (7 + 4 * i.val + s.val) = 3 ∧
      Declined (run.at' (7 + 4 * i.val + s.val)) i ∧
      ¬ Halted (run.at' (7 + 4 * i.val + s.val)) i) ∧
    (run.lbl (32 + 4 * i.val + s.val) = .recv_pathvote i s F0 ∧
      run.clk (32 + 4 * i.val + s.val) = 4 ∧
      Declined (run.at' (32 + 4 * i.val + s.val)) i ∧
      ¬ Halted (run.at' (32 + 4 * i.val + s.val)) i) ∧
    (run.lbl (57 + 4 * i.val + s.val) = .recv_finalized i s X0 ∧
      run.clk (57 + 4 * i.val + s.val) = 5 ∧
      Declined (run.at' (57 + 4 * i.val + s.val)) i ∧
      ¬ Halted (run.at' (57 + 4 * i.val + s.val)) i) := by
  have := i.isLt; have := s.isLt
  simp only [lbl_run, clk_run, at_run, Declined, Halted, stAt, decide_eq_true_eq, not_lt]
  refine ⟨⟨?_, by wclk, by omega, by omega⟩, ⟨?_, by wclk, by omega, by omega⟩,
    ⟨?_, by wclk, by omega, by omega⟩⟩ <;>
  · simp (disch := omega) only [lblAt, if_pos, if_neg, dif_pos, dif_neg,
      QChorus.Label.recv_vote.injEq, QChorus.Label.recv_pathvote.injEq,
      QChorus.Label.recv_finalized.injEq, Fin.ext_iff, and_true]
    omega

/-- Every validator is active by `max(GST, D) = 2`: it has declined at
clock 1. -/
theorem run_punctual : PunctualActivity run := fun i _ =>
  let ⟨n, hc, hd⟩ := declined_by i
  ⟨n, le_trans hc (by decide), Or.inr hd⟩

/-- Validator 0 has halted by clock 5. -/
theorem halted_by (i : Fin 4) : HaltedBy run i 5 := ⟨77, by decide, halted_tail le_rfl i⟩

/-- **Slot totality, applied**: nobody participates, so `NoEarlyStart` holds
vacuously; every validator is active by `max(GST, D)`; validator 0 has
halted by clock 5, so every validator has halted by `max(5, GST) + 3Δ = 8`. -/
theorem run_slot_totality (i : Fin 4) : HaltedBy run i 8 :=
  QChorus.slot_totality thW 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfg) run
    run_delivery run_eager run_clock (fun _ _ _ h => absurd h Bool.false_ne_true) run_punctual
    0 5 (correct 0) (halted_by 0) i (correct i)

end QChorus.WitnessTimed.Empty

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessTimed.Empty.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.premises_satisfiable

/--
info: 'QChorus.WitnessTimed.Empty.run_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_empty_termination

/--
info: 'QChorus.WitnessTimed.Empty.run_bounds_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_bounds_reached

/--
info: 'QChorus.WitnessTimed.Empty.run_receives_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_receives_live

/--
info: 'QChorus.WitnessTimed.Empty.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_slot_totality
