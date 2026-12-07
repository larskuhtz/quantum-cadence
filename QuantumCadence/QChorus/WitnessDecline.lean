import QuantumCadence.QChorus.Witness
import QuantumCadence.QChorus.Liveness.Empty

/-! # QChorus.WitnessDecline — two runs in which correct validators decline

The timed results of [FixedSchedule.md](../../docs/FixedSchedule.md) §3.1
that concern declining validators are conditional theorems; this file shows
that their premises hold together, in two runs of the composed system
(Quantum Chorus running Coda, [System.lean](../System.lean)), and applies
the results to them.

* **Every correct validator declines, and the slot ends empty**
  (`WitnessDecline.Empty`): the premises of `QChorus.empty_termination` hold
  (`Empty.premises_satisfiable`), and the result gives every validator the
  empty meta-block by clock 2 and a halt by clock 3
  (`Empty.run_empty_termination`); the run does it on the fast path
  (`Empty.run_ends_empty`).
* **A validator halts while it has only declined**
  (`WitnessDecline.DeclinedHalt`): validators 0, 1 and 2 participate and
  finalize a non-empty meta-block on the fast path; validator 3 declines,
  never participates, and finalizes and halts through the halting gadget
  with that meta-block (`DeclinedHalt.run_declined_halts`). The premises of
  `QChorus.halting_totality` and `QChorus.slot_totality`, caller conditions
  included, hold (`DeclinedHalt.premises_satisfiable`), and Claim 2
  (`clm:qv:halting`) in its reading with "active" applies to validator 3
  (`DeclinedHalt.run_finalize_after_halt`).

## The configuration

As in [Witness.lean](Witness.lean): four validators, `Fin 4`, all correct
under the quorum system `Witness.nsetW` (passed explicitly), one proposer at
validator 0, every root good, `Δ = 1`, time `ℕ`, GST 0. The deadline is
`D = 0`, with `D + Δ = 1` and `D + 2Δ = 2`, so that a validator can decline
at clock 0.

## How the proofs are arranged

As in [Witness.lean](Witness.lean): every state is a closed formula in its
index, each step lemma unfolds one transition and closes it by arithmetic
over the index. The slot runs at clock 0; the clock moves only once every
validator has halted, when no rule and no receipt is enabled, so (L-eager)
asks nothing of a clock step and every message has a delivery step, in the
sense of (N-delivery), through the disjunct "the receipt is not enabled". -/

namespace QChorus.WitnessDecline

open QuantumCadence
open scoped QuantumCadence.Timed
open System

attribute [local instance] Witness.nsetW Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited

/-- The configuration: one proposer at validator 0, every root good,
deadlines `0, 1, 2`, and the leader schedule of `Witness.cfg`. -/
def cfgD : Config (Fin 4) (ByzNSet 4) Unit Unit ℕ ℕ :=
  { Witness.cfg with t_dead := 0, t_path := 1, t_adopt := 2 }

/-- The configuration meets the model's `assumption`s. -/
theorem cfgD_valid : cfgD.Valid where
  pnode_injective _ _ _ := rfl
  dead_le_path := by decide
  path_le_adopt := by decide
  leaders := Witness.cfg_valid.leaders

/-- The composed transition system at `cfgD`. -/
noncomputable abbrev sysD := System.rts cfgD

/-- The theory (the immutable configuration) at `cfgD`. -/
abbrev thD := System.qtheory cfgD

/-- The fallback consensus of the composed system, Coda at `cfgD`. -/
@[implicit_reducible]
noncomputable def fbD : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => Witness.nsetW.is_byz n) :=
  System.fbOf cfgD

/-- The decline vote: `⊥` for the proposer. -/
def E0 : VoteVec Unit Unit := fun _ => none

/-- The path vote of the empty outcome: fast for `⊥`. -/
def F0 : PathVec Unit Unit := fun _ => (true, none)

/-- The empty meta-block. -/
def X0 : Block Unit Unit := fun _ => none

/-- `E0` read at the proposer. -/
theorem E0_apply (p : Unit) : E0 p = none := rfl

/-- `F0` read at the proposer. -/
theorem F0_apply (p : Unit) : F0 p = (true, none) := rfl

/-- `X0` read at the proposer. -/
theorem X0_apply (p : Unit) : X0 p = none := rfl

/-- `SConfig` at `Δ = 1`. -/
theorem sconfigD : SConfig thD 1 := ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of a run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

-- The same for the Coda transition inside `halt` (its `stop`); `+instances`
-- reaches through the fallback instance `System.fbOf`.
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
-- vectors, or a quorum existential (all four validators, or the first three;
-- the membership hypothesis is cleared, `grind` does not need it).
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2, 3], by decide, by decide, ?_⟩; intro S hS; clear hS; grind)
      | (refine ⟨[0, 1, 2], by decide, by decide, ?_⟩; intro S hS; simp at hS; grind)))

-- Closes every conjunct.
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

/-- Every validator is correct. -/
theorem correct (i : Fin 4) : Correct i := Witness.correct i

/-! ## Every correct validator declines, and the slot ends empty -/

namespace Empty

/-- Coda's state at index `n`: the initial state, with validator `j` stopped
once its `halt` step (index `68 + j`) is past. -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (68 + j.val < n) }

/-- The state at index `n`: every validator declines (indices 0–3),
receives every decline vote (4–19), forms the fast entry for `⊥` (20–23),
sends its path vote fast for `⊥` (24–27), receives every path vote (28–43),
sees the fast-path threshold for `⊥` (44–47), finalizes the empty
meta-block on the fast path (48–51), receives every `Finalized` message
(52–67) and halts (68–71). Nobody participates. -/
def st (n : Nat) : Witness.S where
  msg_chunk _ _ _ := false
  msg_vote s e := decide (e = E0 ∧ s.val < n)
  msg_pathvote s f := decide (f = F0 ∧ 24 + s.val < n)
  msg_finalized s x := decide (x = X0 ∧ 48 + s.val < n)
  local_participating _ := false
  local_declined i := decide (i.val < n)
  local_halted i := decide (68 + i.val < n)
  rcv_chunk _ _ _ := false
  rcv_vote i s e := decide (e = E0 ∧ 4 + 4 * i.val + s.val < n)
  local_efast i _ v := decide (v = none ∧ 20 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F0 ∧ 28 + 4 * i.val + s.val < n)
  local_fastq i _ v := decide (v = none ∧ 44 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X0 ∧ 52 + 4 * i.val + s.val < n)
  local_spec _ _ := false
  local_finalized i x := decide (x = X0 ∧ 48 + i.val < n)
  now := n - 72
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = none ∧ 44 < n)
  aux_fin_fast x := decide (x = X0 ∧ 48 < n)
  aux_fin_fb _ := false
  aux_avail _ _ := false

-- Exposes a Quantum Chorus transition between two `st` states as a
-- conjunction over the index.
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sysD, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thD, System.qtheory, cfgD, Witness.cfg,
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, E0_apply, F0_apply, X0_apply,
      System.good, Witness.byz_w, Witness.member_w, Witness.supermajority_w, Witness.gtt_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

/-- Indices 0–3: validator `i` declines, voting `⊥`. -/
theorem step_decline (n : Nat) (i : Fin 4) (h : n = i.val) :
    sysD.tr thD (st n) (.decline i E0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 4–19: validator `i` receives the decline vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (h : n = 4 + 4 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_vote i s E0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 20–23: validator `i` forms the fast entry for `⊥`. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (h : n = 20 + i.val) :
    sysD.tr thD (st n) (.entry_fast i () none) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 24–27: validator `i` sends its path vote, fast for `⊥`. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (h : n = 24 + i.val) :
    sysD.tr thD (st n) (.pathvote i F0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 28–43: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (h : n = 28 + 4 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_pathvote i s F0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 44–47: validator `i` sees the fast-path threshold for `⊥`. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (h : n = 44 + i.val) :
    sysD.tr thD (st n) (.note_fast i () none) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 48–51: validator `i` finalizes the empty meta-block on the fast
path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (h : n = 48 + i.val) :
    sysD.tr thD (st n) (.fast_finalize i X0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 52–67: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (h : n = 52 + 4 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_finalized i s X0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 68–71: validator `i` halts and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (h : n = 68 + i.val) :
    sysD.tr thD (st n) (.halt i X0) (st (n + 1)) := by
  subst h; wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- From index 72 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : 72 ≤ n) :
    sysD.tr thD (st n) (.tick (n - 71)) (st (n + 1)) := by
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : Witness.L :=
  if h : n < 4 then .decline ⟨n, h⟩ E0
  else if h : n < 20 then .recv_vote ⟨(n - 4) / 4, by omega⟩ ⟨(n - 4) % 4, by omega⟩ E0
  else if h : n < 24 then .entry_fast ⟨n - 20, by omega⟩ () none
  else if h : n < 28 then .pathvote ⟨n - 24, by omega⟩ F0
  else if h : n < 44 then .recv_pathvote ⟨(n - 28) / 4, by omega⟩ ⟨(n - 28) % 4, by omega⟩ F0
  else if h : n < 48 then .note_fast ⟨n - 44, by omega⟩ () none
  else if h : n < 52 then .fast_finalize ⟨n - 48, by omega⟩ X0
  else if h : n < 68 then .recv_finalized ⟨(n - 52) / 4, by omega⟩ ⟨(n - 52) % 4, by omega⟩ X0
  else if h : n < 72 then .halt ⟨n - 68, by omega⟩ X0
  else .tick (n - 71)

-- Reads the label of one phase.
local macro "wlbl" : tactic => `(tactic| (unfold lblAt; split_ifs <;> first | rfl | (exfalso; omega)))

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sysD.tr thD (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n < 4 ∨ (4 ≤ n ∧ n < 20) ∨ (20 ≤ n ∧ n < 24) ∨ (24 ≤ n ∧ n < 28) ∨
      (28 ≤ n ∧ n < 44) ∨ (44 ≤ n ∧ n < 48) ∨ (48 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 68) ∨
      (68 ≤ n ∧ n < 72) ∨ 72 ≤ n by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | h
  · rw [show lblAt n = .decline ⟨n, h⟩ E0 by wlbl]; exact step_decline n _ rfl
  · rw [show lblAt n = .recv_vote ⟨(n - 4) / 4, by omega⟩ ⟨(n - 4) % 4, by omega⟩ E0 by wlbl]
    exact step_recv_vote n _ _ (by dsimp only; omega)
  · rw [show lblAt n = .entry_fast ⟨n - 20, by omega⟩ () none by wlbl]
    exact step_entry_fast n _ (by dsimp only; omega)
  · rw [show lblAt n = .pathvote ⟨n - 24, by omega⟩ F0 by wlbl]
    exact step_pathvote n _ (by dsimp only; omega)
  · rw [show lblAt n = .recv_pathvote ⟨(n - 28) / 4, by omega⟩ ⟨(n - 28) % 4, by omega⟩ F0 by wlbl]
    exact step_recv_pathvote n _ _ (by dsimp only; omega)
  · rw [show lblAt n = .note_fast ⟨n - 44, by omega⟩ () none by wlbl]
    exact step_note_fast n _ (by dsimp only; omega)
  · rw [show lblAt n = .fast_finalize ⟨n - 48, by omega⟩ X0 by wlbl]
    exact step_fast_finalize n _ (by dsimp only; omega)
  · rw [show lblAt n = .recv_finalized ⟨(n - 52) / 4, by omega⟩ ⟨(n - 52) % 4, by omega⟩ X0 by wlbl]
    exact step_recv_finalized n _ _ (by dsimp only; omega)
  · rw [show lblAt n = .halt ⟨n - 68, by omega⟩ X0 by wlbl]
    exact step_halt n _ (by dsimp only; omega)
  · rw [show lblAt n = .tick (n - 71) by wlbl]; exact step_tick n h

/-- Index 0 is an initial state. -/
theorem starts : sysD.init thD (st 0) := by
  simp only [sysD, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thD, System.qtheory, cfgD, Witness.cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbD

/-- **The run**: the slot at clock 0 (indices 0–71), then `tick` from index
72 on, the clock reading `n - 72` at index `n`; GST 0. -/
noncomputable def run : QRun thD where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfgD).mpr cfgD_valid
  starts := starts
  steps := steps
  clk n := n - 72
  clk_mono n := by omega
  clk_unbounded t := ⟨t + 72, by omega⟩
  gst := 0

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = n - 72 := rfl

/-- The reference time `max(clk N, GST)` of index `N`. -/
theorem ref_run (N : Nat) : run.ref N = N - 72 := by
  simp only [TLRun.ref, clk_run]; show max (N - 72) 0 = N - 72; omega

/-- From index 72 on, every validator has halted. -/
theorem halted_tail {n : Nat} (hn : 72 ≤ n) (i : Fin 4) : Halted (st n) i := by
  have := i.isLt
  simp only [Halted, st, decide_eq_true_eq]; omega

open Liveness in
/-- From index 72 on, no rule of any validator is enabled: each needs its
actor not to have halted. -/
theorem rule_disabled {n : Nat} (hn : 72 ≤ n) {l : Witness.L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sysD thD (st n) l := by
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

/-- A message whose receipt is disabled from index 72 on has a delivery
step at `max N 72`. -/
theorem deliver_early (N : Nat) (held : Witness.S → Prop) (recv : Witness.L)
    (hoff : ∀ n, 72 ≤ n → ¬ Enabled sysD thD (st n) recv) :
    ∃ n, DeliveryStep 1 run N held recv n :=
  ⟨max N 72, ⟨le_max_left _ _, by rw [ref_run, clk_run]; omega, by rw [ref_run, clk_run]; omega,
    Or.inr (hoff _ (le_max_right _ _))⟩⟩

/-- **(N-delivery)** at `Δ = 1`: every message is delivered at index
`max N 72`, where its receipt is disabled because its recipient has
halted. -/
theorem run_delivery : NDelivery 1 run where
  chunk _ _ i _ _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (halted_tail hn i)
  vote _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (halted_tail hn i)
  pathvote _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (halted_tail hn i)
  finalized _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (halted_tail hn i)

/-- **(L-eager)**: the clock advances only from index 72 on, where no rule
is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  have hn : 72 ≤ n := by rw [clk_run, clk_run] at hclk; omega
  exact absurd he (rule_disabled hn hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock passes no deadline
without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by rw [clk_run] at h ⊢; omega

/-- **Every validator has declined by clock 0.** -/
theorem declined_by (i : Fin 4) : DeclinedBy run i 0 := ⟨72, by rw [clk_run], by
  have := i.isLt
  simp only [Declined, run, st, decide_eq_true_eq]; omega⟩

/-- **Nobody ever participates.** -/
theorem none_participates (u : ℕ) : NoneParticipatesBefore run u :=
  fun _ _ _ _ h => Bool.false_ne_true h

/-- **The premises of `QChorus.empty_termination` are jointly satisfiable.**
At `cfgD` and `run`, with the quorum system `Witness.nsetW` passed
explicitly: the model's `assumption`s, `0 < Δ`, finitely many validators, a
correct supermajority, the vectors existing, the fallback accepting inputs
and stops, `SConfig`; (N-delivery), (L-eager), (S-clock); every correct
validator has declined by clock 0 and none participates before
`max(0, GST) + 2Δ`. -/
theorem premises_satisfiable :
    cfgD.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) Witness.nsetW ∧
    QChorus.VectorsExist (fb := fbD) thD ∧
    QChorus.FbAcceptsInputs (nset := Witness.nsetW) (fb := fbD) ∧
    SConfig thD 1 ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧
    (∀ i, Correct i → DeclinedBy run i 0) ∧ NoneParticipatesBefore run (max 0 run.gst + 2 • 1) :=
  ⟨cfgD_valid, one_pos, inferInstance, Witness.cqe, System.vectorsExist cfgD,
    System.fbAcceptsInputs cfgD, sconfigD, run_delivery, run_eager, run_clock,
    fun i _ => declined_by i, none_participates _⟩

/-- **Empty termination, applied**: every validator has finalized the empty
meta-block by `max(0, GST) + 2Δ = 2` and has halted by
`max(0, GST) + 3Δ = 3`. -/
theorem run_empty_termination (i : Fin 4) : FinalizedEmptyBy run i 2 ∧ HaltedBy run i 3 :=
  QChorus.empty_termination thD 1 one_pos inferInstance Witness.cqe (System.vectorsExist cfgD)
    (System.fbAcceptsInputs cfgD) run run_delivery run_eager 0 (fun i _ => declined_by i)
    (none_participates _) i (correct i)

/-- **What the run does**: validator `i` has only declined, never
participates, and by index 72 (clock 0) has finalized the empty meta-block
and halted. -/
theorem run_ends_empty (i : Fin 4) :
    (∀ n, ¬ Participating (run.at' n) i) ∧ Declined (run.at' 72) i ∧
      FinalizedAs (run.at' 72) i X0 ∧ (∀ p, X0 p = none) ∧ Halted (run.at' 72) i := by
  have := i.isLt
  refine ⟨fun _ h => Bool.false_ne_true h, ?_, ?_, fun _ => rfl, halted_tail le_rfl i⟩
  · simp only [Declined, run, st, decide_eq_true_eq]; omega
  · simp only [FinalizedAs, run, st, decide_eq_true_eq, true_and]; omega

/-- **Slot totality, applied**: every validator is active by
`max(GST, D) = 0` and none participates, so the caller conditions hold;
validator 0 has halted by clock 0, so every validator has halted by
`max(0, GST) + 3Δ = 3`. -/
theorem run_slot_totality (i : Fin 4) : HaltedBy run i 3 :=
  QChorus.slot_totality thD 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfgD) run
    run_delivery run_eager run_clock (fun _ _ _ h => absurd h Bool.false_ne_true)
    (fun j _ => let ⟨n, hc, hd⟩ := declined_by j; ⟨n, hc, Or.inr hd⟩)
    0 0 (correct 0) ⟨72, by rw [clk_run], halted_tail le_rfl 0⟩ i (correct i)

end Empty

/-! ## A validator halts while it has only declined -/

namespace DeclinedHalt

/-- The vote vector of a participant: the proposer's chunk, held. -/
def E : VoteVec Unit Unit := fun _ => some ()

/-- The path vector of a participant: a fast entry with the value. -/
def F : PathVec Unit Unit := fun _ => (true, some ())

/-- The meta-block every validator finalizes: the proposer's entry is its
value. Not the empty one. -/
def X : Block Unit Unit := fun _ => some ()

/-- `E` read at the proposer. -/
theorem E_apply (p : Unit) : E p = some () := rfl

/-- `F` read at the proposer. -/
theorem F_apply (p : Unit) : F p = (true, some ()) := rfl

/-- `X` read at the proposer. -/
theorem X_apply (p : Unit) : X p = some () := rfl

/-- Coda's state at index `n`: the initial state, with validator `j` stopped
once its `halt` step (index `52 + j`) is past. -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (52 + j.val < n) }

/-- The state at index `n`. Validator 0 proposes (index 0), validators 1
and 2 start participating (1–2), validator 3 declines (3); validators 0–2
receive their chunks (4–6), vote (7–9), receive each other's votes
(10–18), form fast entries (19–21), send path votes (22–24), receive each
other's path votes (25–33), see the fast-path threshold (34–36) and
finalize `X` on the fast path (37–39); every validator, validator 3
included, receives the `Finalized` messages of validators 0–2 (40–51); and
every validator halts (52–55), validator 3 finalizing `X` as it halts. -/
def st (n : Nat) : Witness.S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < n)
  msg_vote s e := decide ((e = E ∧ s.val < 3 ∧ 7 + s.val < n) ∨ (e = E0 ∧ s.val = 3 ∧ 3 < n))
  msg_pathvote s f := decide (f = F ∧ s.val < 3 ∧ 22 + s.val < n)
  msg_finalized s x := decide (x = X ∧ ((s.val < 3 ∧ 37 + s.val < n) ∨ (s.val = 3 ∧ 55 < n)))
  local_participating i := decide (i.val < 3 ∧ i.val < n)
  local_declined i := decide (i.val = 3 ∧ 3 < n)
  local_halted i := decide (52 + i.val < n)
  rcv_chunk i _ v := decide (v = some () ∧ i.val < 3 ∧ 4 + i.val < n)
  rcv_vote i s e := decide (e = E ∧ i.val < 3 ∧ s.val < 3 ∧ 10 + 3 * i.val + s.val < n)
  local_efast i _ v := decide (v = some () ∧ i.val < 3 ∧ 19 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F ∧ i.val < 3 ∧ s.val < 3 ∧ 25 + 3 * i.val + s.val < n)
  local_fastq i _ v := decide (v = some () ∧ i.val < 3 ∧ 34 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X ∧ s.val < 3 ∧ 40 + 3 * i.val + s.val < n)
  local_spec _ _ := false
  local_finalized i x := decide (x = X ∧ ((i.val < 3 ∧ 37 + i.val < n) ∨ (i.val = 3 ∧ 55 < n)))
  now := n - 56
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 34 < n)
  aux_fin_fast x := decide (x = X ∧ 37 < n)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 34 < n)

-- Exposes a Quantum Chorus transition between two `st` states as a
-- conjunction over the index.
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sysD, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thD, System.qtheory, cfgD, Witness.cfg,
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, E_apply, F_apply, X_apply, E0_apply,
      System.good, Witness.byz_w, Witness.member_w, Witness.supermajority_w, Witness.gtt_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

/-- Index 0: validator 0 proposes `()` and sends every validator its chunk. -/
theorem step_propose (n : Nat) (h : n = 0) :
    sysD.tr thD (st n) (.propose 0 () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 1–2: validator `i` starts participating. -/
theorem step_participate (n : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (h3 : i.val < 3) (h : n = i.val) :
    sysD.tr thD (st n) (.participate i) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Index 3: validator 3 declines, voting `⊥`. -/
theorem step_decline (n : Nat) (h : n = 3) :
    sysD.tr thD (st n) (.decline 3 E0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 4–6: validator `i` receives its chunk. -/
theorem step_recv_chunk (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 4 + i.val) :
    sysD.tr thD (st n) (.recv_chunk i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 7–9: validator `i` votes `E`. -/
theorem step_vote (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 7 + i.val) :
    sysD.tr thD (st n) (.vote i E) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 10–18: validator `i` receives the vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 10 + 3 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_vote i s E) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 19–21: validator `i` forms the fast entry `()`. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 19 + i.val) :
    sysD.tr thD (st n) (.entry_fast i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 22–24: validator `i` sends its path vote `F`. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 22 + i.val) :
    sysD.tr thD (st n) (.pathvote i F) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 25–33: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 25 + 3 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_pathvote i s F) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 34–36: validator `i` sees the fast-path threshold for `()`. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 34 + i.val) :
    sysD.tr thD (st n) (.note_fast i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 37–39: validator `i` finalizes `X` on the fast path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 37 + i.val) :
    sysD.tr thD (st n) (.fast_finalize i X) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 40–51: validator `i` receives the `Finalized` message of `s`;
validator 3 too, having declined. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (hs : s.val < 3)
    (h : n = 40 + 3 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_finalized i s X) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 52–54: validator `i` halts and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 52 + i.val) :
    sysD.tr thD (st n) (.halt i X) (st (n + 1)) := by
  obtain ⟨iv, hi⟩ := i
  simp only at h3
  subst h
  rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
    (wexpose; and_intros <;> first | wclose1 | (wcoda; wclose))

/-- Index 55: validator 3, which has only declined, finalizes `X`, sends its
`Finalized` message, halts and stops Coda (the halting gadget, Algorithm 1,
line 76 (`ln:qv:halt`)). -/
theorem step_halt3 (n : Nat) (h : n = 55) :
    sysD.tr thD (st n) (.halt 3 X) (st (n + 1)) := by
  subst h; wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- From index 56 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : 56 ≤ n) :
    sysD.tr thD (st n) (.tick (n - 55)) (st (n + 1)) := by
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : Witness.L :=
  if n < 1 then .propose 0 () (some ())
  else if h : n < 3 then .participate ⟨n, by omega⟩
  else if n < 4 then .decline 3 E0
  else if h : n < 7 then .recv_chunk ⟨n - 4, by omega⟩ () (some ())
  else if h : n < 10 then .vote ⟨n - 7, by omega⟩ E
  else if h : n < 19 then .recv_vote ⟨(n - 10) / 3, by omega⟩ ⟨(n - 10) % 3, by omega⟩ E
  else if h : n < 22 then .entry_fast ⟨n - 19, by omega⟩ () (some ())
  else if h : n < 25 then .pathvote ⟨n - 22, by omega⟩ F
  else if h : n < 34 then .recv_pathvote ⟨(n - 25) / 3, by omega⟩ ⟨(n - 25) % 3, by omega⟩ F
  else if h : n < 37 then .note_fast ⟨n - 34, by omega⟩ () (some ())
  else if h : n < 40 then .fast_finalize ⟨n - 37, by omega⟩ X
  else if h : n < 52 then .recv_finalized ⟨(n - 40) / 3, by omega⟩ ⟨(n - 40) % 3, by omega⟩ X
  else if h : n < 56 then .halt ⟨n - 52, by omega⟩ X
  else .tick (n - 55)

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sysD.tr thD (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 3) ∨ n = 3 ∨ (4 ≤ n ∧ n < 7) ∨ (7 ≤ n ∧ n < 10) ∨
      (10 ≤ n ∧ n < 19) ∨ (19 ≤ n ∧ n < 22) ∨ (22 ≤ n ∧ n < 25) ∨ (25 ≤ n ∧ n < 34) ∨
      (34 ≤ n ∧ n < 37) ∨ (37 ≤ n ∧ n < 40) ∨ (40 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 55) ∨ n = 55 ∨
      56 ≤ n by omega)
    with h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · rw [show lblAt n = .propose 0 () (some ()) by
      rw [lblAt, if_pos (show n < 1 by omega)]]; exact step_propose n (by omega)
  · rw [show lblAt n = .participate ⟨n, by omega⟩ by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_pos (show n < 3 by omega)]]
    exact step_participate n _ (by dsimp only; omega) (by dsimp only; omega) rfl
  · rw [show lblAt n = .decline 3 E0 by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_pos (show n < 4 by omega)]]
    exact step_decline n h
  · rw [show lblAt n = .recv_chunk ⟨n - 4, by omega⟩ () (some ()) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_pos (show n < 7 by omega)]]
    exact step_recv_chunk n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .vote ⟨n - 7, by omega⟩ E by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_pos (show n < 10 by omega)]]
    exact step_vote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_vote ⟨(n - 10) / 3, by omega⟩ ⟨(n - 10) % 3, by omega⟩ E by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_pos (show n < 19 by omega)]]
    exact step_recv_vote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .entry_fast ⟨n - 19, by omega⟩ () (some ()) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_pos (show n < 22 by omega)]]
    exact step_entry_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .pathvote ⟨n - 22, by omega⟩ F by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_neg (show ¬ n < 22 by omega), dif_pos (show n < 25 by omega)]]
    exact step_pathvote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_pathvote ⟨(n - 25) / 3, by omega⟩ ⟨(n - 25) % 3, by omega⟩ F by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_neg (show ¬ n < 22 by omega), dif_neg (show ¬ n < 25 by omega),
        dif_pos (show n < 34 by omega)]]
    exact step_recv_pathvote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblAt n = .note_fast ⟨n - 34, by omega⟩ () (some ()) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_neg (show ¬ n < 22 by omega), dif_neg (show ¬ n < 25 by omega),
        dif_neg (show ¬ n < 34 by omega), dif_pos (show n < 37 by omega)]]
    exact step_note_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .fast_finalize ⟨n - 37, by omega⟩ X by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_neg (show ¬ n < 22 by omega), dif_neg (show ¬ n < 25 by omega),
        dif_neg (show ¬ n < 34 by omega), dif_neg (show ¬ n < 37 by omega),
        dif_pos (show n < 40 by omega)]]
    exact step_fast_finalize n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_finalized ⟨(n - 40) / 3, by omega⟩ ⟨(n - 40) % 3, by omega⟩ X by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_neg (show ¬ n < 22 by omega), dif_neg (show ¬ n < 25 by omega),
        dif_neg (show ¬ n < 34 by omega), dif_neg (show ¬ n < 37 by omega),
        dif_neg (show ¬ n < 40 by omega), dif_pos (show n < 52 by omega)]]
    exact step_recv_finalized n _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .halt ⟨n - 52, by omega⟩ X by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_neg (show ¬ n < 22 by omega), dif_neg (show ¬ n < 25 by omega),
        dif_neg (show ¬ n < 34 by omega), dif_neg (show ¬ n < 37 by omega),
        dif_neg (show ¬ n < 40 by omega), dif_neg (show ¬ n < 52 by omega),
        dif_pos (show n < 56 by omega)]]
    exact step_halt n _ (by dsimp only; omega) (by dsimp only; omega)
  · subst h; exact step_halt3 55 rfl
  · rw [show lblAt n = .tick (n - 55) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), dif_neg (show ¬ n < 7 by omega),
        dif_neg (show ¬ n < 10 by omega), dif_neg (show ¬ n < 19 by omega),
        dif_neg (show ¬ n < 22 by omega), dif_neg (show ¬ n < 25 by omega),
        dif_neg (show ¬ n < 34 by omega), dif_neg (show ¬ n < 37 by omega),
        dif_neg (show ¬ n < 40 by omega), dif_neg (show ¬ n < 52 by omega),
        dif_neg (show ¬ n < 56 by omega)]]
    exact step_tick n h

/-- Index 0 is an initial state. -/
theorem starts : sysD.init thD (st 0) := by
  simp only [sysD, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thD, System.qtheory, cfgD, Witness.cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbD

/-- **The run**: the slot at clock 0 (indices 0–55), then `tick` from index
56 on, the clock reading `n - 56` at index `n`; GST 0. -/
noncomputable def run : QRun thD where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfgD).mpr cfgD_valid
  starts := starts
  steps := steps
  clk n := n - 56
  clk_mono n := by omega
  clk_unbounded t := ⟨t + 56, by omega⟩
  gst := 0

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = n - 56 := rfl

/-- The reference time `max(clk N, GST)` of index `N`. -/
theorem ref_run (N : Nat) : run.ref N = N - 56 := by
  simp only [TLRun.ref, clk_run]; show max (N - 56) 0 = N - 56; omega

/-- From index 56 on, every validator has halted. -/
theorem halted_tail {n : Nat} (hn : 56 ≤ n) (i : Fin 4) : Halted (st n) i := by
  have := i.isLt
  simp only [Halted, st, decide_eq_true_eq]; omega

open Liveness in
/-- From index 56 on, no rule of any validator is enabled: each needs its
actor not to have halted. -/
theorem rule_disabled {n : Nat} (hn : 56 ≤ n) {l : Witness.L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sysD thD (st n) l := by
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

/-- A message whose receipt is disabled from index 56 on has a delivery
step at `max N 56`. -/
theorem deliver_early (N : Nat) (held : Witness.S → Prop) (recv : Witness.L)
    (hoff : ∀ n, 56 ≤ n → ¬ Enabled sysD thD (st n) recv) :
    ∃ n, DeliveryStep 1 run N held recv n :=
  ⟨max N 56, ⟨le_max_left _ _, by rw [ref_run, clk_run]; omega, by rw [ref_run, clk_run]; omega,
    Or.inr (hoff _ (le_max_right _ _))⟩⟩

/-- **(N-delivery)** at `Δ = 1`: every message is delivered at index
`max N 56`, where its receipt is disabled because its recipient has
halted. -/
theorem run_delivery : NDelivery 1 run where
  chunk _ _ i _ _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (halted_tail hn i)
  vote _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (halted_tail hn i)
  pathvote _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (halted_tail hn i)
  finalized _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (halted_tail hn i)

/-- **(L-eager)**: the clock advances only from index 56 on, where no rule
is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  have hn : 56 ≤ n := by rw [clk_run, clk_run] at hclk; omega
  exact absurd he (rule_disabled hn hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock passes no deadline
without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by rw [clk_run] at h ⊢; omega

/-- **No start before `D − Δ`**: `D = 0`, so every participation is at or
after it. -/
theorem run_noEarlyStart : NoEarlyStart 1 run := fun _ _ _ _ => Nat.zero_le _

/-- Every validator is active by clock 0: validators 0–2 participate,
validator 3 has declined. -/
theorem active_by (i : Fin 4) : ActiveBy run i 0 := ⟨56, by rw [clk_run], by
  have := i.isLt
  simp only [Active, Participating, Declined, run, st, decide_eq_true_eq]; omega⟩

/-- **Punctual activity**: every validator is active by `max(GST, D) = 0`. -/
theorem run_punctual : PunctualActivity run := fun i _ => active_by i

/-- Every validator has halted by clock 0. -/
theorem halted_by (i : Fin 4) : HaltedBy run i 0 := ⟨56, by rw [clk_run], halted_tail le_rfl i⟩

/-- **The premises of `QChorus.halting_totality` and `QChorus.slot_totality`
are jointly satisfiable**, with a validator that has only declined. At
`cfgD` and `run`, with the quorum system `Witness.nsetW` passed explicitly:
the model's `assumption`s, `0 < Δ`, finitely many validators, a correct
supermajority, the fallback accepting inputs and stops; (N-delivery),
(L-eager), (S-clock); the caller conditions `NoEarlyStart` and
`PunctualActivity`; every validator active by clock 0. -/
theorem premises_satisfiable :
    cfgD.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) Witness.nsetW ∧
    QChorus.FbAcceptsInputs (nset := Witness.nsetW) (fb := fbD) ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧ NoEarlyStart 1 run ∧ PunctualActivity run ∧
    ∀ i, Correct i → ActiveBy run i 0 :=
  ⟨cfgD_valid, one_pos, inferInstance, Witness.cqe, System.fbAcceptsInputs cfgD, run_delivery,
    run_eager, run_clock, run_noEarlyStart, run_punctual, fun i _ => active_by i⟩

/-- **What the run does**: validator 3 never participates, has declined, and
by index 56 (clock 0) has finalized `X`, which is not the empty meta-block,
and halted. -/
theorem run_declined_halts :
    (∀ n, ¬ Participating (run.at' n) 3) ∧ Declined (run.at' 56) 3 ∧
      FinalizedAs (run.at' 56) 3 X ∧ X () ≠ none ∧ Halted (run.at' 56) 3 := by
  refine ⟨fun n h => ?_, ?_, ?_, by simp [X], halted_tail le_rfl 3⟩
  · simp only [Participating, run, st, decide_eq_true_eq] at h; omega
  · simp only [Declined, run, st, decide_eq_true_eq]; decide
  · simp only [FinalizedAs, run, st, decide_eq_true_eq, true_and]; decide

/-- **Claim 2 (`clm:qv:halting`) with "active", applied to the validator
that has only declined**: validator 0 has halted by clock 0 and validator 3
is active by 0 without participating, so validator 3 has finalized by
`max(0, 0, GST) + Δ = 1`. -/
theorem run_finalize_after_halt : FinalizedBy run 3 1 :=
  QChorus.finalize_after_halt thD 1 one_pos inferInstance run run_delivery run_eager 0 0 (correct 0)
    (halted_by 0) 3 0 (correct 3) (active_by 3)

/-- **Halting totality, applied**: validator 0 has halted by clock 0 and
every validator is active by 0, so every validator has halted by
`max(0, 0, GST) + 2Δ = 2`. -/
theorem run_halting_totality (i : Fin 4) : HaltedBy run i 2 :=
  QChorus.halting_totality thD 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfgD) run
    run_delivery run_eager 0 0 (correct 0) (halted_by 0) 0 (fun j _ => active_by j) i (correct i)

/-- **Slot totality, applied**: validator 0 has halted by clock 0, so every
validator has halted by `max(0, GST) + 3Δ = 3`. -/
theorem run_slot_totality (i : Fin 4) : HaltedBy run i 3 :=
  QChorus.slot_totality thD 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfgD) run
    run_delivery run_eager run_clock run_noEarlyStart run_punctual 0 0 (correct 0) (halted_by 0) i
    (correct i)

end DeclinedHalt

end QChorus.WitnessDecline

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessDecline.Empty.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.premises_satisfiable

/--
info: 'QChorus.WitnessDecline.Empty.run_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.run_empty_termination

/--
info: 'QChorus.WitnessDecline.Empty.run_ends_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.run_ends_empty

/--
info: 'QChorus.WitnessDecline.Empty.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.run_slot_totality

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.premises_satisfiable

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_declined_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_declined_halts

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_finalize_after_halt

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_halting_totality

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_slot_totality
