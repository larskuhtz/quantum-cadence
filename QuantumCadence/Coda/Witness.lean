import QuantumCadence.Coda.UnanimousFast
import QuantumCadence.ViewOrder
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! # Coda.Witness — the premises of the two-delay decision are jointly satisfiable

A conditional theorem whose premises can never hold together proves nothing.
`Coda.unanimous_fast` ([UnanimousFast.lean](UnanimousFast.lean)) is
conditional: it holds in every run that meets `Admissible`
([Schedule.lean](Schedule.lean)) and the three antecedents of
`UnanimousFastClaim`, at a configuration with finitely many validators, a
supermajority of correct validators and `0 < Δ`. This file exhibits **one
configuration and one labelled timed run of the Coda model**
([Coda.lean](../Coda.lean)) that meet all of them at once:

* `Coda.Witness.unanimous_fast_premises_satisfiable`: every hypothesis of
  `Coda.unanimous_fast` and every antecedent of the claim, together;
* `Coda.Witness.run_unanimous_fast`: the claim's conclusion for this run,
  obtained by applying `Coda.unanimous_fast` to them;
* `Coda.Witness.run_decides`: stated directly, every correct validator decides
  the common input at clock 0, so the run is the one the claim is about.

[Premises.md](../../docs/Premises.md) lists the premises one by one; this
header describes the model.

## The instance

* Four validators, `Fin 4`, under the concrete quorum family
  `byzNodeSetFinGen 4 1` ([ByzQuorum.lean](../ByzQuorum.lean)): `f = 1`,
  validator 3 Byzantine, a supermajority is a sorted list of at least three
  validators and `f+1` is two. Validator 3 never acts and nothing it would
  send is ever received: the adversary is under no obligation.
* One proposer (`Unit`); entries are `Bool` with `ALLSAFE` the entry `false`;
  meta-blocks are `Unit`, and the one meta-block has the entry `true`, a
  value, so the decision below is not `ALLSAFE`. A meta-block is determined
  by its entries because there is only one.
* Views are `ℕ` with view 1 the number `0` (`natViewOrder`); view `0` has no
  leader and validator 0 leads every later view, so the model's leader
  assumptions hold and (L-rotation) holds with `k = 2`.
* Time is `ℕ`, `Δ = 1`, `GST = 0`.

## The run

At clock 0 the three correct validators `start` with the meta-block `()`,
each broadcasting `VOTE1(1, ())` (Algorithm 2, line 26
(`ln:core:init_header`)). Every `VOTE1` is received by every correct
validator; each locks and broadcasts `VOTE2(1, (), ())`; every `VOTE2` is
received and accepted (the acceptance rule is enabled once `f+1` `VOTE1`s are
held, and (L-eager) does not let the clock move while it is); each validator
decides. Then the clock moves to 2, past `t + Δ = 1`, and the three correct
validators `stop`. At clock 5 their view-1 timers expire, exactly `5Δ` after
the entry (T-punctual; Algorithm 2, line 43 (`ln:core:on_timer_header`)).
From then on the run repeats validator 0's view-1 timer expiry, one clock
unit per step; that step changes nothing.

The stops are what make finite activity possible. Without them the expired
timers enable the view change (`vc_lock` over the accepted locks), and a
decided validator goes on to change views every `5Δ` for ever. A stopped
validator fires no rule, so after the stops nothing is enabled but receptions,
the environment's steps and inputs, none of which (L-eager) forces.

## How the proofs are arranged

Every state is a **closed formula in its index** (`st`): a row is set at
index `n` exactly when the step that sets it comes before `n`, and that step
is a constant per row plus a linear function of the validators involved
(`3 + 3 i + s` for `i`'s receipt of `s`'s `VOTE1`, for instance). So a
transition is linear arithmetic over the index, and `omega` closes it after
the transition is unfolded (`wstep`). From index 42 on the state no longer
changes (`st_stable`).

The clock advances only out of index 36 (everyone decided, nobody stopped,
no timer expired), index 39 (everyone stopped) and the idle tail (everyone
stopped); at those states no rule action of a correct validator is enabled
(`quiet`), which is (L-eager). (N-delivery) needs every message of a correct
sender to be held by every correct recipient within `Δ`, at every index, the
stopped validators included (a stopped validator's receive actions stay
enabled): every `VOTE1` and `VOTE2` that is ever sent is held by every
correct validator from index 24 on, still at clock 0, and no other message
of a correct validator is ever sent. -/

namespace Coda.Witness

open QuantumCadence
open scoped QuantumCadence.Timed

/-! ## The instance -/

/-- Four validators, one Byzantine (validator 3): the concrete family at
`n = 4`, `f = 1`. -/
@[implicit_reducible]
def nsetW : ByzNodeSet (Fin 4) (ByzNSet 4) :=
  byzNodeSetFinGen 4 1 (by decide) (fun i => i.val = 3) (by decide)

/-- The three counting facts at this quorum system. -/
theorem cntW : ByzNodeSetCounting (Fin 4) (ByzNSet 4) nsetW :=
  byzNodeSetFinGen_counting 4 1 (by decide) (fun i => i.val = 3) (by decide)

/-- `ByzNodeSetHonestQuorum` at this quorum system: the three correct
validators. -/
@[implicit_reducible]
def hqeW : ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) nsetW :=
  byzNodeSetFinGen_honest 4 1 (by decide) (fun i => i.val = 3) (by decide)

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder

-- Veil declares a global quorum system at `Fin (3 * f + 1)`; instance search
-- at this type must find `nsetW` instead, and does.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetW := rfl

-- One simp-lemma list serves every step of the run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

/-- The correct validators, a supermajority: the witness set behind every
lock, acceptance and decision of the run. -/
def Q : ByzNSet 4 := ⟨[0, 1, 2], by decide⟩

/-- **The configuration**: `ALLSAFE` is `false`, the one meta-block has the
entry `true`, view `0` (the paper's view 1) has no leader and validator 0
leads every later view. -/
def theory : Coda.Theory (Fin 4) (ByzNSet 4) Unit Bool Unit ℕ :=
  ⟨false, fun _ _ => true, fun V l => Decidable.decide (V ≠ 0 ∧ l = 0)⟩

/-- A state of the model at this instance. -/
abbrev S := ModelState (Fin 4) (ByzNSet 4) Unit Bool Unit ℕ
/-- The Coda transition system at this instance. -/
noncomputable abbrev sys := Coda.relationalTransitionSystem (Fin 4) (ByzNSet 4) Unit Bool Unit ℕ
/-- A label of the model at this instance. -/
abbrev L := Coda.Label (Fin 4) (ByzNSet 4) Unit Bool Unit ℕ

/-! ## The states

`st n` is the state at index `n`. With `i`, `s` correct validators
(`i, s < 3`), everything happens in view `0`, and the step that sets each row
is:

* `start i`: `i` — the input records, the entry into view `0` with guard
  `()`, `i`'s `VOTE1`, and the auxiliary records of a guard and a `VOTE1`;
* `i` receives `s`'s `VOTE1`: `3 + 3i + s`;
* `lock i`, `i`'s `VOTE2` with lock `()` and its auxiliary records:
  `12 + i`;
* `i` receives `s`'s `VOTE2`: `15 + 3i + s`; `i` accepts it: `24 + 3i + s`;
* `decide i` and the auxiliary decision records: `33 + i`;
* `stop i`: `36 + i`; `expire_timer i 0`: `39 + i`.

Nothing else is ever set: no `PREPARE`, no `VOTE2` without a lock, no echo,
no later view, and validator 3 sends and receives nothing. -/

/-- **The state at index `n`.** -/
def st (n : Nat) : S where
  msg_prepare _ _ _ := false
  msg_vote1 s V _ := Decidable.decide (V = 0 ∧ s.val < 3 ∧ s.val < n)
  msg_vote2_lock s V _ _ := Decidable.decide (V = 0 ∧ s.val < 3 ∧ 12 + s.val < n)
  msg_vote2_none _ _ _ := false
  msg_echo _ _ _ _ := false
  local_entered i V := Decidable.decide (V = 0 ∧ i.val < 3 ∧ i.val < n)
  local_guard i V _ := Decidable.decide (V = 0 ∧ i.val < 3 ∧ i.val < n)
  local_decided i _ := Decidable.decide (i.val < 3 ∧ 33 + i.val < n)
  local_stopped i := Decidable.decide (i.val < 3 ∧ 36 + i.val < n)
  rcv_prepare _ _ _ _ := false
  rcv_vote1 i s V _ := Decidable.decide (V = 0 ∧ i.val < 3 ∧ s.val < 3 ∧ 3 + 3 * i.val + s.val < n)
  rcv_vote2_lock i s V _ _ :=
    Decidable.decide (V = 0 ∧ i.val < 3 ∧ s.val < 3 ∧ 15 + 3 * i.val + s.val < n)
  rcv_vote2_none _ _ _ _ := false
  rcv_echo _ _ _ _ _ := false
  rcv_acc_lock i s V _ _ :=
    Decidable.decide (V = 0 ∧ i.val < 3 ∧ s.val < 3 ∧ 24 + 3 * i.val + s.val < n)
  rcv_acc_none _ _ _ _ := false
  env_timer i V := Decidable.decide (V = 0 ∧ i.val < 3 ∧ 39 + i.val < n)
  aux_input i _ := Decidable.decide (i.val < 3 ∧ i.val < n)
  aux_inp i _ E := Decidable.decide (E = true ∧ i.val < 3 ∧ i.val < n)
  aux_echoed _ _ _ := false
  aux_vote1ed V _ := Decidable.decide (V = 0 ∧ 0 < n)
  aux_guarded V _ := Decidable.decide (V = 0 ∧ 0 < n)
  aux_v2 s V := Decidable.decide (V = 0 ∧ s.val < 3 ∧ 12 + s.val < n)
  aux_v2lock s V _ := Decidable.decide (V = 0 ∧ s.val < 3 ∧ 12 + s.val < n)
  aux_decided V _ := Decidable.decide (V = 0 ∧ 33 < n)
  aux_anydecided _ := Decidable.decide (33 < n)

/-! ## The labels and the clock

The 42 steps of the active prefix, then the idle tail. The clock moves at
step 36 (from 0 to 2: the first `stop`), at step 39 (from 2 to 5: the first
timer expiry) and at every step of the tail. -/

/-- The label of the idle tail: validator 0's view-1 timer expires again,
which changes nothing once it has expired. -/
def idle : L := .expire_timer 0 0

/-- The label of each step of the active prefix. -/
def prefixLabel : Nat → L
  | 0 => .start 0 ()
  | 1 => .start 1 ()
  | 2 => .start 2 ()
  | 3 => .recv_vote1 0 0 0 ()
  | 4 => .recv_vote1 0 1 0 ()
  | 5 => .recv_vote1 0 2 0 ()
  | 6 => .recv_vote1 1 0 0 ()
  | 7 => .recv_vote1 1 1 0 ()
  | 8 => .recv_vote1 1 2 0 ()
  | 9 => .recv_vote1 2 0 0 ()
  | 10 => .recv_vote1 2 1 0 ()
  | 11 => .recv_vote1 2 2 0 ()
  | 12 => .lock 0 0 () ()
  | 13 => .lock 1 0 () ()
  | 14 => .lock 2 0 () ()
  | 15 => .recv_vote2_lock 0 0 0 () ()
  | 16 => .recv_vote2_lock 0 1 0 () ()
  | 17 => .recv_vote2_lock 0 2 0 () ()
  | 18 => .recv_vote2_lock 1 0 0 () ()
  | 19 => .recv_vote2_lock 1 1 0 () ()
  | 20 => .recv_vote2_lock 1 2 0 () ()
  | 21 => .recv_vote2_lock 2 0 0 () ()
  | 22 => .recv_vote2_lock 2 1 0 () ()
  | 23 => .recv_vote2_lock 2 2 0 () ()
  | 24 => .accept_lock 0 0 0 () ()
  | 25 => .accept_lock 0 1 0 () ()
  | 26 => .accept_lock 0 2 0 () ()
  | 27 => .accept_lock 1 0 0 () ()
  | 28 => .accept_lock 1 1 0 () ()
  | 29 => .accept_lock 1 2 0 () ()
  | 30 => .accept_lock 2 0 0 () ()
  | 31 => .accept_lock 2 1 0 () ()
  | 32 => .accept_lock 2 2 0 () ()
  | 33 => .decide 0 0 ()
  | 34 => .decide 1 0 ()
  | 35 => .decide 2 0 ()
  | 36 => .stop 0
  | 37 => .stop 1
  | 38 => .stop 2
  | 39 => .expire_timer 0 0
  | 40 => .expire_timer 1 0
  | _ => .expire_timer 2 0

/-- The label of the step out of index `n`: the active prefix, then the idle
step for ever. -/
def lbl (n : Nat) : L := if n < 42 then prefixLabel n else idle

/-- The clock: 0 through the decisions, 2 for the stops, 5 for the timer
expiries, then one unit per step. -/
def clk (n : Nat) : ℕ := if n ≤ 36 then 0 else if n ≤ 39 then 2 else if n ≤ 42 then 5 else n - 37

/-! ## Proof tactics

A transition of `sys` unfolds to its guards and an equation between the
updated state and the post-state. At `st` both sides are structure literals
of `decide`d linear facts, so the equation splits field by field and every
remaining goal is linear arithmetic over the index, or the existence of the
supermajority `Q` behind a guard. -/

/-- Normalise `decide`d facts over this instance to linear arithmetic. -/
local macro "wnorm" : tactic =>
  `(tactic| (
    try dsimp +instances only [nsetW, byzNodeSetFinGen, QuantumCadence.natViewOrder]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq,
      Bool.not_eq_true, decide_eq_false_iff_not, Fin.ext_iff, List.mem_cons, List.mem_nil_iff,
      List.length_cons, List.length_nil, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Fin.val_zero,
      exists_eq_left, exists_const, and_true, true_and, or_false]))

/-- The same, in a hypothesis. -/
local macro "wnorm_at" h:ident : tactic =>
  `(tactic| (
    try dsimp +instances only [nsetW, byzNodeSetFinGen, QuantumCadence.natViewOrder] at $h:ident
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq,
      Bool.not_eq_true, decide_eq_false_iff_not, Fin.ext_iff, List.mem_cons, List.mem_nil_iff,
      List.length_cons, List.length_nil, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Fin.val_zero,
      forall_eq] at $h:ident))

/-- Split a goal into its conjuncts and close each by arithmetic, or by the
supermajority `Q` of the correct validators. -/
local macro "wclose" : tactic =>
  `(tactic| (and_intros <;> intros <;>
    first | trivial | omega | exact ⟨[0, 1, 2], by decide, by decide, by decide⟩))

/-- Expose a transition's guards and update, evaluated at `st`. -/
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp]
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.sent_vote2,
      Veil.FieldRepresentation.get, st, theory, Q, Coda.State.mk.injEq, funext_iff]))

/-- One step of the run: the guards hold at `st n` and the update is `st m`. -/
local macro "wstep" : tactic => `(tactic| (wexpose <;> wnorm <;> wclose))

/-- The same unfolding as `wexpose`, in a hypothesis, with the view-change
sets of the model unfolded too. -/
local macro "wunfold" h:ident : tactic =>
  `(tactic| (
    simp only [sys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp] at $h:ident
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.justified, Coda.sent_vote2,
      Coda.lock_set, Coda.none_set, Coda.guards_share,
      Veil.FieldRepresentation.get, st, theory, Q] at $h:ident
    try wnorm_at $h:ident))

/-- Evaluate `lbl` at a literal index to the label it names. -/
local macro "wlabel" : tactic =>
  `(tactic| simp only [lbl, prefixLabel, idle, Nat.reduceLT, Nat.reduceSub,
    Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff,
    OfNat.ofNat_ne_zero, one_ne_zero, reduceCtorEq])

/-! ## The run is a run of the model

The configuration meets the model's four assumptions, index 0 is initial,
and every step is a transition: the 42 steps of the active prefix, then the
idle tail, whose state no longer changes. -/

/-- The configuration meets the model's assumptions: meta-blocks are
determined by their entries, and the leader schedule has at most one leader
per view, one in every view but view 1, and none in view 1. -/
theorem holds : sys.assumptions theory := by
  simp only [sys, Coda.relationalTransitionSystem, Coda.Assumptions, Coda.ent_ext,
    Coda.leader_functional, Coda.leader_exists, Coda.no_leader_view1, theory,
    instIsSubReaderOfRefl.readFrom_id]
  dsimp +instances only [QuantumCadence.natViewOrder]
  refine ⟨fun _ _ _ => trivial, fun V L L' h h' => ?_, fun V hV => ⟨0, ?_⟩, fun L => ?_⟩
  · simp only [decide_eq_true_eq] at h h'
    rw [h.2, h'.2]
  · simp only [decide_eq_true_eq]
    exact ⟨hV, trivial⟩
  · simp

/-- Index 0 is the model's initial state: every row is empty. -/
theorem starts : sys.init theory (st 0) := by
  simp only [sys, Coda.relationalTransitionSystem, Coda.Init, trSimp]
  simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      Veil.FieldRepresentation.get, st, Coda.State.mk.injEq, funext_iff]

/-- Steps 0–14: the starts, the `VOTE1` receipts and the locks. -/
theorem steps_0 (n : Nat) (h₂ : n < 15) : sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wstep

/-- Steps 15–23: the `VOTE2` receipts. -/
theorem steps_1 (n : Nat) (h₁ : 15 ≤ n) (h₂ : n < 24) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wstep

/-- Steps 24–32: the acceptances. -/
theorem steps_2 (n : Nat) (h₁ : 24 ≤ n) (h₂ : n < 33) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wstep

/-- Steps 33–41: the decisions, the stops and the timer expiries. -/
theorem steps_3 (n : Nat) (h₁ : 33 ≤ n) (h₂ : n < 42) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wstep

/-- From index 42 on the state no longer changes. -/
theorem st_stable {n : Nat} (h : 42 ≤ n) : st n = st 42 := by
  simp only [st, Coda.State.mk.injEq, funext_iff]
  wnorm
  simp only [and_congr_right_iff]
  wclose

/-- The idle step is a transition from the idle state to itself. -/
theorem tail_step : sys.tr theory (st 42) idle (st 42) := by
  wlabel; wstep

/-- Every step of the run is a transition of the model. -/
theorem steps (n : Nat) : sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  by_cases h1 : n < 15
  · exact steps_0 n h1
  by_cases h2 : n < 24
  · exact steps_1 n (by omega) h2
  by_cases h3 : n < 33
  · exact steps_2 n (by omega) h3
  by_cases h4 : n < 42
  · exact steps_3 n (by omega) h4
  rw [st_stable (by omega), st_stable (n := n + 1) (by omega)]
  have : lbl n = idle := by simp only [lbl, if_neg h4]
  rw [this]
  exact tail_step

/-- **The labelled timed run.** GST is 0. -/
noncomputable def run : TCodaRun theory ℕ where
  at' := st
  lbl := lbl
  holds := holds
  starts := starts
  steps := steps
  clk := clk
  clk_mono n := by simp only [clk]; split_ifs <;> omega
  clk_unbounded t := ⟨t + 42, by simp only [clk]; split_ifs <;> omega⟩
  gst := 0

/-- Evaluate the observables of [Schedule.lean](Schedule.lean) at `st`. -/
local macro "wobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Sent, Holds, Entered, StartedWith, HasStopped, HasDecided,
      TimerExpired, Veil.FieldRepresentation.get, st, run])

/-- The same, in a hypothesis. -/
local macro "wobs_at" h:ident : tactic =>
  `(tactic| simp +unfoldPartialApp [Sent, Holds, Entered, StartedWith, HasStopped, HasDecided,
      TimerExpired, Veil.FieldRepresentation.get, st, run] at $h:ident)

/-! ## No rule is enabled where the clock moves

The clock advances only out of index 36, index 39 and the idle tail. At
index 36 every correct validator has locked, accepted every `VOTE2` it holds
and decided, holds no `PREPARE`, no unlocked `VOTE2` and no echo, and has no
expired timer; at index 39 and in the tail every correct validator has
stopped. -/

/-- At index 36, 39 and 42 no rule action of a correct validator is
enabled. -/
theorem quiet {n : Nat} (hn : n = 36 ∨ n = 39 ∨ n = 42) {l : L} (hl : l.IsRule)
    (ha : ¬ nsetW.is_byz l.actor = true) : ¬ Enabled sys theory (st n) l := by
  rintro ⟨s', htr⟩
  cases l
  all_goals first | (simp [Label.IsRule] at hl; done) | skip
  all_goals simp only [Label.actor] at ha
  all_goals wnorm_at ha
  all_goals wunfold htr
  all_goals (repeat (obtain ⟨_, htr⟩ := htr))
  all_goals (rcases hn with rfl | rfl | rfl)
  all_goals first | omega | skip
  -- What is left are the echo quorums of `amplify`, `enter_next` and
  -- `catch_up`: a set of at least two members, none of which has echoed.
  all_goals (obtain ⟨a, -, hlen, hnot⟩ := ‹∃ a : List (Fin 4), _›)
  all_goals (rcases a with _ | ⟨x, _⟩)
  all_goals first | (simp at hlen; done) | exact absurd List.mem_cons_self (hnot x)

/-! ## Reading the run -/

/-- A correct validator is one of the first three. -/
theorem correct_lt {p : Fin 4} (h : ¬ nsetW.is_byz p = true) : p.val < 3 := by
  dsimp +instances only [nsetW, byzNodeSetFinGen] at h
  simp only [decide_eq_true_eq] at h
  omega

/-- GST is 0, so `max(τ, GST)` is the clock reading itself. -/
theorem ref_eq (m : Nat) : run.ref m = clk m := by
  simp [TLRun.ref, run]

/-- Only the scheduled steps expire a timer: view `0`'s, of a correct
validator `i`, at index `39 + i`, and validator 0's again in the idle
tail. -/
theorem lbl_expire {n : Nat} {i : Fin 4} {V : ℕ} (h : lbl n = .expire_timer i V) :
    V = 0 ∧ i.val < 3 ∧ 39 ≤ n ∧ (n < 42 → n = 39 + i.val) := by
  by_cases hn : n < 42
  · revert h
    interval_cases n <;> wlabel <;>
      simp only [Label.expire_timer.injEq, reduceCtorEq, false_implies, and_imp] <;>
      (rintro rfl rfl; decide)
  · simp only [lbl, if_neg hn, idle, Label.expire_timer.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by decide, by omega, fun h => absurd h hn⟩

/-- Nobody crashes. -/
theorem lbl_ne_crash (n : Nat) (i : Fin 4) : lbl n ≠ .crash i := by
  by_cases hn : n < 42
  · interval_cases n <;> wlabel <;> simp
  · simp [lbl, if_neg hn, idle]

/-- The only entry of the run: a correct validator `i` enters view `0` at
index `i + 1`, at clock 0. -/
theorem entersAt_bound {i : Fin 4} {V : ℕ} {m : Nat} (h : EntersAt run i V m) :
    V = 0 ∧ i.val < 3 ∧ m = i.val + 1 := by
  obtain ⟨he, hbef⟩ := h
  wobs_at he
  refine ⟨he.1, he.2.1, ?_⟩
  by_contra hne
  apply hbef (i.val + 1) (by omega)
  wobs
  omega

/-! ## The run is admissible -/

/-- **(N-delivery)**: a message of a correct sender that is alive at index
`m` has been sent, so it is a `VOTE1` or a `VOTE2` of view `0`; every
correct validator holds it from index 24 on, which is at clock 0, so at
`max m 24` it is held, within `[max(τ, GST), max(τ, GST) + Δ]`. -/
theorem delivery : Delivery 1 run := by
  intro s i msg m hs hi halive
  have hsent := (halive m le_rfl (by rw [ref_eq]; exact Nat.le_succ _)).1
  have hs3 := correct_lt hs
  have hi3 := correct_lt hi
  refine ⟨max m 24, le_max_left _ _, ?_, ?_, Or.inl ?_⟩
  · rw [ref_eq]
    show clk m ≤ clk (max m 24)
    simp only [clk]; split_ifs <;> omega
  · rw [ref_eq]
    show clk (max m 24) ≤ clk m + 1
    simp only [clk]; split_ifs <;> omega
  · cases msg <;> wobs_at hsent <;> wobs <;> omega

/-- **(L-eager)**: the clock moves only out of index 36, index 39 and the
idle tail, where no rule action of a correct validator is enabled
(`quiet`). -/
theorem eager : Eager run := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [ref_eq]
  show clk (n + 1) ≤ clk n
  have hen' : Enabled sys theory (st n) l := hen
  by_cases hq : n = 36 ∨ n = 39 ∨ 42 ≤ n
  · exfalso
    rcases hq with rfl | rfl | hq
    · exact quiet (Or.inl rfl) hl ha hen'
    · exact quiet (Or.inr (Or.inl rfl)) hl ha hen'
    · rw [st_stable hq] at hen'
      exact quiet (Or.inr (Or.inr rfl)) hl ha hen'
  · simp only [clk]; split_ifs <;> omega

/-- **(C-none)**: nobody crashes. -/
theorem noCrash : NoCrashAfterGst run := fun n i _ h => absurd h (lbl_ne_crash n i)

/-- **(T-punctual)**: a correct validator's view-1 timer expires exactly at
clock 5, `5Δ` after its entry at clock 0, and the repetitions in the idle
tail are later still; no other view is entered. -/
theorem punctual : TimerPunctual 1 run where
  notEarly m i V _ hent _ n hl := by
    obtain ⟨-, -, rfl⟩ := entersAt_bound hent
    obtain ⟨-, -, h39, -⟩ := lbl_expire hl
    show clk (i.val + 1) + 5 ≤ clk (n + 1)
    simp only [clk]; split_ifs <;> omega
  onTime m i V _ hent _ := by
    obtain ⟨rfl, hi3, rfl⟩ := entersAt_bound hent
    refine ⟨39 + i.val, ?_, ?_⟩
    · revert hi3
      fin_cases i <;> intro hi3 <;> first | rfl | (simp at hi3)
    · show clk (39 + i.val + 1) = clk (i.val + 1) + 5
      simp only [clk]; split_ifs <;> omega
  beforeGst _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- **(L-rotation)** with `k = 2`: the view after any view is led by
validator 0, which is correct. -/
theorem rotation : LeaderRotation 2 theory := by
  intro V
  refine ⟨1, V + 1, by omega, ⟨V, rfl, rfl⟩, 0, ?_, ?_⟩
  · simp [theory]
  · dsimp +instances only [nsetW, byzNodeSetFinGen]
    decide

/-- **The run is admissible** at `Δ = 1`. -/
theorem run_admissible : Admissible 1 run :=
  ⟨delivery, eager, noCrash, punctual, ⟨2, rotation⟩⟩

/-! ## The claim's antecedents, and what the run does -/

/-- **The three antecedents of `UnanimousFastClaim`** at `x = ()` and
`t = 0`, in the claim's form: every correct validator has started with `()`
by clock 0; none has an input at a state before clock 0; none has stopped by
clock `0 + Δ`. -/
theorem run_antecedents :
    (∀ p, ¬ nsetW.is_byz p = true → ∃ n, run.clk n ≤ 0 ∧ StartedWith (run.at' n) p ()) ∧
    (∀ p, ¬ nsetW.is_byz p = true → ∀ n y, ¬ 0 ≤ run.clk n → ¬ StartedWith (run.at' n) p y) ∧
    (∀ p, ¬ nsetW.is_byz p = true → ∀ n, run.clk n ≤ 0 + 1 → ¬ HasStopped (run.at' n) p) := by
  refine ⟨fun p hp => ⟨3, ?_, ?_⟩, fun _ _ _ _ h => absurd (Nat.zero_le _) h, fun p hp n hn => ?_⟩
  · decide
  · have := correct_lt hp
    wobs
    omega
  · have hn' : n ≤ 36 := by
      change clk n ≤ 1 at hn
      simp only [clk] at hn; split_ifs at hn <;> omega
    wobs
    omega

/-- **The run is the intended one**: every correct validator has decided the
common input `()` at a state with clock 0. -/
theorem run_decides :
    ∀ p, ¬ nsetW.is_byz p = true → ∃ n, run.clk n = 0 ∧ HasDecided (run.at' n) p () := by
  intro p hp
  refine ⟨36, by decide, ?_⟩
  have := correct_lt hp
  wobs
  omega

/-! ## The results -/

/-- **The premises of `Coda.unanimous_fast` are jointly satisfiable.** Some
configuration and timed run meet every one of them at once: the theorem's
hypotheses (finitely many validators, a supermajority of correct validators,
an ordered cancellative time, `0 < Δ`), admissibility (`Admissible`: the
five premises of [Premises.md](../../docs/Premises.md) §1 for Coda), and the
claim's three antecedents — every correct validator starts with the same
meta-block `x` by a time `t ≥ GST`, with no input before `t`, and none has
stopped by `t + Δ`.

It rules out that the two-delay decision holds only because no run can meet
its premises: in the run below the theorem's conclusion is a real
constraint, and `run_decides` shows the run meets it by deciding. -/
theorem unanimous_fast_premises_satisfiable :
    ∃ (node nodeset proposer entry mb view : Type) (_ : Inhabited node) (_ : Inhabited nodeset)
      (_ : Inhabited proposer) (_ : Inhabited entry) (_ : Inhabited mb) (_ : Inhabited view)
      (nset : ByzNodeSet node nodeset) (_ : ByzNodeSetCounting node nodeset nset)
      (_ : TotalOrderWithMinimum view) (_ : Fintype node)
      (_ : ByzNodeSetHonestQuorum node nodeset nset)
      (time : Type) (_ : LinearOrder time) (_ : AddCommMonoid time)
      (_ : IsOrderedCancelAddMonoid time) (Δ : time)
      (th : Coda.Theory node nodeset proposer entry mb view)
      (r : TCodaRun th time) (x : mb) (t : time),
      0 < Δ ∧ Admissible Δ r ∧ r.gst ≤ t ∧
      (∀ p, ¬ nset.is_byz p = true → ∃ n, r.clk n ≤ t ∧ StartedWith (r.at' n) p x) ∧
      (∀ p, ¬ nset.is_byz p = true → ∀ n y, ¬ t ≤ r.clk n → ¬ StartedWith (r.at' n) p y) ∧
      (∀ p, ¬ nset.is_byz p = true → ∀ n, r.clk n ≤ t + Δ → ¬ HasStopped (r.at' n) p) :=
  ⟨Fin 4, ByzNSet 4, Unit, Bool, Unit, ℕ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, nsetW, cntW, QuantumCadence.natViewOrder,
    inferInstance, hqeW, ℕ, inferInstance, inferInstance, inferInstance, 1, theory, run, (), 0,
    Nat.one_pos, run_admissible, le_refl _, run_antecedents⟩

/-- **`Coda.unanimous_fast` applies to the run**: its conclusion for this
run, by applying the theorem to the instance, `0 < 1`, `run_admissible` and
`run_antecedents` — every correct validator has decided or stopped by clock
`0 + Δ + Δ`. Not needed for non-vacuity; it checks that the run is an
instance of what the theorem quantifies over, with nothing re-bundled. -/
theorem run_unanimous_fast :
    ∀ p, ¬ nsetW.is_byz p = true → ∃ n, run.clk n ≤ 0 + 1 + 1 ∧
      ((∃ y, HasDecided (run.at' n) p y) ∨ HasStopped (run.at' n) p) :=
  Coda.unanimous_fast (hhq := hqeW) Nat.one_pos theory run run_admissible () 0 (le_refl _)
    run_antecedents.1 run_antecedents.2.1 run_antecedents.2.2

end Coda.Witness

/-! ## The pinned trust base -/

/--
info: 'Coda.Witness.run_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.Witness.run_admissible

/--
info: 'Coda.Witness.run_antecedents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.Witness.run_antecedents

/--
info: 'Coda.Witness.unanimous_fast_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.Witness.unanimous_fast_premises_satisfiable

/--
info: 'Coda.Witness.run_unanimous_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.Witness.run_unanimous_fast

/--
info: 'Coda.Witness.run_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.Witness.run_decides
