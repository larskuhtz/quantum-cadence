import QuantumCadence.Coda.Temporal
import QuantumCadence.Coda.Termination
import QuantumCadence.ViewOrder
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! # Coda.TerminationWitness — the premises of termination are jointly satisfiable

A conditional theorem whose premises can never hold together proves nothing.
The three termination results of [Termination.lean](../Termination.lean),
Lemma 12 (`lem:coda:termination`) and its two derived forms, are conditional:
they hold in every run that meets `Admissible` ([Schedule.lean](../Schedule.lean))
in which every correct validator starts and none stops, at a configuration
with finitely many validators and proposers, a supermajority of correct
validators, `0 < Δ`, entry vectors that are all meta-blocks, and views that
all have successors. This file exhibits **one configuration and one labelled
timed run of the Coda model** ([Coda.lean](../../Coda.lean)) that meet all of
them at once. No correct validator ever stops, so the run never goes quiet:
after the decision in view 1 the three correct validators change views every
`5Δ`, for ever, and the run's `Admissible` has to be proven over infinitely
many views.

* `termination_premises_satisfiable`: every hypothesis of `Coda.termination`,
  `Coda.termination_gst` and `Coda.eventual_termination`, and every
  antecedent of their claims, together (its docstring says which part serves
  which theorem);
* `run_termination`, `run_termination_gst`, `run_eventual_termination` and
  `run_eventual_termination_timed`: the four conclusions for this run, by
  applying the theorems;
* `run_timedAdmissible` and `run_contract_admissible`: the run, read without
  labels, is admissible for the contract `Coda.fallbackConsensusTemporal`
  ([Temporal.lean](../Temporal.lean));
* `run_decides`, `run_never_stops`, `run_enters_every_view`: stated directly,
  what the run does;
* `runG_admissible` and `runG_termination_gst`: the same run with GST at 5,
  after the decision and the first view change, where the before-GST part of
  (T-punctual) is not vacuous.

[Premises.md](../../../docs/Premises.md) lists the premises one by one; this
header describes the model.

## The instance

* Four validators, `Fin 4`, under the concrete quorum family
  `byzNodeSetFinGen 4 1` ([ByzQuorum.lean](../../ByzQuorum.lean)): `f = 1`,
  validator 3 Byzantine, a supermajority is a sorted list of at least three
  validators and `f+1` is two. Validator 3 never acts and nothing it would
  send is ever received.
* One proposer (`Unit`); entries and meta-blocks are both `Bool`, a
  meta-block's one entry is the meta-block itself (`ent x _ = x`) and
  `ALLSAFE` is the entry `false`. So every entry vector is the vector of a
  meta-block (`entryVectorsAreMetaBlocks`). The input of every correct
  validator is the meta-block `true`, a value, not `ALLSAFE`.
* Views are `ℕ` with view 1 the number `0` (`natViewOrder`); view `0` has no
  leader and validator 0 leads every later view, so the model's leader
  assumptions hold, (L-rotation) holds with `k = 2`, and every view has a
  successor (`natViewOrderEnum`).
* Time is `ℕ`, `Δ = 1`, `GST = 0`.

## The run

**View 1, indices 0–35, clock 0.** The three correct validators `start`
with `true` (Algorithm 2, lines 26–32
(`ln:core:init_header`–`ln:core:on_enter_dummy_vote1`)); every `VOTE1` is
received by every correct validator; each locks `true` and broadcasts its
`VOTE2` (Algorithm 2, lines 37–40
(`ln:core:on_vote1_quorum_header`–`ln:core:on_vote1_quorum_set_vote2`));
every `VOTE2` is received and accepted (Algorithm 2, line 17
(`ln:vc:rule_accept_vote2_lock`)); each decides `true` (Algorithm 2,
lines 41–42 (`ln:core:on_vote2_quorum_header`–`ln:core:on_vote2_quorum_if_undecided`)).
At index 36 everyone has decided and the clock is still 0.

**View `W`, for `W = 0, 1, 2, …`: indices `54 W + 36 + o`, `o < 54`.** The
state at `54 W + 36` has every correct validator in view `W` (the paper's
view `W + 1`) with every `VOTE2` of the view accepted, at clock `5 W`; the
period's first step moves the clock to `5 W + 5`, where the rest of the
period stays. `i` and `s` range over the correct validators 0, 1, 2, in the
order `3 i + s`:

| offsets `o` | step | rule |
|---|---|---|
| 0–2 | `expire_timer i W` | the environment: `5Δ` after `i` entered `W` (Algorithm 2, line 43 (`ln:core:on_timer_header`)) |
| 3–5 | `vc_lock i W Q true ()` | the view change over the lock `true` held by the accepted `VOTE2`s of `Q = {0, 1, 2}` (Algorithm 2, lines 47–48 (`ln:vc:on_vote2_quorum_compute_approved`–`ln:vc:on_vote2_quorum_set_approved_lock`)): echo the entry `true` |
| 6–14 | `recv_echo i s W () true` | receptions |
| 15–17 | `enter_next i W (W+1) true` | enter `W + 1` with guard `true` (Algorithm 2, lines 53–55 (`ln:vc:upon_enter_next_view`–`ln:vc:upon_enter_enter`)); validator 0, the leader, broadcasts `PREPARE` |
| 18–20 | `recv_prepare i 0 (W+1) true` | receptions |
| 21–23 | `vote1 i (W+1) true` | Algorithm 2, lines 34–36 (`ln:core:on_prepare_header`–`ln:core:on_prepare_broadcast_vote1`) |
| 24–32 | `recv_vote1 i s (W+1) true` | receptions |
| 33–35 | `lock i (W+1) true true` | Algorithm 2, lines 37–40 |
| 36–44 | `recv_vote2_lock i s (W+1) true true` | receptions |
| 45–53 | `accept_lock i s (W+1) true true` | Algorithm 2, line 17 |

Nobody decides again (they have decided), and nobody ever stops, so the
state at `54 (W+1) + 36` is the period's start one view up. Each correct
validator enters view `V ≥ 1` at state `54 V - 2 + i`, at clock `5 V`, and
its timer for `V` expires at step `54 V + 36 + i`, at clock `5 V + 5`:
exactly `5Δ` later (T-punctual).

## How the proofs are arranged

Every state is a **closed formula in its index** (`st`): a row is set at
index `n` exactly when the step that sets it comes before `n`, and that step
is `54 V` plus a constant per row plus a linear function of the validators
involved. So a transition is linear arithmetic over the index once it is
unfolded. The first 36 steps are checked at literal indices (three batches
of twelve); the period is checked once for a **symbolic view `W`**, at each
literal offset (six batches of nine, `steps_period_*`), and `steps` puts the
two together through `lbl_period`.

The clock advances only out of the period starts `54 W + 36`; at those
states no rule action of a correct validator is enabled (`quiet`, by case
analysis over the label), which is (L-eager). (N-delivery) holds inside one
clock plateau: every message of a correct validator is held by every correct
validator before the clock next moves (`delivery`, with the receipt indices
of the table). (T-punctual) follows from where the entries are
(`entersAt_bound`) and where the timer expiries are (`lbl_expire`). -/

namespace Coda.TerminationWitness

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

/-- **A correct supermajority** (`ByzNodeSetHonestQuorum`) at this quorum
system: the three correct validators. -/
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
lock, acceptance, decision and view change of the run. -/
def Q : ByzNSet 4 := ⟨[0, 1, 2], by decide⟩

/-- **The configuration**: `ALLSAFE` is `false`, a meta-block's one entry is
the meta-block itself, view `0` (the paper's view 1) has no leader and
validator 0 leads every later view. -/
def theory : Coda.Theory (Fin 4) (ByzNSet 4) Unit Bool Bool ℕ :=
  ⟨false, fun x _ => x, fun V l => Decidable.decide (V ≠ 0 ∧ l = 0)⟩

/-- A state of the model at this instance. -/
abbrev S := ModelState (Fin 4) (ByzNSet 4) Unit Bool Bool ℕ
/-- The Coda transition system at this instance. -/
noncomputable abbrev sys := Coda.relationalTransitionSystem (Fin 4) (ByzNSet 4) Unit Bool Bool ℕ
/-- A label of the model at this instance. -/
abbrev L := Coda.Label (Fin 4) (ByzNSet 4) Unit Bool Bool ℕ

/-! ## The states

`st n` is the state at index `n`. With `i`, `s` correct validators
(`i, s < 3`), each row of view `0` is set by a step of the first 36 and each
row of a view `V ≥ 1` by a step of the period that enters it (offsets 15 and
later, at index `54 (V - 1) + 36 + o = 54 V - 18 + o`) or of the period that
leaves it (offsets below 15, at `54 V + 36 + o`). For instance `i` holds
`s`'s `VOTE1` of view `V ≥ 1` once the step `54 V + 6 + 3 i + s` (offset
`24 + 3 i + s` of the entering period) is behind. Every message, record and
observation of the run has the value `true`. -/

/-- **The state at index `n`**, a closed formula in `n`. -/
def st (n : Nat) : S where
  msg_prepare s V x := Decidable.decide (x = true ∧ s.val = 0 ∧ 0 < V ∧ 54 * V < n + 3)
  msg_vote1 s V x := Decidable.decide (x = true ∧ s.val < 3 ∧
    (V = 0 ∧ s.val < n ∨ 0 < V ∧ 54 * V + 3 + s.val < n))
  msg_vote2_lock s V x g := Decidable.decide (x = true ∧ g = true ∧ s.val < 3 ∧
    (V = 0 ∧ 12 + s.val < n ∨ 0 < V ∧ 54 * V + 15 + s.val < n))
  msg_vote2_none _ _ _ := false
  msg_echo s W _ e := Decidable.decide (e = true ∧ s.val < 3 ∧ 54 * W + 39 + s.val < n)
  local_entered i V := Decidable.decide (i.val < 3 ∧
    (V = 0 ∧ i.val < n ∨ 0 < V ∧ 54 * V + i.val < n + 3))
  local_guard i V x := Decidable.decide (x = true ∧ i.val < 3 ∧
    (V = 0 ∧ i.val < n ∨ 0 < V ∧ 54 * V + i.val < n + 3))
  local_decided i x := Decidable.decide (x = true ∧ i.val < 3 ∧ 33 + i.val < n)
  local_stopped _ := false
  rcv_prepare i s V x := Decidable.decide (x = true ∧ s.val = 0 ∧ i.val < 3 ∧ 0 < V ∧
    54 * V + i.val < n)
  rcv_vote1 i s V x := Decidable.decide (x = true ∧ i.val < 3 ∧ s.val < 3 ∧
    (V = 0 ∧ 3 + 3 * i.val + s.val < n ∨ 0 < V ∧ 54 * V + 6 + 3 * i.val + s.val < n))
  rcv_vote2_lock i s V x g := Decidable.decide (x = true ∧ g = true ∧ i.val < 3 ∧ s.val < 3 ∧
    (V = 0 ∧ 15 + 3 * i.val + s.val < n ∨ 0 < V ∧ 54 * V + 18 + 3 * i.val + s.val < n))
  rcv_vote2_none _ _ _ _ := false
  rcv_echo i s W _ e := Decidable.decide (e = true ∧ i.val < 3 ∧ s.val < 3 ∧
    54 * W + 42 + 3 * i.val + s.val < n)
  rcv_acc_lock i s V x g := Decidable.decide (x = true ∧ g = true ∧ i.val < 3 ∧ s.val < 3 ∧
    (V = 0 ∧ 24 + 3 * i.val + s.val < n ∨ 0 < V ∧ 54 * V + 27 + 3 * i.val + s.val < n))
  rcv_acc_none _ _ _ _ := false
  env_timer i W := Decidable.decide (i.val < 3 ∧ 54 * W + 36 + i.val < n)
  aux_input i x := Decidable.decide (x = true ∧ i.val < 3 ∧ i.val < n)
  aux_inp i _ E := Decidable.decide (E = true ∧ i.val < 3 ∧ i.val < n)
  aux_echoed W _ e := Decidable.decide (e = true ∧ 54 * W + 39 < n)
  aux_vote1ed V x := Decidable.decide (x = true ∧ (V = 0 ∧ 0 < n ∨ 0 < V ∧ 54 * V + 3 < n))
  aux_guarded V x := Decidable.decide (x = true ∧ (V = 0 ∧ 0 < n ∨ 0 < V ∧ 54 * V < n + 3))
  aux_v2 s V := Decidable.decide (s.val < 3 ∧
    (V = 0 ∧ 12 + s.val < n ∨ 0 < V ∧ 54 * V + 15 + s.val < n))
  aux_v2lock s V x := Decidable.decide (x = true ∧ s.val < 3 ∧
    (V = 0 ∧ 12 + s.val < n ∨ 0 < V ∧ 54 * V + 15 + s.val < n))
  aux_decided V x := Decidable.decide (x = true ∧ V = 0 ∧ 33 < n)
  aux_anydecided x := Decidable.decide (x = true ∧ 33 < n)

/-! ## The labels and the clock -/

/-- **The first 36 steps**: view 1, to everyone's decision. -/
def firstLabel : Nat → L
  | 0 => .start 0 true
  | 1 => .start 1 true
  | 2 => .start 2 true
  | 3 => .recv_vote1 0 0 0 true
  | 4 => .recv_vote1 0 1 0 true
  | 5 => .recv_vote1 0 2 0 true
  | 6 => .recv_vote1 1 0 0 true
  | 7 => .recv_vote1 1 1 0 true
  | 8 => .recv_vote1 1 2 0 true
  | 9 => .recv_vote1 2 0 0 true
  | 10 => .recv_vote1 2 1 0 true
  | 11 => .recv_vote1 2 2 0 true
  | 12 => .lock 0 0 true true
  | 13 => .lock 1 0 true true
  | 14 => .lock 2 0 true true
  | 15 => .recv_vote2_lock 0 0 0 true true
  | 16 => .recv_vote2_lock 0 1 0 true true
  | 17 => .recv_vote2_lock 0 2 0 true true
  | 18 => .recv_vote2_lock 1 0 0 true true
  | 19 => .recv_vote2_lock 1 1 0 true true
  | 20 => .recv_vote2_lock 1 2 0 true true
  | 21 => .recv_vote2_lock 2 0 0 true true
  | 22 => .recv_vote2_lock 2 1 0 true true
  | 23 => .recv_vote2_lock 2 2 0 true true
  | 24 => .accept_lock 0 0 0 true true
  | 25 => .accept_lock 0 1 0 true true
  | 26 => .accept_lock 0 2 0 true true
  | 27 => .accept_lock 1 0 0 true true
  | 28 => .accept_lock 1 1 0 true true
  | 29 => .accept_lock 1 2 0 true true
  | 30 => .accept_lock 2 0 0 true true
  | 31 => .accept_lock 2 1 0 true true
  | 32 => .accept_lock 2 2 0 true true
  | 33 => .decide 0 0 true
  | 34 => .decide 1 0 true
  | _ => .decide 2 0 true

/-- **The period of view `W`**: step `o` of the table in the header. -/
def periodLabel (W : ℕ) : Nat → L
  | 0 => .expire_timer 0 W
  | 1 => .expire_timer 1 W
  | 2 => .expire_timer 2 W
  | 3 => .vc_lock 0 W Q true ()
  | 4 => .vc_lock 1 W Q true ()
  | 5 => .vc_lock 2 W Q true ()
  | 6 => .recv_echo 0 0 W () true
  | 7 => .recv_echo 0 1 W () true
  | 8 => .recv_echo 0 2 W () true
  | 9 => .recv_echo 1 0 W () true
  | 10 => .recv_echo 1 1 W () true
  | 11 => .recv_echo 1 2 W () true
  | 12 => .recv_echo 2 0 W () true
  | 13 => .recv_echo 2 1 W () true
  | 14 => .recv_echo 2 2 W () true
  | 15 => .enter_next 0 W (W + 1) true
  | 16 => .enter_next 1 W (W + 1) true
  | 17 => .enter_next 2 W (W + 1) true
  | 18 => .recv_prepare 0 0 (W + 1) true
  | 19 => .recv_prepare 1 0 (W + 1) true
  | 20 => .recv_prepare 2 0 (W + 1) true
  | 21 => .vote1 0 (W + 1) true
  | 22 => .vote1 1 (W + 1) true
  | 23 => .vote1 2 (W + 1) true
  | 24 => .recv_vote1 0 0 (W + 1) true
  | 25 => .recv_vote1 0 1 (W + 1) true
  | 26 => .recv_vote1 0 2 (W + 1) true
  | 27 => .recv_vote1 1 0 (W + 1) true
  | 28 => .recv_vote1 1 1 (W + 1) true
  | 29 => .recv_vote1 1 2 (W + 1) true
  | 30 => .recv_vote1 2 0 (W + 1) true
  | 31 => .recv_vote1 2 1 (W + 1) true
  | 32 => .recv_vote1 2 2 (W + 1) true
  | 33 => .lock 0 (W + 1) true true
  | 34 => .lock 1 (W + 1) true true
  | 35 => .lock 2 (W + 1) true true
  | 36 => .recv_vote2_lock 0 0 (W + 1) true true
  | 37 => .recv_vote2_lock 0 1 (W + 1) true true
  | 38 => .recv_vote2_lock 0 2 (W + 1) true true
  | 39 => .recv_vote2_lock 1 0 (W + 1) true true
  | 40 => .recv_vote2_lock 1 1 (W + 1) true true
  | 41 => .recv_vote2_lock 1 2 (W + 1) true true
  | 42 => .recv_vote2_lock 2 0 (W + 1) true true
  | 43 => .recv_vote2_lock 2 1 (W + 1) true true
  | 44 => .recv_vote2_lock 2 2 (W + 1) true true
  | 45 => .accept_lock 0 0 (W + 1) true true
  | 46 => .accept_lock 0 1 (W + 1) true true
  | 47 => .accept_lock 0 2 (W + 1) true true
  | 48 => .accept_lock 1 0 (W + 1) true true
  | 49 => .accept_lock 1 1 (W + 1) true true
  | 50 => .accept_lock 1 2 (W + 1) true true
  | 51 => .accept_lock 2 0 (W + 1) true true
  | 52 => .accept_lock 2 1 (W + 1) true true
  | _ => .accept_lock 2 2 (W + 1) true true

/-- **The labelling**: the first 36 steps, then one period per view. -/
def lbl (n : Nat) : L :=
  if n < 36 then firstLabel n else periodLabel ((n - 36) / 54) ((n - 36) % 54)

/-- **The clock**: 0 up to index 36, then `5 (W + 1)` from the second state of
the period of view `W` to its last. -/
def clk (n : Nat) : ℕ := if n ≤ 36 then 0 else 5 * ((n - 37) / 54 + 1)

/-! ## The steps

`wexpose` unfolds a transition and evaluates it at `st`; `wnorm` turns the
`decide`d facts into linear arithmetic; `wclose` (`wcloseW` with the view
`W` of a period) closes each conjunct by arithmetic, by the supermajority
`Q`, or by the witness of an existential guard (`0` or `W`). -/

/-- Normalise `decide`d facts over this instance to linear arithmetic. -/
local macro "wnorm" : tactic =>
  `(tactic| (
    try dsimp +instances only [nsetW, byzNodeSetFinGen, QuantumCadence.natViewOrder]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq,
      Bool.not_eq_true, decide_eq_false_iff_not, Fin.ext_iff, List.mem_cons, List.mem_nil_iff,
      List.length_cons, List.length_nil, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Fin.val_zero,
      exists_eq_left, exists_const, and_true, true_and, or_false]))

/-- The supermajority `Q` of the correct validators, whose members all meet
a goal that is linear arithmetic over their index. -/
local macro "wquorum" : tactic =>
  `(tactic| exact ⟨[0, 1, 2], by decide, by decide, fun S hS => by
      simp only [List.mem_cons, List.mem_nil_iff, Fin.ext_iff, Fin.val_zero,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, or_false] at hS
      omega⟩)

/-- Close one conjunct: trivially, by arithmetic, or by `Q`. -/
local macro "wleaf" : tactic => `(tactic| first | trivial | omega | wquorum)

/-- Evaluate the values of `Fin` literals. -/
local macro "wfin" : tactic =>
  `(tactic| (try simp only [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]))

/-- Split a goal into its conjuncts and close each, an existential by the
witness `0`. -/
local macro "wclose" : tactic =>
  `(tactic| (and_intros <;> intros <;> first
    | wleaf
    | (refine ⟨0, ?_⟩; wfin; and_intros <;> intros <;> wleaf)))

/-- The same, an existential also by the witness `t` (a period's view). -/
local macro "wcloseW" t:term : tactic =>
  `(tactic| (and_intros <;> intros <;> first
    | wleaf
    | (refine ⟨0, ?_⟩; wfin; and_intros <;> intros <;> wleaf)
    | (refine ⟨$t, ?_⟩; and_intros <;> intros <;> wleaf)))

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
      Coda.justified, Coda.lock_set,
      Veil.FieldRepresentation.get, st, theory, Q, Coda.State.mk.injEq, funext_iff]))

/-- Evaluate `lbl` at a literal index to the label it names. -/
local macro "wlabel" : tactic =>
  `(tactic| simp only [lbl, firstLabel, Nat.reduceLT, Nat.reduceSub,
    Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff,
    OfNat.ofNat_ne_zero, one_ne_zero, reduceCtorEq])

set_option maxHeartbeats 4000000 in
/-- Steps 0–11 of view 1. -/
theorem steps_first_0 (n : Nat) (h₁ : 0 ≤ n) (h₂ : n < 12) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wexpose <;> wnorm <;> wclose

set_option maxHeartbeats 4000000 in
/-- Steps 12–23 of view 1. -/
theorem steps_first_12 (n : Nat) (h₁ : 12 ≤ n) (h₂ : n < 24) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wexpose <;> wnorm <;> wclose

set_option maxHeartbeats 4000000 in
/-- Steps 24–35 of view 1. -/
theorem steps_first_24 (n : Nat) (h₁ : 24 ≤ n) (h₂ : n < 36) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wexpose <;> wnorm <;> wclose

set_option maxHeartbeats 4000000 in
/-- Offsets 0–8 of the period of an arbitrary view `W`. -/
theorem steps_period_0 (W o : Nat) (h₁ : 0 ≤ o) (h₂ : o < 9) :
    sys.tr theory (st (54 * W + 36 + o)) (periodLabel W o) (st (54 * W + 36 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> wexpose <;> wnorm <;> wcloseW W

set_option maxHeartbeats 4000000 in
/-- Offsets 9–17 of the period of an arbitrary view `W`. -/
theorem steps_period_9 (W o : Nat) (h₁ : 9 ≤ o) (h₂ : o < 18) :
    sys.tr theory (st (54 * W + 36 + o)) (periodLabel W o) (st (54 * W + 36 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> wexpose <;> wnorm <;> wcloseW W

set_option maxHeartbeats 4000000 in
/-- Offsets 18–26 of the period of an arbitrary view `W`. -/
theorem steps_period_18 (W o : Nat) (h₁ : 18 ≤ o) (h₂ : o < 27) :
    sys.tr theory (st (54 * W + 36 + o)) (periodLabel W o) (st (54 * W + 36 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> wexpose <;> wnorm <;> wcloseW W

set_option maxHeartbeats 4000000 in
/-- Offsets 27–35 of the period of an arbitrary view `W`. -/
theorem steps_period_27 (W o : Nat) (h₁ : 27 ≤ o) (h₂ : o < 36) :
    sys.tr theory (st (54 * W + 36 + o)) (periodLabel W o) (st (54 * W + 36 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> wexpose <;> wnorm <;> wcloseW W

set_option maxHeartbeats 4000000 in
/-- Offsets 36–44 of the period of an arbitrary view `W`. -/
theorem steps_period_36 (W o : Nat) (h₁ : 36 ≤ o) (h₂ : o < 45) :
    sys.tr theory (st (54 * W + 36 + o)) (periodLabel W o) (st (54 * W + 36 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> wexpose <;> wnorm <;> wcloseW W

set_option maxHeartbeats 4000000 in
/-- Offsets 45–53 of the period of an arbitrary view `W`. -/
theorem steps_period_45 (W o : Nat) (h₁ : 45 ≤ o) (h₂ : o < 54) :
    sys.tr theory (st (54 * W + 36 + o)) (periodLabel W o) (st (54 * W + 36 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> wexpose <;> wnorm <;> wcloseW W

/-- Normalise `decide`d facts in a hypothesis. -/
local macro "wnorm_at" h:ident : tactic =>
  `(tactic| (
    try dsimp +instances only [nsetW, byzNodeSetFinGen, QuantumCadence.natViewOrder] at $h:ident
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq,
      Bool.not_eq_true, decide_eq_false_iff_not, Fin.ext_iff, List.mem_cons, List.mem_nil_iff,
      List.length_cons, List.length_nil, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Fin.val_zero,
      forall_eq] at $h:ident))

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

/-- The model's assumptions about the theory hold at `theory`. -/
theorem holds : sys.assumptions theory := by
  simp only [sys, Coda.relationalTransitionSystem, Coda.Assumptions, Coda.ent_ext,
    Coda.leader_functional, Coda.leader_exists, Coda.no_leader_view1, theory,
    instIsSubReaderOfRefl.readFrom_id]
  dsimp +instances only [QuantumCadence.natViewOrder]
  refine ⟨fun X Y h => ?_, fun V L L' h h' => ?_, fun V hV => ⟨0, ?_⟩, fun L => ?_⟩
  · exact h ()
  · simp only [decide_eq_true_eq] at h h'
    rw [h.2, h'.2]
  · simp only [decide_eq_true_eq]
    exact ⟨hV, trivial⟩
  · simp

/-- The run starts in the initial state. -/
theorem starts : sys.init theory (st 0) := by
  simp only [sys, Coda.relationalTransitionSystem, Coda.Init, trSimp]
  simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      Veil.FieldRepresentation.get, st, Coda.State.mk.injEq, funext_iff]
  and_intros <;> intros <;> omega

/-- The label at offset `o` of the period of view `W` is `periodLabel W o`. -/
theorem lbl_period {W o : Nat} (ho : o < 54) : lbl (54 * W + 36 + o) = periodLabel W o := by
  simp only [lbl, if_neg (show ¬ 54 * W + 36 + o < 36 by omega)]
  rw [show (54 * W + 36 + o - 36) / 54 = W by omega, show (54 * W + 36 + o - 36) % 54 = o by omega]

/-- Every index from 36 on is an offset of a period. -/
theorem decompose {n : Nat} (h : 36 ≤ n) : ∃ W o, o < 54 ∧ n = 54 * W + 36 + o :=
  ⟨(n - 36) / 54, (n - 36) % 54, Nat.mod_lt _ (by omega), by omega⟩

/-- Every step of the period of an arbitrary view. -/
theorem step_period (W o : Nat) (ho : o < 54) :
    sys.tr theory (st (54 * W + 36 + o)) (periodLabel W o) (st (54 * W + 36 + o + 1)) := by
  by_cases h1 : o < 9
  · exact steps_period_0 W o (by omega) h1
  by_cases h2 : o < 18
  · exact steps_period_9 W o (by omega) h2
  by_cases h3 : o < 27
  · exact steps_period_18 W o (by omega) h3
  by_cases h4 : o < 36
  · exact steps_period_27 W o (by omega) h4
  by_cases h5 : o < 45
  · exact steps_period_36 W o (by omega) h5
  · exact steps_period_45 W o (by omega) ho

/-- Every step of the run is a transition of the model. -/
theorem steps (n : Nat) : sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  by_cases h1 : n < 12
  · exact steps_first_0 n (by omega) h1
  by_cases h2 : n < 24
  · exact steps_first_12 n (by omega) h2
  by_cases h3 : n < 36
  · exact steps_first_24 n (by omega) h3
  obtain ⟨W, o, ho, rfl⟩ := decompose (n := n) (by omega)
  rw [lbl_period ho]
  exact step_period W o ho

/-- **The run**: the states `st`, the labels `lbl`, the clock `clk`, GST 0. -/
noncomputable def run : TCodaRun theory ℕ where
  at' := st
  lbl := lbl
  holds := holds
  starts := starts
  steps := steps
  clk := clk
  clk_mono n := by simp only [clk]; split_ifs <;> omega
  clk_unbounded t := ⟨54 * t + 37, by simp only [clk]; split_ifs <;> omega⟩
  gst := 0

attribute [local instance] hqeW

/-- Evaluate the observables of [Schedule.lean](../Schedule.lean) at `st`. -/
local macro "wobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Sent, Holds, Entered, StartedWith, HasStopped, HasDecided,
      TimerExpired, Veil.FieldRepresentation.get, st, run])

/-- The same, in a hypothesis. -/
local macro "wobs_at" h:ident : tactic =>
  `(tactic| simp +unfoldPartialApp [Sent, Holds, Entered, StartedWith, HasStopped, HasDecided,
      TimerExpired, Veil.FieldRepresentation.get, st, run] at $h:ident)

/-! ## The premises -/

set_option maxHeartbeats 4000000 in
/-- **Nothing is left to do at a period's start**: at `st (54 W + 36)` no rule
action of a correct validator is enabled. Each rule is excluded by a guard
the state fails: the votes, locks, acceptances and the decision of view `W`
are all done, the view-change rules wait for timers that have not expired,
and no echo of view `W` has been sent yet. -/
theorem quiet (W : Nat) {l : L} (hl : l.IsRule)
    (ha : ¬ nsetW.is_byz l.actor = true) : ¬ Enabled sys theory (st (54 * W + 36)) l := by
  rintro ⟨s', htr⟩
  cases l
  all_goals first | (simp [Label.IsRule] at hl; done) | skip
  all_goals simp only [Label.actor] at ha
  all_goals wnorm_at ha
  all_goals wunfold htr
  all_goals (repeat (obtain ⟨_, htr⟩ := htr))
  all_goals first | omega | skip
  case vc_lock | vc_guard | vc_allsafe =>
    have := ‹∀ (W_1 : ℕ), _› W
    omega
  case amplify =>
    obtain ⟨a, -, hlen, hall⟩ := ‹∃ a : List (Fin 4), _›
    rcases a with _ | ⟨S, _⟩
    · simp at hlen
    · obtain ⟨rfl, h2⟩ := hall S List.mem_cons_self
      have := ‹true = true → _› rfl
      omega
  case enter_next | catch_up =>
    obtain ⟨C, ⟨⟨hi, hC⟩, hmax⟩, hrel⟩ := ‹∃ C : ℕ, _›
    have := hmax W
    obtain ⟨a, -, hlen, hall⟩ := ‹∃ a : List (Fin 4), _›
    rcases a with _ | ⟨S, _⟩
    · simp at hlen
    · have := hall S List.mem_cons_self
      omega

/-- A correct validator is one of 0, 1, 2. -/
theorem correct_lt {p : Fin 4} (h : ¬ nsetW.is_byz p = true) : p.val < 3 := by
  dsimp +instances only [nsetW, byzNodeSetFinGen] at h
  simp only [decide_eq_true_eq] at h
  omega

/-- With GST 0, the reference time of a state is its clock. -/
theorem ref_eq (m : Nat) : run.ref m = clk m := by
  simp [TLRun.ref, run]

/-- **(N-delivery)**: a message of a correct validator sent by state `m` is
held by every correct validator at a state of the same clock, the later of
`m` and its last receipt in the table. -/
theorem delivery : Delivery 1 run := by
  intro s i msg m hs hi halive
  have hsent := (halive m le_rfl (by rw [ref_eq]; exact Nat.le_succ _)).1
  have hs3 := correct_lt hs
  have hi3 := correct_lt hi
  obtain ⟨R, hR, hhold⟩ : ∃ R, clk (max m R) = clk m ∧ Holds (st (max m R)) i s msg := by
    cases msg with
    | prepare V x =>
      wobs_at hsent
      obtain ⟨rfl, h⟩ := hsent
      refine ⟨54 * V + 3, ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
    | vote1 V x =>
      wobs_at hsent
      obtain ⟨rfl, h⟩ := hsent
      refine ⟨54 * V + 15, ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
    | vote2Lock V x g =>
      wobs_at hsent
      obtain ⟨rfl, rfl, h⟩ := hsent
      refine ⟨54 * V + 27, ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
    | vote2None V g => wobs_at hsent
    | echo W p e =>
      wobs_at hsent
      obtain ⟨rfl, h⟩ := hsent
      refine ⟨54 * W + 51, ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
  refine ⟨max m R, le_max_left _ _, ?_, ?_, Or.inl hhold⟩
  · rw [ref_eq]
    show clk m ≤ clk (max m R)
    omega
  · rw [ref_eq]
    show clk (max m R) ≤ clk m + 1
    omega

/-- **(L-eager)**: the clock moves only out of a period's start, where
nothing is enabled (`quiet`). -/
theorem eager : Eager run := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [ref_eq]
  show clk (n + 1) ≤ clk n
  have hen' : Enabled sys theory (st n) l := hen
  by_cases hq : 36 ≤ n ∧ (n - 36) % 54 = 0
  · exfalso
    rw [show n = 54 * ((n - 36) / 54) + 36 by omega] at hen'
    exact quiet _ hl ha hen'
  · simp only [clk]; split_ifs <;> omega

/-- No step of the run is a crash. -/
theorem lbl_ne_crash (n : Nat) (i : Fin 4) : lbl n ≠ .crash i := by
  by_cases hn : n < 36
  · interval_cases n <;> wlabel <;> simp
  · obtain ⟨W, o, ho, rfl⟩ := decompose (n := n) (by omega)
    rw [lbl_period ho]
    interval_cases o <;> simp [periodLabel]

/-- **(C-none)**: nobody crashes. -/
theorem noCrash : NoCrashAfterGst run := fun n i _ h => absurd h (lbl_ne_crash n i)

/-- The only expiry of `i`'s timer for `V` is at offset `i` of the period of
`V`. -/
theorem lbl_expire {n : Nat} {i : Fin 4} {V : ℕ} (h : lbl n = .expire_timer i V) :
    i.val < 3 ∧ n = 54 * V + 36 + i.val := by
  by_cases hn : n < 36
  · revert h
    interval_cases n <;> wlabel <;> simp
  · obtain ⟨W, o, ho, rfl⟩ := decompose (n := n) (by omega)
    rw [lbl_period ho] at h
    revert h
    interval_cases o <;>
      simp only [periodLabel, reduceCtorEq, false_implies, Label.expire_timer.injEq, and_imp] <;>
      (rintro rfl rfl; exact ⟨by decide, rfl⟩)

/-- Where `i` enters `V`: state `i + 1` for view `0`, state `54 V + i - 2`
otherwise. -/
theorem entersAt_bound {i : Fin 4} {V : ℕ} {m : Nat} (h : EntersAt run i V m) :
    i.val < 3 ∧ (V = 0 ∧ m = i.val + 1 ∨ 0 < V ∧ m + 2 = 54 * V + i.val) := by
  obtain ⟨he, hbef⟩ := h
  wobs_at he
  refine ⟨he.1, ?_⟩
  by_contra hne
  rcases he.2 with ⟨rfl, hlt⟩ | ⟨hV, hlt⟩
  · apply hbef (i.val + 1) (by omega)
    wobs
    omega
  · apply hbef (54 * V + i.val - 2) (by omega)
    wobs
    omega

/-- **(T-punctual)**: every timer expires exactly `5Δ` after its entry. With
GST 0 there is no entry before GST. -/
theorem punctual : TimerPunctual 1 run where
  notEarly m i V _ hent _ n hl := by
    have he := entersAt_bound hent
    obtain ⟨-, rfl⟩ := lbl_expire hl
    show clk m + 5 ≤ clk (54 * V + 36 + i.val + 1)
    simp only [clk]; split_ifs <;> omega
  onTime m i V _ hent _ := by
    obtain ⟨hi3, he⟩ := entersAt_bound hent
    refine ⟨54 * V + 36 + i.val, ?_, ?_⟩
    · show lbl _ = _
      rw [lbl_period (by omega)]
      revert hi3
      fin_cases i <;> intro hi3 <;> first | rfl | (simp at hi3)
    · show clk (54 * V + 36 + i.val + 1) = clk m + 5
      simp only [clk]; split_ifs <;> omega
  beforeGst _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- **(L-rotation)** with `k = 2`: of `V` and `V + 1`, the latter is led by
validator 0. -/
theorem rotation : LeaderRotation 2 theory := by
  intro V
  refine ⟨1, V + 1, by omega, ⟨V, rfl, rfl⟩, 0, ?_, ?_⟩
  · simp [theory]
  · dsimp +instances only [nsetW, byzNodeSetFinGen]
    decide

/-- **The run is admissible** at `Δ = 1`. -/
theorem run_admissible : Admissible 1 run :=
  ⟨delivery, eager, noCrash, punctual, ⟨2, rotation⟩⟩

/-! ## The configuration hypotheses -/

/-- **Finitely many validators.** -/
@[implicit_reducible]
def fintypeNode : Fintype (Fin 4) := inferInstance

/-- **Finitely many proposers.** -/
@[implicit_reducible]
def fintypeProposer : Fintype Unit := inferInstance

/-- **`0 < Δ`.** -/
theorem delta_pos : (0 : ℕ) < 1 := Nat.one_pos

/-- **Every entry vector is a meta-block**: the vector `g` is that of the
meta-block `g ()`. -/
theorem entryVectorsAreMetaBlocks : EntryVectorsAreMetaBlocks theory :=
  fun g => ⟨g (), fun _ => rfl⟩

/-- **Every view has a successor**, from `natViewOrderEnum`. -/
theorem viewsHaveSuccessors : ViewsHaveSuccessors ℕ :=
  Coda.viewsHaveSuccessors_of_enum (e := natViewOrderEnum)

/-! ## The antecedents and what the run does -/

/-- **No correct validator ever stops.** -/
theorem run_never_stops :
    ∀ i, ¬ nsetW.is_byz i = true → ∀ n, ¬ HasStopped (run.at' n) i := by
  intro i _ n
  wobs

/-- **The antecedents of `TerminationClaim` at `T₀ = 0`**: `GST ≤ 0`, every
correct validator has started by clock 0 (at state 3, with `true`), and none
stops. -/
theorem run_antecedents :
    run.gst ≤ 0 ∧
    (∀ i, ¬ nsetW.is_byz i = true → ∃ n x, run.clk n ≤ 0 ∧ StartedWith (run.at' n) i x) ∧
    (∀ i, ¬ nsetW.is_byz i = true → ∀ n, ¬ HasStopped (run.at' n) i) := by
  refine ⟨le_rfl, fun i hi => ⟨3, true, by decide, ?_⟩, run_never_stops⟩
  have := correct_lt hi
  wobs
  omega

/-- **What is decided, and when**: every correct validator has decided
`true`, the common input, at state 36, at clock 0. -/
theorem run_decides :
    ∀ i, ¬ nsetW.is_byz i = true → ∃ n, run.clk n = 0 ∧ HasDecided (run.at' n) i true := by
  intro i hi
  refine ⟨36, by decide, ?_⟩
  have := correct_lt hi
  wobs
  omega

/-- **The run never goes quiet**: every correct validator enters every view
`V`, by clock `5 V` (the period start `54 V + 36`). -/
theorem run_enters_every_view :
    ∀ (V : ℕ) (i : Fin 4), ¬ nsetW.is_byz i = true →
      ∃ n, run.clk n = 5 * V ∧ Entered (run.at' n) i V := by
  intro V i hi
  have := correct_lt hi
  refine ⟨54 * V + 36, ?_, ?_⟩
  · show clk _ = _
    simp only [clk]; split_ifs <;> omega
  · wobs
    omega

/-- **The premises of termination are jointly satisfiable.** The instance
binders are those of `Coda.termination`, `Coda.termination_gst` and
`Coda.eventual_termination`; the six conjuncts are `0 < Δ`, the two
configuration hypotheses `EntryVectorsAreMetaBlocks` and
`ViewsHaveSuccessors`, `Admissible`, every correct validator started by GST,
and none ever stopped. These meet `TerminationClaim` at `T₀ = GST`,
`TerminationGstClaim` as they stand, and `eventual_termination` with the
bound by GST dropped from the fifth. -/
theorem termination_premises_satisfiable :
    ∃ (node nodeset proposer entry mb view : Type) (_ : Inhabited node) (_ : Inhabited nodeset)
      (_ : Inhabited proposer) (_ : Inhabited entry) (_ : Inhabited mb) (_ : Inhabited view)
      (nset : ByzNodeSet node nodeset) (_ : ByzNodeSetCounting node nodeset nset)
      (_ : TotalOrderWithMinimum view) (_ : Fintype node) (_ : Fintype proposer)
      (_ : ByzNodeSetHonestQuorum node nodeset nset)
      (time : Type) (_ : LinearOrder time) (_ : AddCommMonoid time)
      (_ : IsOrderedCancelAddMonoid time) (Δ : time)
      (th : Coda.Theory node nodeset proposer entry mb view) (r : TCodaRun th time),
      0 < Δ ∧ EntryVectorsAreMetaBlocks th ∧ ViewsHaveSuccessors view ∧ Admissible Δ r ∧
      (∀ i, ¬ nset.is_byz i = true → ∃ n x, r.clk n ≤ r.gst ∧ StartedWith (r.at' n) i x) ∧
      (∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i) :=
  ⟨Fin 4, ByzNSet 4, Unit, Bool, Bool, ℕ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, nsetW, cntW, QuantumCadence.natViewOrder,
    fintypeNode, fintypeProposer, hqeW, ℕ, inferInstance, inferInstance, inferInstance, 1, theory,
    run, delta_pos, entryVectorsAreMetaBlocks, viewsHaveSuccessors, run_admissible,
    run_antecedents.2.1, run_antecedents.2.2⟩

/-! ## The theorems applied to the run -/

/-- **`Coda.termination` applies to the run**, at `T₀ = 0`. -/
theorem run_termination :
    ∃ (V : ℕ) (m : Nat), IsVStar run 0 V ∧ FirstCorrectEntryAt run V m ∧
      ∀ i, ¬ nsetW.is_byz i = true →
        ∃ n x, run.clk n ≤ run.clk m + 5 • 1 ∧ HasDecided (run.at' n) i x :=
  Coda.termination delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors run run_admissible 0
    run_antecedents.1 run_antecedents.2.1 run_antecedents.2.2

/-- **`Coda.termination_gst` applies to the run.** -/
theorem run_termination_gst :
    ∃ (V : ℕ) (m : Nat), IsVStar run run.gst V ∧ FirstCorrectEntryAt run V m ∧
      ∀ i, ¬ nsetW.is_byz i = true →
        ∃ n x, run.clk n ≤ run.clk m + 5 • 1 ∧ HasDecided (run.at' n) i x :=
  Coda.termination_gst delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors run run_admissible
    run_antecedents.2.1 run_antecedents.2.2

/-- **`Coda.eventual_termination` applies to the run.** -/
theorem run_eventual_termination :
    ∀ i, ¬ nsetW.is_byz i = true → ∃ n x, HasDecided (run.at' n) i x :=
  Coda.eventual_termination delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors run
    run_admissible (fun i hi => let ⟨n, x, _, h⟩ := run_antecedents.2.1 i hi; ⟨n, x, h⟩)
    run_never_stops

/-! ## The run as a run of the contract -/

/-- The run without its labels: a run of the contract's `TimedRun`. -/
noncomputable def trW : TimedCodaRun theory ℕ :=
  run.toTimedRun _ _ ⟨holds, starts⟩ (fun n => ⟨_, run.steps n⟩)

/-- **The unlabelled run is admissible**: `run` is its admissible labelling. -/
theorem run_timedAdmissible : TimedAdmissible 1 trW :=
  ⟨run, fun _ => rfl, fun _ => rfl, rfl, run_admissible⟩

/-- **The unlabelled run is admissible for the contract**
`Coda.fallbackConsensusTemporal` at this configuration, at every rotation
window `k`. -/
theorem run_contract_admissible (k : Nat) :
    (Coda.fallbackConsensusTemporal theory delta_pos entryVectorsAreMetaBlocks
      viewsHaveSuccessors k).Admissible trW :=
  (Coda.fallbackConsensusTemporal_admissible_iff theory delta_pos entryVectorsAreMetaBlocks
    viewsHaveSuccessors k trW).mpr run_timedAdmissible

/-- **`Coda.eventual_termination_timed` applies to the unlabelled run.** -/
theorem run_eventual_termination_timed :
    ∀ i, ¬ nsetW.is_byz i = true → ∃ n x, HasDecided (trW.at' n) i x :=
  Coda.eventual_termination_timed delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors trW
    run_timedAdmissible (fun i hi => let ⟨n, x, _, h⟩ := run_antecedents.2.1 i hi; ⟨n, x, h⟩)
    run_never_stops

/-! ## GST after the first view change

The same states, labels and clock with GST at 5: view 1 (entered at clock 0)
is entered before GST and its timers expire, at clock 5; view
2 is entered at clock 5, at GST, and every later view after it. So the
before-GST part of (T-punctual) has instances, and (N-delivery) is measured
from GST for the messages of view 1. -/

/-- **The run with GST at 5.** -/
noncomputable def runG : TCodaRun theory ℕ := { run with gst := 5 }

/-- With GST 5, the reference time of a state is the later of its clock and
5. -/
theorem refG_eq (m : Nat) : runG.ref m = max (clk m) 5 := by
  simp [TLRun.ref, runG, run]

/-- Where `i` enters `V` in `runG`: as in `run`. -/
theorem entersAtG_bound {i : Fin 4} {V : ℕ} {m : Nat} (h : EntersAt runG i V m) :
    i.val < 3 ∧ (V = 0 ∧ m = i.val + 1 ∨ 0 < V ∧ m + 2 = 54 * V + i.val) :=
  entersAt_bound h

/-- **(N-delivery)** with GST 5: a message of view 1 is held by every correct
validator at state 37, at clock 5; the others as in `run`. -/
theorem deliveryG : Delivery 1 runG := by
  intro s i msg m hs hi halive
  have hsent : Sent (st m) s msg := (halive m le_rfl (by
    rw [refG_eq]; show clk m ≤ max (clk m) 5 + 1; omega)).1
  have hs3 := correct_lt hs
  have hi3 := correct_lt hi
  obtain ⟨R, hR, hhold⟩ :
      ∃ R, clk (max m R) = max (clk m) 5 ∧ Holds (st (max m R)) i s msg := by
    cases msg with
    | prepare V x =>
      wobs_at hsent
      obtain ⟨rfl, h⟩ := hsent
      refine ⟨54 * V + 3, ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
    | vote1 V x =>
      wobs_at hsent
      obtain ⟨rfl, h⟩ := hsent
      refine ⟨max 37 (54 * V + 15), ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
    | vote2Lock V x g =>
      wobs_at hsent
      obtain ⟨rfl, rfl, h⟩ := hsent
      refine ⟨max 37 (54 * V + 27), ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
    | vote2None V g => wobs_at hsent
    | echo W p e =>
      wobs_at hsent
      obtain ⟨rfl, h⟩ := hsent
      refine ⟨54 * W + 51, ?_, ?_⟩
      · simp only [clk]; split_ifs <;> omega
      · wobs; omega
  refine ⟨max m R, le_max_left _ _, ?_, ?_, Or.inl hhold⟩
  · rw [refG_eq]
    show max (clk m) 5 ≤ clk (max m R)
    omega
  · rw [refG_eq]
    show clk (max m R) ≤ max (clk m) 5 + 1
    omega

/-- **(L-eager)** with GST 5, as in `run`. -/
theorem eagerG : Eager runG := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [refG_eq]
  show clk (n + 1) ≤ max (clk n) 5
  have hen' : Enabled sys theory (st n) l := hen
  by_cases hq : 36 ≤ n ∧ (n - 36) % 54 = 0
  · exfalso
    rw [show n = 54 * ((n - 36) / 54) + 36 by omega] at hen'
    exact quiet _ hl ha hen'
  · simp only [clk]; split_ifs <;> omega

/-- **(T-punctual)** with GST 5: the timers of view 1, entered before GST,
expire (at clock 5); the others exactly `5Δ` after their entries. -/
theorem punctualG : TimerPunctual 1 runG where
  notEarly m i V _ hent _ n hl := by
    have he := entersAtG_bound hent
    obtain ⟨-, rfl⟩ := lbl_expire hl
    show clk m + 5 ≤ clk (54 * V + 36 + i.val + 1)
    simp only [clk]; split_ifs <;> omega
  onTime m i V _ hent _ := by
    obtain ⟨hi3, he⟩ := entersAtG_bound hent
    refine ⟨54 * V + 36 + i.val, ?_, ?_⟩
    · show lbl _ = _
      rw [lbl_period (by omega)]
      revert hi3
      fin_cases i <;> intro hi3 <;> first | rfl | (simp at hi3)
    · show clk (54 * V + 36 + i.val + 1) = clk m + 5
      simp only [clk]; split_ifs <;> omega
  beforeGst m i V _ hent _ := by
    obtain ⟨hi3, -⟩ := entersAtG_bound hent
    refine ⟨54 * V + 36 + i.val, ?_⟩
    show lbl _ = _
    rw [lbl_period (by omega)]
    revert hi3
    fin_cases i <;> intro hi3 <;> first | rfl | (simp at hi3)

/-- **(C-none)** with GST 5: nobody crashes. -/
theorem noCrashG : NoCrashAfterGst runG := fun n i _ h => absurd h (lbl_ne_crash n i)

/-- **The run with GST 5 is admissible** at `Δ = 1`. -/
theorem runG_admissible : Admissible 1 runG :=
  ⟨deliveryG, eagerG, noCrashG, punctualG, ⟨2, rotation⟩⟩

/-- **`Coda.termination_gst` applies to the run with GST 5**: every correct
validator has started by GST (at clock 0) and none stops. -/
theorem runG_termination_gst :
    ∃ (V : ℕ) (m : Nat), IsVStar runG runG.gst V ∧ FirstCorrectEntryAt runG V m ∧
      ∀ i, ¬ nsetW.is_byz i = true →
        ∃ n x, runG.clk n ≤ runG.clk m + 5 • 1 ∧ HasDecided (runG.at' n) i x :=
  Coda.termination_gst delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors runG
    runG_admissible
    (fun i hi => let ⟨n, x, h, hs⟩ := run_antecedents.2.1 i hi;
      ⟨n, x, le_trans h (Nat.zero_le 5), hs⟩)
    run_never_stops

end Coda.TerminationWitness

/-! ## The pinned trust base -/

/--
info: 'Coda.TerminationWitness.run_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_admissible

/--
info: 'Coda.TerminationWitness.delta_pos' does not depend on any axioms
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.delta_pos

/--
info: 'Coda.TerminationWitness.entryVectorsAreMetaBlocks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.entryVectorsAreMetaBlocks

/--
info: 'Coda.TerminationWitness.viewsHaveSuccessors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.viewsHaveSuccessors

/--
info: 'Coda.TerminationWitness.run_never_stops' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_never_stops

/--
info: 'Coda.TerminationWitness.run_antecedents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_antecedents

/--
info: 'Coda.TerminationWitness.run_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_decides

/--
info: 'Coda.TerminationWitness.run_enters_every_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_enters_every_view

/--
info: 'Coda.TerminationWitness.termination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.termination_premises_satisfiable

/--
info: 'Coda.TerminationWitness.run_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_termination

/--
info: 'Coda.TerminationWitness.run_termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_termination_gst

/--
info: 'Coda.TerminationWitness.run_eventual_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_eventual_termination

/--
info: 'Coda.TerminationWitness.run_timedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_timedAdmissible

/--
info: 'Coda.TerminationWitness.run_contract_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_contract_admissible

/--
info: 'Coda.TerminationWitness.run_eventual_termination_timed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_eventual_termination_timed

/--
info: 'Coda.TerminationWitness.runG_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.runG_admissible

/--
info: 'Coda.TerminationWitness.runG_termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.runG_termination_gst
