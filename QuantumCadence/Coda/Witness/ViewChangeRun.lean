import QuantumCadence.Coda.Witness.Termination

/-! # Coda.ViewChangeWitness — a run of Coda that decides after two view changes

The states, labels and clock of a labelled timed run of the Coda model
([Coda.lean](../../Coda.lean)) in which view 1 does not decide, view 2 has a
Byzantine leader that stays silent, and the decision happens in view 3, led
by a correct validator. This file defines the run's states, labels and
clock; [ViewChangeSteps1.lean](ViewChangeSteps1.lean),
[ViewChangeSteps2.lean](ViewChangeSteps2.lean) and
[ViewChangePeriod.lean](ViewChangePeriod.lean) check its steps,
[ViewChangeQuiet.lean](ViewChangeQuiet.lean) the states where its clock
advances, and [ViewChange.lean](ViewChange.lean) assembles the run, proves
the premises and applies the end theorems.

## The instance

The quorum system of the termination witness
([Termination.lean](Termination.lean)): four validators, `Fin 4`, under
`byzNodeSetFinGen 4 1`, validator 3 Byzantine. One proposer (`Unit`);
entries and meta-blocks are `Bool`, a meta-block's one entry is itself, and
`ALLSAFE` is `false`. Views are `ℕ` with view 1 the number `0`. View `0` has
no leader, **view `1` (the paper's view 2) is led by the Byzantine validator
3**, and validator 0 leads every view from `2` on. Time is `ℕ`.

## The run

The inputs disagree: validators 0 and 1 start with `true`, validator 2 with
`false`. `i` and `s` range over the correct validators 0, 1, 2, in the order
`3 i + s`.

**View 1 (the number `0`), indices 0–11, clock 0.** `start` ×3 (Algorithm 2,
lines 26–32 (`ln:core:init_header`–`ln:core:on_enter_dummy_vote1`)), and
every `VOTE1` is received by every correct validator. No meta-block has
`2f+1 = 3` `VOTE1`s, so nobody locks (Algorithm 2, lines 37–40
(`ln:core:on_vote1_quorum_header`–`ln:core:on_vote1_quorum_set_vote2`)), and
nothing is enabled until the timers expire.

**Indices 12–50, clock 5: the view change out of view 1.** `expire_timer i 0`
×3 (Algorithm 2, line 43 (`ln:core:on_timer_header`)), `timeout i 0 g` ×3
with the validator's own guard `g`, its input (Algorithm 2, lines 43–45
(`ln:core:on_timer_header`–`ln:core:on_timer_set_vote2`)), the `VOTE2`
receptions ×9 and acceptances ×9 (Algorithm 2, line 18
(`ln:vc:rule_accept_vote2_bot`)), `vc_guard i 0 Q () true` ×3: no lock in
the set, and the guards of validators 0 and 1, `f+1` of them, share the
entry `true` (Algorithm 2, lines 49–51
(`ln:vc:on_vote2_quorum_set_approved_allsafe`–`ln:vc:on_vote2_quorum_guard_echo`)),
the echoes ×9, and `enter_next i 0 1 true` ×3 (Algorithm 2, lines 53–55
(`ln:vc:upon_enter_next_view`–`ln:vc:upon_enter_enter`)). Its leader,
validator 3, is Byzantine and sends nothing, so nothing is enabled until the
timers of view 2 expire.

**Indices 51–128, clock 10: the view change out of view 2, and view 3.**
The same 39 steps of view change for view `1`, all guards now `true`; then
validator 0, leader of view `2`, has broadcast `PREPARE`; its receptions ×3,
`vote1 i 2 true` ×3 (Algorithm 2, lines 34–36
(`ln:core:on_prepare_header`–`ln:core:on_prepare_broadcast_vote1`)),
receptions ×9, `lock` ×3, receptions ×9, `accept_lock` ×9 (Algorithm 2,
line 17 (`ln:vc:rule_accept_vote2_lock`)), and `decide i 2 true` ×3
(Algorithm 2, lines 41–42
(`ln:core:on_vote2_quorum_header`–`ln:core:on_vote2_quorum_if_undecided`)).

**View `W ≥ 2`, indices `54 W + 21 + o`, `o < 54`.** Nobody stops, so the
run goes on changing views every `5Δ`: the period of the termination
witness, `periodLabel W` ([Termination.lean](Termination.lean)), at clock
`5 W + 5` after its first step.

## How the proofs are arranged

As in the termination witness: every state is a closed formula in its index
(`st`), the first 129 steps are checked at literal indices, in batches of
twelve, and the period once for a symbolic view, in batches of nine. The
tactics that do it (`vc_expose`, `vc_norm`, `vc_close`) are declared here,
scoped to this namespace. -/

namespace Coda.ViewChangeWitness

open QuantumCadence
open Coda.TerminationWitness (nsetW cntW hqeW Q S sys L periodLabel)

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder

-- Veil declares a global quorum system at `Fin (3 * f + 1)`; instance search
-- at this type must find `nsetW` instead, and does.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetW := rfl

-- One simp-lemma list serves every step of the run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

/-- **The configuration**: `ALLSAFE` is `false`, a meta-block's one entry is
the meta-block itself, view `0` (the paper's view 1) has no leader, view `1`
(the paper's view 2) is led by the Byzantine validator 3, and validator 0
leads every later view. -/
def theory : Coda.Theory (Fin 4) (ByzNSet 4) Unit Bool Bool ℕ :=
  ⟨false, fun x _ => x, fun V l => Decidable.decide (V = 1 ∧ l = 3 ∨ 2 ≤ V ∧ l = 0)⟩

/-! ## The states

`st n` is the state at index `n`. The input of the correct validator `s` is
`true` exactly when `s < 2`. A row of view `0` or `1` is set by a step of the
first 90; a row of view `2` by one of steps 87–128; a row of a view `V ≥ 3`
by the period that enters it (at `54 V - 33 + o`, `o ≥ 15`), and a row of a
view `W ≥ 2` that the view change out of `W` sets by the period of `W` (at
`54 W + 21 + o`, `o < 15`). -/

/-- **The state at index `n`**, a closed formula in `n`. -/
def st (n : Nat) : S where
  msg_prepare s V x := Decidable.decide (x = true ∧ s.val = 0 ∧
    (V = 2 ∧ 87 < n ∨ 3 ≤ V ∧ 54 * V < n + 18))
  msg_vote1 s V x := Decidable.decide (s.val < 3 ∧
    (V = 0 ∧ (x = true ↔ s.val < 2) ∧ s.val < n ∨
     V = 2 ∧ x = true ∧ 93 + s.val < n ∨
     3 ≤ V ∧ x = true ∧ 54 * V + s.val < n + 12))
  msg_vote2_lock s V x g := Decidable.decide (x = true ∧ g = true ∧ s.val < 3 ∧
    (V = 2 ∧ 105 + s.val < n ∨ 3 ≤ V ∧ 54 * V + s.val < n))
  msg_vote2_none s V g := Decidable.decide (s.val < 3 ∧
    (V = 0 ∧ (g = true ↔ s.val < 2) ∧ 15 + s.val < n ∨
     V = 1 ∧ g = true ∧ 54 + s.val < n))
  msg_echo s W _ e := Decidable.decide (e = true ∧ s.val < 3 ∧
    (W = 0 ∧ 36 + s.val < n ∨ W = 1 ∧ 75 + s.val < n ∨ 2 ≤ W ∧ 54 * W + 24 + s.val < n))
  local_entered i V := Decidable.decide (i.val < 3 ∧
    (V = 0 ∧ i.val < n ∨ V = 1 ∧ 48 + i.val < n ∨ V = 2 ∧ 87 + i.val < n ∨
     3 ≤ V ∧ 54 * V + i.val < n + 18))
  local_guard i V x := Decidable.decide (i.val < 3 ∧
    (V = 0 ∧ (x = true ↔ i.val < 2) ∧ i.val < n ∨ V = 1 ∧ x = true ∧ 48 + i.val < n ∨
     V = 2 ∧ x = true ∧ 87 + i.val < n ∨ 3 ≤ V ∧ x = true ∧ 54 * V + i.val < n + 18))
  local_decided i x := Decidable.decide (x = true ∧ i.val < 3 ∧ 126 + i.val < n)
  local_stopped _ := false
  rcv_prepare i s V x := Decidable.decide (x = true ∧ s.val = 0 ∧ i.val < 3 ∧
    (V = 2 ∧ 90 + i.val < n ∨ 3 ≤ V ∧ 54 * V + i.val < n + 15))
  rcv_vote1 i s V x := Decidable.decide (i.val < 3 ∧ s.val < 3 ∧
    (V = 0 ∧ (x = true ↔ s.val < 2) ∧ 3 + 3 * i.val + s.val < n ∨
     V = 2 ∧ x = true ∧ 96 + 3 * i.val + s.val < n ∨
     3 ≤ V ∧ x = true ∧ 54 * V + 3 * i.val + s.val < n + 9))
  rcv_vote2_lock i s V x g := Decidable.decide (x = true ∧ g = true ∧ i.val < 3 ∧ s.val < 3 ∧
    (V = 2 ∧ 108 + 3 * i.val + s.val < n ∨ 3 ≤ V ∧ 54 * V + 3 + 3 * i.val + s.val < n))
  rcv_vote2_none i s V g := Decidable.decide (i.val < 3 ∧ s.val < 3 ∧
    (V = 0 ∧ (g = true ↔ s.val < 2) ∧ 18 + 3 * i.val + s.val < n ∨
     V = 1 ∧ g = true ∧ 57 + 3 * i.val + s.val < n))
  rcv_echo i s W _ e := Decidable.decide (e = true ∧ i.val < 3 ∧ s.val < 3 ∧
    (W = 0 ∧ 39 + 3 * i.val + s.val < n ∨ W = 1 ∧ 78 + 3 * i.val + s.val < n ∨
     2 ≤ W ∧ 54 * W + 27 + 3 * i.val + s.val < n))
  rcv_acc_lock i s V x g := Decidable.decide (x = true ∧ g = true ∧ i.val < 3 ∧ s.val < 3 ∧
    (V = 2 ∧ 117 + 3 * i.val + s.val < n ∨ 3 ≤ V ∧ 54 * V + 12 + 3 * i.val + s.val < n))
  rcv_acc_none i s V g := Decidable.decide (i.val < 3 ∧ s.val < 3 ∧
    (V = 0 ∧ (g = true ↔ s.val < 2) ∧ 27 + 3 * i.val + s.val < n ∨
     V = 1 ∧ g = true ∧ 66 + 3 * i.val + s.val < n))
  env_timer i W := Decidable.decide (i.val < 3 ∧
    (W = 0 ∧ 12 + i.val < n ∨ W = 1 ∧ 51 + i.val < n ∨ 2 ≤ W ∧ 54 * W + 21 + i.val < n))
  aux_input i x := Decidable.decide ((x = true ↔ i.val < 2) ∧ i.val < 3 ∧ i.val < n)
  aux_inp i _ E := Decidable.decide ((E = true ↔ i.val < 2) ∧ i.val < 3 ∧ i.val < n)
  aux_echoed W _ e := Decidable.decide (e = true ∧
    (W = 0 ∧ 36 < n ∨ W = 1 ∧ 75 < n ∨ 2 ≤ W ∧ 54 * W + 24 < n))
  aux_vote1ed V x := Decidable.decide (
    V = 0 ∧ (x = true ∧ 0 < n ∨ x = false ∧ 2 < n) ∨
    V = 2 ∧ x = true ∧ 93 < n ∨ 3 ≤ V ∧ x = true ∧ 54 * V < n + 12)
  aux_guarded V x := Decidable.decide (
    V = 0 ∧ (x = true ∧ 0 < n ∨ x = false ∧ 2 < n) ∨ V = 1 ∧ x = true ∧ 48 < n ∨
    V = 2 ∧ x = true ∧ 87 < n ∨ 3 ≤ V ∧ x = true ∧ 54 * V < n + 18)
  aux_v2 s V := Decidable.decide (s.val < 3 ∧
    (V = 0 ∧ 15 + s.val < n ∨ V = 1 ∧ 54 + s.val < n ∨ V = 2 ∧ 105 + s.val < n ∨
     3 ≤ V ∧ 54 * V + s.val < n))
  aux_v2lock s V x := Decidable.decide (x = true ∧ s.val < 3 ∧
    (V = 2 ∧ 105 + s.val < n ∨ 3 ≤ V ∧ 54 * V + s.val < n))
  aux_decided V x := Decidable.decide (x = true ∧ V = 2 ∧ 126 < n)
  aux_anydecided x := Decidable.decide (x = true ∧ 126 < n)

/-! ## The labels and the clock -/

/-- **The first 129 steps**: view 1 without a decision, the two view changes,
and view 3 to everyone's decision. -/
def firstLabel : Nat → L
  | 0 => .start 0 true
  | 1 => .start 1 true
  | 2 => .start 2 false
  | 3 => .recv_vote1 0 0 0 true
  | 4 => .recv_vote1 0 1 0 true
  | 5 => .recv_vote1 0 2 0 false
  | 6 => .recv_vote1 1 0 0 true
  | 7 => .recv_vote1 1 1 0 true
  | 8 => .recv_vote1 1 2 0 false
  | 9 => .recv_vote1 2 0 0 true
  | 10 => .recv_vote1 2 1 0 true
  | 11 => .recv_vote1 2 2 0 false
  | 12 => .expire_timer 0 0
  | 13 => .expire_timer 1 0
  | 14 => .expire_timer 2 0
  | 15 => .timeout 0 0 true
  | 16 => .timeout 1 0 true
  | 17 => .timeout 2 0 false
  | 18 => .recv_vote2_none 0 0 0 true
  | 19 => .recv_vote2_none 0 1 0 true
  | 20 => .recv_vote2_none 0 2 0 false
  | 21 => .recv_vote2_none 1 0 0 true
  | 22 => .recv_vote2_none 1 1 0 true
  | 23 => .recv_vote2_none 1 2 0 false
  | 24 => .recv_vote2_none 2 0 0 true
  | 25 => .recv_vote2_none 2 1 0 true
  | 26 => .recv_vote2_none 2 2 0 false
  | 27 => .accept_none 0 0 0 true
  | 28 => .accept_none 0 1 0 true
  | 29 => .accept_none 0 2 0 false
  | 30 => .accept_none 1 0 0 true
  | 31 => .accept_none 1 1 0 true
  | 32 => .accept_none 1 2 0 false
  | 33 => .accept_none 2 0 0 true
  | 34 => .accept_none 2 1 0 true
  | 35 => .accept_none 2 2 0 false
  | 36 => .vc_guard 0 0 Q () true
  | 37 => .vc_guard 1 0 Q () true
  | 38 => .vc_guard 2 0 Q () true
  | 39 => .recv_echo 0 0 0 () true
  | 40 => .recv_echo 0 1 0 () true
  | 41 => .recv_echo 0 2 0 () true
  | 42 => .recv_echo 1 0 0 () true
  | 43 => .recv_echo 1 1 0 () true
  | 44 => .recv_echo 1 2 0 () true
  | 45 => .recv_echo 2 0 0 () true
  | 46 => .recv_echo 2 1 0 () true
  | 47 => .recv_echo 2 2 0 () true
  | 48 => .enter_next 0 0 1 true
  | 49 => .enter_next 1 0 1 true
  | 50 => .enter_next 2 0 1 true
  | 51 => .expire_timer 0 1
  | 52 => .expire_timer 1 1
  | 53 => .expire_timer 2 1
  | 54 => .timeout 0 1 true
  | 55 => .timeout 1 1 true
  | 56 => .timeout 2 1 true
  | 57 => .recv_vote2_none 0 0 1 true
  | 58 => .recv_vote2_none 0 1 1 true
  | 59 => .recv_vote2_none 0 2 1 true
  | 60 => .recv_vote2_none 1 0 1 true
  | 61 => .recv_vote2_none 1 1 1 true
  | 62 => .recv_vote2_none 1 2 1 true
  | 63 => .recv_vote2_none 2 0 1 true
  | 64 => .recv_vote2_none 2 1 1 true
  | 65 => .recv_vote2_none 2 2 1 true
  | 66 => .accept_none 0 0 1 true
  | 67 => .accept_none 0 1 1 true
  | 68 => .accept_none 0 2 1 true
  | 69 => .accept_none 1 0 1 true
  | 70 => .accept_none 1 1 1 true
  | 71 => .accept_none 1 2 1 true
  | 72 => .accept_none 2 0 1 true
  | 73 => .accept_none 2 1 1 true
  | 74 => .accept_none 2 2 1 true
  | 75 => .vc_guard 0 1 Q () true
  | 76 => .vc_guard 1 1 Q () true
  | 77 => .vc_guard 2 1 Q () true
  | 78 => .recv_echo 0 0 1 () true
  | 79 => .recv_echo 0 1 1 () true
  | 80 => .recv_echo 0 2 1 () true
  | 81 => .recv_echo 1 0 1 () true
  | 82 => .recv_echo 1 1 1 () true
  | 83 => .recv_echo 1 2 1 () true
  | 84 => .recv_echo 2 0 1 () true
  | 85 => .recv_echo 2 1 1 () true
  | 86 => .recv_echo 2 2 1 () true
  | 87 => .enter_next 0 1 2 true
  | 88 => .enter_next 1 1 2 true
  | 89 => .enter_next 2 1 2 true
  | 90 => .recv_prepare 0 0 2 true
  | 91 => .recv_prepare 1 0 2 true
  | 92 => .recv_prepare 2 0 2 true
  | 93 => .vote1 0 2 true
  | 94 => .vote1 1 2 true
  | 95 => .vote1 2 2 true
  | 96 => .recv_vote1 0 0 2 true
  | 97 => .recv_vote1 0 1 2 true
  | 98 => .recv_vote1 0 2 2 true
  | 99 => .recv_vote1 1 0 2 true
  | 100 => .recv_vote1 1 1 2 true
  | 101 => .recv_vote1 1 2 2 true
  | 102 => .recv_vote1 2 0 2 true
  | 103 => .recv_vote1 2 1 2 true
  | 104 => .recv_vote1 2 2 2 true
  | 105 => .lock 0 2 true true
  | 106 => .lock 1 2 true true
  | 107 => .lock 2 2 true true
  | 108 => .recv_vote2_lock 0 0 2 true true
  | 109 => .recv_vote2_lock 0 1 2 true true
  | 110 => .recv_vote2_lock 0 2 2 true true
  | 111 => .recv_vote2_lock 1 0 2 true true
  | 112 => .recv_vote2_lock 1 1 2 true true
  | 113 => .recv_vote2_lock 1 2 2 true true
  | 114 => .recv_vote2_lock 2 0 2 true true
  | 115 => .recv_vote2_lock 2 1 2 true true
  | 116 => .recv_vote2_lock 2 2 2 true true
  | 117 => .accept_lock 0 0 2 true true
  | 118 => .accept_lock 0 1 2 true true
  | 119 => .accept_lock 0 2 2 true true
  | 120 => .accept_lock 1 0 2 true true
  | 121 => .accept_lock 1 1 2 true true
  | 122 => .accept_lock 1 2 2 true true
  | 123 => .accept_lock 2 0 2 true true
  | 124 => .accept_lock 2 1 2 true true
  | 125 => .accept_lock 2 2 2 true true
  | 126 => .decide 0 2 true
  | 127 => .decide 1 2 true
  | _ => .decide 2 2 true

/-- **The labelling**: the first 129 steps, then one period per view from
view `2` on. -/
def lbl (n : Nat) : L :=
  if n < 129 then firstLabel n else periodLabel ((n - 21) / 54) ((n - 21) % 54)

/-- **The clock**: 0 up to index 12, 5 up to index 51, 10 up to index 129,
then `5 (W + 1)` from the second state of the period of view `W` to its
last. -/
def clk (n : Nat) : ℕ :=
  if n ≤ 12 then 0 else if n ≤ 51 then 5 else if n ≤ 129 then 10 else 5 * ((n - 22) / 54 + 1)

/-! ## The steps -/

/-- Normalise `decide`d facts over this instance to linear arithmetic. -/
scoped macro "vc_norm" : tactic =>
  `(tactic| (
    try dsimp +instances only [nsetW, byzNodeSetFinGen, QuantumCadence.natViewOrder]
    try simp only [← Bool.decide_and, ← Bool.decide_or, ← decide_not, decide_eq_decide, decide_eq_true_eq,
      Bool.not_eq_true, decide_eq_false_iff_not, Fin.ext_iff, List.mem_cons, List.mem_nil_iff,
      List.length_cons, List.length_nil, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Fin.val_zero,
      exists_eq_left, exists_const, and_true, true_and, or_false, Bool.false_eq_true,
      true_iff, false_iff, iff_true, iff_false]))

/-- A supermajority or `f+1` set of correct validators (`l`), whose members
all meet a goal that is linear arithmetic over their index. -/
scoped macro "vc_quorum" l:term : tactic =>
  `(tactic| exact ⟨$l, by decide, by decide, fun S hS => by
      simp only [List.mem_cons, List.mem_nil_iff, Fin.ext_iff, Fin.val_zero,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, or_false] at hS
      first | omega | (refine ⟨true, ?_⟩; omega)⟩)

/-- Close one conjunct: trivially, by arithmetic, or by a set of correct
validators. -/
scoped macro "vc_leaf" : tactic =>
  `(tactic| first | trivial | omega | vc_quorum [0, 1, 2] | vc_quorum [0, 1])

/-- Evaluate the values of `Fin` literals. -/
scoped macro "vc_fin" : tactic =>
  `(tactic| (try simp only [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.zero_mod]))

/-- Split a goal into its conjuncts and close each, an existential by the
witness `0`, `1`, `2` or `t`. -/
scoped macro "vc_close" t:term : tactic =>
  `(tactic| (and_intros <;> intros <;> first
    | vc_leaf
    | (refine ⟨0, ?_⟩; vc_fin; and_intros <;> intros <;> vc_leaf)
    | (refine ⟨1, ?_⟩; and_intros <;> intros <;> vc_leaf)
    | (refine ⟨2, ?_⟩; and_intros <;> intros <;> vc_leaf)
    | (refine ⟨$t, ?_⟩; and_intros <;> intros <;> vc_leaf)))

/-- Expose a transition's guards and update, evaluated at `st`. -/
scoped macro "vc_expose" : tactic =>
  `(tactic| (
    simp only [sys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp]
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.sent_vote2,
      Coda.justified, Coda.lock_set, Coda.none_set, Coda.guards_share,
      Veil.FieldRepresentation.get, st, theory, Q, Coda.State.mk.injEq, funext_iff]))

/-- Evaluate `lbl` at a literal index to the label it names. -/
scoped macro "vc_label" : tactic =>
  `(tactic| simp only [lbl, firstLabel, Nat.reduceLT, Nat.reduceSub,
    Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff,
    OfNat.ofNat_ne_zero, one_ne_zero, reduceCtorEq])

end Coda.ViewChangeWitness
