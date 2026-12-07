import Veil
import QuantumCadence.Tooling

/-! # Gate — the orchestrator of Quantum Cadence on a fixed schedule

The Veil model of the *gate*, the orchestrator that opens the slots of
Quantum Cadence on a fixed slot schedule. It takes the place of the
Conductor that Section 6 (`sec:conductor`) outlines: it has no windows and
no agreement on a core set, and it skips no slot. The rule is the one of the
fixed-schedule proposal, carried over from the Cadence verification project;
the working notes [FixedSchedulePortNotes.md](../docs/dev/FixedSchedulePortNotes.md)
§4 record the port.

This is a **model file**: it declares the state, the actions and the
properties, and persists the statement of every verification condition. The
proofs are in one file per action under [Gate/Proofs](Gate/Proofs), composed
by [Gate/Certify.lean](Gate/Certify.lean), which ends in the
`#veil_status Gate` pin. The contract instance (`Gate ⊨ OrchestratorSafety`,
[SlotInterfaces.lean](SlotInterfaces.lean)) is
[Gate/Compose.lean](Gate/Compose.lean).

## The rule

One parameter, `B ≥ 1`. A correct validator opens slot `s` at the first time
at which all three hold:

* the time is at least the slot's starting time `D_s − Δ`;
* it has opened every smaller slot;
* it has completed every slot `s'` with `s' + B ≤ s`.

In Quantum Cadence a validator *completes* a slot when it halts in it
(Section 6 (`sec:conductor`), "Completion at halting"): halting, not
finalizing, is the event whose timing after GST is bounded (Section 4.1
(`sec:qv:description`), the halting rule). The model does not know what
completing is: `complete_slot` is the caller's input, and only opened slots
are completed.

The model's slot order has no arithmetic, so the third condition reads an
immutable relation: `behind s' s` stands for `s' + B ≤ s`. The three
conditions are `open_slot`'s three guards, in this order.

## The properties

* **no slot is skipped** — `safety [opened_prefix_closed]`: a correct
  validator that has opened a slot has opened every smaller one;
* **no opening before the starting time** — `safety [opened_after_start]`;
* **the gate** — `safety [gate_completed]`: a correct validator that has
  opened a slot has completed every slot behind it. Under the reading
  `s' + B ≤ s` the opened slots that are not completed lie among the `B`
  largest opened ones (the timed layer counts them,
  [Gate/Boundedness.lean](Gate/Boundedness.lean));
* **only opened slots are completed** — `invariant [completed_opened]`,
  enforced by `complete_slot`'s guard.

The properties hold for every relation `behind`: none of them needs a fact
about its shape, so the model assumes none. The count `B`, and the timed
claims, need arithmetic on slots: they are claims about the model at
`slot := ℕ`, where `behind s' s` is `s' + B ≤ s`
([Gate/Schedule.lean](Gate/Schedule.lean)).

## Timing

The rule opens a slot at the *first* time its three conditions hold. Veil
actions fire nondeterministically, so the model admits more behaviours: an
enabled opening may stay unfired while the clock advances. Safety is
unaffected, since every property above holds under arbitrary delay. That an
opening is not late is a premise on timed runs, (L-eager) of the gate
([Gate/Schedule.lean](Gate/Schedule.lean)), as for the rules of the two
consensus models: `open_slot` is the gate's one rule action. The clock
(`now`, advanced by `tick`) exists to make the first guard expressible.

## Validators

The gate has no message: its inputs are a validator's own completions and
the clock. A correct validator's actions read only its own rows
(`local_opened`, `local_completed`), the clock and the configuration
(`start_time`, `behind`, the slot order), and write only its own rows; the
environment's `tick` reads and writes the clock only.
[scripts/locality.py](../scripts/locality.py) checks these rules (Design
§3.2). A Byzantine validator has no action and no property constrains one.
The fault pattern is the one of the quorum system, `is_byz`, as in the two
consensus models; the gate uses no quorum. -/

veil module Gate

/-! ## Sorts and configuration -/

/-- The validators. -/
type node
/-- Sets of validators. The gate uses none; the sort comes with the quorum
system, whose `is_byz` is the fault pattern. -/
type nodeset
/-- Slot identifiers, totally ordered. No arithmetic: "the slot `B` below" is
the immutable relation `behind`. -/
type slot
/-- Time. -/
type time

/-- The fault pattern: `is_byz i` says validator `i` is Byzantine. It is the
quorum system's, as in the two consensus models; the gate reads no quorum
predicate. -/
instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
/-- Slots are totally ordered. -/
instantiate slot_ord : TotalOrder slot
/-- Time is totally ordered. -/
instantiate time_ord : TotalOrder time

/-- The slot's starting time `D_s − Δ`: its deadline minus the delay bound
("we call `D − Δ` the slot's starting time", Section 3 (`sec:model`)). The
schedule is fixed: nothing in the protocol moves it. -/
immutable function start_time : slot → time
/-- **The gate relation.** `behind s0 s` says that `s0` is at least `B` slots
below `s`: it stands for `s0 + B ≤ s`, with `B ≥ 1` the rule's one
parameter. A validator opens `s` only once it has completed every slot
behind `s`.

The model assumes nothing about the relation: every property below holds
for every gate. The timed layer fixes it to the reading `s0 + B ≤ s` at
`slot := ℕ` (`Gate.GateWidth`). -/
immutable relation behind (s0 : slot) (s : slot)
/-- The clock's initial value. No property of the model reads it. -/
immutable individual genesis_time : time

/-! ## State -/

/-- Global time ("validators have synchronized clocks", Section 3
(`sec:model`)). -/
individual now : time

/-- `i` has opened slot `s`: the orchestrator's output `open(s)` at `i`. -/
relation local_opened (i : node) (s : slot)
/-- `i` has completed slot `s`: the caller's input `complete(s)` at `i`. In
Quantum Cadence the caller completes a slot when `i` halts in it (Section 6
(`sec:conductor`), "Completion at halting"). -/
relation local_completed (i : node) (s : slot)

#gen_state

/-- The clock starts at `genesis_time`; nothing is opened or completed. -/
after_init {
  now := genesis_time
  local_opened I S := false
  local_completed I S := false
}

/-! ## Environment -/

/-- Time advances. -/
action tick (t : time) {
  require time_ord.le now t
  now := t
}

/-! ## Opening a slot -/

/-- **Opening a slot**: the output `open(s)` at correct validator `i`, at
most once, under the rule's three conditions, each read off `i`'s own state
and the clock:

* the time is at least the slot's starting time;
* `i` has opened every smaller slot;
* `i` has completed every slot behind `s`, the slots `s'` with
  `s' + B ≤ s`. -/
action open_slot (i : node) (s : slot) {
  require ¬ is_byz i
  -- At most once.
  require ¬ local_opened i s
  -- (a) Not before the slot's starting time.
  require time_ord.le (start_time s) now
  -- (b) Every smaller slot is opened.
  require ∀ (S0 : slot), slot_ord.le S0 s ∧ S0 ≠ s → local_opened i S0
  -- (c) The gate: every slot behind `s` is completed.
  require ∀ (S0 : slot), behind S0 s → local_completed i S0
  local_opened i s := true
}

/-! ## The caller's input -/

/-- **Completing a slot**: the input `complete(s)` at correct validator `i`.
In Quantum Cadence the caller gives it when `i` has halted in slot `s`
(Section 6 (`sec:conductor`), "Completion at halting"), and only for a slot
`i` has opened. Asynchronous and unforced; each slot at most once. -/
action complete_slot (i : node) (s : slot) {
  require ¬ is_byz i
  require local_opened i s
  require ¬ local_completed i s
  local_completed i s := true
}

/-! ## Safety properties -/

/-- **No slot is skipped**: the slots a correct validator has opened are
closed downwards. Whoever has opened a slot has opened every smaller one. -/
safety [opened_prefix_closed]
  ∀ (I : node) (S S0 : slot),
    ¬ is_byz I ∧ local_opened I S ∧ slot_ord.le S0 S → local_opened I S0

/-- **No slot is opened before its starting time.** -/
safety [opened_after_start]
  ∀ (I : node) (S : slot),
    ¬ is_byz I ∧ local_opened I S → time_ord.le (start_time S) now

/-- **The gate**: a correct validator that has opened a slot has completed
every slot behind it. Read from the other side: a slot that is opened and
not completed is behind no opened slot, which under the reading
`s' + B ≤ s` bounds the number of opened slots that are not completed by
`B`. -/
safety [gate_completed]
  ∀ (I : node) (S S0 : slot),
    ¬ is_byz I ∧ local_opened I S ∧ behind S0 S → local_completed I S0

/-! ## Invariants -/

/-- Only opened slots are completed: `complete_slot`'s guard. -/
invariant [completed_opened]
  ∀ (I : node) (S : slot),
    ¬ is_byz I ∧ local_completed I S → local_opened I S

/- Proof reconstruction on: captured at `#gen_spec` for the background
`doesNotThrow` checks this file runs. The proof files set it themselves. -/
set_option veil.smt.trust false

/- The VC registry: `#gen_spec` persists the statement of every verification
condition, which the proof files read back. -/
set_option veil.gen.vcRegistry true

/- Proof cache (`.lake/build/veilcache/`), captured at `#gen_spec`. Every
hit is kernel-checked. -/
set_option veil.cache.proofs true

/- Solver budget, captured at `#gen_spec` (CLAUDE.md, Build). -/
set_option veil.smt.timeout 180

#gen_spec

/-! ## Non-vacuity

Each trace is a run of the model, found by the solver, that reaches the
asserted state, so the guards it passes through can be satisfied. `sat`
verdicts are trusted: a wrong one could only make a non-vacuity check
vacuous, never a safety claim wrong. -/

-- Traces come last: no `set_option … in` may follow a trace block.

-- A slot opened through a gate that is not empty: a slot behind it was
-- opened and completed first.
sat trace [gate_passed] {
  open_slot
  complete_slot
  open_slot
  assert (∃ i s0 s, ¬ is_byz i ∧ behind s0 s ∧ local_completed i s0 ∧ local_opened i s)
}

-- A slot opened and completed by a correct validator.
sat trace [completed_reachable] {
  any 2 actions
  assert (∃ i s, ¬ is_byz i ∧ local_opened i s ∧ local_completed i s)
}

end Gate
