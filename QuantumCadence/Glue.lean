import Veil
import QuantumCadence.Tooling
import QuantumCadence.SlotInterfaces

/-! # Glue — the gate and one slot consensus per slot

The Veil model of the *glue* of Quantum Cadence on a fixed schedule: the
layer that wires the orchestrator (the gate, [Gate.lean](Gate.lean)) and
one slot-consensus instance per slot (Quantum Chorus with its fallback
consensus) into one protocol, and keeps each validator's log. The paper has
no algorithm for it; its rules are those of the fixed-schedule proposal
([FixedSchedule.md](../docs/FixedSchedule.md) §2.3), for a correct validator
and a slot `s` with instance `S[s]`:

* **on `open(s)`**: call `S[s].participate()`, or `S[s].propose(P)` if the
  validator is a proposer of `s` (`on_open`, `on_propose`);
* **when the deadline of `s` passes and `s` is not opened**: call
  `S[s].decline()` (`on_deadline`);
* **when `S[s]` has finalized a meta-block**, opened or not: append it to
  the log, once the meta-blocks of all smaller slots are appended
  (`append`);
* **when `S[s]` has halted and `s` is opened**: call `complete(s)` at the
  orchestrator (`on_halt`).

There is no `abandon`: halting ends a validator's part in an instance.

This is a **model file**: it declares the state, the actions and the
properties, and persists the statement of every verification condition. The
proofs are in one file per action under [Glue/Proofs](Glue/Proofs),
composed by [Glue/Certify.lean](Glue/Certify.lean), which ends in the
`#veil_status Glue` pin. [Composed/System.lean](Composed/System.lean)
instantiates the properties at the gate and at Quantum Chorus over Coda.

## Against the contracts alone

The orchestrator and the slot consensus enter as class constraints, the
contracts `OrchestratorSafety` and `SlotConsensusSafety`
([SlotInterfaces.lean](SlotInterfaces.lean)), over abstract state types
`ostate` and `scstate`. The glue holds the orchestrator's state (`os`) and
one slot-consensus state per slot (`sc_state s`), and reads them only
through the contracts' observables. Every property below therefore holds
for every orchestrator and every slot consensus that meet the contracts;
the contracts' properties are the classes' fields, which Veil hands to the
solver, and no guard restates one. One invariant has the form of a field:
`finalized_agreement` is the slot consensus's agreement at the states the
glue holds, proven from the field like every other invariant here, not
assumed.

## How the sub-protocols appear

* An **internal step** (`orch_step`, `sc_step s`) moves a sub-protocol's
  state by any internal transition its contract allows: the module running
  in the background, which is where an instance finalizes and halts and
  the gate opens slots.
* The glue's **inputs** to a sub-protocol are its input transitions, driven
  by the handlers: `on_open` gives `participate`, `on_propose` gives
  `propose`, `on_deadline` gives `decline`, `on_halt` gives the gate's
  `complete`. The records of the inputs are the sub-protocols' own
  (`participating`, `declined`, `completed` below read them), so there is no
  glue-side copy that could disagree with what the instance received.

The paper's handlers run atomically *upon* their event; here the event is
an internal step and the handler a later, separate action. That admits more
behaviours (a handler may run late), so every safety property here holds of
the atomic rules too. It is also why a slot that a validator halted in while
it had only declined is opened, participated in and completed by separate
steps in any order the guards allow
([FixedSchedule.md](../docs/FixedSchedule.md) §8).

## The properties

* **`log_agreement`** — two correct validators never append different
  meta-blocks for the same slot: from the slot consensus's agreement;
* **`log_gapless`** — a correct validator's log has no gap: below an
  appended slot every slot is appended, from `append`'s guard;
* **`bounded_concurrency_interval`** — a correct validator participates in
  an instance it has not halted in only while the slot is opened and not
  completed. With the gate's own invariant (an opened slot has every slot
  `B` below it completed) this bounds the open instances by `B`
  ([Composed/System.lean](Composed/System.lean)).

The positional form of log safety, over a validator's log as a list, is
plain Lean ([Glue/Log.lean](Glue/Log.lean)).

## Validators

The glue has no message: validators interact only inside the two
sub-protocols. A correct validator's handler reads its own rows, the
sub-protocols' observables at its own index, the slot's deadline marker
(`deadline_passed`, a reading of the clock, which every validator has), and
the configuration (`is_proposer`, the slot order); it writes its own rows
and the sub-protocols' states through an input at its own index. The two
internal steps read and write their sub-protocol's state only, through the
contract's `step`. [scripts/locality.py](../scripts/locality.py) checks
these rules (Design §3.2). A Byzantine validator has no action, and the
contracts constrain only correct validators' observables. The fault pattern
is the quorum system's `is_byz`, shared by the gate and the slot consensus;
the glue uses no quorum. -/

veil module Glue

/-! ## Sorts and configuration -/

/-- The validators. -/
type node
/-- Sets of validators. The glue uses none; the sort comes with the quorum
system, whose `is_byz` is the fault pattern. -/
type nodeset
/-- Slot identifiers, totally ordered. -/
type slot
/-- A proposer's proposal: in Quantum Cadence, the Merkle root of its
encoded proposal. -/
type proposal
/-- A meta-block, as a slot-consensus instance finalizes it. -/
type mb
/-- Time. The glue never reads it: the orchestrator's contract speaks of
the slots' starting times. -/
type time
/-- The states of the orchestrator. -/
type ostate
/-- The states of a slot-consensus instance. -/
type scstate

/-- The fault pattern: `is_byz i` says validator `i` is Byzantine. It is the
quorum system's, as in the gate and the consensus models; the glue reads no
quorum predicate. -/
instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
/-- Slots are totally ordered. -/
instantiate slot_ord : TotalOrder slot
/-- Time is totally ordered. -/
instantiate time_ord : TotalOrder time
/-- **The orchestrator**: any implementation of the contract
`OrchestratorSafety` ([SlotInterfaces.lean](SlotInterfaces.lean)). -/
instantiate orch : OrchestratorSafety node slot ostate time (fun n => nset.is_byz n)
/-- **The slot consensus**: any implementation of the contract
`SlotConsensusSafety` ([SlotInterfaces.lean](SlotInterfaces.lean)). -/
instantiate sc : SlotConsensusSafety slot node proposal mb scstate (fun n => nset.is_byz n)

/-- `i` is a proposer of slot `s`. -/
immutable relation is_proposer (i : node) (s : slot)
/-- The orchestrator's initial state. -/
immutable individual orch_init_state : ostate
/-- The initial state of each slot's instance. -/
immutable function sc_init_state : slot → scstate

/-! ## State -/

/-- The orchestrator's state, changed only through its contract. -/
individual os : ostate
/-- The state of slot `s`'s instance, changed only through its contract. -/
function sc_state (s : slot) : scstate
/-- `i`'s log holds the meta-block `x` for slot `s`. -/
relation local_appended (i : node) (s : slot) (x : mb)

#gen_state

/-! ## Assumptions on the configuration -/

/-- The orchestrator starts in an initial state of its contract. -/
assumption [orch_init] orch.init orch_init_state
/-- Every slot's instance starts in an initial state of its contract. -/
assumption [sc_init] ∀ (S : slot), sc.init (sc_init_state S)
/-- The instance held for slot `s` is the instance for `s`: its state is
tagged `s`. -/
assumption [sc_tag_init] ∀ (S : slot), sc.tag (sc_init_state S) = S

/-! ## The sub-protocols' observables -/

/-- The orchestrator has output `open(s)` at `i`. -/
ghost relation opened (i : node) (s : slot) := orch.opened os i s
/-- `i` has given the orchestrator `complete(s)`: the orchestrator's record. -/
ghost relation completed (i : node) (s : slot) := orch.completed os i s
/-- `i` participates in slot `s`'s instance: the instance's record of
`participate()` or `propose(P)`. -/
ghost relation participating (i : node) (s : slot) := sc.participating (sc_state s) i
/-- `i` has declined slot `s`: the instance's record of `decline()`. -/
ghost relation declined (i : node) (s : slot) := sc.declined (sc_state s) i
/-- `i` has proposed in slot `s`: the instance's record of `propose(P)`. -/
ghost relation proposed (i : node) (s : slot) := ∃ (p : proposal), sc.proposed (sc_state s) i p
/-- `i` has halted in slot `s`. -/
ghost relation halted (i : node) (s : slot) := sc.halted (sc_state s) i
/-- `i` has finalized `x` in slot `s`. -/
ghost relation finalized (i : node) (s : slot) (x : mb) := sc.finalized (sc_state s) i x

/-! ## Initial state -/

/-- The sub-protocols in their initial states; every log empty. -/
after_init {
  os := orch_init_state
  sc_state S := sc_init_state S
  local_appended I S X := false
}

/-! ## The sub-protocols' internal steps -/

/-- An internal step of the orchestrator: any step its contract allows. -/
action orch_step (n : ostate) {
  require orch.step os n
  os := n
}

/-- An internal step of slot `s`'s instance: any step its contract
allows. -/
action sc_step (s : slot) (n : scstate) {
  require sc.step (sc_state s) n
  sc_state s := n
}

/-! ## The handlers -/

/-- **On `open(s)`**, for a validator that is not a proposer of `s`: call
`S[s].participate()`. Once. -/
action on_open (i : node) (s : slot) (n : scstate) {
  require ¬ is_byz i
  require opened i s
  require ¬ is_proposer i s
  require ¬ participating i s
  require sc.participate (sc_state s) i n
  sc_state s := n
}

/-- **On `open(s)`**, for a proposer of `s`: call `S[s].propose(p)`, which
starts its participation and submits its proposal `p`. Once. -/
action on_propose (i : node) (s : slot) (p : proposal) (n : scstate) {
  require ¬ is_byz i
  require opened i s
  require is_proposer i s
  require ¬ participating i s
  require sc.propose (sc_state s) i p n
  sc_state s := n
}

/-- **When the deadline of `s` has passed and `s` is not opened**: call
`S[s].decline()`. A decline does not wait for the gate. Once. -/
action on_deadline (i : node) (s : slot) (n : scstate) {
  require ¬ is_byz i
  require ¬ opened i s
  require sc.deadline_passed (sc_state s)
  require ¬ declined i s
  require sc.decline (sc_state s) i n
  sc_state s := n
}

/-- **When `S[s]` has halted and `s` is opened**: call `complete(s)` at the
orchestrator. Once. -/
action on_halt (i : node) (s : slot) (n : ostate) {
  require ¬ is_byz i
  require opened i s
  require halted i s
  require ¬ completed i s
  require orch.complete os i s n
  os := n
}

/-- **When `S[s]` has finalized `x`**, opened or not: append `x` to the log
for slot `s`, once every smaller slot is appended. Once per slot. -/
action append (i : node) (s : slot) (x : mb) {
  require ¬ is_byz i
  require finalized i s x
  require ∀ (X : mb), ¬ local_appended i s X
  require ∀ (S0 : slot), slot_ord.le S0 s ∧ S0 ≠ s → ∃ (X : mb), local_appended i S0 X
  local_appended i s x := true
}

/-! ## Safety properties -/

/-- **Logs agree slot by slot**: two correct validators never append
different meta-blocks for the same slot. -/
safety [log_agreement]
  ∀ (I J : node) (S : slot) (X Y : mb),
    ¬ is_byz I ∧ ¬ is_byz J ∧ local_appended I S X ∧ local_appended J S Y → X = Y

/-- **A log has no gap**: below a slot a correct validator has appended,
it has appended every slot. -/
safety [log_gapless]
  ∀ (I : node) (S S0 : slot) (X : mb),
    ¬ is_byz I ∧ local_appended I S X ∧ slot_ord.le S0 S ∧ S0 ≠ S →
      ∃ (Y : mb), local_appended I S0 Y

/-- **Open instances are opened and not completed**: a correct validator
that participates in an instance it has not halted in has opened the slot
and not completed it. -/
safety [bounded_concurrency_interval]
  ∀ (I : node) (S : slot),
    ¬ is_byz I ∧ participating I S ∧ ¬ halted I S → opened I S ∧ ¬ completed I S

/-! ## Invariants -/

/-- The orchestrator's state is a reachable state of its contract. -/
invariant [orch_reachable] orch.reachable os

/-- Every slot's state is a reachable state of its contract. -/
invariant [sc_reachable] ∀ (S : slot), sc.reachable (sc_state S)

/-- The instance held for slot `s` is tagged `s`. -/
invariant [sc_tagged] ∀ (S : slot), sc.tag (sc_state S) = S

/-- The slot consensus's agreement at every slot's state. -/
invariant [finalized_agreement]
  ∀ (I J : node) (S : slot) (X Y : mb),
    ¬ is_byz I ∧ ¬ is_byz J ∧ finalized I S X ∧ finalized J S Y → X = Y

/-- An appended meta-block is finalized by its instance. -/
invariant [appended_finalized]
  ∀ (I : node) (S : slot) (X : mb),
    ¬ is_byz I ∧ local_appended I S X → finalized I S X

/-- A correct validator participates only in instances of slots it has
opened: `participate` and `propose` are given on `open(s)` only. -/
invariant [participating_opened]
  ∀ (I : node) (S : slot), ¬ is_byz I ∧ participating I S → opened I S

/-- A correct validator completes only slots it has halted in. -/
invariant [completed_halted]
  ∀ (I : node) (S : slot), ¬ is_byz I ∧ completed I S → halted I S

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
asserted state: the solver constructs an orchestrator and a slot consensus
that meet the contracts. `sat` verdicts are trusted: a wrong one could only
make a non-vacuity check vacuous, never a safety claim wrong. -/

-- Traces come last: no `set_option … in` may follow a trace block.

-- A slot opened, participated in, halted in, completed and appended.
sat trace [completed_appended] {
  orch_step
  on_open
  sc_step
  on_halt
  append
  assert (∃ i s x, ¬ is_byz i ∧ participating i s ∧ completed i s ∧ local_appended i s x)
}

-- A slot opened by a proposer, which proposes.
sat trace [proposed_reachable] {
  orch_step
  on_propose
  assert (∃ i s, ¬ is_byz i ∧ participating i s ∧ proposed i s)
}

-- A slot declined, halted in while only declined, then opened, completed,
-- participated in and appended.
sat trace [declined_then_opened] {
  sc_step
  on_deadline
  sc_step
  orch_step
  on_halt
  on_open
  append
  assert (∃ i s x, ¬ is_byz i ∧ declined i s ∧ participating i s ∧ completed i s ∧
    local_appended i s x)
}

end Glue
