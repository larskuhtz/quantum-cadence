import QuantumCadence.Interfaces

/-! # The module contracts above one slot: the orchestrator

The contract between the orchestrator, which opens slots, and its caller,
which completes them, as Lean type classes. The paper outlines the
orchestrator of Quantum Cadence, the Conductor, in Section 6
(`sec:conductor`) and specifies it no further; the contract here is the one
of the fixed-schedule proposal, carried over from the Cadence verification
project, where it states the orchestrator module of the Cadence paper with
the fixed schedule's changes. Its implementation is the gate
([Gate.lean](Gate.lean)); the working notes
[FixedSchedulePortNotes.md](../docs/dev/FixedSchedulePortNotes.md) §4
record the port.

This file is apart from [Interfaces.lean](Interfaces.lean), which the model
of Quantum Chorus imports: an edit here re-checks neither consensus model.

## The shape

As for the fallback consensus ([Interfaces.lean](Interfaces.lean)): a
state-level fragment over the shared `TransitionSystemSafety` skeleton, every
field first-order (`OrchestratorSafety`). The fault pattern `byz` is a
parameter, and every property speaks of correct validators only.

## Obligations of `OrchestratorSafety`

Interface: input `complete(s)`, output `open(s)`. On a fixed schedule no slot
is skipped: a correct validator opens every slot, in slot order.

* **`opened_mono`** — an `open(s)` output stands, so the event happens at
  most once per validator and slot;
* **`integrity_timing`** — no slot is opened before its starting time;
* **`monotonicity`** — a correct validator opens slots in increasing order;
* **`no_skip`** — a correct validator that has opened a slot has opened every
  smaller one. The open-prefix agreement of correct validators is a theorem
  of the class (`OrchestratorSafety.open_prefix_agreement`);
* **the input's record and frames** (`completed_mono`, `complete_effect`,
  `complete_frame`, `completed_step_frame`) and **the initial state**
  (`init_opened`, `init_completed`).

`Gate.orchestratorSafety` ([Gate/Compose.lean](Gate/Compose.lean)) proves
every field for the gate. -/

/-- **The state-level fragment of the orchestrator.** `open(s)` is an output
(`opened`), `complete(s)` an input (`complete`, with its record
`completed`). `byz i` says that validator `i` is Byzantine.

It carries `time`, `clock` and `start_time` because Integrity's second half
("not before the starting time") is a first-order fact about a reachable
state, which the gate proves, and a first-order fact belongs in the
fragment. -/
class OrchestratorSafety (validator slot state time : Type) [ord : TotalOrder slot]
    [tord : TotalOrder time] (byz : validator → Prop)
    extends TransitionSystemSafety state where
  /-- Input `complete(s)` at validator `i`. -/
  complete : state → validator → slot → state → Prop
  /-- Giving the `complete(s)` input is a transition of the module. -/
  complete_trans : ∀ st i s st', complete st i s st' → trans st st'

  /-- Output `open(s)`: the orchestrator has output `open(s)` at validator `i`. -/
  opened : state → validator → slot → Prop
  /-- Input record: validator `i` has input `complete(s)`. -/
  completed : state → validator → slot → Prop
  /-- The module's clock, read off its state (the gate's `now`). -/
  clock : state → time
  /-- The slot's starting time `D_s − Δ`. -/
  start_time : slot → time

  /-- **Integrity, first half.** An `open(s)` output stands; hence the event
      happens at most once per `(i, s)`. -/
  opened_mono : ∀ st st' i s, reachable st → trans st st' → opened st i s → opened st' i s
  /-- `completed` only ever becomes true. -/
  completed_mono : ∀ st st' i s, reachable st → trans st st' → completed st i s → completed st' i s
  /-- `complete(s)` at `i` records that `i` has completed `s`. -/
  complete_effect : ∀ st i s st', complete st i s st' → completed st' i s
  /-- An input records itself and nothing else: `complete(s)` at `i` leaves
      every other correct validator's `completed` record unchanged. -/
  complete_frame : ∀ st i s st' j s', complete st i s st' → ¬ byz j →
    (j ≠ i ∨ s' ≠ s) → (completed st' j s' ↔ completed st j s')
  /-- Internal steps do not fabricate a correct validator's `complete` inputs. -/
  completed_step_frame : ∀ st st' i s, step st st' → ¬ byz i →
    (completed st' i s ↔ completed st i s)
  /-- No slot is opened initially. -/
  init_opened : ∀ st i s, init st → ¬ opened st i s
  /-- No slot is completed initially. -/
  init_completed : ∀ st i s, init st → ¬ completed st i s

  /-- **Integrity, second half** — no slot is opened before its starting
      time. -/
  integrity_timing : ∀ st, reachable st → ∀ i s,
    ¬ byz i → opened st i s → TotalOrder.le (start_time s) (clock st)
  /-- **Monotonicity** — a correct validator opens slots in increasing order;
      state-level form: a slot below an opened slot that is not opened is
      never opened. -/
  monotonicity : ∀ st st' i s s', reachable st → trans st st' → ¬ byz i →
    opened st i s' → ord.le s s' → s ≠ s' → ¬ opened st i s → ¬ opened st' i s
  /-- **No slot is skipped** — the slots a correct validator has opened are
      closed downwards: whoever has opened a slot has opened every smaller
      one. -/
  no_skip : ∀ st, reachable st → ∀ i s s',
    ¬ byz i → opened st i s → ord.le s' s → opened st i s'

namespace OrchestratorSafety

section
variable {validator slot state time : Type} {ord : TotalOrder slot} [tord : TotalOrder time]
  {byz : validator → Prop}

/-- **Open-prefix agreement**: if correct `j` has opened `s` and correct `i`
has opened `s' < s`, then `j` has opened `s'`. With a skipping orchestrator
this is what the correct validators agree on; on a fixed schedule it is
`no_skip` at `j`. -/
theorem open_prefix_agreement (S : @OrchestratorSafety validator slot state time ord tord byz) :
    ∀ st, S.reachable st → ∀ i j s s', ¬ byz i → ¬ byz j →
      S.opened st i s' → S.opened st j s → ord.le s' s → s' ≠ s → S.opened st j s' :=
  fun st hr _ j s s' _ hj _ hjs hle _ => S.no_skip st hr j s s' hj hjs hle

end

end OrchestratorSafety
