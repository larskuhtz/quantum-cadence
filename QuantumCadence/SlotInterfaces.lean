import QuantumCadence.Interfaces

/-! # The module contracts above one slot: the orchestrator and the slot consensus

Two contracts, as Lean type classes. The first is between the orchestrator,
which opens slots, and its caller, which completes them. The paper outlines
the orchestrator of Quantum Cadence, the Conductor, in Section 6
(`sec:conductor`) and specifies it no further; the contract here is the one
of the fixed-schedule proposal, carried over from the Cadence verification
project, where it states the orchestrator module of the Cadence paper with
the fixed schedule's changes. Its implementation is the gate
([Gate.lean](Gate.lean)); the working notes
[FixedSchedulePortNotes.md](../docs/dev/FixedSchedulePortNotes.md) §4
record the port.

The second is the contract of one slot's consensus instance, which the glue
([Glue.lean](Glue.lean)) drives: its inputs (`participate`, `propose`,
`decline`), its outputs (`finalized`, `halted`) and its agreement
(`SlotConsensusSafety`, at the end of this file). Its implementation is
Quantum Chorus over any fallback consensus
([QChorus/Compose.lean](QChorus/Compose.lean)). Its temporal level
(`SlotConsensusTemporal`, at the end of this file) has the two timed
properties the orchestrator's relies consume, slot totality and slot
halting; Quantum Chorus meets it over a fallback consensus with a latency
constant ([QChorus/SlotTemporal.lean](QChorus/SlotTemporal.lean)).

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
every field for the gate.

## Obligations of `OrchestratorTemporal`

Over timed runs ([Run.lean](Run.lean)) of the transition system the fragment
fixes; consumed in plain Lean only.

* **`totality`** — if a correct validator opens `s`, every correct validator
  eventually opens `s`; in rely form (below);
* **`boundedness`, `bound`** — `B`-Boundedness: an opened slot of a correct
  validator that is not completed has fewer than `B` opened slots above it;
* **`recovery`, `recovery_time`** — every slot whose starting time is at
  least `R` after GST is opened by every correct validator by its starting
  time; in rely form;
* **`OrchestratorWithTotality`** — the bounded form of totality: an opening
  at `t` reaches every correct validator by `max(t, GST) + d_tot`. A
  strengthening, one level up.

`Gate.gateTemporal` and `Gate.gateWithTotality`
([Gate/Temporal.lean](Gate/Temporal.lean)) prove them for the gate, and
`Gate.gateFull` is the full contract, built only by
`orchestrator_of_temporal`.

## The caller's two conditions

Totality and Recovery do not hold of an orchestrator alone: under a caller
that never completes a slot, the gate opens the first `B` slots and no
other. They hold under two conditions on the caller, each stated over the
fragment's own observables and each conditional on the openings:

* **(R-tot)** `CallerTotality` — for every slot whose openings are
  synchronized within `d`, the completions are synchronized within `d` too.
  Within Quantum Cadence a validator completes a slot when it halts in it
  (Section 6 (`sec:conductor`), "Completion at halting"), and halting is
  total: "if every correct validator starts participating by time `T`,
  every correct validator halts by time `max(T, H, GST) + 2Δ`, where `H` is
  the time at which the first correct validator halts" (ibid., from
  Claim 2 (`clm:qv:halting`) and Lemma 5 (`lem:qv:eventualhalting`)).
* **(R-fin)** `CallerFinalization` — for every slot `s` whose openings are
  synchronized within `d`, a correct validator that has opened `s` at clock
  `c` has completed it by `max(c, T_s + Λ)`, where
  `T_s = max(GST, start(s) + Δ)`: the caller brings every slot to its end
  by `T_s + Λ` whether or not the validator has opened it, and completes it
  once it is opened. `Λ` is a parameter of the condition.

They are the antecedents of `totality` and `recovery`. `Admissible` stays
the implementation's own timing model and says nothing about the caller. -/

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

section
variable {time : Type} [TotalOrder time]

/-- `u` is the later of `a` and `b`: the least time at or after both. Over a
linear order it is `max a b` (`OrchestratorSafety.isLater_iff`,
[Gate/Schedule.lean](Gate/Schedule.lean)). -/
def IsLater (a b u : time) : Prop :=
  TotalOrder.le a u ∧ TotalOrder.le b u ∧
    ∀ u', TotalOrder.le a u' → TotalOrder.le b u' → TotalOrder.le u u'

end

section
variable {validator slot state time : Type} {ord : TotalOrder slot} [tord : TotalOrder time]
  [Add time] {byz : validator → Prop}

/-- **Openings of `s` synchronized within `d`**: once a correct validator
has opened `s`, at index `n`, every correct validator opens `s` by
`max(clk n, GST) + d`. -/
def OpeningsSyncWithin (S : @OrchestratorSafety validator slot state time ord tord byz)
    (r : TimedRun state time S.init S.trans) (s : slot) (d : time) : Prop :=
  ∀ n i, ¬ byz i → S.opened (r.at' n) i s →
    ∀ j, ¬ byz j → r.byGstBound (r.clk n) d (fun st => S.opened st j s)

/-- **Completions of `s` synchronized within `d`**: once a correct
validator has completed `s`, at index `n`, every correct validator completes
`s` by `max(clk n, GST) + d`. -/
def CompletionsSyncWithin (S : @OrchestratorSafety validator slot state time ord tord byz)
    (r : TimedRun state time S.init S.trans) (s : slot) (d : time) : Prop :=
  ∀ n i, ¬ byz i → S.completed (r.at' n) i s →
    ∀ j, ¬ byz j → r.byGstBound (r.clk n) d (fun st => S.completed st j s)

/-- **(R-tot), the caller's totality at tolerance `d`**: for every slot
whose openings are synchronized within `d`, the completions are
synchronized within `d` too. One tolerance serves both sides because the
induction on the slot number closes on it. -/
def CallerTotality (S : @OrchestratorSafety validator slot state time ord tord byz)
    (r : TimedRun state time S.init S.trans) (d : time) : Prop :=
  ∀ s, S.OpeningsSyncWithin r s d → S.CompletionsSyncWithin r s d

/-- **(R-fin), the caller's completion on the schedule, at tolerance `d` and
constants `Δ` and `Λ`**: for every slot `s` whose openings are synchronized
within `d`, a correct validator that has opened `s`, at index `n`, has
completed `s` by `max(clk n, T_s + Λ)`, where
`T_s = max(GST, start_time s + Δ)`.

`start_time s + Δ` is the slot's deadline `D_s`, and `T_s` the time from
which the network is synchronous for the slot. The caller brings the slot to
its end by `T_s + Λ` whether or not the validator has opened it, and
completes it once it is opened; so the completion is at the later of the
two. The orchestrator needs only that `Λ` is one constant for every slot. -/
def CallerFinalization (S : @OrchestratorSafety validator slot state time ord tord byz)
    (r : TimedRun state time S.init S.trans) (d Δ Λ : time) : Prop :=
  ∀ s, S.OpeningsSyncWithin r s d →
    ∀ n i, ¬ byz i → S.opened (r.at' n) i s →
      ∃ T u, IsLater r.gst (S.start_time s + Δ) T ∧ IsLater (r.clk n) (T + Λ) u ∧
        r.byTime u (fun st => S.completed st i s)

end

end OrchestratorSafety

/-- **The temporal level of the orchestrator**, over a safety instance `S`. -/
class OrchestratorTemporal (validator slot state time : Type) [ord : TotalOrder slot]
    [TotalOrder time] [Add time] (byz : validator → Prop)
    [S : OrchestratorSafety validator slot state time byz] where
  /-- The executions under which the temporal guarantees hold, defined by the
      implementation: its timing model. -/
  Admissible : TimedRun state time S.init S.trans → Prop
  /-- Admissibility is not vacuous: every initial state starts some admissible
      run. -/
  admissible_exists : ∀ st, S.init st →
    ∃ r : TimedRun state time S.init S.trans, Admissible r ∧ r.at' 0 = st
  /-- In an admissible run the run's clock is the module's own (`S.clock`),
      so the timed properties below and the fragment's `integrity_timing`
      speak about one clock. -/
  clock_agrees : ∀ (r : TimedRun state time S.init S.trans), Admissible r →
    ∀ n, r.clk n = S.clock (r.at' n)

  /-- The tolerance at which (R-tot) and (R-fin) are assumed. -/
  caller_d_tot : time
  /-- The offset of a slot's deadline from its starting time, at which (R-fin)
      is assumed: the deadline of `s` is `start_time s + caller_Δ`. Within
      Quantum Cadence, the delay bound `Δ`. -/
  caller_Δ : time
  /-- The caller's latency, at which (R-fin) is assumed: every slot is
      brought to its end by `T_s + caller_Λ`. -/
  caller_Λ : time

  /-- **Totality**, in rely form — if the caller's completions are total
      ((R-tot), `CallerTotality`) and some correct validator opens `s`,
      every correct validator eventually opens `s`. -/
  totality : ∀ (r : TimedRun state time S.init S.trans), Admissible r →
    S.CallerTotality r caller_d_tot →
    ∀ i j s, ¬ byz i → ¬ byz j →
      r.eventually (fun st => S.opened st i s) → r.eventually (fun st => S.opened st j s)
  /-- The bound `B` (the gate's width). -/
  bound : Nat
  /-- **`B`-Boundedness** — an opened-but-uncompleted slot of a correct
      validator has fewer than `B` opened slots above it; equivalently, if
      `i` has opened `k` slots `s_1 < … < s_k`, every `s_j` with `j ≤ k − B`
      is completed. -/
  boundedness : ∀ st, S.reachable st → ∀ i s, ¬ byz i → S.opened st i s →
    ¬ S.completed st i s →
    ¬ ∃ f : Fin bound → slot, Function.Injective f ∧
      ∀ k, S.opened st i (f k) ∧ ord.le s (f k) ∧ s ≠ f k
  /-- The recovery time `R`. -/
  recovery_time : time
  /-- **`R`-Recovery**, in rely form — if the caller's completions are total
      ((R-tot)) and on the schedule ((R-fin)), every slot whose starting
      time is at least `R` after GST is opened by every correct validator,
      and no later than its starting time (with `integrity_timing`: exactly
      then). The guarantee Section 6 (`sec:conductor`) expects of the
      Conductor: every slot whose starting time is at least `GST + 𝒢` is
      timely. -/
  recovery : ∀ (r : TimedRun state time S.init S.trans), Admissible r →
    S.CallerTotality r caller_d_tot →
    S.CallerFinalization r caller_d_tot caller_Δ caller_Λ →
    ∀ s, TotalOrder.le (r.gst + recovery_time) (S.start_time s) →
    ∀ i, ¬ byz i → r.byTime (S.start_time s) (fun st => S.opened st i s)

/-- **The orchestrator in full**: a safety fragment together with a temporal
level about it. -/
class Orchestrator (validator slot state time : Type) [ord : TotalOrder slot]
    [TotalOrder time] [Add time] (byz : validator → Prop) extends
    OrchestratorSafety validator slot state time byz,
    OrchestratorTemporal validator slot state time byz

/-- **The join**: a proven safety fragment and a temporal level about it
give the full contract. Nothing is restated: the instance is
`{ safetyInstance, temporalInstance with }`. -/
@[implicit_reducible]
def orchestrator_of_temporal {validator slot state time : Type} [TotalOrder slot]
    [TotalOrder time] [Add time] {byz : validator → Prop}
    (S : OrchestratorSafety validator slot state time byz)
    (T : @OrchestratorTemporal validator slot state time _ _ _ byz S) :
    Orchestrator validator slot state time byz :=
  { S, T with }

/-- The join hands back exactly the safety fragment it was given. -/
theorem orchestrator_of_temporal_toSafety {validator slot state time : Type} [TotalOrder slot]
    [TotalOrder time] [Add time] {byz : validator → Prop}
    (S : OrchestratorSafety validator slot state time byz)
    (T : @OrchestratorTemporal validator slot state time _ _ _ byz S) :
    (orchestrator_of_temporal S T).toOrchestratorSafety = S := rfl

/-! ### The orchestrator with bounded totality

`OrchestratorTemporal.totality` is eventual. The gate proves more: an
opening at `t` reaches every correct validator by `max(t, GST) + d_tot`, in
the same rely form. That bound is what the slot consensus consumes as
synchronized participation, so it sits one level up, over the temporal
instance. -/

/-- The bounded strengthening of the orchestrator's Totality, over a safety
instance `S` and a temporal instance `T`. -/
class OrchestratorWithTotality (validator slot state time : Type) [ord : TotalOrder slot]
    [TotalOrder time] [Add time] (byz : validator → Prop)
    [S : OrchestratorSafety validator slot state time byz]
    [T : OrchestratorTemporal validator slot state time byz] where
  /-- The orchestrator's totality latency. -/
  d_tot : time
  /-- **`d_tot`-Totality**, in rely form — if the caller's completions are
      total ((R-tot)), then for every slot, an opening by a correct validator
      at `t` is followed by every correct validator's by
      `max(t, GST) + d_tot`. -/
  totality : ∀ (r : TimedRun state time S.init S.trans), T.Admissible r →
    S.CallerTotality r T.caller_d_tot →
    ∀ s, S.OpeningsSyncWithin r s d_tot

/-! ## The slot consensus

One instance of the slot consensus runs per slot: in Quantum Cadence, one
instance of Quantum Chorus (Algorithm 1 (`alg:qv1`)) with its fallback
consensus. The glue ([Glue.lean](Glue.lean)) holds one abstract state per
slot and gives each instance its inputs; it reads the instance's outputs.
The rules of the glue are those of the fixed schedule
([FixedSchedule.md](../docs/FixedSchedule.md) §2.3).

**The slot is in the state.** The class is not indexed by the slot: a state
knows which instance it belongs to through the observable `tag`, and
`tag_frame` says that transitions stay inside their instance. A consumer
states once, for its initial states, that the instance it holds for slot `s`
is tagged `s`; from then on it is an inductive invariant.

**Interface.** Inputs: `participate()`, for a validator that is not a
proposer of the slot; `propose(P)`, for one that is (it starts participating
and submits its proposal `P`); and `decline()`, for a validator that has not
opened the slot when its deadline has passed
([FixedSchedule.md](../docs/FixedSchedule.md) §2.2). Outputs: the
validator has finalized a meta-block (`finalized`), and it has halted in the
slot (`halted`, Algorithm 1, line 76 (`ln:qv:halt`)). The observable
`deadline_passed` says that the slot's deadline has passed.

There is no input `abandon()`: halting ends a validator's part in the
instance, and its broadcasts stay alive
([FixedSchedule.md](../docs/FixedSchedule.md) §2.3).

## Obligations of `SlotConsensusSafety`

* **`agreement`** — no two correct validators finalize different
  meta-blocks (Lemma 1 (`lem:qv:agreement`));
* **`finalize_once`** — a correct validator finalizes at most one
  meta-block;
* **`halted_finalized`** — a correct validator that has halted has
  finalized (Algorithm 1, line 76 (`ln:qv:halt`): the halting rule finalizes
  if the validator has not);
* **the outputs stand** (`finalized_mono`, `halted_mono`) and are empty
  initially (`init_finalized`, `init_halted`);
* **the inputs' records and frames**: each input is a transition of the
  instance and sets its record (`participate_effect`, `propose_effect`,
  `propose_participates`, `decline_effect`); records only ever become true;
  internal steps leave a correct validator's records alone; an input records
  itself and nothing else (the other validators' records of the same input,
  and every validator's records of the other inputs, are unchanged); nothing
  is recorded initially. The last two are what let a consumer derive a
  state-level fact about one input from its own calls.

`QChorus.slotConsensusSafety` ([QChorus/Compose.lean](QChorus/Compose.lean))
proves every field for Quantum Chorus over any fallback consensus. -/

/-- **The state-level fragment of one slot's consensus.** Validators
(`validator`) finalize meta-blocks (`mb`); a proposer's proposal is a
`proposal`; the instance belongs to a slot (`slot`), which its states carry
(`tag`). `byz i` says that validator `i` is Byzantine. -/
class SlotConsensusSafety (slot validator proposal mb state : Type)
    (byz : validator → Prop) extends TransitionSystemSafety state where

  /-- The slot whose instance this state belongs to. -/
  tag : state → slot
  /-- Transitions stay inside their instance. -/
  tag_frame : ∀ st st', trans st st' → tag st' = tag st

  /-- Output: `i` has finalized the meta-block `x`. -/
  finalized : state → validator → mb → Prop
  /-- Output: `i` has halted in the slot (Algorithm 1, line 76
      (`ln:qv:halt`)). -/
  halted : state → validator → Prop
  /-- The slot's deadline has passed. -/
  deadline_passed : state → Prop

  /-- A finalization stands. -/
  finalized_mono : ∀ st st' i x, trans st st' → finalized st i x → finalized st' i x
  /-- A halt stands. -/
  halted_mono : ∀ st st' i, trans st st' → halted st i → halted st' i
  /-- Initially nobody has finalized. -/
  init_finalized : ∀ st i x, init st → ¬ finalized st i x
  /-- Initially nobody has halted. -/
  init_halted : ∀ st i, init st → ¬ halted st i

  /-- **Agreement** (Lemma 1 (`lem:qv:agreement`)) — no two correct
      validators finalize different meta-blocks. -/
  agreement : ∀ st, reachable st → ∀ i j x y, ¬ byz i → ¬ byz j →
    finalized st i x → finalized st j y → x = y
  /-- A correct validator finalizes at most one meta-block (Section 4.1
      (`sec:qv:description`), "finalizes at most once"). -/
  finalize_once : ∀ st, reachable st → ∀ i x y, ¬ byz i →
    finalized st i x → finalized st i y → x = y
  /-- **A halted validator has finalized** (Algorithm 1, line 76
      (`ln:qv:halt`)): the halting rule finalizes the meta-block of the
      `Finalized` messages it counts if the validator has not finalized
      yet. -/
  halted_finalized : ∀ st, reachable st → ∀ i, ¬ byz i → halted st i → ∃ x, finalized st i x

  /-- Input `participate()` at `i`: a validator that is not a proposer of
      the slot starts participating. -/
  participate : state → validator → state → Prop
  /-- Input `propose(P)` at `i`: a proposer of the slot starts participating
      and submits its proposal `P`. -/
  propose : state → validator → proposal → state → Prop
  /-- Input `decline()` at `i`: a validator that has not opened the slot by
      its deadline declines it ([FixedSchedule.md](../docs/FixedSchedule.md)
      §2.2). -/
  decline : state → validator → state → Prop
  /-- Giving `participate()` is a transition of the instance. -/
  participate_trans : ∀ st i st', participate st i st' → trans st st'
  /-- Giving `propose(P)` is a transition of the instance. -/
  propose_trans : ∀ st i P st', propose st i P st' → trans st st'
  /-- Giving `decline()` is a transition of the instance. -/
  decline_trans : ∀ st i st', decline st i st' → trans st st'

  /-- Input record: `i` participates (through `participate()` or
      `propose(P)`). -/
  participating : state → validator → Prop
  /-- Input record: `i` has declined. -/
  declined : state → validator → Prop
  /-- Input record: `i` has proposed `P`. -/
  proposed : state → validator → proposal → Prop

  /-- `participating` only ever becomes true. -/
  participating_mono : ∀ st st' i, trans st st' → participating st i → participating st' i
  /-- `declined` only ever becomes true. -/
  declined_mono : ∀ st st' i, trans st st' → declined st i → declined st' i
  /-- `proposed` only ever becomes true. -/
  proposed_mono : ∀ st st' i P, trans st st' → proposed st i P → proposed st' i P

  /-- `participate()` at `i` records that `i` participates. -/
  participate_effect : ∀ st i st', participate st i st' → participating st' i
  /-- `propose(P)` at `i` records that `i` has proposed `P`. -/
  propose_effect : ∀ st i P st', propose st i P st' → proposed st' i P
  /-- `propose(P)` at `i` records that `i` participates. -/
  propose_participates : ∀ st i P st', propose st i P st' → participating st' i
  /-- `decline()` at `i` records that `i` has declined. -/
  decline_effect : ∀ st i st', decline st i st' → declined st' i

  /-- Internal steps leave a correct validator's participation unchanged. -/
  participating_step_frame : ∀ st st' i, step st st' → ¬ byz i →
    (participating st' i ↔ participating st i)
  /-- Internal steps leave a correct validator's decline unchanged. -/
  declined_step_frame : ∀ st st' i, step st st' → ¬ byz i →
    (declined st' i ↔ declined st i)
  /-- Internal steps leave a correct validator's proposals unchanged. -/
  proposed_step_frame : ∀ st st' i P, step st st' → ¬ byz i →
    (proposed st' i P ↔ proposed st i P)

  /-- An input records itself and nothing else: `participate()` at `i`
      leaves every other correct validator's participation unchanged… -/
  participate_frame : ∀ st i st' j, participate st i st' → ¬ byz j → j ≠ i →
    (participating st' j ↔ participating st j)
  /-- …and so does `propose(P)` at `i`… -/
  propose_participating_frame : ∀ st i P st' j, propose st i P st' → ¬ byz j → j ≠ i →
    (participating st' j ↔ participating st j)
  /-- …`propose(P)` at `i` every correct proposal but `i`'s of `P`… -/
  propose_frame : ∀ st i P st' j P', propose st i P st' → ¬ byz j →
    (j ≠ i ∨ P' ≠ P) → (proposed st' j P' ↔ proposed st j P')
  /-- …and `decline()` at `i` every other correct validator's decline. -/
  decline_frame : ∀ st i st' j, decline st i st' → ¬ byz j → j ≠ i →
    (declined st' j ↔ declined st j)
  /-- No input records another: `participate()` leaves every correct
      validator's decline unchanged… -/
  participate_declined_frame : ∀ st i st' j, participate st i st' → ¬ byz j →
    (declined st' j ↔ declined st j)
  /-- …and its proposals… -/
  participate_proposed_frame : ∀ st i st' j P, participate st i st' → ¬ byz j →
    (proposed st' j P ↔ proposed st j P)
  /-- …`propose(P)` every correct validator's decline… -/
  propose_declined_frame : ∀ st i P st' j, propose st i P st' → ¬ byz j →
    (declined st' j ↔ declined st j)
  /-- …`decline()` every correct validator's participation… -/
  decline_participating_frame : ∀ st i st' j, decline st i st' → ¬ byz j →
    (participating st' j ↔ participating st j)
  /-- …and its proposals. -/
  decline_proposed_frame : ∀ st i st' j P, decline st i st' → ¬ byz j →
    (proposed st' j P ↔ proposed st j P)

  /-- Initially nobody participates. -/
  init_participating : ∀ st i, init st → ¬ participating st i
  /-- Initially nobody has declined. -/
  init_declined : ∀ st i, init st → ¬ declined st i
  /-- Initially nobody has proposed. -/
  init_proposed : ∀ st i P, init st → ¬ proposed st i P

/-! ## The temporal level of the slot consensus

What the gate's relies need of one slot's instance
([FixedSchedule.md](../docs/FixedSchedule.md) §3.1, §4.2, §4.3): its
halting is total, and bounded once every correct validator is active. Both
in rely form, over the fragment's own observables and a deadline per slot,
with the caller's side stated as conditions on the run that the composition
discharges (`SlotConsensusSafety.NoEarlyStart`,
`SlotConsensusSafety.PunctualActivity`,
`SlotConsensusSafety.SyncParticipationWithin`).

## Obligations of `SlotConsensusTemporal`

Over timed runs ([Run.lean](Run.lean)) of the transition system the
fragment fixes; consumed in plain Lean only.

* **`slot_totality`, `d_tot`** — if a correct validator has halted at `t`,
  every correct validator has halted by `max(t, GST) + d_tot`, under *no
  start before `D − Δ`* and *punctual activity*. The form of (R-tot) the gate
  consumes ([FixedSchedule.md](../docs/FixedSchedule.md) §4.2);
* **`slot_halting`, `d_sync`, `ℓ_slot`** — if every correct validator is
  active by `t`, every correct validator has halted by
  `max(t, GST, D) + ℓ_slot`, under synchronized participation at tolerance
  `d_sync`. The form of (R-fin) the gate consumes
  ([FixedSchedule.md](../docs/FixedSchedule.md) §4.3).

`QChorus.slotConsensusTemporal` ([QChorus/SlotTemporal.lean](QChorus/SlotTemporal.lean))
proves both for Quantum Chorus, with `d_tot = 3Δ` and
`ℓ_slot = 2Δ + d_sync + 4Δ + ℓ_fb`, and `QChorus.slotConsensusFull` is the
full contract, built only by `slotConsensus_of_temporal`. -/

namespace SlotConsensusSafety

section
variable {slot validator proposal mb state time : Type} [tord : TotalOrder time] [Add time]
  {byz : validator → Prop}

/-- **No start before `D − Δ`**, the caller condition
([FixedSchedule.md](../docs/FixedSchedule.md) §5.2): a correct validator
that participates at index `n` has `D ≤ clk n + Δ`, where `D` is the
deadline of the slot the instance belongs to. A caller that opens a slot no
earlier than its starting time `D − Δ` meets it. -/
def NoEarlyStart (S : SlotConsensusSafety slot validator proposal mb state byz)
    (deadline : slot → time) (Δ : time) (r : TimedRun state time S.init S.trans) : Prop :=
  ∀ n i, ¬ byz i → S.participating (r.at' n) i →
    TotalOrder.le (deadline (S.tag (r.at' n))) (r.clk n + Δ)

/-- **Punctual activity**, the caller condition
([FixedSchedule.md](../docs/FixedSchedule.md) §5.2, (G-decline)): every
correct validator participates or has declined by `max(GST, D)`, where `D`
is the deadline of the slot the instance belongs to. A caller that declines
a slot it has not opened when the slot's deadline passes meets it. -/
def PunctualActivity (S : SlotConsensusSafety slot validator proposal mb state byz)
    (deadline : slot → time) (r : TimedRun state time S.init S.trans) : Prop :=
  ∀ i, ¬ byz i → ∃ T, OrchestratorSafety.IsLater r.gst (deadline (S.tag (r.at' 0))) T ∧
    r.byTime T (fun st => S.participating st i ∨ S.declined st i)

/-- **Synchronized participation at tolerance `d`**, the caller condition
([FixedSchedule.md](../docs/FixedSchedule.md) §5.2): once a correct
validator participates, at index `n`, every correct validator participates
by `max(clk n, GST) + d`. A caller whose openings of the slot are
synchronized within `d` meets it. -/
def SyncParticipationWithin (S : SlotConsensusSafety slot validator proposal mb state byz)
    (r : TimedRun state time S.init S.trans) (d : time) : Prop :=
  ∀ n i, ¬ byz i → S.participating (r.at' n) i →
    ∀ j, ¬ byz j → r.byGstBound (r.clk n) d (fun st => S.participating st j)

end

end SlotConsensusSafety

/-- **The temporal level of the slot consensus**, over a safety instance
`S`, at the network's delay bound `Δ`. -/
class SlotConsensusTemporal (slot validator proposal mb state time : Type)
    [TotalOrder time] [Add time] (byz : validator → Prop) (Δ : time)
    [S : SlotConsensusSafety slot validator proposal mb state byz] where
  /-- The executions under which the temporal guarantees hold, defined by the
      implementation: its timing model. -/
  Admissible : TimedRun state time S.init S.trans → Prop
  /-- The deadline `D` of each slot. A state carries its slot (`S.tag`). -/
  deadline : slot → time

  /-- The halting totality latency `d_tot`. -/
  d_tot : time
  /-- **Slot totality**, in rely form — if a correct validator has halted, at
      index `n`, every correct validator has halted by
      `max(clk n, GST) + d_tot`; under the caller's *no start before
      `D − Δ`* and *punctual activity*. Halting needs no participation: a
      validator that has only declined finalizes and halts through the
      `Finalized` messages it counts
      ([FixedSchedule.md](../docs/FixedSchedule.md) §4.2). -/
  slot_totality : ∀ r : TimedRun state time S.init S.trans, Admissible r →
    S.NoEarlyStart deadline Δ r → S.PunctualActivity deadline r →
    ∀ n h, ¬ byz h → S.halted (r.at' n) h →
      ∀ i, ¬ byz i → r.byGstBound (r.clk n) d_tot (fun st => S.halted st i)

  /-- The tolerance of synchronized participation at which `slot_halting` is
      promised. -/
  d_sync : time
  /-- The halting latency `ℓ_slot` once every correct validator is active. -/
  ℓ_slot : time
  /-- **Slot halting**, in rely form — if every correct validator
      participates or has declined by `t`, every correct validator has halted
      by `max(t, GST, D) + ℓ_slot`; under the caller's synchronized
      participation at tolerance `d_sync`
      ([FixedSchedule.md](../docs/FixedSchedule.md) §4.3). -/
  slot_halting : ∀ r : TimedRun state time S.init S.trans, Admissible r →
    S.SyncParticipationWithin r d_sync →
    ∀ t, (∀ i, ¬ byz i → r.byTime t (fun st => S.participating st i ∨ S.declined st i)) →
    ∀ i, ¬ byz i → ∃ u T, OrchestratorSafety.IsLater t r.gst u ∧
      OrchestratorSafety.IsLater u (deadline (S.tag (r.at' 0))) T ∧
      r.byTime (T + ℓ_slot) (fun st => S.halted st i)

/-- **The slot consensus in full**: a safety fragment together with a
temporal level about it. -/
class SlotConsensus (slot validator proposal mb state time : Type)
    [TotalOrder time] [Add time] (byz : validator → Prop) (Δ : time) extends
    SlotConsensusSafety slot validator proposal mb state byz,
    SlotConsensusTemporal slot validator proposal mb state time byz Δ

/-- **The join**: a proven safety fragment and a temporal level about it
give the full contract. Nothing is restated: the instance is
`{ safetyInstance, temporalInstance with }`. -/
@[implicit_reducible]
def slotConsensus_of_temporal {slot validator proposal mb state time : Type}
    [TotalOrder time] [Add time] {byz : validator → Prop} {Δ : time}
    (S : SlotConsensusSafety slot validator proposal mb state byz)
    (T : @SlotConsensusTemporal slot validator proposal mb state time _ _ byz Δ S) :
    SlotConsensus slot validator proposal mb state time byz Δ :=
  { S, T with }

/-- The join hands back exactly the safety fragment it was given. -/
theorem slotConsensus_of_temporal_toSafety {slot validator proposal mb state time : Type}
    [TotalOrder time] [Add time] {byz : validator → Prop} {Δ : time}
    (S : SlotConsensusSafety slot validator proposal mb state byz)
    (T : @SlotConsensusTemporal slot validator proposal mb state time _ _ byz Δ S) :
    (slotConsensus_of_temporal S T).toSlotConsensusSafety = S := rfl
