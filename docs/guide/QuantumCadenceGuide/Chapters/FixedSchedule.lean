/-
A chapter of the guide. The protocol that runs the slots on a fixed schedule: the gate, declining, the glue, and the claims of the composed system.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "The fixed schedule" =>
%%%
file := "fixed-schedule"
%%%

_The protocol that runs the slots on a fixed schedule: the gate, declining a slot, the glue, Coda's latency constant, and the claims of the composed system with their premises._

The paper specifies and proves one slot. For the protocol that schedules
the slots it gives an outline, {cite}`sec:conductor`, which it "does not
specify in full or analyze". This development does not formalize that
outline. It formalizes a different protocol for the same job, specified in
{src}`docs/FixedSchedule.md`: the slots' deadlines are fixed from genesis,
a *gate* with one parameter `B` replaces the windows, the agreement on a
core set and the cumulative `FinalizedUpTo` message of the outline, and a
validator *declines* a slot whose deadline passes before it has opened it.
The claims below are about that protocol. They are not the paper's
expectations proven; where the paper expects something of its outline
(bounded open slots, totality, a grace period), the claim here is the
corresponding property of the fixed schedule, with a constant.

Three Veil models carry it: the gate ({src}`QuantumCadence/Gate.lean`), the
glue that drives one Quantum Chorus instance per slot
({src}`QuantumCadence/Glue.lean`), and the Quantum Chorus model, which
gains the input `decline`. The two new models are read like the other two
({chapter Models}[chapter 4]); the model explorer has a page for each,
{explorer "gate"}[the gate] and {explorer "glue"}[the glue].

# The gate

A correct validator opens a slot at its starting time, or later, once it
has opened every smaller slot and completed every slot `B` or more below
it. "Completed" is the caller's input; the glue gives it when the
validator has halted in the slot.

{model "QuantumCadence/Gate.lean" "action open_slot" "action complete_slot"}

Its safety properties, and the one that bounds the open slots:

{model "QuantumCadence/Gate.lean" "safety [opened_prefix_closed]" "safety [gate_completed]"}

# Declining a slot

{model "QuantumCadence/QChorus.lean" "relation local_declined" "action decline"}

The vote of a declined validator is the vote the paper's Step 2 has a
validator cast that holds no chunk ({cite}`ln:qv:vote`). What changes in
the other actions is one conjunct. The receive actions of votes, path
votes and `Finalized` messages, and the two actions of the halting gadget,
require that the validator is *active*, participating or declined:

{model "QuantumCadence/QChorus.lean" "action halt"}

The fast-path steps are open to a declined validator for `⊥` only, and
every fallback step, the input to the fallback consensus included, still
requires participation. A declined validator can therefore finalize and
halt with any outcome through the gadget, which is what lets a validator
that is behind catch up without opening every slot it missed, and it can
never start the fallback consensus. The second half is the reason for the
first restriction: {src}`docs/FixedSchedule.md` §4.5 gives the attack it
rules out, in which a backlog of declined slots would each be pushed onto
the fallback path.

The new safety properties of the model say exactly that:

{model "QuantumCadence/QChorus.lean" "safety [silent_unless_active]" "safety [nonpart_no_fallback]" "safety [declined_vote_empty]" "safety [nonpart_empty_only]" "safety [nonpart_finalized]" "safety [exclusion_if_unvoted]" "safety [halted_holds_quorum]"}

Every safety property of the paper's single slot keeps its statement over
the model with `decline` ({chapter Safety}[chapter 2]).

# The glue

The paper has no algorithm for the layer between the orchestrator and the
slot instances. The glue's handlers are those of
{src}`docs/FixedSchedule.md` §2.3: on opening, participate or propose; when
the deadline passes and the slot is not opened, decline; append a
finalized meta-block once every smaller slot's is appended; complete a
halted, opened slot.

{model "QuantumCadence/Glue.lean" "action on_deadline" "action on_halt" "action append"}

The glue holds the gate and the instances as abstract states and reads them
through two contracts, {decl}`OrchestratorSafety` and
{decl}`SlotConsensusSafety` ({src}`QuantumCadence/SlotInterfaces.lean`), as
Quantum Chorus holds its fallback consensus. The gate meets the first
({decl}`Gate.orchestratorSafety`) and Quantum Chorus the second, for every
fallback consensus ({decl}`QChorus.slotConsensusSafety`).

{model "QuantumCadence/Glue.lean" "safety [log_agreement]" "safety [log_gapless]" "safety [bounded_concurrency_interval]"}

# Safety of the composed system

The composed system is the glue at the gate and at Quantum Chorus over
Coda. As for one slot, a reachable state is the only hypothesis.

{claim Composed.system_positional_log_safety}

{claim Composed.system_log_gapless}

{claim Composed.system_exists_log}

{defn Composed.BoundedConcurrencyClaim}

{claim Composed.boundedConcurrency}

A *block* is a log entry with an entry that is not `⊥`; blocks are
numbered consecutively, slots keep the deadlines.

{defn Composed.IsBlock}

{claim Composed.system_positional_block_safety}

{claim Composed.block_number_agree}

The light-weight certificate of a slot is the `Finalized` messages a
halted validator holds (the property `halted_holds_quorum` above); such a
collection determines the slot's outcome, whoever holds it:

{defn QChorus.FinalizedQuorumSoundClaim}

{claim QChorus.finalized_quorum_sound}

What a certificate for a party outside the validator set would need
(signature verification, a hash over the chain) is not modelled.

# One slot with declining: the timed claims

The premises are those of {chapter Timed}[chapter 3], with one change to
message delivery: a validator that has only declined is owed the votes
whose entries are all `⊥`, the path votes fast for `⊥` everywhere and the
`Finalized` messages, and not the rest. That is the case "not owed" of
`QChorus.NDelivery`:

{defn QChorus.VoteNotOwed}

{defn QChorus.PathVoteNotOwed}

The paper's halting results hold with "active" for "participates", a
weaker antecedent:

{defn QChorus.ActiveBy}

{defn QChorus.HaltingTotalityClaim}

{claim QChorus.halting_totality}

A slot that every correct validator declines ends empty:

{defn QChorus.EmptyTerminationClaim}

{claim QChorus.empty_termination}

The form of halting totality that the gate relies on, from any halt:

{defn QChorus.SlotTotalityClaim}

{claim QChorus.slot_totality}

The paper bounds no finalization: "finalizing has no such constant bound"
({cite}`sec:qv:description`). Over a fallback consensus that decides within
a constant `ℓ`, halting is bounded once every correct validator
participates, and, under synchronized participation, once every correct
validator is active:

{defn QChorus.BoundedHaltingClaim}

{claim QChorus.bounded_halting}

{defn QChorus.SlotHaltingClaim}

{claim QChorus.slot_halting}

The hypotheses `0 ≤ ℓ` and `0 ≤ d` are signs of constants, as `0 < Δ` is:
the time domain may have negative elements, and the claims are false
without them (the doc comments give the runs).

# Coda's latency constant

The bounded claims need a fallback consensus that decides within a
constant of its last input. The contract states it, and its temporal level
gains the constant, the runs it is promised for, and the bound
({decl}`FallbackConsensusTemporal`, quoted in {chapter Modules}[chapter 5]):

{defn FallbackConsensusSafety.BoundedDecision}

The paper gives Coda no such constant. {cite}`lem:coda:termination` bounds
the decision by `τ(V*) + 5Δ`, and how long after the inputs the view `V*`
is entered depends on the run. Under the paper's premises it is not bounded
at all: a view entered before GST whose leader is Byzantine ends only when
its timers expire, and for a timer started before GST nothing bounds when
that is. The constant needs one more premise:

{defn Coda.TimerBounded}

{defn Coda.BoundedDecisionClaim}

{claim Coda.bounded_decision}

`k` is the rotation window: every `k` consecutive views have a correct
leader. Round-robin among `n` validators of which `f` are Byzantine gives
`k = f + 1`, so the constant grows with `f`.

# The composed claims

The configuration: the gate `B` slots wide, starting times `τ` apart,
deadlines one `Δ` after the starting times, and Coda's leader rotation at
`k`:

{defn Composed.Configured}

{defn Composed.Lam}

The premises on a composed run. The glue's handlers fire at once from GST
on, a correct validator has opened or declined every slot by its deadline
(or GST), the gate meets its own timing model, and every instance a correct
validator is active in meets the premises of one slot, with Coda's part
admissible for the bound:

{defn Composed.GEager}

{defn Composed.GDecline}

{defn Composed.OrchAdmissible}

{defn Composed.CodaBounded}

{defn Composed.SlotScheduled}

{defn Composed.SlotAdmissible}

The scheduling condition is not in the paper, and it is part of per-slot
admissibility rather than a premise of its own: an instance's part of the
run is read at the instance's own steps, and a run of the part is
infinite, so every started instance has to be stepped infinitely often
({decl}`Composed.SlotAdmissible.scheduled`). It asks something of the
scheduler, not of the protocol. An instance can always take an idle tick
to the run's clock, which changes nothing but its clock, and every
conclusion below is read at the composed run's indices, so the count of
an instance's own steps appears in none. The composed witness meets it by
a dovetail: every slot's instance ticks again at infinitely many clock
readings.

{defn Composed.Premises}

The gate's own claims are in rely form: totality and completion assume of
the slot consensus that completions are synchronized and come within a
bound ({decl}`Gate.totality`, {decl}`Gate.completion`,
{decl}`Gate.recovery`). In the composed system those relies are theorems,
from `slot_totality` and `slot_halting` at the tolerance `3Δ`
({decl}`Composed.caller_totality`, {decl}`Composed.caller_finalization`).
What is left, first the gate's totality read on the composed run, which is
what {cite}`sec:conductor` expects of the Conductor's openings:

{defn Composed.TotalityClaim}

{claim Composed.totality}

{defn Composed.LivenessClaim}

{claim Composed.liveness}

{defn Composed.RecoveryClaim}

{claim Composed.recovery}

{defn Composed.LInstantTimely}

{defn Composed.CensorshipClaim}

{claim Composed.censorship}

{defn Composed.BlockCensorshipClaim}

{claim Composed.block_censorship}

Recovery is the paper's expected grace period with a constant: `Λ`. There
is no liveness claim for blocks: a slot every correct validator declines is
empty by design.

# Range messages

The decline votes of consecutive slots, their path votes and their empty
`Finalized` messages can be sent under one signature. The models have only
the per-slot messages. What stands behind that is a lemma over timed
relations ({decl}`Batching.batching`): a per-slot message carried by a
range arrives in the window that (N-delivery) promises, provided the wire
meets this condition:

{defn Batching.Encodes}

A range that once sent stays alive meets it
({decl}`Batching.encodes_of_extending`); an implementation that stops
retransmitting superseded ranges has to meet `covered` itself. Applied to
the composed system, a correct validator's decline votes arrive by
`max(GST, D_s) + Δ` ({decl}`Composed.decline_votes_delivered`).

# Can the premises hold together?

* *The gate*, alone: a run with four validators, one Byzantine, that meets
  all its premises and both relies at once
  ({decl}`Gate.Witness.premises_satisfiable`), in which every opening is
  on time; and a run that is not eager
  ({decl}`Gate.WitnessStall.premises_satisfiable`): before GST the clock
  passes an enabled opening and completions are withheld, the gate blocks
  a slot because `B` slots below it are uncompleted, and one validator
  completes and opens a `d` later than the others.
* *One slot with declining*: three runs at one instant (`D = GST = 0`, four
  correct validators): every validator declines and the slot ends empty
  ({decl}`QChorus.WitnessDecline.Empty.premises_satisfiable`); one
  validator declines, never participates, and halts through the gadget
  with a non-empty meta-block
  ({decl}`QChorus.WitnessDecline.DeclinedHalt.premises_satisfiable`); one
  validator declines and then participates, and the bounded claims apply
  ({decl}`QChorus.WitnessBounded.DeclineParticipate.premises_satisfiable`).
  Three runs over time: the declines come before GST, every message is
  received by a validator that has declined and not halted, and both
  bounds of empty termination are reached
  ({decl}`QChorus.WitnessTimed.Empty.premises_satisfiable`); two validators
  halt before the deadline with a Byzantine validator's help and the
  fourth needs the third `Δ` of slot totality, the messages it does not
  read being delivered through the weaker (N-delivery)
  ({decl}`QChorus.WitnessTimed.ThirdDelta.premises_satisfiable`); a
  validator declines at `D` and participates one `Δ` later
  ({decl}`QChorus.WitnessTimed.Behind.premises_satisfiable`).
  Three more: the condition that nobody starts before `D − Δ` as a real
  constraint, with `D = 2Δ` and a clock that starts before the starting
  time ({decl}`QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable`);
  a Byzantine validator's vote for the root received by validators that
  declined, the slot still ending empty
  ({decl}`QChorus.WitnessExtra.ByzVote.premises_satisfiable`); a validator
  that declines, participates, receives the proposer's chunk, forms a fast
  entry and sends a path vote
  ({decl}`QChorus.WitnessExtra.LateChunk.premises_satisfiable`). It can
  receive the chunk only at `D` exactly: a chunk is recorded until `D`,
  and a decline happens at `D` or later.
* *The mixed case*: two correct validators decline, the third forms a
  fallback entry, the declined ones participate at `D + 2Δ`, every correct
  validator inputs to Coda and the slot ends through it; bounded and slot
  halting apply with Coda's part admissible for the bound
  ({decl}`QChorus.WitnessMixed.premises_satisfiable`). With GST later, the
  same run enters Coda's view before GST, so the premise on Coda's timers
  is in use ({decl}`QChorus.WitnessMixed.BeforeGst.premises_satisfiable`).
* *Coda's latency constant*: a run with a view entered before GST that
  meets every hypothesis of the bound
  ({decl}`Coda.LatencyWitness.bounded_decision_premises_satisfiable`). The
  decision in it comes at once, so the bound is not shown tight. A second
  run needs view changes: the correct validators' inputs differ, view 1
  ends without a decision, view 2's leader is Byzantine and silent, and
  every correct validator decides in view 3, within the termination bound
  ({decl}`Coda.ViewChangeWitness.run_view_change`); it meets the
  premises of the bound at the window `k = 3`, also with both failed
  views entered before GST
  ({decl}`Coda.ViewChangeWitness.runG_boundedAdmissible`). It walks two
  views, so the latency constant is not reached.
* *The composed system*: one configuration and one run meet the
  configuration, the parameter assumption, every premise on the run and
  (L-instant) on timely slots at once, and the composed claims are applied
  to it ({decl}`Composed.Witness.premises_satisfiable`). It is a regular
  run: GST is 0, every slot is opened at its starting time and ends on the
  fast path, nobody declines, nobody is Byzantine, and Coda receives no
  input. Its instances take idle steps for ever, which the one-clock
  reading of an instance asks for. A second run has a stall
  ({decl}`Composed.Witness.Stall.premises_satisfiable`): GST is 2, the
  clock passes slot 0's starting time with its opening enabled, every
  correct validator declines slot 0 through `on_deadline` before GST,
  halts in it while it has only declined, appends the empty meta-block,
  and is opened by the gate afterwards; the composed claims are applied to
  it too. Three more runs apply them. In one the stall spans the gate's
  full width ({decl}`Composed.Witness.Backlog.premises_satisfiable`): GST
  is 36, the 33 slots before it finalize but their last messages arrive
  only at GST, so the gate blocks slot 33; slots 33 to 35 are declined,
  and at GST the whole backlog is completed and the declined slots opened,
  at one instant. In one a slot is mixed
  ({decl}`Composed.Witness.Mixed.premises_satisfiable`): two correct
  validators participate, two decline and are opened late by the gate,
  every correct validator inputs to Coda before GST, and Coda decides. In
  one a validator is Byzantine
  ({decl}`Composed.WitnessByz.premises_satisfiable`): every correct
  validator receives its vote, path vote and `Finalized` message in every
  slot and counts them.
* *Coda's bound under Quantum Chorus*: one slot in which every correct
  validator inputs to Coda meets every premise of bounded halting, with
  Coda's part admissible for the bound
  ({decl}`Composed.Witness.Fallback.premises_satisfiable`).

# What to be sceptical about

* *The premise on Coda's timers* is not in the paper
  ({chapter Open}[chapter 8]). Every claim with a constant `Λ` rests on
  it.
* *`Λ` grows with `k`*, and the gate's width must be at least
  `(Δ + Λ)/τ` for Recovery.
* *Starting times `τ = 0` apart* are admitted by the configuration, but no
  run then meets the premises ((G-decline) would ask infinitely many
  openings or declines by one time), so the timed claims say nothing
  there. The witness has `τ = 1`.
* *A negative vote* no longer always says that a chunk was late: it may be
  a decline. In a timely slot, with `0 < Δ`, no correct validator
  declines, and the accountability lemmas count negative votes only there.
* *The constants count message delays.* A validator that is `K` slots
  behind opens and completes them in `K` steps at one instant; the local
  work grows with the backlog, and for a non-empty slot it includes
  retrieving the proposals.
* *The witnesses are small*: the Byzantine validator of the composed run
  sends what a correct one would, and its proposer is correct; Coda
  changes views only when run alone, never inside a slot; and no glue
  handler waits across a clock move before GST
  ({chapter Open}[chapter 8] has the list).
* *A timely slot has no decline*: with `0 < Δ` no correct validator ever
  declines in a run that meets (S-timely)
  ({decl}`QChorus.timely_none_declines`), so the results that take
  (S-timely) are never shown on a run with declining, and cannot be.
