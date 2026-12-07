/-
A chapter of the guide. The liveness and timing results, every premise they take, and the runs that meet the premises.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "The timed claims" =>
%%%
file := "timed"
%%%

_The liveness and timing results as Lean states them, every premise they take as a definition, and the runs that show the premises can hold together._

A timed result has the form "for every run that meets these premises, …".
Its weight is in the premises: a result is only as good as the assumptions
are true of real networks and real validators. So this chapter gives every
premise in full before the results, and ends with what a careful reader
should be sceptical about. The definitions are in
{src}`QuantumCadence/QChorus/Schedule.lean` and
{src}`QuantumCadence/Coda/Schedule.lean`, the results in
{src}`QuantumCadence/System/Timed.lean`. {src}`docs/Premises.md` lists the
premises on one page.

# Runs

A run is an infinite sequence of states of a transition system, each step
labelled with the action that was taken:

{defn QuantumCadence.LRun}

A timed run adds a clock reading at every index and the run's global
stabilisation time. The clock never goes back and passes every time, which
is the paper's "each validator executes only finitely many handlers in any
finite time interval" ({cite}`sec:model`):

{defn QuantumCadence.TLRun}

{defn System.TimedRun}

So `r.at' n` is the state at index `n`, `r.lbl n` the action taken from
it, `r.clk n` the time at which the run is in that state, and `r.gst` is
GST. Several steps can happen at one time. An action is *enabled* at a
state if it has a transition from it:

{defn QuantumCadence.Enabled}

Three abbreviations say what has happened by a time:

{defn QChorus.ParticipatesBy}

{defn QChorus.FinalizedBy}

{defn QChorus.HaltedBy}

{defn QChorus.AllParticipate}

In these and in the premises below, `QRun th` is a timed run of the Quantum
Chorus model, `Participating`, `HasFinalized` and `Halted` each read one row
of a state, and `r.ref N` is the later of `r.clk N` and GST
({decl}`QuantumCadence.TLRun.ref`): after GST it is the time of step `N`.

# The premises about Quantum Chorus's part of the run

Every premise binds correct validators only. Nothing is assumed about a
Byzantine validator or about a message it sends.

## Message delivery

{defn QChorus.DeliveryStep}

{defn QChorus.NDelivery}

The case "its receive action is disabled" is not a loophole for the
network. When each receive action is enabled is a proven theorem, for
instance {decl}`QChorus.Liveness.enabled_recv_vote_iff`, and the conditions
are the ones the description above lists. The case "not owed" concerns a
validator that has declined the slot and does not participate
({chapter FixedSchedule}[chapter 6]): it is not owed a vote that names a
root or a path vote with an entry other than a fast `⊥`, the messages that
none of its steps reads. A validator that participates is owed every
message.

## Rules fire at once

{defn QChorus.LEager}

This is the strongest of the premises and deserves a careful reading. It
does not say which action is taken next. It says that time does not pass
while a correct validator has a rule to apply, from GST on. Which labels
are rules is an explicit list. Receptions, `participate`, `propose` and
the steps of the environment are not on it:

{defn QChorus.IsRule}

The premise could be unsatisfiable if a rule stayed enabled after firing;
{decl}`QChorus.eager_fires_once` proves that no rule does.

## Clocks

{defn QChorus.SClock}

The second field makes the rules that wait for a deadline fire at the
deadline: the clock may not jump over `D`, `D + Δ` or `D + 2Δ`.

## The timely slot

{defn QChorus.STimely}

## Same-instant order: the premise that is not in the paper

{defn QChorus.LInstant}

The paper's model lets a message arrive at any time in a closed interval
`[τ, τ + Δ]` and lets a rule fire when time reaches a deadline. When both
happen at the same instant, nothing in the paper says which comes first.
The proofs of {cite}`lem:qv:censorship` and {cite}`lem:qv:acc-half` need
the message first: a chunk that arrives exactly at `D` must count for the
vote cast at `D`. Without that, by our reading, each lemma has a
counter-run in the paper's own model. The counter-runs are described in
prose ({src}`docs/dev/DesignReview1.md`; the one for
{cite}`lem:qv:censorship` was reconstructed independently in
{src}`docs/dev/AuditQChorus.md`) and are not formalized. The premise
states the order, and only
{decl}`System.proposal_inclusion` and {decl}`System.accountability_half`
take it. It is a finding about the paper
({chapter Open}[chapter 8]); a reader should decide whether "a validator
handles what has arrived before it acts on a timer" is an acceptable
assumption about an implementation.

# The premise about Coda's part of the run

Three results depend on Coda making progress: termination, the first
part of halting, and accountability under `f` faults. What they assume
about Coda is one premise:

{defn System.CodaAdmissible}

This is the one statement in the chapter that needs machinery to read:
`fbComponent` picks out Coda's state, `liftRun` and `partRun`
({src}`QuantumCadence/PartProjection.lean`) turn the run into a run of
that part, in which a step of the whole system that does not move Coda is
a stutter. The premise is assumed of the run. It is not derived from
premises on the composed run, so it is the reader's to accept: it says
that Coda, where it runs, runs under its own assumptions. Those are:

{defn Coda.Admissible}

{defn Coda.Delivery}

{defn Coda.Eager}

{defn Coda.NoCrashAfterGst}

{defn Coda.TimerPunctual}

{defn Coda.LeaderRotation}

The words in these definitions are Coda's observables, each a one-line
definition in {src}`QuantumCadence/Coda/Schedule.lean`: `Holds` and
`Alive` say that a validator holds a message and that its sender has sent
it and not abandoned it ({decl}`Coda.Holds`, {decl}`Coda.Alive`), `EntersAt`
that a validator enters a view at a step ({decl}`Coda.EntersAt`),
`ViewPlus V j W` that `W` is `j` views after `V`
({decl}`Coda.ViewPlus`), and `CorrectLeader` that a view's leader is
correct ({decl}`Coda.CorrectLeader`).

Delivery and eagerness are the same two premises as above, over Coda's
messages and rules. The other three are Coda's own: a correct validator
may crash and lose its volatile state before GST and not after; a view
timer runs for exactly `5Δ` once clocks are synchronized; and the leader
schedule, which the model leaves arbitrary, reaches a correct leader in
every window of some fixed length, as round-robin rotation does.

# The hypotheses on the configuration

Besides the premises on the run, a result may need:

* `0 < Δ`;
* finitely many validators (`Fintype node`);
* for the three results that depend on Coda, finitely many proposers
  (`Fintype proposer`);
* that the correct validators contain a supermajority
  ({decl}`QuantumCadence.ByzNodeSetHonestQuorum`), which holds whenever at most `f` of
  `n ≥ 3f + 1` are Byzantine ({decl}`QuantumCadence.byzNodeSetFinGen_honest`);
* that every view of Coda has a next view
  ({decl}`Coda.ViewsHaveSuccessors`), which holds for views numbered by
  the natural numbers;
* for the accountability results, that the two later deadlines are `D + Δ`
  and `D + 2Δ`, written out in the statement;
* for {cite}`lem:qv:acc-half`, that the thresholds are counts at
  `n = 3f + 1` ({decl}`QuantumCadence.QuorumCounts`) and that at most
  `⌊f/2⌋` validators are Byzantine ({decl}`QChorus.FewFaults`).

At the paper's quorum system the finiteness of the validators, the correct
supermajority and the next views are proven and disappear from the
statements ({src}`QuantumCadence/System/PaperSetting.lean`).

# The results

## Proposal inclusion

{claim System.proposal_inclusion}

## Termination

{claim System.termination}

No bound is claimed, as in the paper.

## Halting

{claim System.eventual_halting}

{claim System.halting_by}

{claim System.finalize_after_halt}

{claim System.halting_bound}

The last one is the bound that the paper's prose gives under "On halting";
the paper's {cite}`lem:qv:eventualhalting` states the bound of
`halting_by`, and the prose bound follows from it with
{cite}`clm:qv:halting`. The last two also hold with "participates" read as
"participates or has declined", a weaker antecedent
({chapter FixedSchedule}[chapter 6]).

## Accountability

{defn QChorus.ConflictingChunks}

{defn QChorus.ChunkHeld}

{defn QChorus.NegativeVotesHeld}

{claim System.accountability_half}

{defn QChorus.FallbackPathVotesHeld}

{defn QChorus.VoteEquivocation}

{claim System.accountability_f}

For the two kinds of evidence that are equivocations (two chunks, two
votes), {decl}`System.evidence_sound` of the previous chapter says that
they cannot be those of a correct validator. In the second result the
equivocation is of a validator `w`, which need not be the proposer. For
the other two kinds nothing of that sort is proven.

# Can the premises hold together?

A result of the form "premises imply conclusion" is empty if no run meets
the premises. Four runs are constructed, each a closed formula for the
state at every index, with every step proven to be a transition of the
model and every premise proven of the run.

*Quantum Chorus running Coda, on the fallback path.* Four validators, the
fourth Byzantine and the only proposer. Its chunk reaches one validator,
so the correct validators vote differently, take the fallback path, input
to Coda, Coda decides, and all three finalize and halt.

{claim System.FallbackWitness.premises_satisfiable}

{claim System.FallbackWitness.run_terminates}

*Quantum Chorus running Coda, on the fast path*, all four validators
correct ({decl}`QChorus.Witness.premises_satisfiable`). Coda gets no input
in it.

*Coda alone*, deciding in two message delays
({decl}`Coda.Witness.unanimous_fast_premises_satisfiable`), and an infinite
run in which no validator ever stops and views keep changing
({decl}`Coda.TerminationWitness.termination_premises_satisfiable`).

Not witnessed: the antecedents of the two accountability results. In each
run exhibited every correct validator has finalized by `D + 2Δ`, so
those two results are applied to no run. Their premises are met in the
runs above. No run in which a correct validator is in fact late has been
constructed; by our reading, not checked, one would need a Byzantine
proposer that splits the votes and, for {cite}`lem:qv:acc-f`, a view of
Coda that times out.

# What to be sceptical about

* *Eagerness is an idealisation.* Local computation takes no time, as the
  paper says. A real validator needs time to verify signatures and decode;
  the results say nothing about a system in which that time matters
  against `Δ`.
* *The same-instant order* is an assumption that the paper does not state.
* *Coda's part* is assumed admissible, not derived.
* *The clock stops at deadlines* and is one global clock. The paper
  assumes synchronized clocks in {cite}`sec:model`; for Coda it allows
  drift before GST, and Coda's timer premise follows that.
* *Timers of stopped validators.* Coda's timer premise asks the expiry
  also of a validator that has stopped Coda. The event has no effect,
  since every rule of Coda requires that the validator has not stopped,
  but a run that meets the premise contains it.
