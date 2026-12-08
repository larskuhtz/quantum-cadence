/-
A chapter of the guide. What the development leaves out, what is trusted, and the findings about the paper.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "What is not proven, and what was found" =>
%%%
file := "open"
%%%

_What the development leaves out, where a statement or a premise differs from the paper, what is trusted besides the kernel, and what was found about the paper along the way._

An audit is easier when the gaps are listed by the people who know them.
This chapter is that list. The working record behind it, with dates and
detail, is {src}`docs/Status.md`.

# Not formalized

* *The Conductor* ({cite}`sec:conductor`): the paper's outline (windows,
  an agreement on a core set, `FinalizedUpTo`) is not formalized. The
  development formalizes a different protocol for the same job, the fixed
  schedule ({chapter FixedSchedule}[chapter 6]), specified in
  {src}`docs/FixedSchedule.md` and not in the paper.
* *The memory bound of Coda* ({cite}`lem:coda:memory_complexity`). It
  counts words of an implementation's persistent memory, and the model has
  no representation of memory to count. The model does follow the rule the
  bound comes from, in this form: a validator receives only messages of
  its previous view and later ones, and no handler reads a row of an older
  view. The rows themselves are never deleted.
* *The signature and bit counts.* Of {cite}`lem:qv:complexity`, the proven
  part is that a correct validator sends each kind of message at most
  once. That each message carries one signature is a statement about a
  message format, which the model does not have. Of
  {cite}`lem:coda:message_complexity`, the proven part is the number of
  broadcasts of one view.
* *Slot safety.* The paper defines it as "a finalized block carries the
  slot's number" and says that it holds trivially. The model of one slot
  has no slot numbers; on the fixed schedule, logs and block lists agree
  position by position ({decl}`Composed.system_positional_log_safety`).
* *Below the fixed-schedule models* ({src}`docs/FixedSchedule.md` §8): the
  local work of catching up (a backlog of `K` slots is opened and completed
  in `K` steps at one instant, and the constants count message delays);
  the memory a validator keeps for declined slots, and how often a range
  message is retransmitted; when a slot's broadcasts may end, open in the
  paper too; crash recovery of the gate's and the glue's state; the
  retrieval of proposals for a slot a validator halted in without opening
  it; execution, which sees blocks only.
* *Cryptography.* Signatures, Merkle commitments and erasure codes are
  not modelled as algorithms. What the model takes from them: a message
  attributed to a correct validator was sent by it; a chunk is valid or
  not under a root, as an uninterpreted predicate. Hiding and quiescence,
  which the paper sets aside too, and the retrieval of a proposal from its
  chunks are outside the model.

# Where a statement differs in form from the paper

* *Speculation* ({cite}`lem:qv:speculation`) is stated as the
  contrapositive, with the proof of misbehaviour made concrete as two
  different votes of one validator held by correct validators.
* *Proposal inclusion* ({cite}`lem:qv:censorship`) takes the premise on
  same-instant order, which the paper does not state (finding P1 below),
  and `0 < Δ`, which the paper's `Δ` is. With declining it is needed: at
  `Δ = 0` a correct validator of a timely slot could decline at the
  deadline and participate at the same instant, and its `⊥` vote for a
  correct proposer could, with one Byzantine vote, keep that proposer's
  root out of the outcome (finding F-C2-1 below).
* *Halting with declining.* {cite}`clm:qv:halting` and the bound under "On
  halting" are also proven with "participates" read as "participates or
  has declined", which is a weaker antecedent
  ({decl}`QChorus.halting_totality`). A negative vote no longer always
  says that a chunk was late; outside timely slots it may be a decline.
* *The halting gadget* ({cite}`clm:qv:gadget`) is stated over executions
  and, separately, over what a reachable state holds.
* *Coda's contract properties* are stated over reachable states and the
  inputs made so far, not over complete executions. This is the stronger
  form.
* *Thresholds.* The models speak of sets that a threshold predicate
  accepts. Where the paper says "`2f + 1` messages", the model has "the
  messages of a set of at least `2f + 1` validators"
  ({chapter Models}[chapter 4]). For the counting form of Coda's
  view-change rule ({cite}`app:coda:count`), that both readings produce the
  same echoes is argued in prose and not formalized
  ({chapter Modules}[chapter 5]).

# Premises that are stronger than a proof needs

Each premise is stated once and taken whole by every result that needs
part of it. So some results assume more than their proofs use. Known
cases:

* the part of the same-instant premise about votes has a time bound, and
  only the order is used;
* {cite}`lem:qv:acc-half` uses one of the two equations on the deadlines
  and no delivery of chunks;
* the generic forms of {cite}`lem:qv:termination` and
  {cite}`lem:qv:eventualhalting` take both properties of the contract's
  timed level and use only termination. The composed results are not
  affected, since Coda has both;
* Coda's timer premise asks the expiry also of a validator that has
  stopped ({chapter Timed}[chapter 3]);
* {decl}`QChorus.empty_termination` asks that no correct validator
  participates before `max(t, GST) + 2Δ`; the proof uses it up to
  `max(t, GST) + Δ`.

A surplus in a premise makes a result weaker than it could be. It does not
make it wrong.

# The seam between the two protocols

The timed results that depend on Coda assume that Coda's part of the run
is admissible in Coda's own sense (`System.CodaAdmissible`,
{chapter Timed}[chapter 3]). That is an assumption about the run. A
statement of Coda's five premises directly over the composed run, with a
proof that they imply it, would be easier to judge and does not exist yet.
What exists is evidence that the assumption can be met: the witness run in
which Coda runs inside Quantum Chorus and decides.

# Not witnessed, and open

* The antecedents of the two accountability results: no exhibited run has
  a correct validator that has not finalized by `D + 2Δ`.
* A decision with an `ALLSAFE` entry, and a lock carried across a view
  change. One run of Coda decides in view 3, after a view that fails by
  disagreement and one whose Byzantine leader is silent
  ({decl}`Coda.ViewChangeWitness.run_view_change`); its view changes find
  no lock, and it reaches the latency constant only with slack. Every
  other exhibited run decides in view 1.
* The two mutation tests stop before the violation of the safety property
  itself ({chapter Models}[chapter 4]).
* *The composed fixed-schedule system*: five runs meet its premises, a
  regular one ({decl}`Composed.Witness.premises_satisfiable`), one with a
  stall before GST in which every correct validator declines slot 0
  ({decl}`Composed.Witness.Stall.premises_satisfiable`), one with a stall
  over the gate's full width and a backlog opened at GST
  ({decl}`Composed.Witness.Backlog.premises_satisfiable`), one with a
  mixed slot in which Coda receives inputs and decides
  ({decl}`Composed.Witness.Mixed.premises_satisfiable`), and one with a
  Byzantine validator whose messages are counted
  ({decl}`Composed.WitnessByz.premises_satisfiable`). Not exercised: a view
  change of Coda inside a slot, and whether Quantum Chorus can give
  correct validators different inputs to Coda, which one would need; a
  Byzantine proposer, or a Byzantine message that differs from the correct
  ones; a glue handler left pending while the clock moves before GST; a
  vote delivered to a recipient that has not halted; a slot that cannot
  finalize before GST without Coda.
* *One slot with declining*: the runs exercise declining at one instant
  and over time, the mixed case with Coda running, Coda's view entered
  before GST, the third `Δ` of slot totality, a validator behind, the
  condition that nobody starts before `D − Δ` as a real constraint, a
  Byzantine validator's positive vote, and a late participant that
  receives a chunk. Not exercised: a view change of Coda under Quantum
  Chorus (every run decides in its first view), a Byzantine positive vote
  that counts toward a fallback entry, a fallback entry for a root, and
  the term `ℓ_fb` in a bound that is reached. The weaker disjunct of the delivery premise cannot be used
  in any run in which every correct validator declines: every correct
  vote there is a decline vote.
* *The gate*: besides the eager run, one with a stall, a blocking width
  and a validator behind ({decl}`Gate.WitnessStall.premises_satisfiable`).
  From slot 3 on it is eager, so no validator lags after GST, and no run
  reaches the completion bound `T_s + Λ` exactly.
* *The reachability queries* of the declining rules and of the glue are
  met at instances with one validator, where one message meets a
  threshold.
* *Range messages*: the batching lemma ({decl}`Batching.batching`) gives
  the arrival of a per-slot message carried by a range in the window of
  (N-delivery). That an implementation which sends ranges meets the
  model's delivery premise `QChorus.NDelivery` is not a theorem; the lemma
  stops at arrival, and whether the recipient keeps the message is the
  model's.

# What is trusted besides the kernel

* *Lean's kernel* and the three standard axioms.
* *Veil's translation* of a model's text into a transition system
  ({chapter Argument}[chapter 1], item 5). The solver, and the machinery
  that turns its answers into proofs, are not trusted: what they produce
  is checked.
* *The locality script* is a syntactic check and trusts the naming of the
  rows: that a row called `local_x i` is state of `i`.
* *The label map of the paper*, {src}`docs/paper-labels.tsv`, was read
  from the PDF. A wrong entry would make a citation in the documentation
  point to the wrong place. It would not affect a theorem.

# Findings about the paper

None of these has been reported to the authors yet.

*P1. Same-instant order.* Nothing in the paper orders a message delivered
at an instant against a rule that time reaching that instant triggers. The
proofs of {cite}`lem:qv:censorship` and {cite}`lem:qv:acc-half` need the
delivery first: a chunk delivered at exactly `D`, votes delivered at
exactly `D + Δ`. As written, by our reading, each lemma has a counter-run
in the paper's model. The counter-runs are described in prose
({src}`docs/dev/DesignReview1.md`; the one for {cite}`lem:qv:censorship`
also in {src}`docs/dev/AuditQChorus.md`) and are not formalized. The
development adds the premise `QChorus.LInstant`. A fix in the
paper would be a convention: a validator handles the messages delivered at
an instant before the rules that time reaching that instant triggers.

*P2. "The first set `S` obtained"* ({cite}`ln:qv:clean`) does not say
first in which order, and the choice is not in the list of persistent
variables. No proof depends on which clean set is chosen.

*P3. The halting bound.* The prose under "On halting" gives
`max(T, H, GST) + 2Δ` and cites {cite}`lem:qv:eventualhalting`, which
states `max(T, GST) + Δ`. The prose bound follows from the lemma with
{cite}`clm:qv:halting`; both are proven
({decl}`System.halting_by`, {decl}`System.halting_bound`).

*P4. The two-delay decision* of the leaderless view needs that no correct
validator stops before it sends its `Vote2`. The proof of
{cite}`lem:qv:acc-f` covers this by a case split; the prose statement in
{cite}`sec:fallback-implementation`, "The leaderless view", does not
mention it.

*P5. Clocks.* {cite}`sec:model` assumes synchronized clocks;
{cite}`sec:coda:description` says that Coda's proofs allow arbitrary drift
before GST. The Quantum Chorus model follows the first, Coda's timer
premise the second. The two differ only before GST, and no result about a
timely slot is affected.

*P6. Coda has no latency constant under the paper's premises.*
{cite}`lem:coda:termination` bounds the decision by `τ(V*) + 5Δ`, and
nothing bounds when `V*` is entered after GST: a view entered before GST
with a Byzantine leader ends only when its timers expire, and with
clocks that may drift arbitrarily before GST a timer started then is
constrained only to expire eventually (`Coda.TimerPunctual`). The
paper's expectation of a constant grace period ({cite}`sec:model`,
{cite}`sec:conductor`) needs more. The development adds the premise
`Coda.TimerBounded`, a timer running at GST expires by `GST + 5Δ`, which
follows from drift-free clocks after GST ({cite}`sec:coda:description`) if
a timer running at GST shows a non-negative elapsed time then; with it
Coda decides within `(9k + 5)Δ` ({decl}`Coda.bounded_decision`). Only the
claims with a constant take it.

The open questions to the authors are P1, whether the same-instant order
is what they intend, and P6, whether a timer running at GST is meant to
expire by `GST + 5Δ`.

# Findings on the fixed schedule

The specification of the fixed schedule ({src}`docs/FixedSchedule.md`) was
changed where a proof showed a statement false as first written. Each
change is a hypothesis of the kind the paper's results already take, not a
premise about runs.

* *F-C2-1.* Proposal inclusion needs `0 < Δ` once validators can decline
  (above).
* *F-C3-1.* {decl}`QChorus.slot_totality` takes (S-clock): "a decline
  happens at the deadline or later" is the guard of `decline`, which reads
  the model's clock, and only (S-clock) makes that the run's clock.
* *F-C4-1.* The bounded claims take `0 ≤ ℓ_fb`, and slot halting `0 ≤ d`.
  The time domain may have negative elements, and with a negative constant
  the bound can lie before the deadline or before GST.
* *F-X2-1.* The composed claims take, as a condition on the configuration,
  that some root passes the decode check: a correct proposer participates
  only by proposing, and one that has opened a slot can no longer decline
  it, so without a proposal it would never be active in the slot.
