# Design of the Quantum Cadence verification

This document fixes, before any model is written, what is formalized, at
which abstraction, with which statements and premises. It is the reference
for implementation sessions. A decision recorded here is changed here first.

Working notes that informed it (not part of the audit surface):
[dev/CadenceArchitectureDigest.md](dev/CadenceArchitectureDigest.md) (how the
Cadence verification is built) and
[dev/CadenceLessonsDigest.md](dev/CadenceLessonsDigest.md) (what went wrong
there and what to do from the start). Plan and progress:
[Status.md](Status.md).

## 0. Target and scope

**The target** is one revision of the paper repository: commit `4e799f2`
(2026-10-26) of *Quantum Cadence: Post-Quantum Consensus with Multiple
Concurrent Proposers*. Its Sections 3–6 and both appendices are
byte-identical to the arXiv submission of 2026-10-23 (commit `eb17ea6`);
the two revisions differ only in Related Work and the bibliography.
Citations give the reference as the rendered paper shows it, with the LaTeX
label in parentheses. The label map [paper-labels.tsv](paper-labels.tsv) is
the authority, and `scripts/paper-cites.sh` checks every citation against
it.

**In scope** — everything the paper states as a lemma or claim:

| Paper | Content |
|---|---|
| Section 3 (`sec:model`) | the model: faults, unreliable authenticated channels with retransmission, crashes and persistent memory, partial synchrony, timely slots |
| Section 4 (`sec:protocol`), Algorithm 1 (`alg:qv1`) | Quantum Chorus: the slot consensus |
| Step 6 of Section 4.1 | the fallback-consensus primitive and its four properties |
| Section 5 (`sec:fallback-implementation`), Algorithm 2 (`alg:fallback`) | Coda |
| Appendix A (`app:slot`) | proofs for Quantum Chorus |
| Appendix B (`app:coda`) | proofs for Coda |

**The fixed schedule.** The branch `fixed-schedule` formalizes, besides
one slot, a protocol that runs the slots: Quantum Chorus over Coda in every
slot, scheduled by the rules of the fixed-schedule proposal,
[FixedSchedule.md](FixedSchedule.md). They are three: a *gate* with one
parameter `B` opens the slots on a schedule fixed from genesis; a validator
that has not opened a slot when its deadline passes *declines* it, an input
of Quantum Chorus that casts the vote with every entry `⊥`; and the decline
votes of consecutive slots travel as *range messages*. The gate takes the
place of the Conductor that Section 6 (`sec:conductor`) outlines, and it is
not that outline: there are no windows, no agreement on a core set and no
`FinalizedUpTo` message. So on this branch the formalization corresponds to
the paper's one-slot protocol (Sections 3–5, Appendices A and B), with
Algorithm 1 (`alg:qv1`) extended by `decline` and the guards that go with
it (§5.3), and to FixedSchedule.md for everything above one slot. That
document is the authority on the rules of the change, on its claims and on
the arguments for them; this one records how the models state them.

**Out of scope**, with the reason:

* Section 6 (`sec:conductor`) as the paper outlines it. The paper states
  "this version of the paper outlines these changes but does not specify
  them in full or analyze them": there is no algorithm and no lemma to
  formalize. The gate replaces it (above). What Section 6 expects of the
  Conductor without proof (a bounded number of open slots, openings of a
  slot within a constant of one another after GST, a grace period after
  which every slot is timely) is proven of the gate in the composed system
  (§7.3).
* Hiding: the paper does not address it (Section 4.2). Quiescence in the
  paper's sense neither; what the model states is that a correct validator
  that has neither opened nor declined a slot is silent in it
  (`silent_unless_active`, §5.4).
* The retrieval mechanism for proposals (Section 4.1, data availability):
  the paper assumes it and places it outside the protocol. We prove what
  the paper proves: some correct validator holds the proposal. A validator
  that halts in a slot it has not opened relies on the same mechanism.
* When a slot's broadcasts end: open in the paper ("In this version, these
  broadcasts never end", Section 4.1 (`sec:qv:description`)), and not
  stated here.
* Sections 7–8.

## 1. Principles

These come from the Cadence project's record. Each is a rule here.

1. **The audit surface is: the models, the contracts between them, the
   end theorems with their named premises, and the locality rules.** The
   models are the two consensus models and, on the fixed schedule, the gate
   and the glue (§2); the contracts are
   [Interfaces.lean](../QuantumCadence/Interfaces.lean) and
   [SlotInterfaces.lean](../QuantumCadence/SlotInterfaces.lean). Nothing
   else has to be believed. Invariants, proof files and lemma libraries are
   kernel-checked and are not read by an auditor.
2. **Trust scaffolding first.** `veil.smt.trust false` everywhere, an index
   page ([QuantumCadence.lean](../QuantumCadence.lean)) with an axiom pin per
   end result, `#veil_status` pins predicted by formula, before the first
   invariant.
3. **The models are distributed by construction** (§3). A correct validator's
   handler reads its own state only. Reception is explicit. There is no
   meta-level soundness argument for a network abstraction.
4. **The whole module interface is modelled from the start**: participate,
   input, output, finalize, halt, stop taking part.
5. **Statements before proofs.** Every claim and every premise is a named
   `Prop`-valued definition, written and reviewed before its proof. A
   premise is never introduced because a proof needed it.
6. **A non-vacuity witness with every timed claim**, and one for the
   composed system.
7. **The model is never narrower than the paper.** Where the model departs
   from the pseudocode it is wider (more behaviours), and §8 lists every
   such place. A guard the paper does not have is a defect.
8. **Counting lives in plain Lean.** The Veil models keep thresholds
   first-order over abstract quorum sorts. Arguments that partition a set or
   do arithmetic (`⌊f/2⌋`, pigeonhole) are plain-Lean theorems at the
   concrete family `Fin n`, `n = 3f+1`.
9. **One home per fact**; living documents in the present tense; history in
   a ledger.

## 2. Architecture

```
QuantumCadence/
  Support: QuorumCounting, ByzQuorum, ViewOrder, Run (Run/TimedRun),
           Fairness, Timed, Tooling, ProofPrelude      (carried over from Cadence)
  Encoding.lean          the decode/re-encode check as one verdict (plain Lean)
  Interfaces.lean        FallbackConsensusSafety / …Temporal / FallbackConsensus
  Coda.lean              Veil model of Algorithm (alg:fallback)
  Coda/Proofs/*, Certify, Compose      Coda ⊨ FallbackConsensusSafety
  Coda/Liveness*, Temporal, Witness    Coda ⊨ FallbackConsensusTemporal
  QChorus.lean           Veil model of Algorithm (alg:qv1), consuming the contract
  QChorus/Proofs/*, Certify            safety of Quantum Chorus over any fallback
  QChorus/Claims, Schedule, Liveness/*, Halting, Termination, …
                         the timed lemmas over the contract, with witnesses
  System.lean            Quantum Chorus at the Coda instance: no contract hypothesis
  System/*               the timed lemmas at the Coda instance; the paper's quorum system

  The fixed schedule (FixedSchedule.md):
  Coda/Liveness/Timed, Coda/Latency, Coda/Witness/Latency
                         Coda's latency constant (§7.2)
  QChorus/Liveness/Empty, Bounded; QChorus/Witness{Decline,Bounded}
                         the timed claims with `decline` (§5.5)
  QChorus/Certificate    a collection of Finalized messages determines the outcome
  SlotInterfaces.lean    OrchestratorSafety / …Temporal, SlotConsensusSafety / …Temporal (§4.3)
  QChorus/Compose, SlotTemporal        Quantum Chorus ⊨ SlotConsensus
  Gate.lean              Veil model of the gate, consuming nothing
  Gate/Proofs/*, Certify, Compose      Gate ⊨ OrchestratorSafety
  Gate/Schedule, Induction, Boundedness, EagerRun, Temporal, Witness
                         the gate's timed claims in rely form; Gate ⊨ Orchestrator
  Glue.lean              Veil model of the glue, consuming both slot-level contracts
  Glue/Proofs/*, Certify, Log          log safety against the contracts
  Composed/*             the glue at the gate and Quantum Chorus over Coda:
                         system safety, the timed claims of the composed system
  Batching.lean          range messages: the batching lemma
  Blocks.lean            blocks, and block safety
QuantumCadence.lean      the index: every end result and its axiom pin
```

Dependencies between the models: `Coda.lean` and `QChorus.lean` do not
import each other. Both import `Interfaces.lean` only through their
composition files (`Coda/Compose.lean`) or their class constraint
(`QChorus.lean`). `System.lean` is the only file that sees both.

On the fixed schedule, `Gate.lean` imports no contract: it implements
`OrchestratorSafety` (`Gate/Compose.lean`). `Glue.lean` consumes
`OrchestratorSafety` and `SlotConsensusSafety` as class constraints, as
Quantum Chorus consumes the fallback consensus, and never sees a model.
`SlotInterfaces.lean` is imported by neither consensus model, so an edit to
it re-checks neither. `Composed/System.lean` is the only file that sees the
gate, Quantum Chorus and Coda together; the rest of `Composed/` states and
proves the timed claims of that system. The rules of the gate and of the
glue are those of FixedSchedule.md §2.1 and §2.3; the model files' headers
say how they are written.

Both models use the family shape from the start (model file with a VC
registry, one proof file per action, a certificate with the `#veil_status`
pin). Liveness and every timed claim are plain Lean over runs of the
generated transition systems and add no VC.

## 3. Fault and network model

This section is the model of Section 3 (`sec:model`). It replaces Cadence's
monotone message pool. The reason is in the paper's rules themselves: they
read received sets negatively (the `else` branches of the path vote and of
adoption), they cap acceptance at one message per sender, and in Coda a
crash erases received messages. All three need the received set as state.

### 3.1 Actors and state kinds

| Kind | Naming | Meaning |
|---|---|---|
| Sent | `msg_<type> s …` | validator `s` has initiated the send or broadcast of this message. Sender first. Only ever set to `true`. Rows exist only for correct senders. |
| Received | `rcv_<type> i s …` | validator `i` holds this message from sender `s`. Owner first, sender second. Coda's acceptance rows `rcv_acc_* i s …` are of this kind. |
| Local | `local_<name> i …` | other state of validator `i`. Owner first. |
| Environment | `now`, `env_timer i V` | global time (Quantum Chorus); a view timer of `i` having expired (Coda). Not reset by a crash. |
| Sub-protocol | `fb_st`; in the glue `os` and `sc_state s` | the abstract state of a module the model consumes through a contract, changed only through that contract's operations: the fallback consensus (`fb_st`), the orchestrator (`os`), the instance of slot `s` (`sc_state s`). |
| Auxiliary | `aux_<name>` | history for statements and proofs. Written by actions, read by none. |
| Configuration | `immutable …` | fixed per execution. |

### 3.2 The locality rules

* **L1 (handlers).** A handler of validator `i` requires `¬ is_byz i`. It
  reads only: `rcv_* i …`, `local_* i …`, `msg_* i …` (what it sent), the
  environment state (a per-validator environment row only at index `i`),
  configuration, and the fallback consensus at index `i`.
  It writes only `rcv_* i`, `local_* i`, `msg_* i` (the latter only
  `:= true`), `aux_*` (at any index: no action reads them), and the
  fallback state through an input at index `i`.
* **L2 (reception).** The only read of another validator's state is in a
  receive action `recv_<type> i s …`, and it has exactly this form:
  `require is_byz s ∨ msg_<type> s …` (for a point-to-point message, at
  recipient `i`), together with `¬ is_byz i` and conditions on `i`'s own
  state. It writes `rcv_<type> i s …` only, with the content it received.
  The only point-to-point message of the two models is the chunk (L6);
  every other message is a broadcast.
* **L3 (Byzantine validators).** They have no actions and own no state. The
  disjunct `is_byz s` in L2 is their whole behaviour: a correct validator
  may receive, at any time, any message attributed to a Byzantine sender,
  and different recipients may receive different ones.
* **L4 (environment).** The environment actions are `tick`,
  `expire_timer` and `crash`, and a model cannot add to that list. They
  write environment state, and `crash i` resets the volatile rows of one
  validator (§3.4). They read nothing of any validator. The internal step
  of the fallback consensus (`fb_step`) is a class of its own: it changes
  `fb_st` through the contract's `step` and touches nothing else.
* **L5 (auxiliary).** No action reads an `aux_*` row.
* **L6 (chunks).** `msg_chunk p r v` is indexed by a proposer; its sender is
  `pnode p`. L1 and L2 apply with that sender.

**The gate and the glue.** The same rules apply to the two models of the
fixed schedule. The gate (`Gate.lean`) has one environment action, `tick`,
and its handlers read the actor's own rows, the clock and configuration.
The glue (`Glue.lean`) has no environment action and no message: its
handlers read and write the sub-protocol states `os` and `sc_state s`
through their contracts only. For it, L1's "the fallback consensus at index
`i`" reads "a sub-protocol at index `i`": a handler of `i` reads a
contract's observation at `i` only, and gives a contract's input at `i`
only. One observation has no validator index:
`sc.deadline_passed (sc_state s)`, that the slot's deadline has passed, is
a reading of the clock, which every validator has, as `now` is global. The
internal steps `orch_step` and `sc_step s` are of the class of `fb_step`
(L4): each changes its own sub-protocol state through its contract's `step`
and touches nothing else.

These rules are syntactic: every relation's kind is in its name and every
index position is fixed. `scripts/locality.py` checks them, on all four
model files, and generates the per-action audit table. It fails closed: a
construct it cannot classify is an error. Its header lists what it does not
see. The main items: it trusts names (that `local_x i` is state of `i`), it
does not look at `safety` and `invariant` statements, which are not
actions, and which contract fields are inputs, which are observations
(which of them global), which is the internal step and which are pure is a
table in the script (`CONTRACTS`), one entry per contract class
(`FallbackConsensusSafety`, `OrchestratorSafety`, `SlotConsensusSafety`),
that must match [Interfaces.lean](../QuantumCadence/Interfaces.lean) and
[SlotInterfaces.lean](../QuantumCadence/SlotInterfaces.lean). A contract
field that is not an operation (such as `fb.reachable`) is not allowed in
an action: a guard does not restate a contract property.

### 3.3 What the rules model, sentence by sentence

| Paper (Section 3) | Model |
|---|---|
| "point-to-point authenticated channels: the recipient of a message can tell who sent it" | L2: a receipt row names its sender, and for a correct sender it requires the sent row. |
| "Reliability, however, is not assumed" | Receive actions are never forced in the untimed models. |
| "retransmits it, again and again"; "received by every correct recipient, including after the recipient recovers" | A sent row stays; a receive action can fire at any later time, and again after a crash. |
| "explicitly abandoned" (Coda only, on view entry) | Not state. *Alive* is a derived predicate of the sender's state (§7.1). The untimed models allow reception of abandoned messages, which is wider. |
| "at most `f` are Byzantine and may deviate arbitrarily" | L3, and the quorum axioms of `ByzNodeSet`. |
| "A crash strikes only between handler executions" | Actions are atomic; `crash` is an action. |
| "leaves the validator's persistent memory intact … wipes the rest" | §3.4. |
| "We assume that a crash does not abandon the validator's ongoing broadcasts" | `crash` leaves `msg_*` rows. |
| signatures (accountability only) | A receipt row attributed to `s` is a message signed by `s`. Evidence of misbehaviour is a pair of receipt rows held by correct validators (§5.4). `evidence_sound` proves no correct validator is ever accused. |

### 3.4 Persistence

Quantum Chorus persists every received message of the slot and every
variable of Algorithm 1 (`alg:qv1`) (its "Local variables (persistent
memory)" and Rules). Two things a validator computes are not in that list:
which clean set it obtained first, and that it has speculatively finalized.
A crash can therefore change which clean set is "first" after recovery. The
model covers this without a crash action: it lets a validator record any
clean set (§8), and nothing forces a step before GST, after which there are
no crashes. So the Quantum Chorus model has no crash action. That a crashed
validator takes no step is covered by the untimed model imposing no
fairness and by the timed premises starting at GST.

Coda persists its view, guards, locks, its own votes and echoes, the
decision flag and the entry time, and does not persist received messages
(Section 5.1, State). The Coda model has `crash i`, which sets every
`rcv_* i …` row of `i`, acceptance rows included, to `false`. In the
composed system a validator's Coda part crashes on its own; the paper
crashes the whole validator, which is the same thing because the Quantum
Chorus part has nothing to lose (§8).

### 3.5 Quorums

`instantiate nset : ByzNodeSet node nodeset` (Veil) and
`instantiate cnt : ByzNodeSetCounting node nodeset nset` (carried over).
"`2f+1` messages" is `∃ q, supermajority q ∧ ∀ s, member s q → …`;
"`f+1` messages" uses `greater_than_third`. "From different validators" is
the set. At `Fin (3f+1)` with at most `f` Byzantine these formulas are
exact: the family contains every set of the stated size
(`ByzQuorum.lean` proves the axioms for it; they are not assumed).

## 4. The contract: `FallbackConsensus`

Step 6 of Section 4.1 defines the primitive: "Byzantine agreement with
per-proposer strong unanimity". Section 5.2 (`sec:coda:model`) restates it
for Coda. The class follows Cadence's two-level shape.

Parameters: `party`, `proposer`, `entry`, `mb` (meta-blocks), `state`,
`byz : party → Prop`. Data: `ent : mb → proposer → entry`,
`allsafe : entry`. The contract does not restrict what is input; the
paper's inputs have no `ALLSAFE` entry, and neither have Quantum Chorus's
(§5.1).

### 4.1 `FallbackConsensusSafety` (first-order; Quantum Chorus instantiates it)

Extends `TransitionSystemSafety state`.

Interface:

| Operation | Kind | Paper |
|---|---|---|
| `input st p x st'` | input | "inputs its adopted meta-block" (Algorithm 1, line 70 (`ln:qv:input`)); starts the primitive in the same handler |
| `stop st p st'` | input | "A correct validator may also stop taking part" (Section 5.1, Model) |
| `hasInput st p x`, `stopped st p` | input records | |
| `decided st p x` | output | "outputs a meta-block" |

Frame and effect fields: the records and the output are monotone; an input
has its effect; nothing is decided, input or stopped initially; and the
records of a correct party change only by that party's own input:

* an internal step changes no correct party's `hasInput` or `stopped`;
* `input st p x st'` adds, for correct parties, at most the record that `p`
  has input `x`, and changes no `stopped`;
* `stop st p st'` adds, for correct parties, at most the record that `p` has
  stopped, and changes no `hasInput`.

Quantum Chorus needs each of these: the adopted meta-block is the input
record (§5.2), so "every correct input so far has `v` at `p`" must survive
another validator's input, and "no correct validator halts, so none has
stopped" must survive every step.

`ent` and `allsafe` are data of the class, so the consuming model uses the
contract's projection and the contract's `ALLSAFE`, and declares none of
its own.

Properties, each for `reachable st` and correct parties:

* **agreement**: `decided st p x → decided st q y → x = y`.
* **strong unanimity (per proposer)**:
  `v ≠ allsafe → (∀ w x, ¬ byz w → hasInput st w x → ent x j = v) →
  decided st p y → ent y j ≠ allsafe`.
* **obligation (per proposer)**:
  `decided st p y → ent y j ≠ allsafe →
  ∃ w x, ¬ byz w ∧ hasInput st w x ∧ ent x j = ent y j`.

Strong unanimity and obligation are stated over the inputs made *so far*.
This is the paper's property (which speaks of the whole execution) in the
form a state-based consumer can use, and it is stronger: it holds at every
prefix. So the contract asks of an implementation more than Step 6's
wording does; an implementation that met only the whole-execution form
would not be covered by the results about Quantum Chorus.
Coda's proof gives exactly this (the induction of Claim 16
(`clm:coda:unanimity_invariant`) is over the order of events). The
whole-execution form follows from it and is derived as a corollary so the
paper's wording appears among the end results. One consequence serves as
a sanity check of the pair: with obligation it implies that no correct
party decides before some correct party has input.

The paper's "even if some correct validators stop taking part, possibly
before inputting" needs no field: `stop` is an input, and the properties
hold in every reachable state, with any set of stopped parties.

`input` and `stop` are the only inputs. An implementation's internal steps
(`step`) are all its other transitions; for Coda these include `crash` and
`expire_timer`. `Coda/Compose.lean` states this partition of Coda's labels,
so that in the composed system a Coda instance starts only through
`fb_input` and stops only through `halt`.

### 4.2 `FallbackConsensusTemporal` (over timed runs; plain Lean only)

`Admissible` is a field of the class: a predicate on timed runs of the
implementation, which each implementation defines from its own premises
(for Coda: §7.1 over Coda's labels). The composed system's timed results
take it of the Coda part of the run as a premise (`System.CodaAdmissible`;
on the fixed schedule `Composed.CodaBounded`), stated with Coda's premises
by name. The class does not
ask that an admissible run exists: a run without inputs would satisfy such
a field and show nothing. Non-vacuity is the witness that comes with each
instance (principle 6): a run that is admissible and in which the
antecedents of both properties hold.

The network delay bound `Δ` is a parameter of the class, so Quantum Chorus
and its fallback share one `Δ` by type.

* **termination**: in an admissible run, if every correct party inputs and
  no correct party stops, every correct party eventually decides.
  (Step 6: "termination is required only when no correct validator stops
  taking part".)
* **unanimous_fast**: in an admissible run, if every correct party inputs
  the same meta-block at one time `t ≥ GST` and no correct party stops by
  `t + Δ`, then every correct party has decided or stopped by `t + 2Δ`.
  "At one time `t`" is: it has input by `t` and has input nothing before
  `t`. Inputs spread over time would not do: a validator that started long
  before would leave view 1 on its timer.

**The module accepts its two inputs** is not a field of the class. It is
the named hypothesis `QChorus.FbAcceptsInputs` on the safety level: in a
reachable state, a correct party that has not stopped and has no input yet
can input any meta-block, and a correct party that has not stopped can
stop. No safety proof needs it and the solver need not see it; what needs
it is that the consumer is not narrower than the paper. Quantum Chorus
takes the contract's input relations in its `fb_input` and `halt` actions,
so each of the two is enabled only where the fallback accepts the input.
It is a hypothesis of the claims and not a field of the timed level because
two claims that need its stop half (`HaltingByClaim`, `HaltingBoundClaim`)
involve no timed property of the fallback consensus and take no timed
instance. It is proven for Coda (`Coda.input_enabled`,
`Coda.stop_enabled'`, `System.fbAcceptsInputs`), so at the composed system
`fb_input` and `halt` are enabled exactly where their own guards hold
(`System.fb_input_enabled`, `System.halt_enabled`, §2), which is what the
eagerness premise (§7.1) and the claim "no narrower" (§8) need.

`unanimous_fast` is what Lemma 8 (`lem:qv:acc-f`) uses of Coda. Its proof
splits on whether a correct validator halts by `D+3Δ`, which is `t + Δ` for
`t = D+2Δ`; a validator that halts later has finalized. The paper states
the lemma for Coda specifically ("Suppose that Quantum Chorus runs with
Coda as its fallback consensus"); making the leaderless view's two-delay
decision a contract field keeps the proof modular and makes precise what it
needs. The paper's prose version (Section 5, "The leaderless view") omits
the stop condition; [Status.md](Status.md) records that. Caller conditions
are antecedents of the fields (rely form), never part of `Admissible`.

**The latency constant** (FixedSchedule.md §6). The composed claims of the
fixed schedule need the decision within a constant of the last input,
which `termination` does not give. The class has three fields and a law
for it:

* `ℓ`, the latency constant `ℓ_fb`;
* `BoundedAdmissible`, the runs under which the bound is promised, with the
  law `boundedAdmissible_admissible` (each is `Admissible`);
* **bounded_decision**, `S.BoundedDecision BoundedAdmissible ℓ`: in a run
  admissible for the bound, if every correct party has input by `t ≥ GST`
  and none has stopped by `t + ℓ`, every correct party has decided by
  `t + ℓ`. `FallbackConsensusSafety.BoundedDecision` is a definition of its
  own, so that a consumer can take it as a hypothesis.

The condition on stopping covers only the interval the bound covers: in
Quantum Chorus validators stop (they halt). `BoundedAdmissible` is a
predicate of its own, not a stronger `Admissible`, because the bound takes
two things Coda's termination does not, a rotation window that is named
(the constant contains it) and the premise (T-bounded) (§7.1); a stronger
`Admissible` would weaken `termination` and `unanimous_fast` for every
consumer. As for `Admissible`, the class does not ask that a run admissible
for the bound exists: a fallback consensus with none meets
`bounded_decision` at every `ℓ`. That is why the claims that use it state
Coda's premises by name (§7.1) and why the instance comes with a witness.
Coda's instance (`Coda.fallbackConsensusTemporal`) is at a rotation window
`k`, a parameter, with `ℓ = (9k + 5)Δ` and `BoundedAdmissible` the runs
admissible with (L-rotation) at `k` and (T-bounded)
(`Coda.TimedBoundedAdmissible`, §7.2); the ideal fallback's
(`QuantumCadence.IdealFallback.idealTemporal`) is at any `ℓ`.

The join `FallbackConsensus` is built only as
`{ safetyInstance, temporalInstance with }`, with a `_toSafety` `rfl` lemma.

### 4.3 The contracts above one slot (`SlotInterfaces.lean`)

On the fixed schedule two more contracts meet in the glue
([SlotInterfaces.lean](../QuantumCadence/SlotInterfaces.lean); the doc
comment of each field is its statement). They have the two-level shape of
§4.1 and §4.2 and the same rules: only first-order fields in a `…Safety`
class, the temporal obligations in the `…Temporal` class in rely form, and
a full instance only as the join with a `rfl` lemma
(`orchestrator_of_temporal`, `slotConsensus_of_temporal`).

* **The orchestrator** (`OrchestratorSafety`, `OrchestratorTemporal`,
  `Orchestrator`): the output `open(s)` (`opened`), the input `complete(s)`
  (`complete`, recorded as `completed`), the module's clock and the
  starting times; integrity (an opening stands, and is not before the
  starting time), monotonicity and `no_skip`. The temporal level has
  boundedness at a width `bound`, totality under the caller's (R-tot)
  (`CallerTotality`: the completions of a slot whose openings are
  synchronized within `d` are synchronized within `d`), and recovery after
  a time `recovery_time` under (R-tot) and (R-fin) (`CallerFinalization`: a
  correct validator that has opened such a slot at `u` has completed it by
  `max(u, T_s + Λ)`). The gate meets it
  (`Gate.orchestratorSafety`, `Gate.gateFull`).
* **The slot consensus** (`SlotConsensusSafety`, `SlotConsensusTemporal`,
  `SlotConsensus`): the inputs `participate`, `propose` and `decline` with
  their records `participating`, `proposed`, `declined`; the outputs
  `finalized` and `halted`; the global observation `deadline_passed`; the
  slot a state belongs to (`tag`); `agreement`, `finalize_once` and
  `halted_finalized` (a halted validator has finalized). There is no
  `abandon` and no field about hiding. The temporal level has
  `slot_totality` (from any halt, every correct validator halts within
  `d_tot`) under the caller conditions `NoEarlyStart` and
  `PunctualActivity`, and `slot_halting` (once every correct validator is
  active, every one halts within `ℓ_slot` of the later of that time, GST
  and the deadline) under `SyncParticipationWithin d_sync`. Quantum Chorus
  over any fallback consensus meets the safety level
  (`QChorus.slotConsensusSafety`), and over a fallback consensus with a
  latency constant the temporal level (`QChorus.slotConsensusTemporal`,
  with `d_tot = 3Δ` and `ℓ_slot = 2Δ + d + (4Δ + ℓ_fb)`).

## 5. The Quantum Chorus model (`QChorus.lean`)

### 5.1 Sorts and configuration

`node`, `nodeset` (§3.5); `proposer` with `immutable function pnode :
proposer → node` (the validator that is the proposer), injective
("Some of the validators are proposers, each of which disseminates one
proposal", Section 4.1, Setting); `val` (a value for a proposer: a Merkle
root or `⊥`) with `immutable individual bot : val`; `time` with a total
order.

Vectors with one entry per proposer are opaque sorts read through immutable
projections, as Cadence's `Mvba.lean` does for entry vectors:

| Sort | Projection | Paper |
|---|---|---|
| `vvec` | `vent : vvec → proposer → val` | the entry vector `E` of a `Vote` |
| `pvec` | `pfast : pvec → proposer → Bool`, `pval : pvec → proposer → val` | the entry vector `F` of a `PathVote` |
| `fmb` | `fent : fmb → proposer → val` | a meta-block as Quantum Chorus finalizes it: a root or `⊥` per proposer |
| `mb` | `ent : mb → proposer → entry` | a meta-block of the fallback consensus: `entry` adds `allsafe` to `val` |

The paper has both notions under one name: a finalized meta-block holds a
root or `⊥` for each proposer (Section 4.1), and a meta-block of the
fallback consensus holds a value or `ALLSAFE` (Algorithm 2 (`alg:fallback`),
Notation). Two sorts make "a finalized meta-block holds no `ALLSAFE`" a
typing fact. They meet in two handlers: `fb_input` inputs the `mb` whose
entry at each proposer is `ofVal` of the adopted value, with
`ofVal : val → entry` injective and never `allsafe`; `fallback_finalize`
finalizes the `fmb` that the decided `mb` *strips to* (`allsafe` becomes
`bot`, `ofVal v` becomes `v`). Extensionality of both projections is an `assumption` on the
immutable projections. The existence of the vectors the handlers build is
not first-order and is not stated in the model: it is the hypothesis
`QChorus.VectorsExist` of the timed claims (§7.1). At the instantiation the
vectors are functions and both are proved by computation (`System.lean`).

Encoding. `immutable relation good (v : val)`: the verdict of the
decode/re-encode check for `v`. `good bot` holds. The checked value is
`chk v := if good v then v else bot`. [Encoding.lean](../QuantumCadence/Encoding.lean)
justifies treating the check as one verdict per root: from a binding Merkle
commitment and an erasure code in which any `f+1` symbols of a codeword
decode to its proposal, the check on any `f+1` validated chunks under a
root returns the same answer ("a valid encoding decodes to the same
proposal from any `f+1` of its symbols, and an invalid one never re-encodes
to the root"). That file is plain Lean with model instances for its two
primitive classes, so the classes cannot be contradictory. A Byzantine
validator's vote may name a value under which no chunk exists; `good` is a
verdict per value, so this needs no case (§8).

Time. `individual now : time`, advanced by the environment action `tick`.
`immutable individual t_dead t_path t_adopt : time` are `D`, `D+Δ`, `D+2Δ`,
with the assumption `t_dead ≤ t_path ≤ t_adopt`. The guards of Algorithm 1 (`alg:qv1`)
compare `now` to these, as written in the paper. That
`t_path = t_dead + Δ` is a configuration premise of the timed claims only.
The models do no arithmetic.

### 5.2 State

Sent: `msg_chunk p r v` — the proposer `p` sent `r` its chunk under root
`v` (sender `pnode p`, rule L6); `msg_vote s e`; `msg_pathvote s f`;
`msg_finalized s x`.

Received and local, for validator `i`:

| Row | Algorithm 1 (`alg:qv1`) |
|---|---|
| `local_participating i`, `local_halted i` | participation; halt status |
| `local_declined i` | none: the record of the input `decline` (FixedSchedule.md §2.2) |
| `rcv_chunk i p v` | `chunk_i[j]`, with its root |
| `rcv_vote i s e` | `votes_i` (at most one per sender) |
| `local_efast i p v`, `local_efb i p v` | `entry_i[j]`: a fast entry for `v`, a fallback entry for `v` |
| `rcv_pathvote i s f` | `pathVotes_i` (at most one per sender) |
| `local_fastq i p v` | `i` has seen the fast-path threshold for `p`: a supermajority of path votes fast for `v`, and the chunks to check `v` |
| `local_accfast i s p v`, `local_accfb i s p v` | `i` has accepted `s`'s entry for `p` (Algorithm 1, line 18 (`ln:qv:accept`)) |
| `local_clean i p q` | the clean set `clean(j)`, recorded once |
| `local_adopted i p v` | `adopted_i[j]` |
| `local_input i` | once-only: input given |
| `rcv_finalized i s x` | received `Finalized` messages (at most one per validator) |
| `local_spec i x` | speculatively finalized `x : fmb` (output) |
| `local_finalized i x` | finalized `x : fmb` (`finalized_i`; output) |

`msg_vote i e` and `msg_pathvote i f` are also the record of the once-only
steps 2 and 3. The adopted meta-block as a whole is the input record of the
fallback consensus at index `i` (`fb.hasInput fb_st i a`).

A fast entry and a fallback entry are two rows, and so are the two kinds
of accepted entry: a relation with a `Bool` argument is mistranslated by
the tool under its default options
([dev/Spikes12.md](dev/Spikes12.md), pitfall 2).

Auxiliary (read by no action; `scripts/locality.py` checks that):

| Row | Set by | Meaning |
|---|---|---|
| `aux_seen i p s e` | `entry_fb_root`, `entry_fb_bot` | the votes `i` held when it computed its fallback entry for `p` (the proofs of Lemma 2 (`lem:qv:speculation`) and Lemma 7 (`lem:qv:acc-half`) reason about exactly this set) |
| `aux_fastq p v` | `note_fast` | some correct validator has seen the fast-path threshold for `v` at `p` |
| `aux_fin_fast x`, `aux_fin_fb x` | `fast_finalize`, `fallback_finalize` | some correct validator finalized `x` on the fast path, on the fallback path |
| `aux_avail p v` | `note_fast`, `entry_fb_root`, `accept_fast` | some correct validator holds `f+1` votes naming the root `v` at `p` |

Two safety properties are stated over them, `gadget_backed` and
`finalized_available` (§5.4); each has an invariant that unfolds the row
into the rows of the protocol (`fin_fast` with `fastq_backed`, `fin_fb`,
`avail_held`), and `System.lean` restates both without the auxiliary rows.

The initial state has every row empty, the fallback consensus in an initial
state of its own (`assumption [fb_init_ok] fb.init fb_init`, the base case
of "the fallback state is reachable") and an arbitrary time: a run may
start at any `now`, which only adds runs.

### 5.3 Actions

Environment: `tick t` (requires `now ≤ t`). Fallback: `fb_step` — an
internal step of the fallback consensus (§4.1).

Handlers of a correct validator `i`. All require `¬ is_byz i`. All but
`participate`, `propose` and `decline` require `¬ local_halted i` and a
guard on participation. A validator is *active* if it participates or has
declined (`local_participating i ∨ local_declined i`). The guard on
participation is the paper's `local_participating i` for every handler but
those that an empty outcome and the halting gadget need, which a validator
that has only declined takes too:

| Handler | Guard on participation |
|---|---|
| `recv_vote`, `recv_pathvote`, `recv_finalized`, `echo_finalize`, `halt` | active |
| `entry_fast i p v`, `note_fast i p v` | participating, or declined and `v = bot` |
| `pathvote i f` | participating, or declined and `f` fast for `bot` at every proposer |
| `fast_finalize i x` | participating, or declined and `fent x P = bot` at every `P` |
| every other handler | participating |

The guard table and the reason for each row are FixedSchedule.md §2.2. The
restrictions of `pathvote` and `fast_finalize` follow from those of
`entry_fast` and `note_fast` (`nonpart_empty_only`, §5.4) and are written
out so that each action reads as its rule. A validator that has declined
and then participates continues from the state it is in, with its vote
cast.

**Per-proposer steps.** Algorithm 1 (`alg:qv1`) computes, inside one
handler, one thing per proposer: an entry (Step 3), an adopted value
(Step 5), and on the fast path a threshold. The model computes each in a
step of its own and records it in the row the paper's variable corresponds
to; the handler's remaining step requires the record for every proposer.
The reason is the tool: a guard that nests "for every proposer there is a
value and a quorum" inside the rule does not get through the solver within
the budget ([dev/Spikes345.md](dev/Spikes345.md), spike 4;
[dev/Spikes12.md](dev/Spikes12.md), spike 2). The split admits more
interleavings than the handler, never fewer (§8), and under the eagerness
premise all steps of one handler happen at one instant.

| Action | Algorithm 1 (`alg:qv1`) | Guard (beyond the above) and effect |
|---|---|---|
| `participate i` | "upon starting", a validator that is no proposer | `i` is no `pnode p`; not participating: starts participating |
| `propose i p v` | "upon starting", a proposer, to Algorithm 1, line 36 (`ln:qv:disseminate`) | `pnode p = i`; not participating; no chunk of `p` sent yet (`¬ ∃ R w, msg_chunk p R w`); `good v`, `v ≠ bot`: starts participating and sets `msg_chunk p R v` for every `R` |
| `recv_chunk i p v` | Algorithm 1, line 37 (`ln:qv:chunk`) | `is_byz (pnode p) ∨ msg_chunk p i v`; `v ≠ bot` (a chunk is under a root); no chunk for `p` yet; `now ≤ t_dead`: records `rcv_chunk i p v` |
| `vote i e` | Step 2, Algorithm 1, line 46 (`ln:qv:vote`) | not voted; `t_dead ≤ now` or a chunk for every proposer; `e` has the chunk's root where there is one and `bot` elsewhere: `msg_vote i e` |
| `decline i e` | none: the input of FixedSchedule.md §2.2; the vote is Step 2's for a validator without chunks | not participating; not halted; not voted; `t_dead ≤ now`; `e` is `bot` at every proposer: `local_declined i`, `msg_vote i e` |
| `recv_vote i s e` | Rules, Algorithm 1, line 15 (`ln:qv:allornothing`) | `is_byz s ∨ msg_vote s e`; none from `s` yet |
| `entry_fast i p v` | Step 3, Algorithm 1, lines 49–50 (`ln:qv:fastroot`–`ln:qv:fastbot`) | no entry for `p` yet; not path-voted; a supermajority of held votes name `v` for `p`: `local_efast i p v` |
| `entry_fb_root i p v` | Step 3, Algorithm 1, line 51 (`ln:qv:decode`) | no entry for `p` yet; not path-voted; `t_path ≤ now`; votes held from a supermajority; no value named for `p` by a supermajority of them; `v ≠ bot`, `good v`, `v` named by `f+1` of them: `local_efb i p v`, snapshot `aux_seen i p` |
| `entry_fb_bot i p` | Step 3, Algorithm 1, line 51 (`ln:qv:decode`) | as above up to "no value named by a supermajority"; no root is named by `f+1` held votes, or one that is fails the check: `local_efb i p bot`, snapshot |
| `pathvote i f` | Step 3, Algorithm 1, line 58 (`ln:qv:pathvote`) | not path-voted; for every `p`, `f` is fast at `p` with `local_efast i p (pval f p)` or not fast with `local_efb i p (pval f p)`: `msg_pathvote i f` |
| `speculate i x` | Algorithm 1, lines 60–62 (`ln:qv:speccheck`–`ln:qv:speculate`) | own path vote sent and all fast; not finalized; not yet speculated; `fent x p` is the checked value of the own entry at each `p`: `local_spec i x` |
| `recv_pathvote i s f` | Rules | `is_byz s ∨ msg_pathvote s f`; none from `s` yet |
| `note_fast i p v` | Algorithm 1, line 64 (`ln:qv:fastcheck`) | not yet noted for `p`; a supermajority of held path votes fast for `v` at `p`; if `v ≠ bot`, `f+1` held votes positive for `v` at `p`: `local_fastq i p v` |
| `fast_finalize i x` | Algorithm 1, line 65 (`ln:qv:fastdecide`) | not finalized; for every `p` a `v` with `local_fastq i p v` and `fent x p` the checked value of `v`: finalizes `x`, `msg_finalized i x` |
| `accept_fast i s p v` | Step 4, Algorithm 1, line 18 (`ln:qv:accept`) | holds `s`'s path vote, fast for `v` at `p`; `f+1` held votes name `v` for `p`; not yet accepted: `local_accfast i s p v` |
| `accept_fb i s p v` | Step 4, Algorithm 1, line 18 (`ln:qv:accept`) | holds `s`'s path vote, a fallback entry for `v` at `p`; not yet accepted: `local_accfb i s p v` |
| `fix_clean i p q` | Step 4, Algorithm 1, line 21 (`ln:qv:clean`) | no clean set for `p` yet; `q` a supermajority; `i` has accepted the entry for `p` of every member; the accepted fast entries of members agree: `local_clean i p q` |
| `adopt_fast i p u v` | Step 5, Algorithm 1, lines 26–29 (`ln:qv:adoptcheck`–`ln:qv:adoptbot`) | `t_adopt ≤ now`; nothing adopted for `p` yet; the clean set of `p` has a member with an accepted fast entry for `u`; `v` is the checked value of `u`: `local_adopted i p v` |
| `adopt_fb_root i p u` | Step 5 | `t_adopt ≤ now`; nothing adopted for `p` yet; no member of the clean set of `p` has an accepted fast entry; `u ≠ bot` carried by the accepted fallback entries of `f+1` members: `local_adopted i p u` |
| `adopt_fb_bot i p` | Step 5 | as above up to "no fast entry"; no root is carried by the fallback entries of `f+1` members: `local_adopted i p bot` |
| `fb_input i a` | Step 5, Algorithm 1, line 70 (`ln:qv:input`) | not yet input; a value adopted for every `p`, and `ent a p = ofVal` of it: `local_input i`, and the input `fb.input fb_st i a` |
| `fallback_finalize i y x` | Step 6, Algorithm 1, line 73 (`ln:qv:fallbackdecide`) | not finalized; `fb.decided fb_st i y`; `y` strips to `x`: finalizes `x`, `msg_finalized i x` |
| `recv_finalized i s x` | Rules | `is_byz s ∨ msg_finalized s x`; none from `s` yet |
| `echo_finalize i x` | Algorithm 1, line 74 (`ln:qv:echo`) | not finalized; `f+1` received `Finalized x`: finalizes `x`, `msg_finalized i x` |
| `halt i x` | Algorithm 1, line 76 (`ln:qv:halt`) | `2f+1` received `Finalized x`: if not finalized, finalizes `x` and sets `msg_finalized i x`; `local_halted i`; the input `fb.stop fb_st i` |

Notes on this table.

*The trigger of Step 3.* The paper's handler fires when "`D+Δ` has come and
votes from `2f+1` validators are held, or every proposer has a
supermajority of votes naming one value". In the model `pathvote` needs an
entry for every proposer; a fallback entry needs the first disjunct, and a
fast entry needs its own supermajority and nothing else. So `pathvote` is
enabled exactly under the paper's trigger. Computing a fast entry before
the trigger changes nothing: a supermajority of votes naming `v` stays one
(votes are kept, one per sender), so the handler would compute the same
entry at the trigger.

*The checked value.* "`w` is the checked value of `v`" is the relation
`chk_is v w := w = (if good v then v else bot)`.

*Fired once.* Every handler other than a reception carries a guard that
its own effect makes false (`halt` by the standing `¬ local_halted i`).
`QChorus.eager_fires_once` states this for the eager class of §7.1 and is
proved, not read off the table.

*Successor states.* `fb_step`, `fb_input` and `halt` change `fb_st`
through the contract's relations. The successor is chosen inside the action
body (`let n :| fb.input fb_st i a n`), so a label names who acts on what
and nothing else. The model carries `fb.reachable fb_st` as an invariant;
that is not a restatement of a contract property but what makes the
contract's properties apply.

*Finalizing does not end participation.* No handler other than the
finalizing ones requires "not finalized"; in particular `fb_input` does
not.

### 5.4 Safety properties (Veil `safety`)

Each holds for every reachable state, for any fallback consensus meeting
`FallbackConsensusSafety`. "Holds" is a receipt row of a correct validator.

| Name | Statement | Paper |
|---|---|---|
| `agreement` | correct `i`, `i'` finalize `x`, `x'` ⟹ `x = x'` | Lemma 1 (`lem:qv:agreement`) |
| `finalize_once` | a correct validator finalizes at most one meta-block | Section 4.1, "finalizes at most once" |
| `gadget_backed` | a correct validator finalized `x` through the gadget ⟹ a correct validator finalized `x` on the fast or the fallback path | Claim 1 (`clm:qv:gadget`) |
| `speculation` | if any two votes held by correct validators and attributed to one validator agree at every proposer, then a meta-block speculatively finalized by a correct validator equals every meta-block finalized by a correct validator | Lemma 2 (`lem:qv:speculation`) |
| `evidence_sound` | two votes held by correct validators and attributed to one correct validator are equal; two chunks held by correct validators for one correct proposer carry one root | "transferable proof of its misbehavior" (Section 4.1) |
| `finalized_available` | a correct validator finalized `x` with `fent x p = v`, `v ≠ bot` ⟹ `good v` and some correct validator holds `f+1` votes positive for `v` | Section 4.1 (`sec:qv:availability`), data availability |
| `inclusion_if_recorded` | `p`'s proposer is correct and sent root `v`, and every vote sent by a correct validator has `v` at `p` ⟹ every meta-block finalized by a correct validator has `v` at `p` | Lemma 3 (`lem:qv:censorship`), the part after its first paragraph |
| `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk` | a correct validator sends at most one of each (one chunk per recipient) | Lemma 6 (`lem:qv:complexity`), counts |
| `silent_unless_active` | a correct validator that is not active has sent no `Vote`, `PathVote` or `Finalized`, holds no message of the slot and has finalized nothing | Section 4.1 (`sec:qv:description`), "a validator keeps no message of the slot that arrives before it starts participating", with "or declines" |
| `nonpart_no_fallback` | a correct validator that does not participate holds no chunk, has no fallback entry, has accepted no entry, has no clean set, has adopted nothing, has not speculated, and has given the fallback consensus no input | FixedSchedule.md §3.1 |
| `declined_vote_empty` | the vote of a correct validator that has declined is `bot` at every proposer | FixedSchedule.md §2.2 |
| `nonpart_empty_only` | every fast entry and fast-path threshold of a correct validator that does not participate is for `bot`, and its path vote is fast for `bot` everywhere | FixedSchedule.md §3.1 |
| `nonpart_finalized` | a meta-block finalized by a correct validator that does not participate is the empty one, or it holds `Finalized` messages for it from `f+1` validators | FixedSchedule.md §3.1 |
| `exclusion_if_unvoted` | if no vote sent by a correct validator names a root for `p`, every meta-block finalized by a correct validator has `bot` at `p` | the counterpart for `⊥` of `inclusion_if_recorded` |
| `halted_holds_quorum` | a correct validator that has halted holds `Finalized` messages for the meta-block it finalized from `2f+1` validators | Algorithm 1, line 76 (`ln:qv:halt`); FixedSchedule.md §7 |

The seven properties after the counts are those of the input `decline`.
None of them restricts the behaviours of a validator that participates;
together they say what a validator that has only declined can do: send its
`⊥` vote, the path vote and the `Finalized` message of the empty outcome,
and finalize and halt through the gadget. Their proofs add five invariants
(`excl_efast`, `excl_efb`, `excl_adopt`, `excl_input`, the `⊥` counterparts
of the `incl_*` invariants, and `declined_voted`). Every property of the
list before them keeps its statement over the model with `decline`: no
invariant mentions `local_participating`, every relaxed guard keeps its
conjuncts on held messages, and `decline` writes the rows `vote` writes
with the right-hand side `vote` has for a validator without chunks
(FixedSchedule.md §4.1).

`QChorus.finalized_quorum_sound` (plain Lean,
[QChorus/Certificate.lean](../QuantumCadence/QChorus/Certificate.lean)):
if every correct member of a set of `f+1` validators has sent
`Finalized x`, every meta-block a correct validator finalizes is `x`. With
`halted_holds_quorum` (`QChorus.halted_certificate`), the `2f+1` signed
`Finalized` messages a halted validator holds are a certificate of the
slot's outcome (FixedSchedule.md §7).

"Exactly one signature per message" (the first sentence of Lemma 6 (`lem:qv:complexity`))
is a statement about message formats. The model has
no message format, so it is not formalized; [Status.md](Status.md) lists it
under what is not proven. Slot safety (Section 4.2: it "holds trivially")
is about several slots; the model has one, and `agreement` is its content.

`speculation` is the lemma in contrapositive form: the model states "no
evidence ⟹ no reversion", which is a universal statement and so a good
invariant. `QChorus.speculation_evidence` restates it in the paper's
direction (a reversion ⟹ correct validators `j`, `j'`, possibly equal,
hold `rcv_vote j w E` and `rcv_vote j' w E'` with `vent E p ≠ vent E' p`),
by classical logic, in plain Lean. Likewise `finalized_available`'s "some
correct validator holds" is recorded by an auxiliary row and unfolded in
plain Lean. [dev/QChorusInvariants.md](dev/QChorusInvariants.md) has the
invariant plan.

### 5.5 Timed claims (plain Lean; §7)

| Name | Statement | Paper |
|---|---|---|
| `QChorus.proposal_inclusion` | `0 < Δ`, timely slot ⟹ every meta-block finalized by a correct validator has `v` at `p`, for every correct proposer `p` with root `v` | Lemma 3 (`lem:qv:censorship`) |
| `QChorus.finalize_after_halt` | a correct validator halts at `H` ⟹ a correct validator active from `S` finalizes by `max(S,H,GST)+Δ` | Claim 2 (`clm:qv:halting`), with "active" for "participating" |
| `QChorus.termination` | every correct validator participates ⟹ every correct validator finalizes | Lemma 4 (`lem:qv:termination`) |
| `QChorus.halting` | every correct validator participates ⟹ all halt; all finalized by `T` ⟹ all halt by `max(T,GST)+Δ` | Lemma 5 (`lem:qv:eventualhalting`) |
| `QChorus.halting_bound` | a correct validator halts at `H`, all correct validators participate by `T` ⟹ all halt by `max(T,H,GST)+2Δ` | Section 4.1, "On halting" |
| `QChorus.accountability_half` | timely, at most `⌊f/2⌋` Byzantine, some correct validator not finalized by `D+2Δ` ⟹ there is a proposer `p` such that (1) two correct validators hold chunks of `p` under different roots, or (2) a correct validator holds a chunk of `p` and there are `⌊f/2⌋+1` validators each of whose votes, held by some correct validator, is negative at `p` | Lemma 7 (`lem:qv:acc-half`) |
| `QChorus.accountability_f` | timely, the fallback meets `unanimous_fast`, some correct validator not finalized by `D+4Δ` ⟹ there is a proposer `p` such that some correct validator holds path votes from a supermajority whose entries for `p` are fallback entries, or correct `j`, `j'` hold `rcv_vote j w E`, `rcv_vote j' w E'` with `vent E p ≠ vent E' p` | Lemma 8 (`lem:qv:acc-f`) |
| `QChorus.halting_totality` | a correct validator halts at `H`, all correct validators active by `T` ⟹ all halt by `max(T,H,GST)+2Δ` | Section 4.1, "On halting", with "active" for "participating" |
| `QChorus.empty_termination` | all correct validators declined by `t`, none participates before `max(t,GST)+2Δ` ⟹ all finalize the empty meta-block by `max(t,GST)+2Δ` and halt by `max(t,GST)+3Δ` | none: FixedSchedule.md §4.3, case B |
| `QChorus.slot_totality` | under *no start before `D−Δ`* and *punctual activity*: a correct validator halts at `t` ⟹ all halt by `max(t,GST)+3Δ` | none: FixedSchedule.md §4.2 |
| `QChorus.bounded_halting` | the fallback decides within `ℓ_fb` (`BoundedDecision`), all correct validators participate by `t` ⟹ all halt by `max(t,GST,D)+4Δ+ℓ_fb` | none: the paper has no bound ("finalizing has no such constant bound", Section 4.1 (`sec:qv:description`), "On halting"); FixedSchedule.md §4.3 |
| `QChorus.slot_halting` | as `bounded_halting`, under *synchronized participation at tolerance `d`*: all correct validators active by `t` ⟹ all halt by `max(t,GST,D)+2Δ+d+4Δ+ℓ_fb` | none: FixedSchedule.md §4.3, cases A and B |

The first two rows are stated with "active" where the paper has
"participates": a weaker antecedent, so a stronger claim. The paper's
reading is the case of a validator that participates, and
`QChorus.halting_bound` keeps it. Lemma 3 takes `0 < Δ`, as every other
timed claim does: at `Δ = 0` a correct validator of a timely slot can
decline at `D` and participate at `D`, and its `⊥` vote can keep a correct
proposer's root out of the finalized meta-block (FixedSchedule.md §2.2;
finding F-C2-1 in [Status.md](Status.md)). With `0 < Δ` no correct
validator declines in a timely slot, so Lemma 3 and the accountability
lemmas apply as the paper states them.

`bounded_halting` and `slot_halting` are stated over any fallback
consensus with the hypothesis `BoundedDecision Adm ℓ`, and the fallback's
part of the run in `Adm` (`FbBoundedAdmissible`); the `…_temporal` forms
take the class fields of §4.2 instead. They take `0 ≤ ℓ_fb`, and
`slot_halting` also `0 ≤ d` (§7.1, "Sign conditions"). The two forms that
the gate relies on, `slot_totality` and `slot_halting`, are the fields of
the slot contract's temporal level (§4.3).

The claims are `Prop`-valued definitions in `QChorus/Claims.lean`
(`ProposalInclusionClaim`, …), each with exactly the premises of §7.1 its
proof uses; the file's doc comments are the authority for which. The
claims that pass through the fallback consensus (termination, the first
part of halting, Lemma 8) take, besides the run premises, that the
fallback's part of the run is admissible for its contract (`FbAdmissible`,
over the stutter lift of `PartProjection.lean`) and that the fallback
accepts its inputs.

`QChorus.accountability_f` is stated over the contract. `System.lean`
states it once more at the Coda instance, with the paper's hypothesis
("Quantum Chorus runs with Coda as its fallback consensus") and no contract
hypothesis.

## 6. The Coda model (`Coda.lean`)

### 6.1 Sorts and configuration

`node`, `nodeset`, `proposer`, `entry` with `immutable individual allsafe`,
`mb` with `immutable function ent : mb → proposer → entry` (extensional).
`view` with `instantiate vord : TotalOrderWithMinimum view` — the minimum
is the paper's view 1. "`V+1`", "the previous view" and "`n` consecutive
views" are written with the order's immediate-successor relation
(`vord.next`), without arithmetic. The model does not require that every
view has a successor (the order may be finite); the safety results hold
either way, and the termination theorems take it as a configuration
hypothesis (§7.1; `ViewOrder.lean` proves it at `ℕ`). `immutable relation leader (V) (l)`: every view other than the
minimum has exactly one leader, and the minimum has none (Section 5.1,
Protocol overview).

Coda treats entries as opaque (`VALUE ∪ {ALLSAFE}`), as the paper does.

Meta-blocks are action parameters: `enter_next i V x` requires the echoes
for `ent x P` at every `P`. That a meta-block with the echoed entries
exists is not an assumption of the model (it is not first-order). It is
proved where it is used, in the liveness proofs at the instance where a
meta-block is a function, as for Quantum Chorus.

The format rule (Algorithm 2, line 16 (`ln:vc:rule_vote2_format`): a `Vote2` is accepted only if
its guard is a meta-block and its lock is `NONE` or a meta-block) has no
counterpart: the rows are typed, so a malformed `Vote2` is not
representable.

### 6.2 State

Sent: `msg_prepare s V x`; `msg_vote1 s V x`; `msg_vote2_lock s V x g`
(lock `x`, guard `g`); `msg_vote2_none s V g`; `msg_echo s V p e`.

Persistent local state of `i` (Algorithm 2 (`alg:fallback`), variables):
`local_entered i V` (monotone; the current view is the greatest entered
one, as in Cadence's `Mvba.lean`); `local_guard i V x`; `local_decided i x`;
`local_stopped i`. Its votes, its lock (the lock of view `V` is the one in
its `msg_vote2_lock i V …`) and its echoes are its `msg_*` rows.

Volatile state of `i` (erased by `crash i`): `rcv_prepare i s V x`,
`rcv_vote1 i s V x`, `rcv_vote2_lock i s V x g`, `rcv_vote2_none i s V g`,
`rcv_echo i s V p e`, and the acceptance rows `rcv_acc_lock i s V x g`,
`rcv_acc_none i s V g` (at most one accepted `Vote2` per sender and view,
Algorithm 2, line 19 (`ln:vc:rule_one_vote2_per_sender`)).

Environment: `env_timer i V` — `5Δ` have elapsed on `i`'s clock since it
entered `V`. A crash does not reset it ("persistent memory intact, timers
included").

Auxiliary (written by actions, read by none): `aux_input i x` — `i`
started with input `x`. The paper keeps the input only as the guard of
view 1, which is discarded after view 2; the row is the contract's input
record. `aux_inp i p e` — `i` input a meta-block whose entry for `p` is
`e` (the paper's "admissible for `p`"); `start` writes it with
`aux_input`. The remaining auxiliary rows say that *some correct
validator* did something, without naming it, which keeps the invariants
first-order and stratified: `aux_echoed W p e`, `aux_vote1ed W y`,
`aux_guarded W y`, `aux_v2 s V`, `aux_v2lock s V x`, `aux_decided V x`,
`aux_anydecided x`. No property an auditor reads mentions them except
`strong_unanimity` and `obligation`, through `aux_inp`; the contract
instance restates both over `aux_input` (§6.4).

The memory rule (Algorithm 2, line 14 (`line:persistant_memory`): variables for the current and
previous view only) is modelled by what the handlers can reach: no handler
reads or writes a row of a view below the previous one, and that is a
syntactic fact of the guards. Older rows stay as history.

### 6.3 Actions

Environment: `expire_timer i V` (sets `env_timer i V`; it reads nothing: a
timer row of a view never entered is never read), `crash i`.

Inputs (§4.1): `start i x` and `stop i`. Every other action is an internal
step.

Handlers of a correct `i`. All require `¬ is_byz i ∧ ¬ local_stopped i`.
All but `start` and `stop` require that `i` has started
(`∃ V, local_entered i V`): "Before it starts Coda, a validator executes
none of its rules" (Section 5.1, Model).

*Entering view `W` with guard `x`* is one effect, used by three actions:
`local_entered i W`, `local_guard i W x`, and, if `i` is the leader of `W`,
`msg_prepare i W x`. The timer restarts because `env_timer i W` is a fresh
row.

| Action | Algorithm 2 (`alg:fallback`) | Guard and effect |
|---|---|---|
| `start i x` | Algorithm 2, lines 26–32 (`ln:core:init_header`–`ln:core:on_enter_dummy_vote1`) | not started: `aux_input i x` and `aux_inp i P (ent x P)`, enters view 1 with guard `x`, `msg_vote1 i 1 x` |
| `stop i` | "may also stop taking part" | `local_stopped i`. Does not require a start. |
| `recv_prepare`, `recv_vote1`, `recv_vote2_lock`, `recv_vote2_none`, `recv_echo` | Section 5.1, Model | reception (L2) of a message of the previous view or a later one |
| `vote1 i V x` | Algorithm 2, lines 34–36 (`ln:core:on_prepare_header`–`ln:core:on_prepare_broadcast_vote1`) | current view `V > 1`; holds the leader's `Prepare(V, x)`; `x` justified by held echoes of `V−1`; no `Vote1` in `V` yet |
| `lock i V x g` | Algorithm 2, lines 37–40 (`ln:core:on_vote1_quorum_header`–`ln:core:on_vote1_quorum_set_vote2`) | current view `V`; a supermajority of held `Vote1(V, x)`; no `Vote2` in `V` yet: `msg_vote2_lock i V x g` for the guard `g` of `V` |
| `timeout i V g` | Algorithm 2, lines 43–45 (`ln:core:on_timer_header`–`ln:core:on_timer_set_vote2`) | current view `V`; `env_timer i V`; no `Vote2` in `V` yet: `msg_vote2_none i V g` |
| `decide i V x` | Algorithm 2, line 41 (`ln:core:on_vote2_quorum_header`) | `V` current or previous; a supermajority of held (not accepted) `Vote2` of `V` with lock `x`; not decided |
| `accept_lock i s V x g`, `accept_none i s V g` | Algorithm 2, line 17 (`ln:vc:rule_accept_vote2_lock`), Algorithm 2, line 18 (`ln:vc:rule_accept_vote2_bot`) | `V` the previous view or later; holds the `Vote2`; none accepted from `s` in `V` yet; the acceptance condition of the line |
| `vc_lock i V q x p` | Algorithm 2, line 48 (`ln:vc:on_vote2_quorum_set_approved_lock`) | current view `V`; `env_timer i V`; `q` a supermajority of senders of accepted `Vote2` of `V` whose locks are `x` or none, at least one `x`; the echo of `ent x p` not yet sent: `msg_echo i V p (ent x p)` |
| `vc_guard i V q p e` | Algorithm 2, line 51 (`ln:vc:on_vote2_quorum_guard_echo`) | as above with no lock in `q`; `f+1` members of `q` whose guards have `e` at `p`; that echo not yet sent: `msg_echo i V p e` |
| `vc_allsafe i V q p` | Algorithm 2, line 52 (`ln:vc:on_vote2_quorum_allsafe_echo`) | as above with no lock in `q`; no entry at `p` shared by `f+1` guards in `q`; that echo not yet sent: `msg_echo i V p allsafe` |
| `amplify i V p e` | Algorithm 2, line 61 (`ln:vc:upon_echo_amplification`) | `V` current or previous; `f+1` held echoes of `V` for `e` at `p`; that echo not yet sent |
| `enter_next i V w x` | Algorithm 2, lines 53–55 (`ln:vc:upon_enter_next_view`–`ln:vc:upon_enter_enter`) | `V ≥` current; `w` the successor of `V`; for every `P` a supermajority of held echoes of `V` for `ent x P`: enters `w` with guard `x`. (That `w` is not entered follows from `V ≥` current.) |
| `catch_up i V x` | Algorithm 2, lines 57–59 (`ln:vc:upon_catch_up`–`ln:vc:upon_catch_up_enter`) | `V >` current; for every `P`, `f+1` held echoes of `V` for `ent x P`: enters `V` with guard `x` |

The view, the guard and the successor view appear as action parameters
where the handler names them; each is determined by the guard (`V` is the
current view, `g` the guard of `V`, `w` the successor of `V`), so they add
no choice. Witness sets (the supermajority behind `lock`, `decide`,
`amplify`) are quantified inside the guard. `q` stays a parameter of the view-change
actions because the paper's rule fires "once for every such set `S`".
"Not yet sent" is the test of Algorithm 2, line 22 (`ln:vc:fn_echo_if`), per echo.

### 6.4 Safety properties

| Name | Paper |
|---|---|
| `agreement` | Lemma 11 (`lem:coda:agreement`) |
| `strong_unanimity` (prefix form, §4.1) | Lemma 13 (`lem:coda:strong_unanimity`) |
| `obligation` | Lemma 14 (`lem:coda:obligation`) |
| `one_prepare`, `one_vote1`, `one_vote2` per view | Claim 4 (`clm:coda:unique_votes`) |
| `echo_admissible` | Claim 17 (`clm:coda:obligation_invariant`), from which Claim 18 (`clm:coda:echoes_per_view`) counts |
| `views_monotone` | Claim 3 (`clm:coda:monotonic`) |

`strong_unanimity` and `obligation` are stated in the model over `aux_inp`:
a correct decision has `ALLSAFE` at `p` only if `ALLSAFE` is *admissible*
at `p` (`allsafe_admissible p`: some correct input has `ALLSAFE` at `p`, or
two correct inputs differ at `p`), and a decided entry other than `ALLSAFE`
is some correct input's entry. The contract's forms (§4.1), over
`hasInput`, are `Coda.strong_unanimity_contract` and
`Coda.obligation_contract` in `Coda/Compose.lean`, from the model's forms
and `Coda.inp_link` (an `aux_inp` record belongs to a correct validator
whose input has that entry). The disjunct "some correct input has
`ALLSAFE`" is needed because the contract does not restrict inputs; the
contract's premise `v ≠ allsafe` excludes it.

The agreement proof of Appendix B is an induction on events after the
first decision view. Its direct translation, keyed on the residue of
Claim 8 (`clm:coda:residue`) being complete, is not inductive: it says
nothing at the moment the residue is not yet complete. The model's
invariants have the *blocking* form instead. A supermajority is blocked
for `(V, x)` when it has a correct member that has sent its `Vote2` of
view `V` without locking `x`; such a set can never become a quorum of
`Vote2`s of `V` with lock `x`. The three invariants `echo_blocks`,
`vote1_blocks` and `guard_blocks` say that what a correct validator
echoes, votes for or carries as a guard in view `W` blocks every
supermajority, in every lower view, for every other meta-block: the
all-views form of Claim 9 (`clm:coda:messages_after_vdec`). The auxiliary
rows of §6.2 keep them stratified
([CodaInvariants.md](dev/CodaInvariants.md)). An auditor does not read
them: they are kernel-checked consequences of the model.

### 6.5 Counting results (plain Lean at the concrete family)

`Coda.message_complexity` — at most `3 + (c+1)·k` broadcasts per view and
validator (Lemma 9 (`lem:coda:message_complexity`)), from the three
`one_*` invariants and `echo_admissible`. `Coda.vc_rule_by_counts` — the
equivalence of Appendix B.3 (`app:coda:count`) between the set-based
view-change rule and its three count conditions.

Lemma 10 (`lem:coda:memory_complexity`) counts words of an implementation's
persistent memory. Its formal content here is the two-view window and the
echo count; the word count itself is not formalized.

## 7. Timed layer

All of it is plain Lean over `TLRun`s (carried over: labelled runs with a
clock in the run).

### 7.1 Premises of the timed claims, from Section 3 sentence by sentence

Two classes of labels are written out as enumerations, never as
complements, so a new action is in neither until someone puts it there.

* **Rule actions** (the eager class). Quantum Chorus: `vote`,
  `entry_fast`, `entry_fb_root`, `entry_fb_bot`, `pathvote`, `speculate`,
  `note_fast`, `fast_finalize`, `accept_fast`, `accept_fb`, `fix_clean`,
  `adopt_fast`, `adopt_fb_root`, `adopt_fb_bot`, `fb_input`,
  `fallback_finalize`, `echo_finalize`, `halt`. Coda: `vote1`, `lock`,
  `timeout`, `decide`, `accept_lock`, `accept_none`, `vc_lock`, `vc_guard`,
  `vc_allsafe`, `amplify`, `enter_next`, `catch_up`. The gate:
  `open_slot` (`Gate.IsRule`). The glue's handlers, under (G-eager):
  `on_open`, `on_propose`, `on_deadline`, `on_halt`, `append`
  (`Glue.IsHandler`).
* **Receptions**: the `recv_*` actions. The gate and the glue have none.

Everything else is governed by its own premise or by a claim's antecedent:
`participate` and `propose` by (S-timely) or "every correct validator
participates"; `decline` by the caller condition *punctual activity*, which
(G-decline) discharges in the composed system; `start` and `stop` by the
caller conditions of §4.2; `tick`, `crash` and `expire_timer` by
(L-finite), (S-clock), (C-none) and (T-punctual); the gate's
`complete_slot` by the glue's `on_halt`. `decline` is in neither class: its
caller decides when it happens, as for `participate`.

| Tag | Premise | Paper |
|---|---|---|
| (N-alive) | *definition*, not a premise: a Quantum Chorus message is alive from its send on; a Coda message of view `W` sent by `s` is alive while `s` has entered no view above `W+1` | Algorithm 2, line 15 (`ln:rule_abandon`); "never abandons a broadcast" |
| (N-delivery) | for every time `τ` of the run, a message of a correct sender that is alive throughout `[τ, max(τ,GST)+Δ]`, and a correct recipient: there is a state of the run whose time lies in `[max(τ,GST), max(τ,GST)+Δ]` at which the recipient holds the message or its receive action for it is disabled, or (Quantum Chorus) the recipient does not participate and the message is a `Vote` with a positive entry or a `PathVote` with an entry that is not fast for `⊥` (`VoteNotOwed`, `PathVoteNotOwed`) | "After GST, message delays are bounded by the known `Δ`…" |
| (L-eager) | while a rule action of a correct validator is enabled, the next step happens no later than `max(now, GST)`: from GST on the clock stands still, and before GST it does not pass GST | "Every rule fires as soon as its condition holds"; "Local computation is instantaneous" |
| (L-instant) | the step of (N-delivery) for a chunk precedes every step at which its recipient fires `vote` at a time `≥ max(τ,GST)+Δ`; the same for a vote and the recipient's `entry_fb_root` and `entry_fb_bot` | none: the paper's tacit assumption (below) |
| (L-finite) | time diverges | "only finitely many handlers in any finite time interval" |
| (C-none) | no `crash` after GST | "crashes correct validators only before GST" |
| (T-punctual) | for a correct validator `i`: if `i` enters `V` at `e ≥ GST`, `expire_timer i V` occurs at time `e+5Δ` and at no earlier time; if `e < GST`, it occurs at some time, with no bound on when. (The action reads nothing, so the model does not exclude an expiry before the entry, and the premise does not either: no result needs it) | "arbitrary drift … before GST and … drift-free clocks after GST" |
| (S-clock) | the run's clock is the model's `now`, and no `tick` jumps over `t_dead`, `t_path` or `t_adopt` (Quantum Chorus) | "validators have synchronized clocks"; "upon time reaches `D`" |
| (S-config) | `t_path = t_dead + Δ`, `t_adopt = t_dead + 2Δ` | Steps 3 and 4 |
| (S-timely) | `t_dead − Δ ≥ GST`, and every correct validator participates by `t_dead − Δ` | "timely" (Section 3, Slots) |
| (L-rotation) | there is a `k` such that every window of `k` consecutive views has a correct leader | "rotates round-robin among the validators" |
| (T-bounded) | for a correct validator that enters a view at a time before GST, `expire_timer` of that view occurs by `GST + 5Δ` (`Coda.TimerBounded`); taken only by Coda's latency constant (§7.2), with (L-rotation) at a named window `k` | "drift-free clocks after GST", if a timer running at GST shows a non-negative elapsed time then, which the paper does not say. **A finding** (below) |

On the fixed schedule, the gate and the composed system have premises of
their own, in the same forms:

| Tag | Premise | Paper |
|---|---|---|
| (O-eager) | `Gate.LEager`: while `open_slot` of a correct validator is enabled, the next step happens no later than `max(now, GST)` | the gate's rule, "at the first time at which all three hold" (FixedSchedule.md §2.1); "Local computation is instantaneous" |
| (S-clock), the gate's | `Gate.SClock`: the run's clock is the gate's `now`, and no `tick` jumps over a slot's starting time | "validators have synchronized clocks" |
| (G-eager) | `Composed.GEager`: while a handler of the glue of a correct validator is enabled, the next step happens no later than `max(now, GST)` | as (L-eager), over the glue's rules (FixedSchedule.md §2.3) |
| (G-decline) | `Composed.GDecline`: by `max(GST, D_s)` every correct validator has opened slot `s` or declined it | the glue's rule "when `D_s` passes and `s` is not opened, decline", on synchronized clocks |
| per-slot admissibility | `Composed.SlotAdmissible`: once a correct validator is active in slot `s`, the instance is stepped infinitely often (`Composed.SlotScheduled`), the run of `s`'s instance meets (N-delivery), (L-eager) and (S-clock), and its Coda part is admissible with (T-bounded) (`Composed.CodaBounded`) | the premises above, for each instance; "active", since a declined instance takes steps. The scheduling condition is not the paper's: an instance's part is read at its own steps, and a run of it is infinite. It constrains the scheduler only: a `tick` of the instance to the run's clock is always enabled and changes only the instance's clock, so interleaved idle ticks meet it, and the conclusions are read at indices of the composed run. The witness meets it by a dovetail |
| (L-instant) on timely slots | `Composed.LInstantTimely`: the instance of a timely slot meets (L-instant); taken by censorship resistance only | as (L-instant) |

`Composed.Premises` is the conjunction of (G-eager), (G-decline), the
gate's part admissible for the gate (`Composed.OrchAdmissible`: (O-eager)
and the gate's (S-clock)) and per-slot admissibility. The composed system
has one clock, the run's; the gate is read at every step of the run, an
instance at its own steps, and each part's (S-clock) ties its `now` to the
run's clock ([Composed/Schedule.lean](../QuantumCadence/Composed/Schedule.lean),
"One clock").

Besides the premises on runs, the timed claims take hypotheses on
the configuration, each a type-class argument of the theorem that needs it,
so they show in its statement:

| Hypothesis | Why |
|---|---|
| finitely many validators (`Fintype node`) | the paper's `n`; a quorum is assembled at one state, and "the last correct validator to start" exists |
| finitely many proposers (`Fintype proposer`), for Coda's termination only | proposers are validators; with infinitely many, a view change has infinitely many echo steps at one instant and (L-eager) cannot be met. The claims of Quantum Chorus do not need it |
| a supermajority of correct validators (`ByzNodeSetHonestQuorum`) | "at most `f` of `n ≥ 3f+1` are Byzantine"; proven for the concrete family in `ByzQuorum.lean` |
| `0 < Δ` | a delay bound. Two uses: at `Δ = 0` a view timer expires at the instant of the entry and can preempt the votes it races; and `0 < Δ` gives a time without a last instant (`t < t + Δ`), without which (L-eager) forces nothing, since a run could rest at the last instant forever with a rule enabled |
| every view has a successor (`Coda.ViewsHaveSuccessors`) | the model's view order (`TotalOrderWithMinimum`) has finite instances; with a last view Coda's termination fails (a run that enters the last view before GST, where timers may expire early). The paper's views are 1, 2, 3, …; holds at `ℕ` |
| the vectors exist (`VectorsExist`; for Coda, every entry vector is a meta-block) | the models take the vector a handler builds (a vote's entries, a meta-block) as an action parameter, so a handler is enabled only if a vector with the computed entries exists; not first-order, so no model states it; true by computation where vectors are functions |
| the fallback accepts its inputs (`FbAcceptsInputs`, §4.2) | Quantum Chorus's `fb_input` and `halt` take the contract's input relations |
| for Lemma 7 (`lem:qv:acc-half`) only: the quorum predicates are counts at `n = 3f+1` (`QuorumCounts f`), and at most `⌊f/2⌋` validators are Byzantine (`FewFaults f`) | the lemma counts votes; the models keep thresholds first-order |
| for the bounded claims: `0 ≤ ℓ_fb`, and for `slot_halting` `0 ≤ d` | sign conditions on constants, like `0 < Δ` (below) |
| for the gate's timed claims: the gate `B ≥ 1` slots wide (`Gate.GateWidth B`, `1 ≤ B`), starting times that do not decrease, a run that begins no later than slot 1's start, `0 ≤ d`, `0 ≤ Λ` (Completion also `0 ≤ Δ`, Recovery also `0 ≤ τ`), a time without a last instant (`NoMaxOrder time`) | the gate's rule and schedule; sign conditions; without a later time (O-eager) forces nothing, as for (L-eager) and `0 < Δ` ([dev/GateReport.md](dev/GateReport.md) §2) |
| for the composed claims: `Composed.Configured` — a gate `B ≥ 1` wide, starting times `τ` apart with `0 ≤ τ` (at `τ = 0` no run meets `Composed.Premises`, since (G-decline) would ask infinitely many openings or declines by one time on an unbounded clock, and the timed claims are vacuous there), the run beginning no later than slot 1's start, every slot on the schedule (`OnSchedule`: `D_s = start(s) + Δ` and (S-config) at every slot), the glue's proposers the instances' (`ProposersAgree`), a root that passes the check (`RootAvailable`), (L-rotation) at the window `k` of Coda's leader schedule; for Recovery and Censorship resistance `Δ + Λ ≤ B·τ` | the configuration of FixedSchedule.md §5.2. `RootAvailable` is needed by Liveness: a correct proposer participates only through `propose`, which needs a root that passes the check, and a proposer that opens a slot before its deadline cannot decline it (finding F-X2-1 in [Status.md](Status.md)). `NoMaxOrder` follows from `0 < Δ` there |

Notes on the forms.

*Time of a step.* A run is a sequence of states with a clock reading each.
State `n` is at time `clk n`, and the step from state `n` to `n+1` happens
at `clk (n+1)`.

*(N-delivery) is for every time, not only the send time* ("for every time
`τ`", "including messages received and lost before `τ`"). That is what
delivers a message again after a crash wiped it, and what reaches a
validator that starts late.

*(L-rotation)* is weaker than round-robin, which gives `k = n`. The window
form, and not "some later view has a correct leader", makes `V*` exist for
every view order.

*(N-delivery) is an existence statement.* The paper's message "is received
during" the interval, at one time of it, and whether it is kept is decided
by the recipient's rules at that time (proof of Claim 2 (`clm:qv:halting`):
"This interval starts no earlier than `S`, so the validator participates
when the messages arrive"). A receive action for a sent message of a
correct sender is disabled exactly when the recipient does not keep such
messages (in Quantum Chorus: not active, or halted, and for a chunk not
participating or the deadline passed; in Coda: not started, or the view
more than one above the message's) or, in Quantum Chorus, already holds one
from that sender; Coda's receive actions stay enabled for a message already
held, and the premise's "holds" disjunct covers that. So a validator that
becomes active in mid-interval is not owed the message.

*(L-eager) is about the clock, not about labels.* "Enabled" quantifies
over the action's parameters, so a rule whose witness set changes between
steps is still covered. It holds from GST only: before GST a crashed
validator fires nothing. It is satisfiable only if every rule action
disables itself, which is `QChorus.eager_fires_once` and
`Coda.eager_fires_once` (§5.3).

*(L-instant) is a finding about the paper.* Nothing in the paper orders a
message delivered at an instant against a rule that time reaching that
instant triggers. The proofs of Lemma 3 (`lem:qv:censorship`) and Lemma 7 (`lem:qv:acc-half`)
need the delivery first: a chunk delivered at exactly `D` must count for
the vote cast at `D`, and the votes delivered at exactly `D+Δ` for the path
vote formed at `D+Δ`. Without the premise both lemmas are false in the
model, and in the paper's model as written
([dev/DesignReview1.md](dev/DesignReview1.md), E2 and P1, gives a run
against each). The two runs are kept as negative witnesses: each meets
every other premise and fails (L-instant). The premise is used by
`QChorus.proposal_inclusion` and `QChorus.accountability_half`, and in the
composed system on the fixed schedule by censorship resistance, on timely
slots only (`Composed.LInstantTimely`). Coda's proofs leave slack between
deliveries and timers and do not take it.

*(T-punctual), before GST.* A view entered before GST must still time out:
the proof of Claim 13 (`clm:coda:all_enter`) uses it, and uses no more than
that it happens ("the timer … eventually reaches `5Δ`"). The premise asks
exactly that. A bound of `GST + 5Δ` would follow from drift-free clocks
after GST only if a local clock never ran backwards before GST, which the
paper does not say; and the clocks drift arbitrarily until GST, so there is
no lower bound either. The bound is the separate premise (T-bounded), which
only the latency constant takes.

*(T-bounded) is a finding about the paper.* Under (T-punctual) Coda
decides, and the decision has no constant after GST: every correct
validator can enter, before GST, a view whose leader is Byzantine and
proposes nothing, and the timers of that view, started before GST, expire
at an arbitrarily late time; until then no correct validator sends a
`Vote2` or passes the view-change gate (Algorithm 2, line 47
(`ln:rule_view_change_gate`)) (FixedSchedule.md §6). A constant needs a
bound on that expiry, and (T-bounded) is the bound. The paper's expected
grace period (Section 3 (`sec:model`), Section 6 (`sec:conductor`)) rests
on it. The eventual results do not take it. [Status.md](Status.md) records
the finding.

*(N-delivery) for Quantum Chorus is the weaker form.* With `decline`, a
receive action is enabled at a validator that has only declined. The
premise does not owe such a validator a `Vote` with a positive entry or a
`PathVote` with an entry that is not fast for `⊥`: those are what it does
not read in its allowed steps, and an implementation may drop them until it
opens the slot. It is owed the decline votes, the path votes fast for `⊥`
everywhere and every `Finalized` message; a participant is owed everything,
from every `τ`, so again from the time it starts participating
(FixedSchedule.md §5.1). Every timed claim of the one-slot model holds
under this form with its statement unchanged.

*Sign conditions.* The claims are generic in the time domain, an ordered
cancellative monoid, which may have negative elements (`ℤ`). The bounded
claims take `0 ≤ ℓ_fb`, and `slot_halting` also `0 ≤ d`; without them they
are false: a fallback consensus with no run admissible for the bound meets
`BoundedDecision` at every `ℓ`, a run that ends on the fast path halts no
earlier than `D`, and for `ℓ < −4Δ` the bound lies before `D`; a very
negative `d` puts slot halting's bound before GST (finding F-C4-1 in
[Status.md](Status.md)). Both hold where the claims are used: Coda's
`ℓ_fb = (9k + 5)Δ`, and `d = 3Δ`. The gate's `0 ≤ Λ`, `0 ≤ Δ` and `0 ≤ τ`
are of the same kind.

*Caller conditions.* A claim in rely form takes what its caller does as an
antecedent, never as part of admissibility. Those of the slot consensus:
*no start before `D − Δ`* (`NoEarlyStart`), *punctual activity*, every
correct validator active by `max(GST, D)` (`PunctualActivity`), and
*synchronized participation at tolerance `d`* (`SyncParticipationWithin`).
Those of the gate: (R-tot) and (R-fin) (§4.3). The composition discharges
all of them: the gate's from the slot contract's `slot_totality` and
`slot_halting` at `d = 3Δ` (`Composed.caller_totality`,
`Composed.caller_finalization`), the slot consensus's from the gate's
first condition, (G-decline) and the gate's totality.

The premises name environment events only, they bind correct parties only,
and there is no premise on anything attributed to a Byzantine validator.
[Premises.md](Premises.md) carries one entry per premise (what it says, the
paper's sentence, which result uses it), with the configuration hypotheses
and the caller conditions.

### 7.2 Coda's termination

`Coda.termination` (Lemma 12 (`lem:coda:termination`), in the form of the
late-start remark that follows it): if every correct validator starts by
`T₀ ≥ GST` and none stops, every correct validator decides, and by
`τ(V*) + 5Δ`, where `V*` is the first view above 1 that no correct
validator enters before `T₀` and whose leader is correct. Its proof follows
Claim 10 (`clm:coda:echo_implies_entry`) to Claim 15 (`clm:coda:prompt_entry`).
This is the one theorem, because in Quantum Chorus a validator starts Coda
at adoption. The lemma as the paper states it (all start by GST) is the
corollary `Coda.termination_gst`.

`Coda.unanimous_fast`: the contract field of §4.2 for Coda (Section 5,
"The leaderless view"; used in the proof of Lemma 8 (`lem:qv:acc-f`)). Its
proof is the paper's: `Vote1` at `t`, `Vote2` by `t+Δ`, received by
`t+2Δ`; the messages of view 1 stay alive because no correct validator
enters view 2 before `t+5Δ`.

`Coda.Admissible` bundles (N-delivery), (L-eager), (C-none), (T-punctual)
and (L-rotation) over Coda's labels ((L-finite) is in the type of runs); it
is the `Admissible` of the temporal instance.

**Coda's latency constant.** `Coda.bounded_decision`
([Coda/Latency.lean](../QuantumCadence/Coda/Latency.lean)): in a run
admissible with (L-rotation) at the window `k` and (T-bounded)
(`Coda.BoundedAdmissible`), if every correct validator has started by
`t ≥ GST` and none stops by `t + ℓ_fb`, every correct validator decides by
`t + ℓ_fb`, with `ℓ_fb = (9k + 5)Δ`. The configuration hypotheses are those
of `Coda.termination`. The proof (FixedSchedule.md §6): the view in progress
at `t` ends by `t + 9Δ`, by (T-bounded) for a validator that entered it
before GST; every later view lasts at most `9Δ` (Steps 1 to 3 of the proof
of Claim 13 (`clm:coda:all_enter`) with times); a view with a correct
leader is among the next `k`; and Lemma 12 (`lem:coda:termination`)'s
Steps 1 to 3 decide within `5Δ` of its entry. "No correct validator
stops" is needed only up to the bound. `Coda.bounded_decision_timed` is the
same on the contract's runs, and is the field `bounded_decision` of Coda's
instance at `k` (§4.2). Round-robin among `n` validators of which at most
`f` are Byzantine gives `k = f + 1`.

### 7.3 The gate and the composed system

The gate's timed claims are plain Lean over runs of the gate model at
`slot := ℕ`, in rely form over (R-tot) and (R-fin), generic in the
tolerance `d` and the caller's latency `Λ` (FixedSchedule.md §3.1):
`Gate.boundedness` (at most `B` opened slots are uncompleted; a state
property), `Gate.totality`, `Gate.completion` (every slot opened and
completed by `T_s + Λ`) and `Gate.recovery` (under `Δ + Λ ≤ B·τ`, a slot
starting at or after `GST + Λ` is opened by every correct validator at its
starting time). Punctual opening is a theorem from (O-eager)
(`Gate.open_punctual`). `Gate.gateFull` is the gate's instance of
`Orchestrator`, built as the join.

The composed system is the glue at the gate and at one Quantum Chorus over
Coda per slot, with slots `ℕ`. Its safety
([Composed/System.lean](../QuantumCadence/Composed/System.lean)) holds in
every reachable state with no contract hypothesis: the logs of two correct
validators agree at every position both have
(`Composed.system_positional_log_safety`), a log has no gap
(`Composed.system_log_gapless`), a log exists at every reachable state
(`Composed.system_exists_log`), and a correct validator that has opened
slot `s` has halted in every slot up to `s − B`
(`Composed.bounded_concurrency_state_nat`). Its timed claims
([Composed/Schedule.lean](../QuantumCadence/Composed/Schedule.lean) states
them) are over `Composed.Premises` and `Composed.Configured` (§7.1), with
`Λ = 9Δ + ℓ_fb` (`Composed.Lam`):

* `Composed.boundedConcurrency` — a state property: a correct validator
  participates in at most `B` instances it has not halted in, and has given
  the fallback consensus an input only in instances it participates in;
* `Composed.totality` — the openings of every slot by correct validators
  are within `d_tot = 3Δ` of one another after GST, and every correct
  validator opens every slot by `T_s + Λ`: no slot is skipped; the gate's
  Totality and Completion with their relies discharged;
* `Composed.liveness` — every slot `s` is in every correct log, and halted
  in by every correct validator, by `T_s + Λ`; no parameter assumption;
* `Composed.recovery` — under `Δ + Λ ≤ B·τ`, every slot starting at or
  after `GST + Λ` is opened and participated in by every correct validator
  at its starting time: it is timely;
* `Composed.censorship`, `Composed.block_censorship` — under the same and
  (L-instant) on timely slots, such a slot has every correct proposer's
  root in every correct log by `T_s + Λ`, and is a block there.

The premises of the composed claims hold together in one run
(`Composed.Witness.premises_satisfiable`,
[Composed/Witness.lean](../QuantumCadence/Composed/Witness.lean)): a
regular run at `Δ = τ = 1`, `k = 2`, `B = 33`, in which GST is 0, every slot
is opened at its starting time and ends on the fast path, and nobody
declines. Its instances are stepped forever, through a dovetail, because
the composed run reads an instance at its own steps and asks for
infinitely many of them (`Composed.SlotScheduled`, §7.1;
[dev/ComposedWitnessReport.md](dev/ComposedWitnessReport.md) §3). They
hold together with a stall as well
(`Composed.Witness.Stall.premises_satisfiable`,
[Composed/WitnessStall.lean](../QuantumCadence/Composed/WitnessStall.lean)):
GST is 2, the clock passes slot 0's starting time with its opening
enabled, every correct validator declines slot 0 through `on_deadline`
before GST, halts in it while only declined, appends the empty meta-block,
and is then opened by the gate; from there on the run is the regular one.
Three more composed runs, at the same configuration, put the rest of the
fixed schedule to work: a stall over the gate's full width
(`Composed.Witness.Backlog.premises_satisfiable`,
[Composed/WitnessBacklog.lean](../QuantumCadence/Composed/WitnessBacklog.lean)),
GST 36, in which the `Finalized` messages of slots 0–32 are delivered only
at GST, so that at slot 33's start every correct validator has `B = 33`
unhalted slots and the gate blocks; slots 33–35 are declined through
`on_deadline` and the backlog is opened and completed at GST; a mixed slot
(`Composed.Witness.Mixed.premises_satisfiable`,
[Composed/WitnessMixed.lean](../QuantumCadence/Composed/WitnessMixed.lean)),
GST 4, in which two correct validators decline slot 0, two participate,
the gate opens it late at the decliners, every correct validator inputs to
Coda, whose view is entered before GST, and Coda decides; and a run with a
Byzantine validator (`Composed.WitnessByz.premises_satisfiable`,
[Composed/WitnessByz.lean](../QuantumCadence/Composed/WitnessByz.lean)),
whose votes, path votes and `Finalized` messages the correct validators
receive through the disjunct `is_byz` and count.
The gate alone has, besides the eager run, a run in which an opening stays
enabled across a clock move before GST, the gate blocks a slot at width
`B = 2`, and one validator lags the others by `d`
(`Gate.WitnessStall.premises_satisfiable`,
[Gate/WitnessStall.lean](../QuantumCadence/Gate/WitnessStall.lean)). The
per-slot rules of declining are witnessed over time, in the mixed case
with Coda running, and in the run that needs the third `Δ` of slot
totality, with `NoEarlyStart` as a real condition, with a Byzantine
positive vote, and with a late participant that receives a chunk; Coda's
view changes are witnessed in Coda alone
(`Coda.ViewChangeWitness.run_view_change`) ([Premises.md](Premises.md),
"What the machine checks about the premises"). In a timely slot nobody
declines (`QChorus.timely_none_declines`), so (S-timely) and (L-instant)
have no witness with declining. Not built: a view change of Coda under
Quantum Chorus, a Byzantine proposer or Byzantine messages that differ
from the correct ones in a composed run, a glue handler left enabled
across a clock move before GST ([Status.md](Status.md) has the list).

Blocks ([Blocks.lean](../QuantumCadence/Blocks.lean)): a block is a log
entry with an entry other than `⊥`; two correct validators' block lists
agree position by position (`Composed.system_positional_block_safety`), and
a block has the same number at both (`Composed.block_number_agree`).

Range messages ([Batching.lean](../QuantumCadence/Batching.lean)) are not
in the models: a range is the per-slot messages it stands for. The batching
lemma `Batching.batching` says that a per-slot message that travels in
ranges arrives in every window of (N-delivery) from its send on, if the
ranges encode it (`Batching.Encodes`); `Batching.encodes_of_extending` that
extending a range as deadlines pass, with every range kept alive, is such an
encoding. `Composed.decline_votes_delivered` applies it to the decline
votes of the composed system, which are sent within
`[D_s, max(GST, D_s)]` (`Composed.decline_window`).

## 8. Where the model is wider than the pseudocode

| Place | Paper | Model | Why it is sound |
|---|---|---|---|
| Reception | retransmission until abandoned | any sent message can be received at any time, abandoned ones included | more behaviours; safety proofs use only "received from a correct sender ⟹ sent"; timed claims use (N-delivery) for alive messages |
| First clean set | "the first set `S` obtained" | any clean set, recorded once | every proof holds for an arbitrary clean set; the paper's choice is not persistent (§3.4), so after a crash it is not determined either |
| Ties in Step 3 | "ties broken arbitrarily" | any root with `f+1` votes | same |
| `speculate` | part of the path-vote handler | a separate step, enabled when the handler's `if` holds | the model's speculations are a subset of the paper's with the same content; the step is a rule action under (L-eager) |
| Per-proposer steps | entries, acceptance, adoption and the fast-path threshold are computed inside their handlers, for all proposers on one set of held messages | one recorded step per proposer (§5.3); the entries of different proposers may be computed on different sets of held votes | every argument of Appendix A is per proposer and uses the messages held when that proposer's entry was computed; each recorded fact other than a fallback entry is stable once true; under (L-eager) the steps of one handler happen at one instant |
| Fallback output | output and the finalization it causes form one handler | `fb_step` decides, `fallback_finalize` finalizes | `decided` is monotone, Quantum Chorus has no crash, and an intervening `halt` finalizes anyway |
| View-change echoes | one handler echoes for every proposer | `vc_lock`, `vc_guard` and `vc_allsafe` echo for one proposer | each step sends an echo the paper's handler sends for the same set |
| Reception after a stop | a stopped validator takes no part | Coda's receive actions do not require `¬ local_stopped i` | more behaviours; every handler that reads a held message requires `¬ local_stopped i` |
| `propose` | proposal chosen before the slot | any good root, once | the proposal's content is not modelled |
| Votes of Byzantine validators | name roots of chunks | name any value | `good` is a verdict per value |
| Crashes in the composed system | the validator crashes | its Coda part crashes | the Quantum Chorus part has nothing volatile (§3.4) |
| Eagerness | every rule fires as soon as enabled | untimed models do not force any step; timed claims force rule actions from GST only | safety holds for more runs; before GST the paper's validators may be crashed |
| Leader rotation | round-robin | the model allows any assignment of at most one leader to each view above view 1 (`leader_functional`, `leader_exists`, `no_leader_view1`); the timed results assume (L-rotation): for some `k`, every `k` consecutive views contain one with a correct leader | safety holds for every assignment; the termination proof uses only that `V*` exists; round-robin gives (L-rotation) |
| Timer expiry | "upon `5Δ` time has elapsed since entering `view_i`" | `expire_timer i V` has no guard: in the untimed model a timer can expire at any time, also before its view is entered | more behaviours; safety does not depend on when a timer expires; the timed results assume (T-punctual) |
| Coda's inputs | a value per proposer (`VALUE`, which has no `ALLSAFE`) | `start i x` accepts any meta-block, also one with `ALLSAFE` entries | more behaviours; `strong_unanimity` carries the case as a disjunct and the contract's form excludes it; Quantum Chorus inputs values only |
| `crash` | correct validators crash, before GST | `crash i` has no guard: it applies to any validator at any time, also one that has not started or has stopped | more behaviours; a Byzantine validator has no state that an action reads; the timed results assume (C-none) |

| Size of a quorum set | "a set of `2f+1`" accepted entries (a clean set), accepted `VOTE2` messages (the view-change rule) | a set that the threshold predicate accepts, which at the concrete family is a set of *at least* `2f+1` validators | every step taken on a larger set is the paper's step on some subset of exactly `2f+1`: a subset of a clean set is clean and keeps the fast entry or the `f+1` entries that decide the adoption; a subset of a view-change set keeps the lock or the `f+1` guards sharing the echoed entry; and a set with no entry shared by `f+1` members has no such subset. Argued here, not formalized |
| `entry_fast` before the trigger of Step 3 | fast and fallback entries are computed in one handler | `entry_fast` is a rule of its own, enabled as soon as a supermajority of the held votes name one value, and (L-eager) forces it then | §5.3, "The trigger of Step 3": the paper's trigger for a fast entry is that supermajority; only the path vote waits for all entries |
| `speculate` after a finalization | speculation is part of the path-vote handler | if the validator finalizes at the same instant before its `speculate` step, the step is disabled for good | the model's speculations are a subset of the paper's; no result says that a speculation happens |

On the fixed schedule the "paper" column reads the rules of
FixedSchedule.md §2, which the paper does not have.

| Place | Rule (FixedSchedule.md §2) | Model | Why it is sound |
|---|---|---|---|
| When a validator declines | at the deadline, if the slot is not opened | `decline` is enabled at any time from `D` on, for a validator that does not participate | more behaviours; the timed claims assume (G-decline) |
| What a declined validator takes in | the messages its allowed steps read | every `Vote`, `PathVote` and `Finalized` message | more behaviours; every step that reads a positive vote or a fallback entry requires participation, apart from the corroboration of a fast `⊥` entry, which reads `⊥` entries only; the timed claims owe a declined validator the messages of the empty outcome only (§7.1) |
| Opening a slot one has halted in | participate and complete in one step | the instance's `participate` and the glue's `on_halt` are two steps; the halted instance takes none in between | no handler of the instance is enabled for a halted validator |
| A decline and an opening at the instant `D` | one or the other | both, in either order the guards allow | no property is affected; Lemma 3 (`lem:qv:censorship`) takes `0 < Δ` (§5.5) |
| A proposer that opens late | has nothing to propose | `propose` with any good root, after the deadline | its chunks are recorded by nobody (`recv_chunk` requires `now ≤ D`) |
| The gate's opening | at the first time the three conditions hold | `open_slot` is enabled from then on | more behaviours; the timed claims assume (O-eager) |
| The glue's handlers | run atomically upon their event | each handler is an action of its own, after the sub-protocol's step that enables it | more behaviours (a handler may run late); the timed claims assume (G-eager) |
| Range messages | one signature for the per-slot messages of several slots | the per-slot messages | a range is an encoding of them; the batching lemma (§7.3) carries (N-delivery) over the encoding under `Batching.Encodes`, whose field `covered` is the condition on retransmission an implementation has to meet: for every time from a message's send on, one range covering its slot is alive throughout the window of (N-delivery). Keeping every range alive meets it (`Batching.encodes_of_extending`); an implementation that stops retransmitting superseded ranges has to meet `covered` directly |

What the fixed-schedule formalization does not model (local work, memory
for declined slots, the cadence of retransmission, when a slot's
broadcasts end, crash recovery of the new state, retrieval of proposals,
execution) is listed in FixedSchedule.md §8.

No guard of an action excludes a behaviour of the pseudocode's correct
validator; a review item for every action is: "is there a behaviour of the
pseudocode this guard excludes?" Two places where the model keeps or admits
less, neither a restriction of a correct validator's behaviour:

* **What a validator keeps.** A receipt row holds at most one `Vote`, one
  `PathVote`, one `Finalized` and one chunk per sender, as the variables
  that Algorithm 1's rules read do (`chunk_i[j]`; "At most one `Vote` from
  each validator is added to `votes_i`, and at most one `PathVote`";
  "Received `Finalized` messages (at most one per validator)"). Algorithm 1
  also persists every received message; a second, different message of a
  Byzantine sender that reaches the same validator is not recorded in the
  model, and no rule of the paper reads it. So the evidence of the
  accountability results and the hypothesis of speculative safety speak of
  the recorded messages only: the results promise evidence among them, and
  speculative safety needs no conflict among them, which is in each case
  the stronger statement.
* **Configurations without a good root.** `propose` takes a root that
  passes the check and is not `⊥`. At a configuration in which no root
  passes the check no correct proposer can propose, and the timed results
  about a timely slot hold there vacuously. A correct proposer's root
  passes the check by construction (`Encoding.lean`), so no execution of
  the paper is at such a configuration; the witness runs are at
  configurations with good roots. In the composed system a correct
  proposer that has opened a slot participates only through `propose`, so
  Liveness takes a good root as a hypothesis on the configuration
  (`Composed.RootAvailable`, §7.1).

## 9. Tool decisions

Five spikes settled how the models are written. Each ran with proof
reconstruction on and the proof cache off, and each has negative controls
that fail as they should. Reports:
[dev/Spikes12.md](dev/Spikes12.md), [dev/Spikes345.md](dev/Spikes345.md);
files under `spikes/`.

| Question | Decision |
|---|---|
| A guard "for every proposer, a supermajority of held echoes for `ent x P`" | Written directly in the guard (Coda's `enter_next`, `catch_up`, `vote1`). The invariant behind it is stated over the *sent* echoes. |
| A guard "for every proposer, some value with a quorum of some messages" | Not written directly: it does not fit the solver budget. One recorded step per proposer (§5.3). |
| Negated threshold conditions | Work as guards and in invariants. One action per case of a rule, not one action holding the whole rule. |
| The snapshot of held votes | Kept (`aux_seen`), for facts carried across time. |
| The contract as a class constraint | Works as written; the consumer carries `fb.reachable fb_st`; the successor of a contract operation is chosen in the action body. |
| The checked value | The relation `chk_is v w`. A Lean function taking `good` as an argument breaks the translation. |
| A `Bool`-valued projection (`pfast`) | Works. A `Bool` *argument* of a relation does not: one relation per flag value. |
| Crash as a bulk reset | Accepted and cheap. Every invariant is stated over sent rows, or over received rows in the form "held ⟹ sent". |
| Trace queries on a model of 26 actions | The class of action tags that `sat trace` needs is declared by hand in front of `veil module QChorus`, in the shape the tool generates: the tool emits it only together with its model-checking scaffolding, which does not elaborate at this number of actions. It plays no part in any proof. |

Three things to know when working on a model file: one `veil module` per
file; declaration order can change a cell's time by two orders of
magnitude, so a slow cell is timed in a few perturbed copies before its
number is believed; a cell that times out may be reported as a solver crash
by the tool's second attempt, and counts as not discharged.

The known hard part of Coda's safety proof is the view change: the
invariant that a decision constrains every later guard is not inductive
view by view. [dev/CodaInvariants.md](dev/CodaInvariants.md) has the form
that is, and [dev/QChorusInvariants.md](dev/QChorusInvariants.md) the plan
for Quantum Chorus.
