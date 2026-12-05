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

**Out of scope**, with the reason:

* Section 6 (`sec:conductor`). The paper outlines the Conductor's changes
  and states "this version of the paper outlines these changes but does not
  specify them in full or analyze them". There is no algorithm and no lemma
  to formalize. The slot consensus is modelled with its whole interface
  (participate, finalize, halt), so a later Conductor can consume it.
* Hiding and quiescence: the paper does not address them (Section 4.2).
* The retrieval mechanism for proposals (Section 4.1, data availability):
  the paper assumes it and places it outside the protocol. We prove what
  the paper proves: some correct validator holds the proposal.
* Sections 7–8.

## 1. Principles

These come from the Cadence project's record. Each is a rule here.

1. **The audit surface is: the two models, the contract between them, the
   end theorems with their named premises, and the locality rules.** Nothing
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
  QChorus/Counting, Timed*, Witness    the timed lemmas
  System.lean            Quantum Chorus at the Coda instance: no contract hypothesis
QuantumCadence.lean      the index: every end result and its axiom pin
```

Dependencies between the models: `Coda.lean` and `QChorus.lean` do not
import each other. Both import `Interfaces.lean` only through their
composition files (`Coda/Compose.lean`) or their class constraint
(`QChorus.lean`). `System.lean` is the only file that sees both.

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
| Sub-protocol | `fb_st` | the abstract state of the fallback consensus, changed only through contract operations. |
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

These rules are syntactic: every relation's kind is in its name and every
index position is fixed. `scripts/locality.py` checks them and generates
the per-action audit table. It fails closed: a construct it cannot classify
is an error. Its header lists what it does not see. The main items: it
trusts names (that `local_x i` is state of `i`), it does not look at
`safety` and `invariant` statements, which are not actions, and which
contract fields are inputs (`input`, `stop`) and which are observations
(`decided`, `hasInput`, `stopped`) is a table in the script that must match
[Interfaces.lean](../QuantumCadence/Interfaces.lean).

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
(for Coda: §7.1 over Coda's labels). `System.lean` proves that the composed
run's premises imply it for the Coda part of the run. The class does not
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

The join `FallbackConsensus` is built only as
`{ safetyInstance, temporalInstance with }`, with a `_toSafety` `rfl` lemma.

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
`participate` and `propose` require
`local_participating i ∧ ¬ local_halted i`.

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
| `QChorus.proposal_inclusion` | timely slot ⟹ every meta-block finalized by a correct validator has `v` at `p`, for every correct proposer `p` with root `v` | Lemma 3 (`lem:qv:censorship`) |
| `QChorus.finalize_after_halt` | a correct validator halts at `H` ⟹ a correct validator participating from `S` finalizes by `max(S,H,GST)+Δ` | Claim 2 (`clm:qv:halting`) |
| `QChorus.termination` | every correct validator participates ⟹ every correct validator finalizes | Lemma 4 (`lem:qv:termination`) |
| `QChorus.halting` | every correct validator participates ⟹ all halt; all finalized by `T` ⟹ all halt by `max(T,GST)+Δ` | Lemma 5 (`lem:qv:eventualhalting`) |
| `QChorus.halting_bound` | a correct validator halts at `H`, all correct validators participate by `T` ⟹ all halt by `max(T,H,GST)+2Δ` | Section 4.1, "On halting" |
| `QChorus.accountability_half` | timely, at most `⌊f/2⌋` Byzantine, some correct validator not finalized by `D+2Δ` ⟹ there is a proposer `p` such that (1) two correct validators hold chunks of `p` under different roots, or (2) a correct validator holds a chunk of `p` and there are `⌊f/2⌋+1` validators each of whose votes, held by some correct validator, is negative at `p` | Lemma 7 (`lem:qv:acc-half`) |
| `QChorus.accountability_f` | timely, the fallback meets `unanimous_fast`, some correct validator not finalized by `D+4Δ` ⟹ there is a proposer `p` such that some correct validator holds path votes from a supermajority whose entries for `p` are fallback entries, or correct `j`, `j'` hold `rcv_vote j w E`, `rcv_vote j' w E'` with `vent E p ≠ vent E' p` | Lemma 8 (`lem:qv:acc-f`) |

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
  `vc_allsafe`, `amplify`, `enter_next`, `catch_up`.
* **Receptions**: the `recv_*` actions.

Everything else is governed by its own premise or by a claim's antecedent:
`participate` and `propose` by (S-timely) or "every correct validator
participates"; `start` and `stop` by the caller conditions of §4.2; `tick`,
`crash` and `expire_timer` by (L-finite), (S-clock), (C-none) and
(T-punctual).

| Tag | Premise | Paper |
|---|---|---|
| (N-alive) | *definition*, not a premise: a Quantum Chorus message is alive from its send on; a Coda message of view `W` sent by `s` is alive while `s` has entered no view above `W+1` | Algorithm 2, line 15 (`ln:rule_abandon`); "never abandons a broadcast" |
| (N-delivery) | for every time `τ` of the run, a message of a correct sender that is alive throughout `[τ, max(τ,GST)+Δ]`, and a correct recipient: there is a state of the run whose time lies in `[max(τ,GST), max(τ,GST)+Δ]` at which the recipient holds the message or its receive action for it is disabled | "After GST, message delays are bounded by the known `Δ`…" |
| (L-eager) | while a rule action of a correct validator is enabled, the next step happens no later than `max(now, GST)`: from GST on the clock stands still, and before GST it does not pass GST | "Every rule fires as soon as its condition holds"; "Local computation is instantaneous" |
| (L-instant) | the step of (N-delivery) for a chunk precedes every step at which its recipient fires `vote` at a time `≥ max(τ,GST)+Δ`; the same for a vote and the recipient's `entry_fb_root` and `entry_fb_bot` | none: the paper's tacit assumption (below) |
| (L-finite) | time diverges | "only finitely many handlers in any finite time interval" |
| (C-none) | no `crash` after GST | "crashes correct validators only before GST" |
| (T-punctual) | for a correct validator `i`: if `i` enters `V` at `e ≥ GST`, `expire_timer i V` occurs at time `e+5Δ` and at no earlier time; if `e < GST`, it occurs at some time, with no bound on when. (The action reads nothing, so the model does not exclude an expiry before the entry, and the premise does not either: no result needs it) | "arbitrary drift … before GST and … drift-free clocks after GST" |
| (S-clock) | the run's clock is the model's `now`, and no `tick` jumps over `t_dead`, `t_path` or `t_adopt` (Quantum Chorus) | "validators have synchronized clocks"; "upon time reaches `D`" |
| (S-config) | `t_path = t_dead + Δ`, `t_adopt = t_dead + 2Δ` | Steps 3 and 4 |
| (S-timely) | `t_dead − Δ ≥ GST`, and every correct validator participates by `t_dead − Δ` | "timely" (Section 3, Slots) |
| (L-rotation) | there is a `k` such that every window of `k` consecutive views has a correct leader | "rotates round-robin among the validators" |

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
messages (not participating, halted, not started, the view more than one
above the message's, the deadline passed) or, in Quantum Chorus, already
holds one from that sender; Coda's receive actions stay enabled for a
message already held, and the premise's "holds" disjunct covers that. So a validator that starts
participating in mid-interval is not owed the message.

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
`QChorus.proposal_inclusion` and `QChorus.accountability_half` only. Coda's
proofs leave slack between deliveries and timers; whether they need it is
checked when they are written, and if they do that is a further finding.

*(T-punctual), before GST.* A view entered before GST must still time out:
the proof of Claim 13 (`clm:coda:all_enter`) uses it, and uses no more than
that it happens ("the timer … eventually reaches `5Δ`"). The premise asks
exactly that. A bound of `GST + 5Δ` would follow from drift-free clocks
after GST only if a local clock never ran backwards before GST, which the
paper does not say; and the clocks drift arbitrarily until GST, so there is
no lower bound either. (The premise was first stated with the bound
`GST + 5Δ`; the audit of the Coda model found the surplus, and the proofs
did not need it.)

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

`Coda.admissible` bundles (N-delivery), (L-eager), (L-finite), (C-none),
(T-punctual) and (L-rotation) over Coda's labels; it is the `Admissible` of
the temporal instance.

### 7.3 Order of work

The Coda termination proof is the largest single item (the comparable MVBA
leg in Cadence is about 8,500 lines). The Quantum Chorus timed claims are
constant-round arguments and come first, against the contract. Each claim
gets its witness run when it is proved.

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
  configurations with good roots.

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
