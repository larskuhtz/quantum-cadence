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
the two revisions differ only in Related Work and the bibliography. Until
the label map exists ([Status.md](Status.md), stage S9), citations name the
LaTeX label: "Lemma (`lem:qv:agreement`)".

**In scope** — everything the paper states as a lemma or claim:

| Paper | Content |
|---|---|
| Section 3 (`sec:model`) | the model: faults, unreliable authenticated channels with retransmission, crashes and persistent memory, partial synchrony, timely slots |
| Section 4 (`sec:protocol`), Algorithm (`alg:qv1`) | Quantum Chorus: the slot consensus |
| Step 6 of Section 4.1 | the fallback-consensus primitive and its four properties |
| Section 5 (`sec:fallback-implementation`), Algorithm (`alg:fallback`) | Coda |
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
| Received | `rcv_<type> i s …` | validator `i` holds this message from sender `s`. Owner first, sender second. |
| Local | `local_<name> i …` | other state of validator `i`. Owner first. |
| Environment | `now`, `local_timer i V` | global time (Quantum Chorus); a view timer having expired (Coda). |
| Sub-protocol | `fb_st` | the abstract state of the fallback consensus, changed only through contract operations. |
| Auxiliary | `aux_<name>` | history for statements and proofs. Written by actions, read by none. |
| Configuration | `immutable …` | fixed per execution. |

### 3.2 The locality rules

* **L1 (handlers).** A handler of validator `i` requires `¬ is_byz i`. It
  reads only: `rcv_* i …`, `local_* i …`, `msg_* i …` (what it sent), the
  environment state, configuration, and the fallback consensus at index `i`.
  It writes only `rcv_* i`, `local_* i`, `msg_* i` (the latter only
  `:= true`), `aux_*`, and the fallback state through an input at index `i`.
* **L2 (reception).** The only read of another validator's state is in a
  receive action `recv_<type> i s …`, and it has exactly this form:
  `require is_byz s ∨ msg_<type> s …` (for a point-to-point message, at
  recipient `i`), together with conditions on `i`'s own state. It writes
  `rcv_<type> i s …` only.
* **L3 (Byzantine validators).** They have no actions and own no state. The
  disjunct `is_byz s` in L2 is their whole behaviour: a correct validator
  may receive, at any time, any message attributed to a Byzantine sender,
  and different recipients may receive different ones.
* **L4 (environment).** Environment actions write environment state, and
  `crash i` resets the volatile rows of one validator (§3.4). They read
  nothing of any validator.
* **L5 (auxiliary).** No action reads an `aux_*` row.

These rules are syntactic: every relation's kind is in its name and every
index position is fixed. A script checks them
([Status.md](Status.md), stage S2). The per-action audit table is generated
from that check.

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

Quantum Chorus persists every received message of the slot (Algorithm
(`alg:qv1`), Rules). A crash therefore changes nothing in its state, and
the Quantum Chorus model has no crash action. That a crashed validator
takes no step is covered by the untimed model imposing no fairness and by
the timed premises starting at GST, after which there are no crashes.

Coda persists its view, guards, locks, its own votes and echoes, the
decision flag and the entry time, and does not persist received messages
(Section 5.1, State). The Coda model has `crash i`, which sets every
`rcv_* i …` row and every acceptance row of `i` to `false`.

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
`allsafe : entry`.

### 4.1 `FallbackConsensusSafety` (first-order; Quantum Chorus instantiates it)

Extends `TransitionSystemSafety state`.

Interface:

| Operation | Kind | Paper |
|---|---|---|
| `input st p x st'` | input | "inputs its adopted meta-block" (line (`ln:qv:input`)); starts the primitive in the same handler |
| `stop st p st'` | input | "A correct validator may also stop taking part" (Section 5.1, Model) |
| `hasInput st p x`, `stopped st p` | input records | |
| `decided st p x` | output | "outputs a meta-block" |

Frame and effect fields as in `MVBASafety`: the records are monotone,
inputs have their effect, internal steps do not change a correct party's
input records, nothing is decided or input initially.

Properties, each for `reachable st` and correct parties:

* **agreement**: `decided st p x → decided st q y → x = y`.
* **strong unanimity (per proposer)**:
  `v ≠ allsafe → (∀ w x, ¬ byz w → hasInput st w x → ent x j = v) →
  decided st p y → ent y j ≠ allsafe`.
* **obligation (per proposer)**:
  `decided st p y → ent y j ≠ allsafe →
  ∃ w x, ¬ byz w ∧ hasInput st w x ∧ ent x j = ent y j`.

Strong unanimity is stated over the inputs made *so far*. This is the
paper's property (which speaks of the whole execution) in the form a
state-based consumer can use, and it is stronger: it holds at every prefix.
Coda's proof gives exactly this (the induction of Claim
(`clm:coda:unanimity_invariant`) is over the order of events). The
whole-execution form follows from it and is derived as a corollary so the
paper's wording appears among the end results.

The paper's "even if some correct validators stop taking part, possibly
before inputting" needs no field: the properties hold in every reachable
state, with any set of stopped parties.

### 4.2 `FallbackConsensusTemporal` (over timed runs; plain Lean only)

* **termination**: in an admissible run, if every correct party inputs and
  no correct party stops, every correct party eventually decides.
  (Step 6: "termination is required only when no correct validator stops
  taking part".)
* **unanimous_fast**: in an admissible run, if every correct party inputs
  the same meta-block at one time `t ≥ GST` and no correct party stops by
  `t + 2Δ`, every correct party decides by `t + 2Δ`.

`unanimous_fast` is what Lemma (`lem:qv:acc-f`) uses of Coda. The paper
states that lemma for Coda specifically ("Suppose that Quantum Chorus runs
with Coda as its fallback consensus"); making the leaderless view's
two-delay decision a contract field keeps the proof of the lemma modular
and makes precise what it needs. Caller conditions are antecedents of the
fields (rely form), never part of `Admissible`.

The join `FallbackConsensus` is built only as
`{ safetyInstance, temporalInstance with }`, with a `_toSafety` `rfl` lemma.

## 5. The Quantum Chorus model (`QChorus.lean`)

### 5.1 Sorts and configuration

`node`, `nodeset` (§3.5); `proposer` with `immutable function pnode :
proposer → node` (the validator that is the proposer); `val` (a value for a
proposer: a Merkle root or `⊥`) with `immutable individual bot : val`;
`time` with a total order.

Vectors with one entry per proposer are opaque sorts read through immutable
projections, as Cadence's `Mvba.lean` does for entry vectors:

| Sort | Projection | Paper |
|---|---|---|
| `vvec` | `vent : vvec → proposer → val` | the entry vector `E` of a `Vote` |
| `pvec` | `pfast : pvec → proposer → Bool`, `pval : pvec → proposer → val` | the entry vector `F` of a `PathVote` |
| `mb` | `ent : mb → proposer → entry` | a meta-block; `entry` adds `allsafe` to `val` |

`entry` and `val`: the fallback consensus works over `entry`, with
`allsafe : entry` and an injection `ofVal : val → entry` whose range
excludes `allsafe`. Extensionality (`∀ j, ent x j = ent y j → x = y`) and
the existence of the meta-blocks the handlers build (the meta-block of the
fast entries; the output with `allsafe` replaced by `ofVal bot`) are
`assumption`s on the immutable projections. At the instantiation the
vectors are functions and every such assumption is proved by computation
(`System.lean`).

Encoding. `immutable relation good (v : val)`: the verdict of the
decode/re-encode check for `v`. `good bot` holds. The checked value is
`chk v := if good v then v else bot`. [Encoding.lean](../QuantumCadence/Encoding.lean)
justifies treating the check as one verdict per root: from a binding Merkle
commitment and an erasure code in which any `f+1` symbols of a codeword
decode to its proposal, the check on any `f+1` validated chunks under a
root returns the same answer ("a valid encoding decodes to the same
proposal from any `f+1` of its symbols, and an invalid one never re-encodes
to the root"). That file is plain Lean with model instances for its two
primitive classes, so the classes cannot be contradictory.

Time. `individual now : time`, advanced by the environment action `tick`.
`immutable individual t_dead t_path t_adopt : time` are `D`, `D+Δ`, `D+2Δ`,
with the assumption `t_dead ≤ t_path ≤ t_adopt`. The guards of Algorithm
(`alg:qv1`) compare `now` to these, as written in the paper. That
`t_path = t_dead + Δ` is a configuration premise of the timed claims only.
The models do no arithmetic.

### 5.2 State

Sent: `msg_chunk (p) (r) (v)` — the proposer of `p` sent `r` its chunk
under root `v`; `msg_vote s E`; `msg_pathvote s F`; `msg_finalized s x`.

Received and local, for validator `i`:

| Row | Algorithm (`alg:qv1`) |
|---|---|
| `local_participating i`, `local_halted i` | participation; halt status |
| `local_chunk i p v` | `chunk_i[j]`, with its root |
| `rcv_vote i s E` | `votes_i` (at most one per sender) |
| `rcv_pathvote i s F` | `pathVotes_i` (at most one per sender) |
| `rcv_finalized i s x` | received `Finalized` messages (at most one per validator) |
| `local_clean i p q` | the clean set `clean(j)`: the first one obtained, recorded |
| `local_adopted i p v` | `adopted_i[j]` |
| `local_input i` | once-only: adoption done, input given |
| `local_spec i x` | speculatively finalized `x` |
| `local_finalized i x` | finalized `x` (`finalized_i`) |

`msg_vote i E` and `msg_pathvote i F` are also the record of the once-only
steps 2 and 3, and `msg_pathvote i F` holds `entry_i`.

Auxiliary: `aux_pv_seen i s E` — the votes `i` held when it issued its path
vote (the proofs of Lemmas (`lem:qv:speculation`), (`lem:qv:censorship`)
and (`lem:qv:acc-half`) reason about exactly this set);
`aux_fin_fast i`, `aux_fin_fallback i`, `aux_fin_gadget i` — on which path
`i` finalized (Claim (`clm:qv:gadget`)).

### 5.3 Actions

Environment: `tick (t)`. Fallback: `fb_step (next)` — an internal step of
the fallback consensus.

Handlers of a correct validator `i` (all require `¬ is_byz i`; all but
`participate` require `local_participating i ∧ ¬ local_halted i`):

| Action | Algorithm (`alg:qv1`) | Guard (beyond the above) and effect |
|---|---|---|
| `participate i` | "upon starting", non-proposers | starts participating |
| `propose i p v` | "upon starting", lines to (`ln:qv:disseminate`) | `pnode p = i`, not yet proposed for `p`, `good v`, `v ≠ bot`: sends `msg_chunk p R v` to every `R`. Bundled with `participate` for a proposer. |
| `recv_chunk i p v` | (`ln:qv:chunk`) | `is_byz (pnode p) ∨ msg_chunk p i v`; no chunk for `p` yet; `now ≤ t_dead`: records `local_chunk i p v` |
| `vote i E` | Step 2, (`ln:qv:vote`) | not voted; `t_dead ≤ now` or a chunk for every proposer; `E` has the chunk's root where there is one and `bot` elsewhere: `msg_vote i E` |
| `recv_vote i s E` | Rules, (`ln:qv:allornothing`) | `is_byz s ∨ msg_vote s E`; none from `s` yet |
| `pathvote i F` | Step 3, (`ln:qv:fastroot`)–(`ln:qv:pathvote`) | not path-voted; (`t_path ≤ now` and votes from a supermajority) or (for every proposer, a supermajority of votes naming one value); `F` is given by the entry rule below: `msg_pathvote i F`, snapshot `aux_pv_seen` |
| `speculate i x` | (`ln:qv:speccheck`)–(`ln:qv:speculate`) | own path vote all fast, not finalized, `x` the checked values: `local_spec i x`. One handler with `pathvote` in the paper; see §8. |
| `recv_pathvote i s F` | Rules | `is_byz s ∨ msg_pathvote s F`; none from `s` yet |
| `fast_finalize i x` | (`ln:qv:fastdecide`), (`ln:qv:fastcheck`) | for every proposer `p` a value `v` with a supermajority of received path votes fast for `v`, `ent x p = chk v`, and if `v ≠ bot` then `f+1` received votes positive for `v`; not finalized: finalizes `x`, `msg_finalized i x` |
| `fix_clean i p q` | Step 4, (`ln:qv:clean`) | no clean set for `p` yet; `q` a supermajority of senders whose entries for `p` are accepted and whose fast entries agree: `local_clean i p q` |
| `adopt_input i a next` | Step 5, (`ln:qv:adopt`)–(`ln:qv:input`) | not yet input; `t_adopt ≤ now`; a clean set for every proposer; `a` given by the adoption rule: records `local_adopted`, `local_input`, and gives `fb.input fb_st i a next` |
| `fallback_finalize i y x` | Step 6, (`ln:qv:fallbackdecide`) | `fb.decided fb_st i y`; `x` is `y` with `allsafe` replaced by `bot`; finalizes `x` and broadcasts, unless already finalized |
| `recv_finalized i s x` | Rules | `is_byz s ∨ msg_finalized s x`; none from `s` yet |
| `echo_finalize i x` | (`ln:qv:echo`) | `f+1` received `Finalized x`; not finalized: finalizes `x`, broadcasts |
| `halt i x next` | (`ln:qv:halt`) | `2f+1` received `Finalized x`: finalizes `x` and broadcasts unless already finalized; `local_halted i`; gives `fb.stop fb_st i next` |

Derived predicates (`ghost relation`s over `i`'s own rows):

* *accepted* (Step 4, (`ln:qv:accept`)): `i` holds `s`'s path vote `F`, and
  the entry for `p` is a fallback entry, or it is fast for `v` and `i`
  holds `f+1` votes whose entry for `p` is `v`.
* *entry rule* (Step 3) for proposer `p`, over `votes_i`: fast `v` if a
  supermajority of the held votes name `v` for `p`; otherwise fallback `v`
  for a root `v` named by `f+1` held votes with `good v`; otherwise
  fallback `bot`, when no root is named by `f+1` held votes or the root
  chosen among those that are fails the check.
* *adoption rule* (Step 5, `adopt(S)`) for the recorded clean set of `p`:
  `bot` if it holds a fast entry for `bot`; `chk v` if it holds a fast
  entry for a root `v`; otherwise a root carried by `f+1` of its fallback
  entries; otherwise `bot`.

### 5.4 Safety properties (Veil `safety`)

Each holds for every reachable state, for any fallback consensus meeting
`FallbackConsensusSafety`.

| Name | Statement | Paper |
|---|---|---|
| `agreement` | correct `i`, `i'` finalize `x`, `x'` ⟹ `x = x'` | Lemma (`lem:qv:agreement`) |
| `finalize_once` | a correct validator finalizes at most one meta-block | Section 4.1, "finalizes at most once" |
| `gadget_backed` | a correct validator finalized `x` through the gadget ⟹ a correct validator finalized `x` on the fast or the fallback path | Claim (`clm:qv:gadget`) |
| `speculation` | correct `s` speculatively finalized `x`, correct `i` finalized `y ≠ x` ⟹ two correct validators hold votes attributed to one validator that differ at some proposer | Lemma (`lem:qv:speculation`) |
| `evidence_sound` | two votes held by correct validators and attributed to a correct validator are equal | "transferable proof of its misbehavior" (Appendix A) |
| `finalized_available` | a correct validator finalized `x` with `ent x p` a root `v` ⟹ `good v` and some correct validator holds `f+1` votes positive for `v` | Section 4.1, data availability |
| `inclusion_if_recorded` | `p`'s proposer is correct with root `v`, and every vote sent by a correct validator has `v` at `p` ⟹ every meta-block finalized by a correct validator has `v` at `p` | Lemma (`lem:qv:censorship`), the part after its first paragraph |
| `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk` | a correct validator sends at most one of each (one chunk per recipient) | Lemma (`lem:qv:complexity`), counts |

"Exactly one signature per message" (the first sentence of Lemma
(`lem:qv:complexity`)) is a statement about message formats. The model has
no message format, so it is not formalized; [Status.md](Status.md) lists it
under what is not proven.

### 5.5 Timed claims (plain Lean; §7)

| Name | Statement | Paper |
|---|---|---|
| `QChorus.proposal_inclusion` | timely slot ⟹ every finalized meta-block has every correct proposer's root | Lemma (`lem:qv:censorship`) |
| `QChorus.finalize_after_halt` | a correct validator halts at `H` ⟹ a correct validator participating from `S` finalizes by `max(S,H,GST)+Δ` | Claim (`clm:qv:halting`) |
| `QChorus.termination` | every correct validator participates ⟹ every correct validator finalizes | Lemma (`lem:qv:termination`) |
| `QChorus.halting` | every correct validator participates ⟹ all halt; all finalized by `T` ⟹ all halt by `max(T,GST)+Δ` | Lemma (`lem:qv:eventualhalting`) |
| `QChorus.accountability_half` | timely, at most `⌊f/2⌋` Byzantine, some correct validator not finalized by `D+2Δ` ⟹ evidence (1) or (2) | Lemma (`lem:qv:acc-half`) |
| `QChorus.accountability_f` | timely, some correct validator not finalized by `D+4Δ` ⟹ `2f+1` fallback entries for one proposer, or two differing votes of one validator | Lemma (`lem:qv:acc-f`) |

## 6. The Coda model (`Coda.lean`)

### 6.1 Sorts and configuration

`node`, `nodeset`, `proposer`, `entry` with `immutable individual allsafe`,
`mb` with `immutable function ent : mb → proposer → entry` (extensional),
`view` with `instantiate vord : TotalOrderWithMinimum view` — the minimum
is the paper's view 1 — and `immutable relation leader (V) (l)`, functional;
the first view has no leader.

Coda treats entries as opaque (`VALUE ∪ {ALLSAFE}`), as the paper does.

### 6.2 State

Sent: `msg_prepare s V x`; `msg_vote1 s V x`; `msg_vote2_lock s V x g`
(lock `x`, guard `g`); `msg_vote2_none s V g`; `msg_echo s V p e`.

Persistent local state of `i` (Algorithm (`alg:fallback`), variables):
`local_entered i V` (monotone; the current view is the greatest entered
one, as in `Mvba.lean`); `local_guard i V x`; `local_lock i V x`;
`local_decided i x`; `local_input i x`; `local_stopped i`;
`local_timer i V` (`5Δ` have elapsed on `i`'s clock since it entered `V`).
Its votes and echoes are its `msg_*` rows.

Volatile state of `i` (erased by `crash i`): `rcv_prepare i s V x`,
`rcv_vote1 i s V x`, `rcv_vote2_lock i s V x g`, `rcv_vote2_none i s V g`,
`rcv_echo i s V p e`, and the acceptance rows `acc_lock i s V x g`,
`acc_none i s V g` (at most one accepted `Vote2` per sender and view,
(`ln:vc:rule_one_vote2_per_sender`)).

The memory rule ((`line:persistant_memory`): variables for the current and
previous view only) is modelled by what the handlers can reach: no handler
reads or writes a row of a view below the previous one, and that is an
invariant-free syntactic fact of the guards. Older rows stay as history.

### 6.3 Actions

Environment: `expire_timer i V` (sets `local_timer i V` for an entered
view), `crash i`.

Handlers of a correct `i` (all require `¬ is_byz i ∧ ¬ local_stopped i`):

| Action | Algorithm (`alg:fallback`) |
|---|---|
| `start i x` | (`ln:core:init_header`)–(`ln:core:on_enter_dummy_vote1`): input `x`, guard for view 1, enter view 1, `msg_vote1 i 1 x` |
| `stop i` | stop taking part |
| `recv_prepare`, `recv_vote1`, `recv_vote2_lock`, `recv_vote2_none`, `recv_echo` | reception (L2), for the previous view and later ones |
| `vote1 i x` | (`ln:core:on_prepare_header`): in view `V > 1`, holds the leader's `Prepare(V, x)`, `x` justified, no `Vote1` in `V` yet |
| `lock i x q` | (`ln:core:on_vote1_quorum_header`): `2f+1` held `Vote1(V, x)`, no `Vote2` in `V` yet: lock, `msg_vote2_lock i V x g` |
| `timeout i` | (`ln:core:on_timer_header`): timer of the current view expired, no `Vote2` yet: `msg_vote2_none i V g` |
| `decide i V x q` | (`ln:core:on_vote2_quorum_header`): `V` current or previous, `2f+1` held `Vote2` with lock `x`, not decided |
| `accept_lock i s V x g b`, `accept_none i s V g` | (`ln:vc:rule_accept_vote2_lock`), (`ln:vc:rule_accept_vote2_bot`) |
| `vc_lock i q x` | (`ln:vc:on_vote2_quorum_set_approved_lock`): timer expired, `q` a supermajority of accepted `Vote2` of the current view whose locks are all `x` or none, at least one `x`: echo `ent x P` for every `P` |
| `vc_guard i q p e b` | (`ln:vc:on_vote2_quorum_guard_echo`): as above with no lock in `q`, and `f+1` members of `q` whose guards have `e` at `p`: echo `e` for `p` |
| `vc_allsafe i q p` | (`ln:vc:on_vote2_quorum_allsafe_echo`): no lock in `q`, no entry at `p` shared by `f+1` guards in `q`: echo `allsafe` for `p` |
| `amplify i V p e b` | (`ln:vc:upon_echo_amplification`): `V` current or previous, `f+1` held echoes |
| `enter_next i V x` | (`ln:vc:upon_enter_next_view`): `V ≥` current, `2f+1` held echoes of `V` for `ent x P`, for every `P`: guard `x` for `V+1`, enter; the leader sends `Prepare` |
| `catch_up i V x` | (`ln:vc:upon_catch_up`): `V >` current, `f+1` held echoes of `V` for every `P` |

Each echo action requires that the echo has not been sent
((`ln:vc:fn_echo_if`)).

### 6.4 Safety properties

| Name | Paper |
|---|---|
| `agreement` | Lemma (`lem:coda:agreement`) |
| `strong_unanimity` (prefix form, §4.1) | Lemma (`lem:coda:strong_unanimity`) |
| `obligation` | Lemma (`lem:coda:obligation`) |
| `one_prepare`, `one_vote1`, `one_vote2` per view | Claim (`clm:coda:unique_votes`) |
| `echo_admissible` | Claim (`clm:coda:obligation_invariant`), from which Claim (`clm:coda:echoes_per_view`) counts |

The agreement proof of Appendix B is an induction on events after the
first decision view. Its inductive form over all views is the invariant
set: a decision in view `V` for `x` (recorded with its supermajority in
`aux_*` rows) forces every correct echo of a view `≥ V` to carry `ent x P`,
every correct `Vote1` of a later view to carry `x`, and every guard of a
later view to be `x` (Claim (`clm:coda:messages_after_vdec`), quantified
over every decision instead of the first). The per-proposer invariants for
unanimity and obligation use the ghost history "some correct validator
input a meta-block with entry `e` at `p`".

### 6.5 Counting results (plain Lean at the concrete family)

`Coda.message_complexity` — at most `3 + (c+1)·k` broadcasts per view and
validator (Lemma (`lem:coda:message_complexity`)), from the three
`one_*` invariants and `echo_admissible`. `Coda.vc_rule_by_counts` — the
equivalence of Appendix B.3 (`app:coda:count`) between the set-based
view-change rule and its three count conditions.

Lemma (`lem:coda:memory_complexity`) counts words of an implementation's
persistent memory. Its formal content here is the two-view window and the
echo count; the word count itself is not formalized.

## 7. Timed layer

All of it is plain Lean over `TLRun`s (carried over: labelled runs with a
clock in the run, bounded weak fairness measured from `max(clk N, gst)`).

### 7.1 Premises of the timed claims, from Section 3 sentence by sentence

| Tag | Premise | Paper |
|---|---|---|
| (N-delivery) | a message of a correct sender that is alive throughout `[τ, max(τ,GST)+Δ]` is received by every correct recipient within `[max(τ,GST), max(τ,GST)+Δ]`, unless the recipient's own rule does not keep it | "After GST, message delays are bounded by the known `Δ`…" |
| (N-alive) | *definition*, not a premise: a Quantum Chorus message is alive from its send on; a Coda message of view `W` sent by `s` is alive while `s` has entered no view above `W+1` | (`ln:rule_abandon`); "never abandons a broadcast" |
| (L-eager) | from GST on, an enabled handler of a correct validator fires before time advances | "Every rule fires as soon as its condition holds"; "Local computation is instantaneous" |
| (L-finite) | time diverges | "only finitely many handlers in any finite time interval" |
| (C-none) | no `crash` after GST | "crashes correct validators only before GST" |
| (T-punctual) | for a view entered at or after GST, the timer expires exactly `5Δ` after entry; before GST it is unconstrained | "arbitrary drift … before GST and … drift-free clocks after GST" |
| (S-clock) | the run's clock is the model's `now` (Quantum Chorus) | "validators have synchronized clocks" |
| (S-config) | `t_path = t_dead + Δ`, `t_adopt = t_dead + 2Δ` | Steps 3 and 4 |
| (S-timely) | `t_dead − Δ ≥ GST`, and every correct validator participates by `t_dead − Δ` | "timely" (Section 3, Slots) |
| (L-rotation) | every window of `n` consecutive views has a correct leader | "rotates round-robin among the validators" |

The premises name environment events only, they bind correct parties only,
and there is no premise on anything attributed to a Byzantine validator.
[Premises.md](Premises.md) will carry one entry per premise (role,
plausibility, satisfiability witness, where used, paper sentence) once the
statements exist in Lean.

### 7.2 Coda's termination

`Coda.termination` (Lemma (`lem:coda:termination`)): if every correct
validator starts by GST and none stops, every correct validator decides,
and by `τ(V*) + 5Δ`, where `V*` is the first view above 1 that no correct
validator enters before GST and whose leader is correct. Its proof follows
Claims (`clm:coda:echo_implies_entry`) to (`clm:coda:prompt_entry`). The
late-start remark after the lemma (`T₀ = max(GST, T_start)` in place of
GST) is the form the contract field needs, because in Quantum Chorus a
validator starts Coda at adoption; the theorem is stated with `T₀`.

`Coda.unanimous_fast`: the leaderless view decides within `2Δ` when all
correct validators start at one time `t ≥ GST` with one input (Section 5,
"The leaderless view"; used in the proof of Lemma (`lem:qv:acc-f`)).

### 7.3 Order of work

The Coda termination proof is the largest single item (the comparable MVBA
leg in Cadence is about 8,500 lines). The Quantum Chorus timed claims are
constant-round arguments and come first, against the contract. Each claim
gets its witness run when it is proved.

## 8. Where the model is wider than the pseudocode

| Place | Paper | Model | Why it is sound |
|---|---|---|---|
| Reception | retransmission until abandoned | any sent message can be received at any time | more behaviours; timed claims use (N-delivery) only for alive messages |
| First clean set | "the first set `S` obtained" | any clean set, recorded once | every proof holds for an arbitrary clean set |
| Ties in Step 3 | "ties broken arbitrarily" | any root with `f+1` votes | same |
| `speculate` | part of the path-vote handler | a separate step, enabled exactly when the handler's `if` holds | atomicity is not used by any proof; the step is urgent under (L-eager) |
| `propose` | proposal chosen before the slot | any good root, once | the proposal's content is not modelled |
| Eagerness | every rule fires as soon as enabled | untimed models do not force any step | safety holds for more runs; timed claims assume (L-eager) from GST |

No place is narrower. A review item for every action is: "is there a
behaviour of the pseudocode this guard excludes?"

## 9. Risks and spikes

Before the full models, small spikes settle the tool questions, each with a
negative control, on a one-view / one-proposer sibling model:

1. **Nested threshold guards.** `∀ P, ∃ Q, supermajority Q ∧ ∀ S, member S Q
   → rcv_echo …` in a guard, versus a recorded local assembly row per
   proposer. Decide by solver behaviour; both are faithful.
2. **Negative threshold conditions** in a guard (`¬ ∃ b, greater_than_third
   b ∧ …`) and an invariant restating the entry rule over the `aux_pv_seen`
   snapshot. Fallback: derive the snapshot facts at run level.
3. **The contract consumer**: a model instantiating
   `FallbackConsensusSafety` and proving a toy agreement from the
   unanimity field as stated (it has a universal antecedent).
4. **Opaque vectors with a `Bool`-valued projection and an `if`-defined
   function** (`chk`, the stripped output) under `foldBoolAtoms`.
5. **Crash as a bulk reset** of volatile rows, and the invariants that must
   survive it.

The known hard part of Coda's safety proof is the view change: the
invariant that a decision constrains every later guard is not inductive
view by view and needs the all-views strengthening of §6.4, as the MVBA's
lock persistence did in Cadence.
