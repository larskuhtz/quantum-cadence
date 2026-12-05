# Quantum Chorus: timed vocabulary, premises, claims (statements only)

Stage report. Files:
[QChorus/Schedule.lean](../../QuantumCadence/QChorus/Schedule.lean) (vocabulary,
premises, configuration conditions, the fallback component) and
[QChorus/Claims.lean](../../QuantumCadence/QChorus/Claims.lean) (the claims). No
claim is proven; every claim is a `def … : Prop`. No change to any other file.

## 1. The definitions

### Vocabulary (Schedule.lean)

| Name | Reading | Paper |
|---|---|---|
| `IsRule` | the 18 rule actions, listed by constructor | "Every rule fires as soon as its condition holds" (Section 4.1) |
| `IsReception` | `recv_chunk`, `recv_vote`, `recv_pathvote`, `recv_finalized` | Design §3.2 L2 |
| `Label.actor` | the validator whose action a label is (`none` for `tick`, `fb_step`) | |
| `IsFallbackEntryOf i` | `entry_fb_root i _ _` or `entry_fb_bot i _` | Algorithm 1, line 51 (`ln:qv:decode`) |
| `Correct i` | `¬ is_byz i` | Section 3 |
| `Participating`, `Halted`, `HoldsChunk`, `HoldsVote`, `HoldsPathVote`, `HoldsFinalized`, `SentChunk`, `SentVote`, `SentPathVote`, `SentFinalized`, `FinalizedAs`, `HasFinalized`, `SpecFinalized`, `Now`, `fbPart` | one model row each, read off a state | Algorithm 1 variables |
| `QRun th` | a labelled timed run (`TLRun`) of the model at configuration `th` | Section 3 |
| `ParticipatesBy r i S`, `HaltedBy r i H`, `FinalizedBy r i T` | the fact holds at some step whose clock reads at most the time | "participates from", "halts at", "finalized by" |
| `AllParticipate r` | every correct validator participates at some step | Lemma 4 antecedent |
| `DeliveryStep Δ r N held recv n` | `N ≤ n`, clock of `n` in `[max(τ,GST), max(τ,GST)+Δ]` (`τ` = clock of `N`), and at `n` the message is held or its receive action disabled | |

Instances and small lemmas: `IsRule`, `IsReception` decidable;
`IsRule.actor_isSome`, `IsReception.actor_isSome`,
`not_isRule_and_isReception`; `lFinite`; `fb_step_fb`, `fb_input_fb`, `halt_fb`,
`fb_init_fb` (the transition bodies at `fb_st`); `FbLabel`, `fbComponent`.

### Premises (Schedule.lean)

| Name | Reading | Paper sentence quoted |
|---|---|---|
| `NDelivery Δ r` | for each of chunk / vote / path vote / `Finalized`: sent by a correct sender by step `N`, correct recipient ⇒ a `DeliveryStep` exists | Section 3, the delay bound; Section 4.1, "forever-alive"; "keeps no message … before it starts participating" |
| `LEager r` | at a step from which a rule action of a correct validator is enabled (some parameters), the clock does not move to a time after GST | Section 4.1 "Every rule fires as soon as …"; Section 3 "Local computation is instantaneous", "continuously online from GST onward" |
| `LInstant Δ r` | chunk: some delivery step precedes (by index) every `vote` of the recipient at time ≥ `max(τ,GST)+Δ`; vote: some delivery step precedes every fallback-entry step of the recipient at time ≥ `max(τ,GST)+Δ` | none (finding P1) |
| `LFinite r` | `∀ t, ∃ n, t ≤ clk n` | "only finitely many handlers in any finite time interval" |
| `SClock r` | `clk n = now` at every step; no step moves the clock from before `t_dead`/`t_path`/`t_adopt` to after it | "synchronized clocks"; "upon time reaches `D`" |
| `SConfig th Δ` | `t_path = t_dead + Δ`, `t_adopt = t_dead + 2•Δ` | Steps 3 and 4 |
| `STimely Δ r` | some `s` with `s + Δ = D`, `GST ≤ s`, every correct validator participates by `s` | Section 3, "Slots" |
| `FbAdmissible T r` | once a correct validator has input to the fallback, the stutter-lifted part's run (`partRun`) is `T.Admissible` | Design §4.2 |

### Configuration conditions (Schedule.lean; not premises about runs)

| Name | Reading | Why |
|---|---|---|
| `VectorsExist th` | every per-proposer choice is a vote vector, a path-vote vector, a finalized meta-block, and (through `ofVal`) a fallback meta-block | finding F1 |
| `FbAcceptsInputs` | in a reachable fallback state, a correct party not stopped and without input can input any meta-block; a correct party not stopped can stop | Design §4.2 `input_enabled`/`stop_enabled`, not yet fields |
| `CorrectQuorumExists` | some supermajority has only correct members | finding F2 |
| `members q` | the members of `q` as a `Finset` | |
| `QuorumCounts f` | `card node = 3f+1`; supermajority ⇔ ≥ `2f+1` members; greater-than-third ⇔ ≥ `f+1`; every finite set is some `members q` | judgment call J10 |
| `FewFaults f` | at most `f / 2` Byzantine validators | Lemma 7 hypothesis |

### Claims (Claims.lean)

Evidence predicates: `ConflictingChunks r p` (correct validators hold chunks
of `p` under two roots), `ChunkHeld r p`, `NegativeVotesHeld r p k` (a
`Finset` of ≥ `k` validators, each with a vote negative at `p` held by a
correct validator), `FallbackPathVotesHeld r p` (a correct validator holds
path votes of a supermajority, all fallback at `p`), `VoteEquivocation r p`
(two correct validators hold two votes of one validator differing at `p`).

| Claim | Statement | Paper |
|---|---|---|
| `ProposalInclusionClaim th Δ` | timely ⇒ every correct proposer `p` sent its chunks to everyone under one root `v ≠ ⊥`, and every finalized meta-block has `v` at `p` | Lemma 3 (`lem:qv:censorship`) |
| `FinalizeAfterHaltClaim th Δ` | correct `h` halted by `H`, correct `i` participates by `S` ⇒ `i` finalized by `max(S,H,GST)+Δ` | Claim 2 (`clm:qv:halting`) |
| `TerminationClaim th Δ T` | all correct participate ⇒ all correct finalize | Lemma 4 (`lem:qv:termination`) |
| `EventualHaltingClaim th Δ T`, `HaltingByClaim th Δ`, `HaltingClaim` (their conjunction) | all participate ⇒ all halt; all finalized by `T₀` ⇒ all halted by `max(T₀,GST)+Δ` | Lemma 5 (`lem:qv:eventualhalting`) |
| `HaltingBoundClaim th Δ` | correct `h` halted by `H`, all participate by `T₀` ⇒ all halted by `max(T₀,H,GST)+2•Δ` | Section 4.1, "On halting" |
| `AccountabilityHalfClaim f th Δ` | timely, `QuorumCounts f`, `FewFaults f`, a correct validator not finalized by `D+2•Δ` ⇒ `∃ p`, `ConflictingChunks` or (`ChunkHeld` and `NegativeVotesHeld … (f/2+1)`) | Lemma 7 (`lem:qv:acc-half`) |
| `AccountabilityFClaim th Δ T` | timely, a correct validator not finalized by `D+4•Δ` ⇒ `∃ p`, `FallbackPathVotesHeld` or `VoteEquivocation` | Lemma 8 (`lem:qv:acc-f`) |
| `EagerFiresOnceClaim` | for every configuration, state and rule label: after a step of it, it is not enabled | Design §5.3 |

## 2. Judgment calls, deviations, findings

* **J1, time.** As in the sibling `Conductor/Schedule.lean`: `time` is a
  `LinearOrder`, and the model is instantiated with the `TotalOrder` of the
  scoped bridge (`open scoped QuantumCadence.Timed`), so `time_ord.le a b`
  is `a ≤ b` definitionally. Premises that add take `[Add time]` /
  `[AddCommMonoid time]`; the claims take `[AddCommMonoid time]
  [IsOrderedCancelAddMonoid time]`. `EagerFiresOnceClaim` is over any
  `TotalOrder`. `0 ≤ Δ` is **not** a premise: in a cancellative ordered
  monoid it follows from `times_ordered` with `SConfig`, and in every claim
  without `SConfig` it follows from any (N-delivery) window that contains a
  step (`ref ≤ clk n ≤ ref + Δ`). If the reviewer prefers it explicit, it
  belongs in `SConfig`.
* **J2, (L-eager) is slightly stronger than Design §7.1's literal text.**
  Design: "the clock does not advance at or after GST while a rule … is
  enabled" (`GST ≤ clk n → enabled → clk (n+1) = clk n`). Mine: "while a rule
  is enabled, the clock does not move to a time after GST" (`enabled →
  clk n < clk (n+1) → clk (n+1) ≤ GST`). Mine implies Design's. The
  difference: Design's lets the clock jump from before GST to well after GST
  with a rule pending; the paper's "every crashed validator recovers before
  GST, so that all correct validators are continuously online from GST
  onward" says a rule pending at GST fires at GST. (N-delivery) already
  forbids most such jumps. Alternative: Design's literal form.
* **J3, (N-delivery).** Index form: "sent at τ" is "sent in the state at
  step `N`, `τ = clk N`", for every such `N` — the paper's "for every time τ"
  (a Quantum Chorus message is alive from its send on, so the alive
  condition is dropped, with the Section 4.1 sentence quoted). The delivery
  step must be at or after `N`: without `N ≤ n` the premise would be met by a
  step before the send at the same clock reading, where the receive action
  is disabled because nothing has been sent — a vacuity hole.
* **J4, (L-instant)** is Design's form exactly: an existence of a delivery
  step together with its order before the rule steps. It therefore carries
  (N-delivery)'s existential for chunks and votes itself, which is why
  `ProposalInclusionClaim` does not list (N-delivery). Alternative (simpler,
  state-local): "at every `vote` step of `i` at time ≥ `max(τ,GST)+Δ`, `i`
  holds the chunk or cannot receive it". Edge case: at `Δ = 0` the premise
  also orders the *send* before the rule at the same instant (a rule step at
  an index before the send, at the send's clock, would need a delivery step
  before it, which cannot exist); at `Δ > 0` it only orders steps at one
  instant.
* **J5, (L-finite)** is the run type's `clk_unbounded`; `LFinite` and
  `lFinite` exist so the premise has a name. No claim lists it.
* **J6, (S-clock)** is stated over steps ("no step moves the clock past a
  deadline") rather than over `tick` labels; with `clk = now`, and `tick`
  the only action that changes `now`, the two are the same.
* **J7, (S-timely)** names the starting time `s` with `s + Δ = D`
  (existential), since the monoid has no subtraction.
* **J8, `FbAdmissible`** follows `AcsAdmissible`: guarded by "a correct
  validator has input", so runs without fallback inputs (fast path) need no
  fallback field. The premise asserts that the stutter-lift projection
  exists; once the part stops being stepped this needs the fallback's
  `trans` to allow a stutter at its final state. Whether Coda's does is
  `System.lean`'s concern.
* **J9, `FbAcceptsInputs`** is one Prop, two conjuncts, over reachable
  fallback states, matching Design §4.2's sentence.
* **J10, counting for Lemma 7 (flagged).** The claim stays over the abstract
  sorts, with `[Fintype node]`, `QuorumCounts f` (the abstract quorum
  predicates are counts at `3f+1` validators, and every finite set is a
  quorum set — the last is what turns "no supermajority names `v`" into "fewer
  than `2f+1` votes name `v`") and `FewFaults f` (`f / 2` is `⌊f/2⌋`). The
  conclusion counts with a `Finset` of validators. The concrete family meets
  `QuorumCounts` (Veil's `byzNodeSetFin` at `Fin (3f+1)`; to be proven when
  the claim is). Alternative: state Lemma 7 directly at `node := Fin n`,
  `nodeset := ByzNSet n`, `nset := byzNodeSetFin …`, with the fault count as
  a list length, as Cadence's `Φ_oc_eq_chorus` section does; that ties the
  claim to one quorum instance and a different run type from the other
  claims.
* **J11, "by" forms.** "Starts participating at `S`", "halts at `H`" are
  `ParticipatesBy`, `HaltedBy`: the facts are monotone and the bounds
  monotone in `S` and `H`, so the claims are equivalent.
* **J12.** Lemma 3's conclusion is in the existence form ("every correct
  proposer sent its chunks under some root `v ≠ ⊥`, and `v` is in every
  finalized meta-block"), which says "contains the proposals of all correct
  proposers"; `v` is unique (`chunk_sent`).
* **J13.** Lemma 5 is two named claims and their conjunction, because the
  parts use different premises.
* **J14.** In the evidence predicates both rows are held at one step `n`;
  received rows are never erased (Quantum Chorus has no crash), so this is
  "from some point on".

Findings (premises or hypotheses Design §7.1 does not list; each is an
explicit, named hypothesis of the claims that need it):

* **F1, `VectorsExist`.** The model's `vote`, `pathvote`, `speculate`,
  `fast_finalize`, `fallback_finalize`, `fb_input` take the vector as a
  parameter and are enabled only if a vector with the computed entries
  exists. Design §5.1 says "the existence of the meta-blocks the handlers
  build are `assumption`s on the immutable projections", but the model has
  no such assumption (they are not first-order) and §7.1 does not list one.
  Without it every liveness claim is false at an abstract configuration
  where, say, no vote vector has the needed entries. At the instance
  (vectors are functions) it holds by computation. Used by Termination,
  Halting (first part), Lemma 7, Lemma 8.
* **F2, `CorrectQuorumExists`.** Termination, Lemma 5 (second part), the
  halting bound and Lemma 8 need `2f+1` correct validators' messages; the
  `ByzNodeSet` axioms do not imply that a correct supermajority exists.
  Proven at the concrete family (`byzNodeSetFinGen_honest`). Lemma 7 does
  not list it: it follows from `QuorumCounts` and `FewFaults`.
* **F3, finiteness.** Every liveness claim takes `Finite node` (assembling a
  quorum of receptions at one step), and those that combine per-proposer
  steps take `Finite proposer`. Finiteness is also what makes (L-eager)
  satisfiable (§3 below).
* **F4, Design §5.5's termination row** names no fallback premise; the
  claim needs `FbAdmissible`, `FbAcceptsInputs` and `T.termination`.
* **F5, S-timely needs a proposal to exist**: a correct proposer
  participates only through `propose`, which needs a root `v ≠ ⊥` with
  `good v`. A configuration with no such value makes (S-timely)
  unsatisfiable once a correct proposer exists. A property of `th`, met at
  the instance; no hypothesis added.
* **F6, invariants the proofs will need that `QChorus.lean` does not have
  yet** (each a simple inductive fact or a plain-Lean induction):
  `halted ⇒ finalized` (Claim 2, Lemmas 7, 8); `finalized ⇒ sent
  Finalized` (the converse of `finalized_msg_backed`; Lemma 5);
  `finalized ⇒ participating` (Lemma 5); a participating correct
  `pnode p` has sent its chunk to every validator under one root (Lemma 3);
  `fb.stopped fb_st i ⇒ halted i` for correct `i` (from the contract's frame
  fields; Termination, Lemma 5, Lemma 8); `adopted ⇒ t_adopt ≤ now`
  (Lemma 8: no input before `D + 2Δ`).

## 3. Self-disabling rule actions, and satisfiability

**Every one of the eighteen rule actions disables itself, literally, at
every state (reachable or not)**: its guard reads a row that its own effect
sets, for the same parameters or for all values of them.

| Action | Guard | Effect |
|---|---|---|
| `vote i e` | `∀ E, ¬ msg_vote i E` | `msg_vote i e` |
| `entry_fast i p v` | `∀ w, ¬ local_efast i p w ∧ ¬ local_efb i p w` | `local_efast i p v` |
| `entry_fb_root i p v` | same | `local_efb i p v` |
| `entry_fb_bot i p` | same | `local_efb i p bot` |
| `pathvote i f` | `∀ F, ¬ msg_pathvote i F` | `msg_pathvote i f` |
| `speculate i x` | `∀ X, ¬ local_spec i X` | `local_spec i x` |
| `note_fast i p v` | `∀ w, ¬ local_fastq i p w` | `local_fastq i p v` |
| `fast_finalize i x` | `∀ X, ¬ local_finalized i X` | `local_finalized i x` |
| `accept_fast i s p v` | `¬ local_accfast i s p v` | `local_accfast i s p v` |
| `accept_fb i s p v` | `¬ local_accfb i s p v` | `local_accfb i s p v` |
| `fix_clean i p q` | `∀ Q, ¬ local_clean i p Q` | `local_clean i p q` |
| `adopt_fast i p u v` | `∀ w, ¬ local_adopted i p w` | `local_adopted i p v` |
| `adopt_fb_root i p u` | same | `local_adopted i p u` |
| `adopt_fb_bot i p` | same | `local_adopted i p bot` |
| `fb_input i a` | `¬ local_input i` | `local_input i` |
| `fallback_finalize i y x` | `∀ X, ¬ local_finalized i X` | `local_finalized i x` |
| `echo_finalize i x` | `∀ X, ¬ local_finalized i X` | `local_finalized i x` |
| `halt i x` | `¬ local_halted i` | `local_halted i` |

No finding. More holds: the rows are never reset (no crash in Quantum
Chorus), so each rule label fires at most once per run, and with finitely
many validators and proposers only finitely many rule steps can ever
happen (per validator: the per-proposer and per-sender rows, one held path
vote per sender fixing `accept_*`'s value).

Satisfiability, premise by premise (informal):

* **(N-delivery)**: a receive action of a correct sender's sent message for a
  correct recipient that participates and has not halted stays enabled
  until it is held (or, for a chunk, until `D` passes); a scheduler that
  performs the finitely many owed receptions in each window meets it.
* **(L-eager)**: by the table, each rule label fires once; with finitely
  many validators and proposers finitely many rule steps happen at any
  instant, after which the clock may advance. Not satisfiable together with
  (L-finite) for infinitely many proposers once votes are held (infinitely
  many `entry_*` steps owed at one instant); the claims carry finiteness.
* **(L-instant)**: within an instant, do receptions before rules; at `Δ > 0`
  that is all it asks; at `Δ = 0` also do sends of chunks and votes before the
  rules that read them (no cycle: votes depend on chunks and time only).
* **(L-finite)**: holds of every run.
* **(S-clock)**: take `clk = now`; when the clock crosses a deadline, tick to
  it first; a `tick now` stutter is always enabled, so a run never gets
  stuck.
* **(S-config)**: a choice of `t_path`, `t_adopt`; consistent with the
  model's `times_ordered` iff `0 ≤ Δ`.
* **(S-timely)**: let every correct validator participate (proposers
  propose a good root) by `s`; needs F5.
* **`FbAdmissible`**: vacuous without correct inputs; otherwise depends on
  the fallback (Coda: `System.lean`).
* **Together**: GST = 0, Δ = 1, D = 2 (s = 1), four correct validators, one
  proposer, vectors as functions. All participate by 1, the proposer sends;
  at instant 2 every validator receives, votes, receives the votes, forms
  fast entries, path-votes, receives, notes the fast path, finalizes,
  broadcasts `Finalized`, receives, halts (in that order inside the
  instant); then the clock ticks to 3, 4 and on. Every premise holds,
  `FbAdmissible` vacuously (nobody inputs). A witness that exercises the
  fallback needs a `T` and is S10's.

## 4. Claims: premises and proof sketches

**`ProposalInclusionClaim`** — (S-timely), (S-clock), (L-instant).
1. `pnode p` participates by `s`, hence ran `propose p v` (participate
   excludes proposers): `msg_chunk p R v` for all `R` by `s`, `v ≠ ⊥`.
2. For correct `i` participating by `s`: from the later of the two indices,
   (L-instant) gives a delivery step by `s + Δ = D`, where `i` holds the
   chunk (= `v`) or has halted (`now ≤ D` by (S-clock)); every vote `i`
   casts at `D` or later comes after it, and an early vote holds every
   chunk: every correct vote has `v` at `p`.
3. `inclusion_if_recorded` gives the conclusion.
Invariants: `inclusion_if_recorded`, `rcv_chunk_backed`, `chunk_sent`,
`rcv_chunk_unique`; new: a participating correct proposer has sent its
chunks (F6).

**`FinalizeAfterHaltClaim`** — (N-delivery), (L-eager), finite validators.
1. `h` held `Finalized x` from a supermajority; `honest_third_in_supermajority`
   gives `f+1` correct senders, who sent it by `H` (`rcv_finalized_backed`).
2. From the later of `h`'s halt and `i`'s participation, (N-delivery)
   delivers each by `max(S,H,GST)+Δ` or `i` has halted (then finalized);
   assemble at one step (finite).
3. `echo_finalize i x` is enabled there unless `i` finalized; the clock is
   past GST, so (L-eager) holds it until `i` finalizes.
Invariants: `rcv_finalized_backed`, `one_finalized_msg`; new:
`halted ⇒ finalized`.

**`TerminationClaim`** — (N-delivery), (L-eager), (S-clock), `FbAdmissible`,
`FbAcceptsInputs`, `VectorsExist`, `CorrectQuorumExists`, finiteness.
1. If a correct validator halts: Claim 2.
2. Else every correct validator votes, holds `2f+1` votes, forms entries and
   path-votes; correct fast entries agree and are accepted everywhere
   (`f+1` correct corroborating votes), fallback entries on receipt; the
   correct validators' entries are a clean set; adoption and `fb_input` at
   `D+2Δ` or later (enabled by `FbAcceptsInputs`: no input yet, not stopped).
3. All correct input, none stops: `T.termination` on `partRun` gives every
   correct decision; `fallback_finalize` (L-eager).
Invariants: `efast_backed`, `efast_agree`, `accfast_corrob`, `accfb_held`,
`clean_*`, `adopted_*`, `input_adopted`, `fb_reachable`; new:
`fb.stopped ⇒ halted`.

**`EventualHaltingClaim`** — Termination's premises: all finalize; finitely
many validators, so by some `T₀`; then `HaltingByClaim`.

**`HaltingByClaim`** — (N-delivery), (L-eager), `CorrectQuorumExists`,
`FbAcceptsInputs`, finite validators.
1. All correct finalized the same `x` (`agreement`) by `T₀` and sent
   `Finalized x`.
2. (N-delivery) delivers the correct supermajority's messages by
   `max(T₀,GST)+Δ` (or the recipient halted); assemble.
3. `halt i x` is enabled (participating, not stopped, the fallback accepts
   the stop); (L-eager).
Invariants: `agreement`, `rcv_finalized_backed`; new: `finalized ⇒ sent`,
`finalized ⇒ participating`, `fb.stopped ⇒ halted`.

**`HaltingBoundClaim`** — Claim 2's and `HaltingByClaim`'s premises. Claim 2
with `S = T₀` gives all finalized by `T' = max(T₀,H,GST)+Δ`; `HaltingByClaim`
at `T'` gives `max(T',GST)+Δ = max(T₀,H,GST)+2Δ` (`T' ≥ GST` as `0 ≤ Δ`, J1).

**`AccountabilityHalfClaim`** — (S-timely), (S-config), (N-delivery),
(L-eager), (L-instant), (S-clock), `QuorumCounts`, `FewFaults`,
`VectorsExist`, finite proposers.
1. A correct halt by `D+Δ` gives (Claim 2) all finalized by `D+2Δ`; else the
   unfinalized `i` has not halted by `D+2Δ`.
2. Votes by `D`, path votes by `D+Δ`, received by `D+2Δ`; if every proposer
   had all correct entries fast and equal, `i` would finalize fast by
   `D+2Δ`; correct fast entries never disagree; so some correct `w` has a
   fallback entry for some `p`.
3. `w` formed it at `≥ D+Δ`, after every correct vote's delivery
   (L-instant): `n−t ≥ 2f+1+⌈f/2⌉` correct votes, fewer than `2f+1` negative;
   a correct positive vote gives a held chunk; two roots give (1), one root
   gives `≥ ⌈f/2⌉+1` correct negative votes held by `w`, (2).
Invariants: `efast_agree`, `efast_backed`, `snap_held`, `vote_chunks`,
`rcv_vote_backed`, `one_vote`, `rcv_vote_unique`; new: `halted ⇒ finalized`.

**`AccountabilityFClaim`** — (S-timely), (S-config), (N-delivery), (L-eager),
(S-clock), `FbAdmissible`, `FbAcceptsInputs`, `VectorsExist`,
`CorrectQuorumExists`, finiteness; `T.unanimous_fast`.
1. A correct halt by `D+3Δ`: Claim 2. Else none halts by `D+3Δ`.
2. All correct accept all correct entries by `D+2Δ`, adopt and input at
   exactly `D+2Δ` (none earlier: `t_adopt`). Equal inputs:
   `T.unanimous_fast` gives decided or stopped by `D+4Δ`, hence finalized.
3. Else two correct validators adopted differently at some `p`: no correct
   fast entry, or a fallback-only clean set, gives `FallbackPathVotesHeld`;
   else two different fast values in clean sets, one `≠ v`; its `f+1`
   corroborating votes and the `2f+1` behind a correct fast entry for `v`
   share a sender (`supermajority_meets_third`): `VoteEquivocation`.
Invariants: `efast_backed`, `efast_agree`, `accfast_held`, `accfast_corrob`,
`accfb_held`, `clean_super`, `clean_accepted`, `clean_agree`,
`adopted_fast`, `adopted_fb_root`, `adopted_fb_bot`, `adopted_clean`,
`input_adopted`, `fb_reachable`; new: `adopted ⇒ t_adopt ≤ now`,
`fb.stopped ⇒ halted`, `halted ⇒ finalized`.

**`EagerFiresOnceClaim`** — no premise; by cases on the eighteen labels,
the table of §3.

## 5. Build and checks

* `VOLUME=qc-lake-t2 CPUS=4 JOBS=4 scripts/container.sh build
  QuantumCadence.QChorus.Schedule QuantumCadence.QChorus.Claims`:
  `Build completed successfully (1643 jobs).` The only non-progress lines
  are `ℹ … Replayed QuantumCadence.QChorus` and the model's VC-registry
  `info:` line. No warning, no error from either new file.
* Pins in Schedule.lean (`#guard_msgs`): `QChorus.fbComponent` and
  `QChorus.lFinite` depend on `[propext, Classical.choice, Quot.sound]`.
* `scripts/paper-cites.sh QuantumCadence/QChorus/Schedule.lean
  QuantumCadence/QChorus/Claims.lean`: `58 citation(s) checked in 2 file(s),
  0 problem(s)`. On the whole repository: `454 citation(s) checked in 157
  file(s), 0 problem(s)` (before this report; docs/dev is not checked).
* Every relative Markdown link in the two files resolves.
