# Status and plan

Read this first when resuming. The design is [Design.md](Design.md); this
file says where the work stands and what comes next. Update it at the end
of every session.

## Where things stand (2026-12-04)

* **Repository**: local only, branch `master`, no remote yet.
* **Paper target**: commit `4e799f2` of the paper repository (Design §0).
* **Design**: written ([Design.md](Design.md)) and reviewed once against
  the paper, action by action and statement by statement
  ([dev/DesignReview1.md](dev/DesignReview1.md): 3 blockers, 8 majors, 23
  minors). Every finding is resolved in Design.md. Stage S1 is done.
* **Paper label map**: [paper-labels.tsv](paper-labels.tsv), read from the
  submitted PDF because this machine has no TeX; `scripts/paper-cites.sh`
  checks every citation against it and passes.
* **Scaffold**: toolchain `v4.32.0`, dependency pins identical to the
  Cadence project's manifest (Verso entries left out),
  `ProofPrelude`/`Tooling`/`scripts/scratch.sh` carried over,
  `QuantumCadence/Smoke.lean`. Stage S0 is done: the build is green and the
  smoke model's two axiom pins hold.
* **Build**: `scripts/container.sh build` (podman). It runs `lake build`
  inside the Cadence project's published development image, whose built
  dependency tree has exactly this repository's pins; the script's header
  explains the mechanism. A scratch file:
  `scripts/container.sh scratch FILE`. A native build needs Node for Veil's
  widget step, which this machine does not have; nothing else stands in its
  way.

## What is proven

Proven so far, each pinned at `[propext, Classical.choice, Quot.sound]` or
fewer:

* **Coda, safety** ([Coda.lean](../QuantumCadence/Coda.lean) and its
  family): agreement (Lemma 11 (`lem:coda:agreement`)), strong unanimity
  (Lemma 13 (`lem:coda:strong_unanimity`)), obligation (Lemma 14
  (`lem:coda:obligation`)), one `Prepare`, `Vote1` and `Vote2` per view
  (Claim 4 (`clm:coda:unique_votes`)), admissible echoes (Claim 17
  (`clm:coda:obligation_invariant`)), monotone views (Claim 3
  (`clm:coda:monotonic`)). Every cell is solver-found and kernel-checked,
  none is written by hand; the count is the `#veil_status Coda` pin in
  [Coda/Certify.lean](../QuantumCadence/Coda/Certify.lean).
  `Coda.fallbackConsensusSafety`
  ([Coda/Compose.lean](../QuantumCadence/Coda/Compose.lean)): Coda meets
  the safety level of the contract. The mutation test
  [Coda/NoAcceptance.lean](../QuantumCadence/Coda/NoAcceptance.lean) pins a
  run of the model without the acceptance rule of Algorithm 2, line 17
  (`ln:vc:rule_accept_vote2_lock`) that reaches an inadmissible guard.

* [Encoding.lean](../QuantumCadence/Encoding.lean): the decode check is one
  verdict per root.
* [IdealFallback.lean](../QuantumCadence/IdealFallback.lean): the contract
  classes of [Interfaces.lean](../QuantumCadence/Interfaces.lean) have an
  instance (they are not contradictory).

In progress: S6 (the Quantum Chorus model and its safety proofs), from the
invariant plan in [dev/QChorusInvariants.md](dev/QChorusInvariants.md).

Stated, not proven (statements reviewed, proofs in progress or waiting):
the timing model and timed claims of Coda
([Coda/Schedule.lean](../QuantumCadence/Coda/Schedule.lean)) and of Quantum
Chorus (`QChorus/Schedule.lean`, `QChorus/Claims.lean`, not committed until
the model is). Coda's first liveness leg (every rule action disables
itself; the two-delay decision of the leaderless view) is in progress.

Cleanup owed once those legs land: one generic eagerness definition in
`Timed.lean` for both models; one form of "the correct validators form a
supermajority" (`ByzNodeSetHonestQuorum` and `CorrectQuorumExists` are the
same hypothesis); `FbAcceptsInputs` moved into the contract's temporal
level; six small facts the Quantum Chorus proofs need that the model's
invariants do not state ([dev/QChorusScheduleReport.md](dev/QChorusScheduleReport.md), F6).

Open after S5 ([dev/CodaReport.md](dev/CodaReport.md)):

* **Two witnesses are missing.** A decision in a view above view 1, and a
  decision with an `ALLSAFE` entry, are not witnessed by a trace: the runs
  are longer than Veil's trace tactic accepts (its simplifier budget is
  fixed). The traces reach a lock in view 2 and an `ALLSAFE` echo. The
  same limit keeps the mutation test at an inadmissible guard instead of a
  violated `obligation`. To close: the concrete run of the composed witness
  (S10) should decide in view 2, or the Veil fork gets a configurable
  budget.
* **A CI risk.** The slowest cells (`vc_allsafe_echo_blocks`,
  `decide_agreement`) take up to a third of the solver budget on this
  machine under load. On a slow CI runner they may not fit; the first to
  write by hand is `decide_agreement`.

## What will not be formalized (and why)

* "Every `Chunk`, `Vote`, `PathVote` carries exactly one signature" (Lemma 6
  (`lem:qv:complexity`), first sentence): a statement about message
  formats, which the model does not have. The send counts of that lemma are
  proven.
* The word count of Lemma 10 (`lem:coda:memory_complexity`): its formal
  content here is the two-view window and the echo count.
* Section 6 (the Conductor), hiding, quiescence, the retrieval mechanism:
  Design §0.
* Slot safety across slots (Section 4.2: it "holds trivially"): the model
  has one slot, and `agreement` is its content.

## Findings about the paper

From the design review. None has been reported to the authors yet.

* **P1 (affects two lemmas).** Nothing orders a message delivered at an
  instant against a rule that time reaching that instant triggers. The
  proofs of Lemma 3 (`lem:qv:censorship`) and Lemma 7 (`lem:qv:acc-half`)
  need the delivery first (a chunk delivered at exactly `D`; votes
  delivered at exactly `D+Δ`). As written, each lemma has a counter-run in
  the paper's model. The formalization adds the named premise (L-instant)
  (Design §7.1). A fix in the paper: a convention that a validator handles
  the messages delivered at an instant before the rules that time reaching
  that instant triggers.
* **P2.** "The first set `S` obtained" (Algorithm 1, line 21
  (`ln:qv:clean`)) is ambiguous, and the choice is not in the persistent
  memory. No proof depends on which clean set is chosen.
* **P3.** Section 4.1, "On halting", gives the bound `max(T, H, GST)+2Δ`
  and cites Lemma 5 (`lem:qv:eventualhalting`), which states
  `max(T, GST)+Δ`. The prose bound follows from Claim 2 (`clm:qv:halting`)
  with the lemma.
* **P4.** Section 5, "The leaderless view": the two-delay decision needs
  "no correct validator stops before sending its `Vote2`". The proof of
  Lemma 8 (`lem:qv:acc-f`) handles this by its case split; the statement in
  the prose does not.

## Stages

Each stage has an exit criterion. A stage that touches a model file bundles
its model edits into one cold re-solve.

| Stage | Content | Exit criterion |
|---|---|---|
| S0 | (**done**) Scaffold and dependency build | `lake build` green; smoke model's axiom pin holds |
| S1 | Design review against the paper (**done**) | every action, rule and statement of Design §4–§7 checked against the pseudocode and appendices; findings resolved in Design.md |
| S2 | Trust scaffolding. Done: the locality checker (`scripts/locality.py`, tests in `scripts/locality-test.sh`), `CLAUDE.md`, README. Open: the index page (with the first end result), CI (with the upstream repository), the skill | index builds; the locality script runs on every model |
| S3 | (**done**) Spikes, each with negative controls | a decision recorded in Design §9 for each of the five |
| S4 | (**done**) Support files carried over: `QuorumCounting`, `ByzQuorum`, `ViewOrder`, `Run`, `Fairness`, `Timed`; `Encoding.lean`; `Interfaces.lean` | all build; each primitive class has a model instance |
| S5 | (**done**, two witnesses open, see above) `Coda.lean` and its family: agreement, strong unanimity, obligation, the `one_*` invariants | `#veil_status Coda` n/n real at the predicted count; `Coda ⊨ FallbackConsensusSafety`; a `sat trace` or witness that a decision and an `allsafe` decision are reachable; one mutation test |
| S6 | `QChorus.lean` and its family: Design §5.4 | `#veil_status QChorus` n/n real; witness that fast, fallback and gadget finalization are each reachable; one mutation test (acceptance of fast entries without corroboration) |
| S7 | `System.lean`: Quantum Chorus at the Coda instance | every §5.4 property with no contract hypothesis, stated without auxiliary rows; axiom pins |
| S8 | Timed layer, Quantum Chorus claims (Design §5.5) against the contract, each with its witness. First: the enabledness fields of Design §4.2 in `Interfaces.lean`. `PartProjection.lean` (the stutter lift for a part that stops being stepped) is carried over | claims and premises reviewed as statements before proofs; `Premises.md` |
| S9 | Guide; README; label map regenerated from a TeX build (the map and the citation check exist) | citations checked mechanically |
| S10 | Coda liveness: `Coda.unanimous_fast`, then `Coda.termination`; `FallbackConsensusTemporal` instance; composed witness | the temporal instance from named premises; Lemma 8 (`lem:qv:acc-f`) with no contract hypothesis |
| S11 | Counting results (Design §6.5) | pinned |
| S12 | Independent audit of statements, premises and model fidelity | findings resolved or recorded |

S8 and S10 are the bulk of the effort. S5 and S6 can run in parallel once
S4 is done; their re-solves are serialised.

## Open questions for the owner

1. The build runs in the Cadence development image (see above). Say so if
   a native build is wanted instead; it needs Node on the machine.
2. Scope: the Conductor (Section 6) is treated as out of scope because the
   paper specifies no algorithm and states no lemma for it.
3. The premise (L-instant) and finding P1: is the same-instant ordering the
   authors' intent, and should the paper say so?
4. An upstream repository for this one (nothing is pushed).

## Session log

* 2026-12-04 — kickoff. Decision: separate repository. Digests of the
  Cadence project (`docs/dev/`). Scaffold written; a native build is blocked on Node.
  Design written. First green build, in the container. Label map and citation check. Design review 1; Design.md
  revised for every finding (the network model with explicit reception and
  no Byzantine actions survived the review; the timed premises changed
  most: an enumerated eager class, delivery as an existence statement, the
  premise (L-instant), timers of views entered before GST).
* 2026-12-04, later — S5 integrated. The Coda family re-solved cold in the
  main volume (model, 22 proof files, certificate, contract instance,
  mutation test), the model read against Algorithm 2 line by line. Design
  §6 brought to the model as implemented; §8 has two new rows; (T-punctual)
  now names timer expiry before entry. Review of the Quantum Chorus model
  in progress found one gap of the design (`recv_chunk` admitted a chunk
  under `⊥`); fixed in Design §5.3 and passed to S6. Design §4.2: the
  contract's temporal level gets two enabledness fields.
  `PartProjection.lean` carried over.
