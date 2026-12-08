# Status and plan

Read this first when resuming. The design is [Design.md](Design.md); this
file says where the work stands and what comes next. Update it at the end
of every session.

## Where things stand (2026-12-07)

* **Repository**: `github.com/larskuhtz/quantum-cadence`. `master` has the
  paper's protocol, one slot of Quantum Chorus over Coda. The branch
  `fixed-schedule` (a stack of stage branches, `fixed-schedule-f0` …
  `fixed-schedule-x4`) has the protocol on a fixed slot schedule: the gate,
  declining, the glue, range messages, and the composed system with its
  timed claims. Its specification and stage plan is
  [FixedSchedule.md](FixedSchedule.md); every stage of its §9 is done.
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
fewer; the index page [QuantumCadence.lean](../QuantumCadence.lean) lists
each result with its statement.

**On a fixed schedule** ([FixedSchedule.md](FixedSchedule.md); the stage
reports in [dev/](dev/) name the files):

* **The gate** ([Gate.lean](../QuantumCadence/Gate.lean) and its family;
  [dev/GateReport.md](dev/GateReport.md)): the orchestrator's contract
  (`Gate.orchestratorSafety`), boundedness at `B`, and in rely form
  totality, completion by `T_s + Λ` and recovery; its full contract instance
  through the join; a witness run of all its premises at once.
* **Declining in Quantum Chorus**
  ([QChorus.lean](../QuantumCadence/QChorus.lean);
  [dev/DeclineReport.md](dev/DeclineReport.md)): the input `decline`, the
  guards of FixedSchedule.md §2.2, seven new safety properties (quiescence,
  no fallback step without participating, the decline vote is empty, only
  the empty outcome without participating, exclusion, the halted
  validator's quorum), every cell re-solved cold; every theorem of `master`
  keeps its statement except Lemma 3, which takes `0 < Δ` (F-C2-1, below).
  The timed claims with declining: Claim 2 and halting totality with
  "active", empty termination, slot totality, bounded halting
  (`4Δ + ℓ_fb`) and slot halting, the last two over any fallback consensus
  with a latency constant; witnesses with declining validators.
* **Coda's latency constant** ([Coda/Latency.lean](../QuantumCadence/Coda/Latency.lean);
  [dev/CodaLatencyReport.md](dev/CodaLatencyReport.md)):
  `ℓ_fb = (9k + 5)Δ` at the leader-rotation window `k`, under the new
  premise (T-bounded) (finding P6, below); the contract's temporal level has
  the constant as a field, and Coda's instance and the ideal fallback's
  meet it; a witness with a view entered before GST.
* **The glue and system safety** ([Glue.lean](../QuantumCadence/Glue.lean),
  [Composed/System.lean](../QuantumCadence/Composed/System.lean);
  [dev/GlueReport.md](dev/GlueReport.md)): the slot consensus contract and
  Quantum Chorus's instance; logs agree position by position and have no
  gap; a log exists at every reachable state; bounded concurrency at the
  state level; no contract hypothesis.
* **Range messages, blocks, the certificate**
  ([Batching.lean](../QuantumCadence/Batching.lean),
  [Blocks.lean](../QuantumCadence/Blocks.lean),
  [QChorus/Certificate.lean](../QuantumCadence/QChorus/Certificate.lean);
  [dev/BlocksReport.md](dev/BlocksReport.md)): the batching lemma in the
  network shape of (N-delivery); block safety and block numbers, at one
  state and across two times; a collection of `Finalized` messages from
  `f+1` validators determines the slot's outcome.
* **The composed timed claims**
  ([Composed/](../QuantumCadence/Composed/Liveness.lean);
  [dev/ComposedReport.md](dev/ComposedReport.md)): the gate's relies
  discharged at `d_tot = 3Δ` and `Λ = 9Δ + (9k + 5)Δ`; Totality (openings
  of a slot within `3Δ` of one another after GST, no slot skipped); Liveness (every slot
  in every correct log and halted in by `T_s + Λ`), Recovery (every slot
  from `GST + Λ` on is timely, under `Δ + Λ ≤ B·τ`), Censorship resistance
  and its block form, bounded concurrency (at most `B` unhalted instances
  participated in, Coda only in those), the decline window and the
  delivery of decline votes through ranges.
* **The composed witness**
  ([Composed/Witness.lean](../QuantumCadence/Composed/Witness.lean);
  [dev/ComposedWitnessReport.md](dev/ComposedWitnessReport.md)): one
  configuration and one run of the composed system meeting every premise of
  the composed claims at once, with the claims applied to it. It is a
  regular run: GST is 0, every slot is opened at its starting time and ends
  on the fast path, nobody declines, nobody is Byzantine, and Coda never
  receives an input in it. A second witness
  ([Composed/Witness/Fallback.lean](../QuantumCadence/Composed/Witness/Fallback.lean))
  meets the premises of bounded halting on a single slot in which every
  correct validator inputs to Coda, so Coda's bound is used.
* **Witnesses of the fixed schedule's rules at work** (stage reports
  [dev/StallWitnessReport.md](dev/StallWitnessReport.md),
  [dev/MixedWitnessReport.md](dev/MixedWitnessReport.md),
  [dev/TimedDeclineWitnessReport.md](dev/TimedDeclineWitnessReport.md),
  [dev/GateWitnessReport.md](dev/GateWitnessReport.md)), each a run meeting
  every premise of the claims applied to it:
  * a composed run with a stall before GST
    (`Composed.Witness.Stall.premises_satisfiable`, GST 2): the clock
    passes slot 0's start with its opening enabled, every correct validator
    declines slot 0 through `on_deadline` before GST, halts in it while
    only declined, appends the empty meta-block and is then opened by the
    gate; every composed claim is applied to it;
  * the mixed case of FixedSchedule.md §4.3 with Coda running
    (`QChorus.WitnessMixed.premises_satisfiable`): two correct validators
    decline, the third forms a fallback entry, the declined ones
    participate at `D + 2Δ`, everyone inputs to Coda and the slot ends
    through it; bounded and slot halting applied. A variant with GST 4
    (`QChorus.WitnessMixed.BeforeGst.premises_satisfiable`) enters Coda's
    view before GST, with (T-bounded) in use;
  * three runs of one slot over time
    (`QChorus.WitnessTimed.Empty`, `ThirdDelta`, `Behind`): declines before
    GST with every delivery to a live recipient and both bounds of empty
    termination reached; the run that needs the third `Δ` of slot totality,
    with the weaker (N-delivery) in use (`VoteNotOwed`, `PathVoteNotOwed`)
    and a Byzantine validator's messages received; a validator that
    declines at `D` and participates one `Δ` later. The weaker disjunct of
    (N-delivery) cannot be used in any run of empty termination: every
    correct vote there is the decline vote, every correct path vote fast
    for `⊥` (an observation, not a defect;
    [dev/TimedDeclineWitnessReport.md](dev/TimedDeclineWitnessReport.md)
    §4);
  * a gate run that is not eager (`Gate.WitnessStall.premises_satisfiable`,
    GST 12): an opening left enabled across a clock move before GST,
    completions withheld until GST, the gate blocking a slot at width
    `B = 2`, and a validator lagging the others by `d`.
* **More witnesses** (stage reports
  [dev/BacklogWitnessReport.md](dev/BacklogWitnessReport.md),
  [dev/ComposedMixedWitnessReport.md](dev/ComposedMixedWitnessReport.md),
  [dev/ViewChangeWitnessReport.md](dev/ViewChangeWitnessReport.md),
  [dev/ExtraWitnessReport.md](dev/ExtraWitnessReport.md),
  [dev/ByzWitnessReport.md](dev/ByzWitnessReport.md)), each a run meeting
  every premise of the claims applied to it:
  * a composed run with a stall over the gate's full width
    (`Composed.Witness.Backlog.premises_satisfiable`, GST 36): slots 0–32
    finalize on the fast path, but their `Finalized` messages, sent before
    GST, arrive at GST, so at slot 33's start every correct validator has
    `B = 33` unhalted slots, the gate blocks and bounded concurrency is
    reached with equality; slots 33–35 are declined through `on_deadline`
    (two before GST, one at GST), each by every correct validator; at GST
    the 33 stalled slots are halted in and completed and the three
    declined ones opened, participated in and completed, at one clock
    reading; every composed claim is applied to it;
  * a mixed slot inside the composed system
    (`Composed.Witness.Mixed.premises_satisfiable`, GST 4): two correct
    validators participate in slot 0, two decline it through `on_deadline`
    and are opened late by the gate; every validator forms the fallback
    entry `⊥` and inputs to Coda, whose view is entered before GST; Coda
    decides; the later slots' appends wait for slot 0's. The fallback part
    of the slot's premises holds with a correct input, (T-bounded) has an
    instance, and an instance's rule is enabled across a clock move before
    GST (by inspection: no lemma pins it); every composed claim is applied;
  * a composed run with a Byzantine validator that sends
    (`Composed.WitnessByz.premises_satisfiable`, at
    `System.witnessQuorums`): in every slot the correct validators receive
    validator 3's vote, path vote and `Finalized` message through the
    disjunct `is_byz` and count them (`run_byz_sends`, `run_byz_counted`);
    every composed claim is applied;
  * Coda with view changes (`Coda.ViewChangeWitness`): the correct
    validators' inputs differ, view 1 fails, view 2's leader is Byzantine
    and silent, every correct validator decides in view 3 (`V*`) within
    `τ(V*) + 5Δ`; (L-rotation) at `k = 3`; termination and the latency
    constant applied, also with GST 10, so that both failed views are
    entered before GST and (T-bounded) has instances;
  * three runs of one slot (`QChorus.WitnessExtra.NoEarlyStart`,
    `ByzVote`, `LateChunk`): `NoEarlyStart` as a real condition (`D = 2Δ`,
    a clock that starts before the starting time); a Byzantine positive
    vote received by validators that declined, with no fallback step ever
    enabled; a validator that declines, participates, receives the
    proposer's chunk, forms a fast entry and sends a path vote. A chunk
    reaches a validator that declined only at `D` exactly: `recv_chunk`
    needs `now ≤ D` and `decline` needs `now ≥ D`
    (`QChorus.WitnessExtra.LateChunk.run_chunk_closed`; an observation,
    not a defect);
  * a theorem, not a run: in a timely slot no correct validator declines
    (`QChorus.timely_none_declines`, with `0 < Δ`), so (S-timely) and
    (L-instant), which is asked of timely slots, have no witness with
    declining.

**One slot** (the paper's protocol, as on `master`):

* **The composed system, safety**
  ([System.lean](../QuantumCadence/System.lean)): every safety property of
  Design §5.4 for Quantum Chorus running Coda, with a reachable state as
  the only hypothesis and no auxiliary record in any statement; Claim 1
  (`clm:qv:gadget`) also in its run form (`System.gadget_run`). The
  configuration hypotheses are `System.Config.Valid`, and
  `System.witness_reachable` shows a configuration and a reachable state
  exist.
* **The end theorems at the paper's quorum system**
  ([System/PaperSetting.lean](../QuantumCadence/System/PaperSetting.lean)):
  the twenty end theorems of the composed system, safety and timed,
  restated by instantiation for validators `Fin n` with `3f+1 ≤ n`, at most
  `f` of them Byzantine, and views `ℕ`. No quorum class, no honest-quorum
  hypothesis and no hypothesis on the views is left in those statements;
  `supermajority_iff`, `greater_than_third_iff`, `correct_iff` and
  `byz_bound_iff` say what the abstract words mean there. The statements
  take the instance `NeZero n`, which follows from `3f+1 ≤ n` (`neZero`).
* **Quantum Chorus, safety** ([QChorus.lean](../QuantumCadence/QChorus.lean)
  and its family), for any fallback consensus meeting
  `FallbackConsensusSafety`: agreement (Lemma 1 (`lem:qv:agreement`)), at
  most one finalization, the halting gadget's backing (Claim 1
  (`clm:qv:gadget`)), speculative safety (Lemma 2 (`lem:qv:speculation`)),
  the untimed part of proposal inclusion (Lemma 3 (`lem:qv:censorship`)),
  availability of finalized roots, soundness of evidence, and the send
  counts of Lemma 6 (`lem:qv:complexity`). The count of cells is the
  `#veil_status QChorus` pin in
  [QChorus/Certify.lean](../QuantumCadence/QChorus/Certify.lean); the cells
  written by hand are listed in [dev/QChorusReport.md](dev/QChorusReport.md)
  §4. Six traces witness a speculation, a fast, a fallback and an echo
  finalization and a halt. The mutation test
  [QChorus/NoCorroboration.lean](../QuantumCadence/QChorus/NoCorroboration.lean)
  pins a run of the model without the corroboration of Algorithm 1, line 18
  (`ln:qv:accept`) in which a correct validator adopts, for a correct
  proposer, a value other than the root every correct vote names.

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

* **Coda, timed, first leg**
  ([Coda/UnanimousFast.lean](../QuantumCadence/Coda/UnanimousFast.lean),
  [Coda/EagerOnce.lean](../QuantumCadence/Coda/EagerOnce.lean)):
  `Coda.unanimous_fast` (the two-delay decision of the leaderless view),
  `Coda.eager_fires_once` (every rule action disables itself), and the two
  enabledness facts `Coda.input_enabled`, `Coda.stop_enabled'`.

* **Coda, termination**
  ([Coda/Termination.lean](../QuantumCadence/Coda/Termination.lean), over
  `Coda/Liveness/`): `Coda.termination` (Lemma 12
  (`lem:coda:termination`), in the late-start form), `Coda.termination_gst`
  (as the paper states it), `Coda.eventual_termination` (the form the
  contract asks for). Claims 10 to 15 of Appendix B are its lemmas
  ([dev/CodaTerminationReport.md](dev/CodaTerminationReport.md) maps them).
* **Quantum Chorus, timed, first leg**
  ([QChorus/Halting.lean](../QuantumCadence/QChorus/Halting.lean), over
  the run library in `QChorus/Liveness/`): `QChorus.finalize_after_halt`
  (Claim 2 (`clm:qv:halting`)), `QChorus.halting_by` (Lemma 5
  (`lem:qv:eventualhalting`), second part), `QChorus.halting_bound`, and
  `QChorus.eager_fires_once`.
  [dev/QChorusLiveness1Report.md](dev/QChorusLiveness1Report.md) has the
  library by purpose and a proof plan for each remaining lemma.
* **Quantum Chorus, timed, through the contract**
  ([QChorus/Termination.lean](../QuantumCadence/QChorus/Termination.lean),
  [QChorus/AccountabilityF.lean](../QuantumCadence/QChorus/AccountabilityF.lean)):
  `QChorus.termination` (Lemma 4 (`lem:qv:termination`)),
  `QChorus.halting` (Lemma 5 (`lem:qv:eventualhalting`), both parts),
  `QChorus.accountability_f` (Lemma 8 (`lem:qv:acc-f`)), for any fallback
  consensus meeting both levels of the contract.
* **Quantum Chorus, timed, in a timely slot**
  ([QChorus/Inclusion.lean](../QuantumCadence/QChorus/Inclusion.lean),
  [QChorus/AccountabilityHalf.lean](../QuantumCadence/QChorus/AccountabilityHalf.lean)):
  `QChorus.proposal_inclusion` (Lemma 3 (`lem:qv:censorship`)) and
  `QChorus.accountability_half` (Lemma 7 (`lem:qv:acc-half`)), the two
  results that use (L-instant). With them every claim of
  [QChorus/Claims.lean](../QuantumCadence/QChorus/Claims.lean) is proven.
  The claims no longer assume finitely many proposers: no proof used it
  ([dev/QChorusLemma458Report.md](dev/QChorusLemma458Report.md), F1;
  [dev/QChorusLemma37Report.md](dev/QChorusLemma37Report.md)).
* **Coda meets the whole contract**
  ([Coda/Temporal.lean](../QuantumCadence/Coda/Temporal.lean)):
  `Coda.fallbackConsensusTemporal`, from `Coda.eventual_termination_timed`
  and `Coda.unanimous_fast` and their hypotheses only, and the join
  `Coda.fallbackConsensusFull` with its `rfl` lemma.
* [QChorus/ConcreteQuorum.lean](../QuantumCadence/QChorus/ConcreteQuorum.lean):
  the quorum hypotheses of the timed claims hold at the concrete quorum
  system.

* **The timed results at the composed system**
  ([System/Timed.lean](../QuantumCadence/System/Timed.lean)): every claim
  of Quantum Chorus at Coda's instance, written out, with no contract
  hypothesis: `System.proposal_inclusion`, `finalize_after_halt`,
  `termination`, `eventual_halting`, `halting_by`, `halting_bound`,
  `accountability_half`, `accountability_f`. What remains a premise about
  Coda is `System.CodaAdmissible`, the seam.
* **A witness run for Coda's two-delay decision**
  ([Coda/Witness.lean](../QuantumCadence/Coda/Witness.lean)): one
  configuration and one run meeting every premise of `Coda.unanimous_fast`
  at once (`Coda.Witness.unanimous_fast_premises_satisfiable`).
* **A witness run for Quantum Chorus's premises**
  ([QChorus/Witness.lean](../QuantumCadence/QChorus/Witness.lean)): one
  configuration and one run of the composed system meeting every premise on
  runs and every configuration hypothesis at once
  (`QChorus.Witness.premises_satisfiable`). It is a fast-path run at clock
  0 with all four validators correct: after everyone has halted, delivery
  and eagerness ask nothing, and Coda receives no input, so the seam holds
  in it vacuously ([dev/QChorusWitnessReport.md](dev/QChorusWitnessReport.md)).
* **Coda's counting results**
  ([Coda/MessageComplexity.lean](../QuantumCadence/Coda/MessageComplexity.lean),
  [Coda/ViewChangeCounts.lean](../QuantumCadence/Coda/ViewChangeCounts.lean)):
  `Coda.message_complexity` (Lemma 9 (`lem:coda:message_complexity`), its
  first sentence) and `Coda.vc_rule_by_counts` (Appendix B.3
  (`app:coda:count`)), with `Coda.one_accepted_vote2`, proven by induction
  over reachable states in plain Lean because the certificate has no such
  invariant. The model's view-change sets are supermajorities, the paper's
  have exactly `2f+1` messages; that both give the same echoes is argued in
  the file's header, not formalized
  ([dev/CodaCountingReport.md](dev/CodaCountingReport.md)).
* **A witness run for Coda's termination**
  ([Coda/Witness/Termination.lean](../QuantumCadence/Coda/Witness/Termination.lean)):
  one configuration and one infinite run, in which no correct validator
  stops, meeting every premise of the three termination theorems
  (`Coda.TerminationWitness.termination_premises_satisfiable`); the run is
  also admissible for Coda's contract instance. The decision is in view 1,
  at clock 0: the bound of Lemma 12 (`lem:coda:termination`) is met with
  slack, and a decision above view 1 is still not witnessed.
* **A witness run for the composed system with Coda running**
  ([System/Witness.lean](../QuantumCadence/System/Witness.lean)): one
  configuration (4 validators, the Byzantine one is the only proposer) and
  one run of the composed system meeting every premise on runs, the seam
  premise `System.CodaAdmissible` and every configuration hypothesis at
  once, with a correct validator's input to Coda in it
  (`System.FallbackWitness.premises_satisfiable`). The proposer's chunk
  reaches one validator; the correct validators take the fallback path,
  input to Coda at `D + 2Δ`, Coda decides in its first view, and all
  finalize the meta-block without the proposer and halt.
  `System.termination` and `System.eventual_halting` are applied to it.
  Two things the run shows about the premises
  ([dev/QChorusWitnessReport.md](dev/QChorusWitnessReport.md)):
  (T-punctual) asks the timer expiry also of a validator that has stopped
  Coda, so the run carries three steps of Coda after every halt (the
  premise's doc comment says so now); and the projection onto Coda is the
  identity in this run because the Byzantine validator's `crash` is a
  stutter of Coda, which a run with only correct validators would not
  have.
* **One cold solve of the whole repository**, 2026-12-05, at commit
  `39aeab8`, from an empty proof cache and no build outputs of this
  repository: green, no cache hit, no counterexample, crash or timeout; the
  slowest solver cell took 43 s of the 180 s budget on this machine (16
  cores, 6 jobs). CI's slower machines are the open risk, below.

Open on the fixed schedule (the independent reading after C4,
[dev/ReadingAfterC4.md](dev/ReadingAfterC4.md), found no break, and of its
points only two wording points below stay; the final reading,
[dev/ReadingFinal.md](dev/ReadingFinal.md), found no break, and its points
are closed; the stage reports add the rest):

* **What the witnesses do not exercise** (the stage reports' lists; the
  reading's G1 and G6, the stall run of FixedSchedule.md §10, question 6,
  the backlog, the mixed slot, Coda's input and a Byzantine sender in the
  composed system are closed in the shapes above):
  * *Coda under Quantum Chorus*: a view change or leader rotation of Coda
    inside a slot (every run under Quantum Chorus decides in Coda's first
    view), and whether Quantum Chorus can hand correct validators
    different Coda inputs at all, which a view change inside a slot would
    need (identical inputs at one clock decide in two delays,
    `Coda.unanimous_fast`;
    [dev/ViewChangeWitnessReport.md](dev/ViewChangeWitnessReport.md),
    "Secondary");
  * *Coda alone*: locks carried across a view change (both view changes
    go through `vc_guard` with no lock; `vc_lock` fires only in the
    periodic tail, `vc_allsafe`, `amplify` and `catch_up` never); the
    latency constant reached (the run walks two views, not `k`); delivery
    with slack, or a correct validator that crashes;
  * *Byzantine behaviour*: a Byzantine proposer, or Byzantine messages
    that differ from the correct ones (equivocation, a Byzantine chunk, a
    vote that splits the correct validators), in a composed run; a
    Byzantine positive vote that counts toward a participant's fallback
    entry (in the one-slot run it reaches only validators that declined);
    a Byzantine validator in the gate or in Coda in a composed run;
  * *timing in the composed system*: a glue handler left enabled across a
    clock move before GST, so that the "before GST" clause of (G-eager) is
    needed (an instance's rule enabled across such a move occurs in the
    mixed run, by inspection); a Quantum Chorus vote or path vote delivered
    to a live recipient, so that (N-delivery) and (L-instant) are met by a
    receipt (the backlog run's `Finalized` messages are received at GST,
    but the premise is discharged after the last halt); a stall that is not
    the network's, an instance that cannot finalize before GST and needs
    Coda; the gate's width and a mixed slot together;
  * *in one slot*: the term `ℓ_fb` in a bound that is reached; the fallback
    entry at `D + Δ` (the mixed composed run forms it at `D + 2Δ`), a
    fallback entry for a root and adoption of a root, a decliner that
    halts while only declined in a mixed slot; `NoEarlyStart` at `D ≥ 2Δ`
    with an input to Coda; a late participant that receives path votes or
    takes a fallback step;
  * *in the gate*: lag after GST (from slot 3 on the stall run is eager),
    and (R-fin)'s bound `T_s + Λ` reached exactly.
* **Two wording points of the reading** stay as they are: the batching
  lemma stops at arrival, and its link to (N-delivery) is
  `Composed.decline_votes_delivered` (W3); the new `sat trace`s pass a
  threshold with one reception per validator, as the existing ones do (W4).
* **One leader schedule for every slot's Coda.** The fallback consensus is
  one class instance, so Coda's configuration is shared by all slots; a
  rotation that depends on the slot is not expressible
  ([dev/GlueReport.md](dev/GlueReport.md) §3, item 2). No claim depends on
  it.
* **Antecedents stronger than the proofs use.** Empty termination asks
  that no correct validator participates before `max(t, GST) + 2Δ`; the
  proof uses it up to `max(t, GST) + Δ`. The statement keeps
  FixedSchedule.md's form.

Open after the audit of the Coda model
([dev/AuditCoda.md](dev/AuditCoda.md): no place where the model is narrower
than Algorithm 2, no statement weaker than the paper's lemma):

* (**resolved**) (T-punctual), before GST, assumed more than the paper's
  proof needs: `TimerPunctual.beforeGst` bounded the expiry of a timer
  started before GST by `GST + 5Δ`, which follows from "arbitrary drift
  before GST" only if a local clock never runs backwards. The paper's proof
  of Claim 13 (`clm:coda:all_enter`) uses only that the timer eventually
  expires. The premise now asks only that, and every proof goes through
  with it.
* (**resolved**) Imprecise doc comments in the two model files (the Coda
  audit's D4–D6, the Quantum Chorus audit's D6 and D7) are corrected, and
  both families re-checked with them.

Open after the audit of the Quantum Chorus model
([dev/AuditQChorus.md](dev/AuditQChorus.md): no guard that excludes a
behaviour of a correct validator that Algorithm 1 allows, no effect
missing, no safety statement weaker than the paper's lemma beyond the
declared part of Lemma 6):

* **The vote part of (L-instant) orders slightly more than the two lemmas
  need.** Outside timely slots it also orders a delivery against a fallback
  entry triggered by a late vote. Only the two timely-slot lemmas take the
  premise, so nothing follows from the surplus; a premise restricted to
  the two instants `D` and `D + Δ` would be smaller.
* **The generic claims take the whole timed level of the contract.**
  `TerminationClaim` and `EventualHaltingClaim` are stated for a fallback
  that meets `FallbackConsensusTemporal`, which includes the two-delay
  decision. Their proofs use only its termination field, so the generic
  Lemma 4 and Lemma 5 apply to fewer fallbacks than the paper's ("any
  primitive with the four properties"). The composed results are not
  affected. Splitting the timed level in two would remove the surplus.
* **Lemma 6 is covered in part** (declared, Design §8): the model proves
  "at most one message of each kind per validator", not the signature
  count.

Open after Coda's termination:

* **Parts of premises that no proof uses**
  ([dev/QChorusLemma37Report.md](dev/QChorusLemma37Report.md)): the time
  bound in the vote part of (L-instant) (only the order is used); Lemma 7
  uses one of the two equations of (S-config) and no chunk delivery. They
  are left in the premises: each premise is stated once, for all results.
* **The seam, stated on the composed run.** The composed timed results will
  first take "the Coda part of the run is admissible" as their premise on
  Coda (`QChorus.FbAdmissible`). Coda's premises stated directly on the
  composed run, with a proof that they imply it, would be easier to audit.
* **Witness runs.** The antecedents of the two accountability lemmas
  (some correct validator has not finalized by `D + 2Δ`, by `D + 4Δ`) are
  not witnessed: in every run exhibited the correct validators finalize
  earlier. A run for Lemma 8 (`lem:qv:acc-f`) needs a view of Coda that
  times out. The witness of the two-delay decision has `t = GST = 0`, so
  the antecedent "no input before `t`" holds in it for lack of an earlier
  time.
* **(T-punctual) and a stopped validator.** The premise asks the timer
  expiry also of a validator that has stopped Coda. The event has no
  consequence and every execution has it (time passes), so no behaviour is
  lost; a premise that excepts stopped validators would be smaller.

Cleanup owed once those legs land: one generic eagerness definition in
`Timed.lean` for both models; one form of "the correct validators form a
supermajority" (`ByzNodeSetHonestQuorum` and `CorrectQuorumExists` are the
same hypothesis).

Open after S6 ([dev/QChorusReport.md](dev/QChorusReport.md)):

* **The mutation test stops three steps short of the safety violation.**
  The pinned run reaches the adoption that the invariant `incl_adopt`
  excludes; the violation of `inclusion_if_recorded` itself, and of
  `speculation`, is argued in the file's header, not pinned (the same
  fixed simplifier budget of Veil's trace tactic as for Coda, below).
* **The CI risk did not materialize.** Three solver cells
  (`entry_fb_root snap_root`, `fast_finalize speculation`,
  `fix_clean adopted_fb_bot`) take about a third of the solver budget on
  this machine under load; on the CI runner, at two jobs, the slowest cell
  of the repository takes under a quarter of it (each run's build log lists
  the slowest cells).
* **A tool item** (Veil fork): the action-tag class that `sat trace` needs
  is emitted only with the model-checking scaffolding; the model declares
  it by hand (Design §9).

Open after S5 ([dev/CodaReport.md](dev/CodaReport.md)):

* **Two witnesses are missing.** A decision in a view above view 1, and a
  decision with an `ALLSAFE` entry, are not witnessed by a trace: the runs
  are longer than Veil's trace tactic accepts (its simplifier budget is
  fixed). The traces reach a lock in view 2 and an `ALLSAFE` echo. The
  same limit keeps the mutation test at an inadmissible guard instead of a
  violated `obligation`. To close: the concrete run of the composed witness
  (S10) should decide in view 2, or the Veil fork gets a configurable
  budget.
* **The CI risk did not materialize.** The slowest cells
  (`vc_allsafe_echo_blocks`, `decide_agreement`) take up to a third of the
  solver budget on this machine under load, and less on the CI runner at
  two jobs.

## What will not be formalized (and why)

* "Every `Chunk`, `Vote`, `PathVote` carries exactly one signature" (Lemma 6
  (`lem:qv:complexity`), first sentence): a statement about message
  formats, which the model does not have. The send counts of that lemma are
  proven.
* The word count of Lemma 10 (`lem:coda:memory_complexity`): its formal
  content here is the two-view window and the echo count.
* Section 6 (the Conductor) as the paper outlines it (windows, a
  signature-free ACS, `FinalizedUpTo`): on `master` out of scope; on the
  fixed-schedule branch replaced by the gate, which is not the paper's
  outline (Design §0).
* Hiding and the retrieval mechanism: Design §0. What the fixed schedule
  leaves unmodelled (local work of catching up, memory for declined slots,
  retransmission of ranges, when a slot's broadcasts end): FixedSchedule.md
  §8.
* Slot safety (Section 4.2: "a finalized block carries the slot's number",
  which "holds trivially"): on `master` the model has one slot and no slot
  numbers; on the fixed-schedule branch the logs carry slot numbers and
  agree position by position.

## Findings about the paper

From the design review and the two audits. None has been reported to the
authors yet.

* **P1 (affects two lemmas).** Nothing orders a message delivered at an
  instant against a rule that time reaching that instant triggers. The
  proofs of Lemma 3 (`lem:qv:censorship`) and Lemma 7 (`lem:qv:acc-half`)
  need the delivery first (a chunk delivered at exactly `D`; votes
  delivered at exactly `D+Δ`). As written, by our reading, each lemma has
  a counter-run in the paper's model; the counter-runs are described in
  prose ([dev/DesignReview1.md](dev/DesignReview1.md)) and are not
  formalized. The formalization adds the named premise (L-instant)
  (Design §7.1). A fix in the paper: a convention that a validator handles
  the messages delivered at an instant before the rules that time reaching
  that instant triggers. The audit of the Quantum Chorus model
  ([dev/AuditQChorus.md](dev/AuditQChorus.md), B1) reconstructed the
  counter-run of Lemma 3 independently and found the premise necessary,
  and minimal in the two timely-slot lemmas that take it.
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
* **P5.** Section 3 (`sec:model`) says the validators have synchronized
  clocks; Section 5.1 (`sec:coda:description`) says Coda's proofs allow arbitrary
  drift of the local clocks before GST. The Quantum Chorus model follows
  Section 3 (one clock, also before GST), Coda's timing premises follow
  Section 5.1 (a timer is constrained only from GST on). The two readings
  differ only before GST, where a drifting validator could vote early; no
  timely-slot result is affected.
* **P6 (Coda has no latency constant under the paper's premises).** The
  paper expects a constant grace period after GST (Section 3
  (`sec:model`), Section 6 (`sec:conductor`)), and every bound with a
  constant on the fixed schedule contains one for Coda. Under the paper's
  timer premise, as Design §7.1 states it ((T-punctual): a timer started
  before GST expires at some time), there is none: in a run in which every
  correct validator has entered a view with a Byzantine leader before GST
  and the leader proposes nothing, nothing happens until those timers
  expire, which may be arbitrarily late after GST; the decision comes, as
  Lemma 12 (`lem:coda:termination`) says, arbitrarily late. **Led to the
  premise (T-bounded)** (`Coda.TimerBounded`): a view timer of a correct
  validator that entered its view before GST has expired by `GST + 5Δ`. It
  follows from "drift-free clocks after GST" (Section 5.1
  (`sec:coda:description`)) if a timer running at GST shows a non-negative
  elapsed time then, which the paper does not say. Under it Coda decides
  within `(9k + 5)Δ` of the last input after GST (`Coda.bounded_decision`).
  Only the claims with a constant take it (`Composed.CodaBounded`); the
  eventual forms do not ([FixedSchedule.md](FixedSchedule.md) §6).

Findings of the fixed-schedule stages, about the rules or the statements
of [FixedSchedule.md](FixedSchedule.md) (each changed there first):

* **F-C2-1 (Lemma 3 takes `0 < Δ`).** With `decline`, a correct validator
  of a timely slot at `Δ = 0` can decline at `D` and participate at `D`,
  and its `⊥` vote can keep a correct proposer's root out of the finalized
  meta-block (argued, not checked by a trace). **Led to** the hypothesis
  `0 < Δ` in `QChorus.ProposalInclusionClaim`, `System.proposal_inclusion`
  and `System.PaperSetting.proposal_inclusion`, as every sibling claim has
  it ([dev/DeclineReport.md](dev/DeclineReport.md), C2 §3). With
  `0 < Δ` nobody declines in a timely slot at all
  (`QChorus.timely_none_declines`).
* **F-C3-1 (slot totality takes (S-clock)).** "A decline happens at `D` or
  later" is the guard of `decline` read on the run's clock, so the clock
  must be the model's `now`. **Led to** `SClock` among the premises of
  `QChorus.SlotTotalityClaim`; it is a premise of the per-slot
  admissibility already, so the composed claims gain nothing (C3 §4).
* **F-C4-1 (sign conditions).** The bounded claims are generic in a time
  domain that may have negative elements, and are false at a negative
  latency or tolerance. **Led to** `0 ≤ ℓ` in `QChorus.BoundedHaltingClaim`
  and `QChorus.SlotHaltingClaim`, and `0 ≤ d` in the latter: conditions on
  the constants, like `0 < Δ`, which hold where the claims are used (C4
  §4).
* **F-X2-1 (a root passes the check).** A correct proposer participates
  only through `propose`, which needs a root that passes the decode check;
  without one, a proposer that opens a slot before its deadline is never
  active, and Liveness fails. **Led to** the configuration condition
  `Composed.RootAvailable` in `Composed.Configured`; "proposing at the
  opening" is then a theorem, not a premise
  ([dev/ComposedReport.md](dev/ComposedReport.md) §4).
* **The gate's punctual opening is derived** (stage O2). The Cadence
  formalization assumed it ((P-open)); here the gate has this project's
  timing model, (O-eager) (the gate's (L-eager)) and the gate's (S-clock),
  and punctual opening is `Gate.open_punctual`, weaker before GST, as for
  the consensus models. **Led to** three sign conditions on the gate's
  timed claims: a time without a last instant (`NoMaxOrder`; without a
  later time (O-eager) forces nothing), and `0 ≤ Λ` (with `0 ≤ Δ` for
  Completion) in place of the Cadence formalization's `0 ≤ Δ + Λ`
  ([dev/GateReport.md](dev/GateReport.md) §2).

## Stages

Each stage has an exit criterion. A stage that touches a model file bundles
its model edits into one cold re-solve.

| Stage | Content | Exit criterion |
|---|---|---|
| S0 | (**done**) Scaffold and dependency build | `lake build` green; smoke model's axiom pin holds |
| S1 | Design review against the paper (**done**) | every action, rule and statement of Design §4–§7 checked against the pseudocode and appendices; findings resolved in Design.md |
| S2 | Trust scaffolding. Done: the locality checker (`scripts/locality.py`, tests in `scripts/locality-test.sh`), `CLAUDE.md`, README. The index page ([QuantumCadence.lean](../QuantumCadence.lean)). CI ([verify.yml](../.github/workflows/verify.yml)): a cold build of everything per commit. Open: the skill | index builds; the locality script runs on every model |
| S3 | (**done**) Spikes, each with negative controls | a decision recorded in Design §9 for each of the five |
| S4 | (**done**) Support files carried over: `QuorumCounting`, `ByzQuorum`, `ViewOrder`, `Run`, `Fairness`, `Timed`; `Encoding.lean`; `Interfaces.lean` | all build; each primitive class has a model instance |
| S5 | (**done**, two witnesses open, see above) `Coda.lean` and its family: agreement, strong unanimity, obligation, the `one_*` invariants | `#veil_status Coda` n/n real at the predicted count; `Coda ⊨ FallbackConsensusSafety`; a `sat trace` or witness that a decision and an `allsafe` decision are reachable; one mutation test |
| S6 | (**done**; the mutant's violation is of an invariant, see above) `QChorus.lean` and its family: Design §5.4 | `#veil_status QChorus` n/n real; witness that fast, fallback and gadget finalization are each reachable; one mutation test (acceptance of fast entries without corroboration) |
| S7 | (**done**; the enabledness results and the composed timed claims are S8's) `System.lean`: Quantum Chorus at the Coda instance | every §5.4 property with no contract hypothesis, stated without auxiliary rows; axiom pins |
| S8 | (**done**) Timed layer, Quantum Chorus claims (Design §5.5) against the contract, each with its witness. The fallback's enabledness is the named hypothesis `QChorus.FbAcceptsInputs` (Design §4.2), not a class field. `PartProjection.lean` (the stutter lift for a part that stops being stepped) is carried over | claims and premises reviewed as statements before proofs; `Premises.md` |
| S9 | (**done**, but for the label map) The guide ([docs/guide/](guide/QuantumCadenceGuide.lean)): a Verso document of seven chapters whose statements are quoted from the sources and whose axiom lines are computed at build time; built by CI and published from `master` once GitHub Pages is enabled for the repository. README. Open: the label map regenerated from a TeX build (the map and the citation check exist) | citations checked mechanically; the guide builds |
| S10 | (**done**) Coda liveness: `Coda.unanimous_fast`, then `Coda.termination`; `FallbackConsensusTemporal` instance; composed witness | the temporal instance from named premises; Lemma 8 (`lem:qv:acc-f`) with no contract hypothesis |
| S11 | (**done**) Counting results (Design §6.5) | pinned |
| S12 | (**done**) Independent audit of statements, premises and model fidelity | findings resolved or recorded |

S8 and S10 are the bulk of the effort. S5 and S6 can run in parallel once
S4 is done; their re-solves are serialised.

The stages of the fixed-schedule branch (F0, O1, O2, C2, C3, C4, K, X1, X2,
X3, X5, X4), with their content and exit criteria, are
[FixedSchedule.md](FixedSchedule.md) §9.

## Open questions for the owner

1. Scope: on `master` the Conductor (Section 6) is out of scope because the
   paper specifies no algorithm and states no lemma for it; the
   fixed-schedule branch replaces it by the gate (Design §0).
2. The premise (L-instant) and finding P1: is the same-instant ordering the
   authors' intent, and should the paper say so?

3. GitHub Pages: the workflow publishes the guide of `master` only once
   Pages is enabled (Settings → Pages → Source: GitHub Actions). Until then
   the rendered guide is an artifact of each run.
4. The fixed-schedule branch: the questions of
   [FixedSchedule.md](FixedSchedule.md) §10. The one with the widest
   consequence is (T-bounded) (P6 above): every constant of the composed
   claims rests on it.

Answered (2026-12-05): the containerized build stays; the upstream
repository exists.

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
* 2026-12-04, third — S6 integrated: the Quantum Chorus family re-checked
  in the main volume (the solver-found cells replayed from the proof cache,
  each kernel-checked; the cold solve was the stage's own, in its volume —
  one cold solve of the whole repository from an empty cache is owed before
  the audit stage), the model's actions and safety statements read against
  Algorithm 1 and Design §5. Coda's timing model and timed claims
  stated and reviewed (Design §7.1 as reviewed); its first liveness leg
  proven. Quantum Chorus's timing model and claims stated and reviewed.
  The index page written. Design §5.2 lists the auxiliary records as
  implemented.
* 2026-12-04, fourth — Quantum Chorus's first liveness leg integrated. A
  gap in the claims as first stated: they lacked `0 < Δ`, and without a
  time that has no last instant (L-eager) forces nothing (a run can rest at
  the last instant with a rule enabled). `0 < Δ` now heads the seven
  liveness claims; Design §7.1 had it as a configuration hypothesis
  already. The quorum hypotheses proven at the concrete family.
  `docs/Premises.md` written.
* 2026-12-04, fifth — S7 integrated (`System.lean`; the two enabledness
  results added in `System/Inputs.lean`). Coda's termination integrated. A
  gap in the configuration hypotheses found by it: the view order may be
  finite, and then termination fails; `Coda.ViewsHaveSuccessors` is now a
  hypothesis of the termination theorems (Design §6.1 had claimed the
  model's order has successors; it does not require them). Lemma 3 and 7,
  Lemma 4, 5 and 8, and two witness runs are in progress.
* 2026-12-05, sixth — Lemma 4, 5, 8, then Lemma 3 and 7 integrated: every
  stated claim of Quantum Chorus is proven against the contract. Coda's
  temporal instance and the join integrated. `Finite proposer` removed
  from the four claims that listed it (no proof used it). The composed
  system's timed results, the counting results of Coda and four witness
  runs integrated (the last one a composed run in which Coda runs); one definition of the quorum counts for both models.
  One cold solve of the whole repository. Two independent audits of the
  models against the paper ([dev/AuditCoda.md](dev/AuditCoda.md),
  [dev/AuditQChorus.md](dev/AuditQChorus.md)); their findings are applied
  as documentation or listed above as open.
* 2026-12-05, seventh — CI: the `verify` workflow (a cold build in the
  pinned image, the three checks, the marker assertions). Its first run
  took 26 minutes on a 4-core runner; the slowest solver cell took 40 s of
  the 180 s budget, so the CI risks noted above for S5 and S6 did not
  materialize. Merged with the owner's approval. The end theorems at the
  paper's quorum system. The guide: infrastructure carried over from the
  Cadence project without its literate rendering of the sources (code
  links go to GitHub at the built revision; definitions of Veil that the
  statements use are quoted from the pinned checkout), seven chapters, the
  build in CI with a deploy job for GitHub Pages.
* 2026-12-06, eighth — the model explorer, a prototype: pages generated
  from the two model files by [scripts/explorer.py](../scripts/explorer.py)
  when the guide is built (properties with their vocabulary, rows with
  their writers and readers, actions with linked code, maps, cited
  pseudocode lines, the runs of the trace queries step by step). It is
  static HTML, fails closed and reuses the locality check's parser. Not yet
  looked at in a browser by the session that built it: the maps were
  checked as rendered pictures, the pages as text.
* 2026-12-07 — the fixed schedule, on the branch `fixed-schedule`. The
  specification [FixedSchedule.md](FixedSchedule.md) written (F0) from the
  proposal for Cadence and an adversarial reading of its rules; then the
  stages, each on its own stacked branch and volume: the gate ported from
  the Cadence formalization with this project's timing model (O1, O2);
  declining in Quantum Chorus, re-solved cold (C2); the weaker (N-delivery),
  Claim 2 and halting with "active", empty termination and slot totality
  (C3); bounded halting and slot halting over a fallback latency (C4);
  Coda's latency constant under (T-bounded), and the contract field (K);
  the slot consensus contract, the glue and system safety (X1); batching,
  blocks and the certificate (X5); the composed timed claims (X2); the
  documents and the guide (X4). Findings: P6 and (T-bounded) (K); F-C2-1,
  F-C3-1, F-C4-1, F-X2-1; the gate's punctual opening derived (O2). An
  independent reading after C4 found no break; X2 closed four of its gaps
  ([dev/ReadingAfterC4.md](dev/ReadingAfterC4.md)).
* 2026-12-07, later — the composed witness (X3) merged into X4 and folded
  into the index page, Status, Premises, Design and the guide: the
  composed premises are jointly satisfiable in a regular run; the run with
  a stall stays open.
* 2026-12-07, review — the final independent reading
  ([dev/ReadingFinal.md](dev/ReadingFinal.md)) found no break. Closed: the
  scheduling condition inside per-slot admissibility (every started
  instance stepped infinitely often) is named, `Composed.SlotScheduled`,
  and listed with the premises; the composed Totality is a theorem,
  `Composed.totality`, applied to the witness; (G-decline) is described as
  assumed; `τ = 0`, where no run meets the premises, is documented;
  `chunk_participating` moved to the Quantum Chorus family; the fallback
  witness guards its quorum system.
* 2026-12-07, witnesses — four runs of the fixed schedule's rules at work
  (stages W1–W4), imported by the index page and folded into Premises,
  Design §7.3, FixedSchedule.md and the guide: a composed run with a stall
  before GST in which every correct validator declines a slot; the mixed
  case with Coda running, also with Coda's view entered before GST; three
  runs of one slot over time (empty termination with its bounds reached,
  the third `Δ` of slot totality, a validator behind); a gate run with a
  blocking width and a laggard. Closed: the reading's G1 and G6, the
  stall run of the composed witness's §5 (b) in its smallest shape. No
  premise or statement changed.
* 2026-12-07, witnesses round two — five more stages (R1–R5), imported by
  the index page and folded into Premises, Design §7.3, FixedSchedule.md
  and the guide: a composed run with a stall over the gate's full width,
  three declined slots and the backlog opened at GST; a mixed slot inside
  the composed system with Coda receiving inputs and deciding; a composed
  run with a Byzantine validator whose messages are received and counted;
  Coda alone with view changes and a Byzantine-led view; `NoEarlyStart`
  as a real condition, a Byzantine positive vote in a declined slot, a
  late participant that receives a chunk. New theorem:
  `QChorus.timely_none_declines`, which turns the open item "(S-timely)
  and (L-instant) on a run with declining" into an impossibility. Still
  open: Coda's view change under Quantum Chorus, a Byzantine proposer or
  Byzantine messages that differ, locks across a view change, a pending
  glue handler across a clock move before GST, a vote delivered to a live
  recipient in a composed run, `ℓ_fb` reached. No premise or statement
  changed.
