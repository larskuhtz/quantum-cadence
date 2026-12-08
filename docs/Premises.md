# The premises

*Every assumption of every timed result, each listed once. The index page
[QuantumCadence.lean](../QuantumCadence.lean) says which results are
proven; this page says from what.*

The safety results (agreement, speculation, inclusion once recorded, the
send counts, Coda's agreement, strong unanimity and obligation; on the
fixed schedule, the safety of logs and blocks and bounded concurrency) hold in
every reachable state and assume nothing on this page: no timing, no
delivery, no fairness. Their only assumptions are the quorum system (at
most `f` of `n ≥ 3f+1` validators are Byzantine, as intersection and
counting facts on quorums) and the configuration assumptions each model
declares with the keyword `assumption`.

The timed results (termination, the halting bounds, proposal inclusion,
accountability, Coda's termination, its two-delay decision and its latency
constant; on the fixed schedule, empty termination, bounded and slot
halting, the gate's claims, and liveness, recovery and censorship
resistance of the composed system) are
conditional: each holds in every run that meets its premises. The premises
are therefore what an auditor has to believe about the network and the
validators' clocks. Each is one named definition whose docstring quotes the
paper's sentence it formalizes.

**What the machine checks about the premises, and what it does not.**

* *The results follow from the premises listed and nothing else*: each
  proof is kernel-checked and its axioms are pinned.
* *The premises of a result can hold together*: a witness run meeting all
  of them at once. On the one-slot protocol: for Coda's two-delay decision
  (`Coda.Witness.unanimous_fast_premises_satisfiable`); for Coda's
  termination (`Coda.TerminationWitness.termination_premises_satisfiable`,
  a run in which no correct validator ever stops); for every premise on
  Quantum Chorus's runs with every hypothesis on the configuration
  (`QChorus.Witness.premises_satisfiable`, a run of the composed system on
  the fast path, in which Coda receives no input and the seam of §3 holds
  for that reason); and for the same premises with the seam while Coda
  runs (`System.FallbackWitness.premises_satisfiable`, a run of the
  composed system on the fallback path, with a Byzantine proposer, in
  which the correct validators input to Coda and Coda decides). On the
  fixed schedule, for one slot: a slot every correct validator declines
  and that ends empty (`QChorus.WitnessDecline.Empty.premises_satisfiable`,
  at one instant, and `QChorus.WitnessTimed.Empty.premises_satisfiable`,
  with the declines before GST, every delivery to a recipient that has
  declined and not halted, and both bounds of empty termination reached);
  a validator that halts while it has only declined
  (`QChorus.WitnessDecline.DeclinedHalt.premises_satisfiable`); the run
  that needs the third `Δ` of slot totality, in which a Byzantine
  validator's messages are received and the weaker (N-delivery) is met
  through `VoteNotOwed` and `PathVoteNotOwed`
  (`QChorus.WitnessTimed.ThirdDelta.premises_satisfiable`); a validator
  that declines at `D` and participates one `Δ` later
  (`QChorus.WitnessTimed.Behind.premises_satisfiable`); the premises of
  bounded and slot halting with a validator that declines and then
  participates
  (`QChorus.WitnessBounded.DeclineParticipate.premises_satisfiable`), and
  in the mixed case of FixedSchedule.md §4.3, where Coda runs with a
  correct input and its part is admissible for the bound
  (`QChorus.WitnessMixed.premises_satisfiable`), also with Coda's view
  entered before GST and (T-bounded) in use
  (`QChorus.WitnessMixed.BeforeGst.premises_satisfiable`); slot totality
  with its caller condition `NoEarlyStart` as a real condition (`D = 2Δ`,
  a clock that starts before the starting time,
  `QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable`); empty
  termination with a Byzantine positive vote received by the validators
  that declined (`QChorus.WitnessExtra.ByzVote.premises_satisfiable`);
  halting and slot totality with a validator that declines, participates,
  receives the proposer's chunk, forms a fast entry and sends a path vote
  (`QChorus.WitnessExtra.LateChunk.premises_satisfiable`); Coda's latency
  constant with a view entered before GST
  (`Coda.LatencyWitness.bounded_decision_premises_satisfiable`), and
  Coda's termination and latency constant in a run with view changes, a
  Byzantine-led view, and views entered before GST
  (`Coda.ViewChangeWitness.run_boundedAdmissible`,
  `runG_boundedAdmissible`). For the
  gate: the eager run (`Gate.Witness.premises_satisfiable`) and a run with
  an opening left enabled across a clock move before GST, a blocking
  width and a laggard (`Gate.WitnessStall.premises_satisfiable`). For the
  composed claims: a regular run (`Composed.Witness.premises_satisfiable`:
  GST 0, every slot opened at its start and ended on the fast path, nobody
  declines, nobody Byzantine, no input to Coda), a run with a stall before
  GST in which every correct validator declines slot 0 through
  `on_deadline` and is opened by the gate afterwards
  (`Composed.Witness.Stall.premises_satisfiable`), a run with a stall over
  the gate's full width before GST, in which the gate blocks a slot, three
  slots are declined and the backlog is opened at GST
  (`Composed.Witness.Backlog.premises_satisfiable`), a run with a mixed
  slot in which correct validators decline and participate, every correct
  validator inputs to Coda and Coda decides
  (`Composed.Witness.Mixed.premises_satisfiable`), a run with a Byzantine
  validator whose votes, path votes and `Finalized` messages the correct
  validators receive and count (`Composed.WitnessByz.premises_satisfiable`),
  and bounded halting with Coda's bound in use
  (`Composed.Witness.Fallback.premises_satisfiable`, one slot in which every
  correct validator inputs to Coda). **Not witnessed**: the antecedents of the two accountability lemmas, "some
  correct validator has not finalized by `D + 2Δ`" (Lemma 7
  (`lem:qv:acc-half`)) and "… by `D + 4Δ`" (Lemma 8 (`lem:qv:acc-f`)).
  Every premise of both lemmas is met in a witness; no run exhibited makes
  a correct validator finalize that late. No run exhibits the term `ℓ_fb`
  in a bound that is reached, nor a view change of Coda under Quantum
  Chorus (Coda's view changes are witnessed in Coda alone). In the composed
  runs the one Byzantine validator sends what a correct one would and the
  proposer is correct; no glue handler is left enabled across a clock move
  before GST, so the "before GST" clause of (G-eager) is never needed; and
  every vote and path vote of Quantum Chorus is delivered to a recipient
  that has halted, so (N-delivery) and (L-instant) are met there without a
  receipt. (S-timely) and (L-instant) have no witness with declining, and
  cannot have one: in a timely slot nobody declines
  (`QChorus.timely_none_declines`). The weaker disjunct of
  (N-delivery) cannot be used in a run of empty termination: every
  correct vote there is a decline vote
  ([dev/TimedDeclineWitnessReport.md](dev/TimedDeclineWitnessReport.md)
  §4). [Status.md](Status.md) has the full list of what the runs do not
  exercise.
* *That a premise describes real networks and real validators* is the
  auditor's judgement. The column "Paper" says which sentence of the
  paper's model it formalizes; one premise, (L-instant), formalizes no
  sentence and is a finding about the paper.

Conventions. A run is a sequence of states with a clock reading each; state
`n` is at time `clk n`, and the step from state `n` to state `n+1` happens
at time `clk (n+1)`. `GST` is the run's global stabilization time. "Holds a
message" is a receipt row of the model. Every premise binds correct
validators only; nothing is assumed about a Byzantine validator.

## 1. Premises on runs

Definitions:
[Coda/Schedule.lean](../QuantumCadence/Coda/Schedule.lean) (namespace
`Coda`) and
[QChorus/Schedule.lean](../QuantumCadence/QChorus/Schedule.lean) (namespace
`QChorus`).

| Tag | Lean name | What it says | Paper |
|---|---|---|---|
| (N-delivery) | `Coda.Delivery`, `QChorus.NDelivery` | For every time `τ` of the run: a message that a correct validator has sent and that stays alive throughout `[τ, max(τ,GST)+Δ]` reaches every correct recipient at some time in `[max(τ,GST), max(τ,GST)+Δ]`. "Reaches" is: at some state in that interval the recipient holds the message, or its receive action for it is disabled (it does not keep such messages at that time: not active (participating or declined), halted, not started, the view more than one above the message's, for a chunk not participating or the deadline passed; in Quantum Chorus also when it already holds one from that sender), or, in Quantum Chorus, the recipient does not participate and the message is a `Vote` with a positive entry or a `PathVote` with an entry that is not fast for `⊥` (`VoteNotOwed`, `PathVoteNotOwed`): a validator that has only declined is owed the messages of the empty outcome and `Finalized` messages only. | Section 3 (`sec:model`), "After GST, message delays are bounded by the known `Δ` …" |
| (L-eager) | `Coda.Eager`, `QChorus.LEager` | While a rule action of a correct validator is enabled, time does not pass beyond `max(now, GST)`: from GST on the clock stands still until no rule is enabled. The rule actions are an enumerated list (`Coda.Label.IsRule`, `QChorus.IsRule`). | Section 4.1 (`sec:qv:description`), "Every rule fires as soon as its condition holds"; Section 3 (`sec:model`), "Local computation is instantaneous" |
| (C-none) | `Coda.NoCrashAfterGst` | No correct validator crashes at or after GST. (The Quantum Chorus model has no crash action: nothing of Algorithm 1 is volatile.) | Section 3 (`sec:model`), "The adversary crashes correct validators only before GST …" |
| (T-punctual) | `Coda.TimerPunctual` | A correct validator's view timer expires, for a view entered at `e ≥ GST`, exactly at `e+5Δ`; for a view entered before GST, at some time, with no bound. | Section 5.1 (`sec:coda:description`), "arbitrary drift of the local clocks before GST and … drift-free clocks after GST"; Algorithm 2, line 43 (`ln:core:on_timer_header`) |
| (L-rotation) | `Coda.LeaderRotation` | For some `k`, every `k` consecutive views contain a view with a correct leader. Weaker than round-robin, which gives `k = n`. | Section 5.1 (`sec:coda:description`), "rotates round-robin among the validators" |
| (S-clock) | `QChorus.SClock` | The run's clock is the model's global time, and no step jumps over one of the three deadlines `D`, `D+Δ`, `D+2Δ`. | Section 3 (`sec:model`), "validators have synchronized clocks"; Algorithm 1, line 46 (`ln:qv:vote`), "upon time reaches `D`" |
| (S-timely) | `QChorus.STimely` | The slot is timely: its starting time `D−Δ` is at least GST and every correct validator participates by then. | Section 3 (`sec:model`), "We call a slot timely if …" |
| (T-bounded) | `Coda.TimerBounded` | If a correct validator enters a view at a time before GST, the timer of that view has expired by `GST + 5Δ`. Taken only by Coda's latency constant (`Coda.BoundedAdmissible`) and the results built on it. | **A finding.** It follows from "drift-free clocks after GST" (Section 5.1 (`sec:coda:description`)) if a timer running at GST shows a non-negative elapsed time then, which the paper does not say. It is the one premise that a proof was found to need: under (T-punctual) alone Coda decides with no constant after GST ([FixedSchedule.md](FixedSchedule.md) §6; [Status.md](Status.md)) |
| (L-instant) | `QChorus.LInstant` | A chunk delivered by `max(τ,GST)+Δ` is handled before its recipient casts a vote at that time or later; a vote delivered by then is handled before its recipient computes a fallback entry at that time or later. | **None.** The paper orders nothing at one instant; the proofs of Lemma 3 (`lem:qv:censorship`) and Lemma 7 (`lem:qv:acc-half`) need this order. Finding P1 in [Status.md](Status.md) |

`Coda.Admissible` is the conjunction of Coda's five; it is what Coda's
contract instance promises its timed properties under.
`Coda.BoundedAdmissible Δ k` adds (L-rotation) at the named window `k` and
(T-bounded); it is what the latency constant is promised under
(`Coda.TimedBoundedAdmissible` on the contract's runs).

### 1.1 Premises of the gate and of the composed system

Definitions: [Gate/Schedule.lean](../QuantumCadence/Gate/Schedule.lean)
(namespace `Gate`) and
[Composed/Schedule.lean](../QuantumCadence/Composed/Schedule.lean)
(namespace `Composed`), for the protocol of
[FixedSchedule.md](FixedSchedule.md).

| Tag | Lean name | What it says | Paper |
|---|---|---|---|
| (O-eager) | `Gate.LEager` | While the opening of a slot by a correct validator is enabled, time does not pass beyond `max(now, GST)`. | the gate's rule, "at the first time at which all three hold" ([FixedSchedule.md](FixedSchedule.md) §2.1; not the paper's); Section 3 (`sec:model`), "Local computation is instantaneous" |
| (S-clock), the gate's | `Gate.SClock` | The run's clock is the gate's `now`, and no step jumps over a slot's starting time. | Section 3 (`sec:model`), "validators have synchronized clocks" |
| (G-eager) | `Composed.GEager` | While a handler of the glue (`on_open`, `on_propose`, `on_deadline`, `on_halt`, `append`; `Glue.IsHandler`) of a correct validator is enabled, time does not pass beyond `max(now, GST)`. | as (L-eager), over the glue's rules (FixedSchedule.md §2.3) |
| (G-decline) | `Composed.GDecline` | By `max(GST, D_s)` every correct validator has opened slot `s` or declined it. | the glue's rule "when `D_s` passes and `s` is not opened, decline", on synchronized clocks |
| the gate's part | `Composed.OrchAdmissible` | The gate's part of the run meets (O-eager) and the gate's (S-clock) (`Gate.Admissible`). | as above |
| per-slot admissibility | `Composed.SlotAdmissible`, `Composed.SlotScheduled`, `Composed.CodaBounded` | Once a correct validator is active in slot `s`, `s`'s instance is stepped infinitely often (`Composed.SlotScheduled`), the run of the instance meets (N-delivery), (L-eager) and (S-clock) of Quantum Chorus (`QChorus.SlotAdmissible`), and its Coda part meets `Coda.Admissible` and (T-bounded). | §1, for every slot's instance. The scheduling condition has no counterpart in the paper: an instance's part is read at its own steps, and a run of it is infinite. It is a condition on the scheduler, not on the protocol: a `tick` of the instance to the run's clock is always enabled and changes nothing but the instance's clock, so idle ticks interleaved for every started instance meet it, and every conclusion is read at indices of the composed run. The witness meets it by a dovetail ([Composed/Witness/Run.lean](../QuantumCadence/Composed/Witness/Run.lean)) |
| (L-instant) on timely slots | `Composed.LInstantTimely` | The instance of a slot that is timely (starts at or after GST, every correct validator participates by its start) meets (L-instant). | as (L-instant): **none** |

`Composed.Premises` is the conjunction of (G-eager), (G-decline), the
gate's part (which carries the gate's two premises) and per-slot
admissibility. Censorship resistance takes
`LInstantTimely` besides. The composed system has one clock, the run's;
each part's (S-clock) ties its own `now` to it
([Composed/Schedule.lean](../QuantumCadence/Composed/Schedule.lean), "One
clock").

## 2. Hypotheses on the configuration

These are not about runs. Each is an explicit argument of the theorems that
need it, so it shows in the statement.

| Hypothesis | Lean | Why it is needed | Why it is true of the protocol |
|---|---|---|---|
| finitely many validators; for Coda's termination, finitely many proposers | `Fintype node`, `Fintype proposer` | a quorum is assembled at one state; with infinitely many proposers a view change of Coda would take infinitely many steps at one instant. No result about Quantum Chorus bounds the number of proposers: its rules handle one proposer each and (L-eager) is applied state by state | the paper's `n` |
| the correct validators contain a supermajority | `ByzNodeSetHonestQuorum`, `QChorus.CorrectQuorumExists` (one hypothesis in two spellings: `QChorus.correctQuorumExists_iff_honestQuorum`) | progress may rest on correct validators' messages only; the quorum intersection facts do not say that enough correct validators exist | at most `f` of `n ≥ 3f+1`; proven for the concrete quorum family (`QChorus.Concrete.correctQuorumExists_gen`) |
| `0 < Δ` | explicit | (L-eager) makes a rule fire only because time must pass eventually, which needs a time without a last instant (`t < t + Δ`); and at `Δ = 0` a view timer expires at the instant of the entry | `Δ` is a delay bound |
| the deadlines are `D`, `D+Δ`, `D+2Δ` | `QChorus.SConfig` | the model compares time to three named instants and does no arithmetic | Steps 3 and 5 of Section 4.1 (`sec:qv:description`) |
| every view has a successor | `Coda.ViewsHaveSuccessors` | the model's view order also has finite instances, and with a last view termination fails: a run can enter the last view before GST, where timers may expire early, and never decide | the paper's views are 1, 2, 3, …; holds at `view := ℕ` (`Coda.viewsHaveSuccessors_of_enum`) |
| every entry vector is a meta-block | `Coda.EntryVectorsAreMetaBlocks` | a validator enters a view with the meta-block of the echoed entries, which must exist | meta-blocks are functions from proposers to entries; by computation at the concrete instance |
| the vectors exist | `QChorus.VectorsExist` | a handler that builds a vote, a path vote or a meta-block is enabled only if a vector with the computed entries exists; the models treat vectors as opaque | vectors are functions from proposers; proven by computation at the concrete instance (`System.vectorsExist`) |
| the fallback consensus accepts its inputs | `QChorus.FbAcceptsInputs` | Quantum Chorus gives its input and its stop through the fallback's own transitions | proven for Coda: `Coda.input_enabled`, `Coda.stop_enabled'` |
| for Lemma 7 (`lem:qv:acc-half`) only: thresholds are counts at `n = 3f+1`, and at most `⌊f/2⌋` validators are Byzantine | `QuantumCadence.QuorumCounts nset f` ([QuorumCounts.lean](../QuantumCadence/QuorumCounts.lean)), `QChorus.FewFaults f` | the lemma counts votes | the lemma's own hypothesis, at the paper's `n = 3f+1`; both hold together at the concrete quorum system with `⌊f/2⌋` Byzantine validators ([QChorus/ConcreteQuorum.lean](../QuantumCadence/QChorus/ConcreteQuorum.lean)) |
| for Coda's latency constant: (L-rotation) at a named window `k` | `Coda.LeaderRotation k`; in the composed system `Composed.Configured.rotation` | the constant `ℓ_fb = (9k + 5)Δ` contains `k` | round-robin among `n` validators of which at most `f` are Byzantine gives `k = f + 1` |
| for the bounded claims: `0 ≤ ℓ_fb`, and for slot halting `0 ≤ d` | explicit | sign conditions on constants, like `0 < Δ`: over a time domain with negative elements the claims are false without them ([Design.md](Design.md) §7.1, "Sign conditions") | Coda's `ℓ_fb = (9k + 5)Δ` and `d = 3Δ` |
| for the gate's claims: the gate `B ≥ 1` slots wide, starting times that do not decrease, a run that begins no later than slot 1's start, `0 ≤ d`, `0 ≤ Λ` (Completion also `0 ≤ Δ`, Recovery also `0 ≤ τ` and starting times `τ` apart), a time without a last instant | `Gate.GateWidth B`, `1 ≤ B`, `Gate.StartsMonotone`, `Gate.GenesisBeforeStart`, `Gate.StartTimes`, `NoMaxOrder time` | the gate's rule and schedule; sign conditions; without a later time (O-eager) forces nothing | the schedule of FixedSchedule.md §2.1; `NoMaxOrder` holds at `ℕ`, `ℚ`, `ℝ` |
| for the composed claims: the configuration | `Composed.Configured` | a gate `B ≥ 1` wide; starting times `τ` apart, `0 ≤ τ` (at `τ = 0` no run meets `Composed.Premises`: (G-decline) would ask a correct validator to open or decline infinitely many slots by one time, and the clock is unbounded, so the timed claims are vacuous there); the run beginning no later than slot 1's start; every slot on the schedule (`Composed.OnSchedule`: `D_s = start(s) + Δ`, and (S-config) at every slot); the glue's proposers the instances' (`Composed.ProposersAgree`); a root that passes the check (`Composed.RootAvailable`); (L-rotation) at `k` | the configuration of FixedSchedule.md §5.2. `RootAvailable`: a correct proposer participates only through `propose`, which needs a good root, and a proposer that opened a slot cannot decline it, so without one Liveness fails (finding F-X2-1, [Status.md](Status.md)); a correct proposer's root passes the check by construction ([Encoding.lean](../QuantumCadence/Encoding.lean)) |
| for Recovery and Censorship resistance: `Δ + Λ ≤ B·τ`, with `Λ = 9Δ + ℓ_fb` | explicit; `Composed.Lam` | a slot `B` behind is completed before the next one starts | the parameter assumption of FixedSchedule.md §3: `B` is bounded below by `(Δ + Λ)/τ` |

At the paper's own quorum system (validators `Fin n` with `3f+1 ≤ n`, at
most `f` of them Byzantine, views numbered by `ℕ`) the first, second and
fifth rows are proven and the quorum classes are instantiated:
[System/PaperSetting.lean](../QuantumCadence/System/PaperSetting.lean)
restates every end theorem of the composed system there, and of this table
only `0 < Δ`, finitely many proposers, the deadlines and the counts of
Lemma 7 (`lem:qv:acc-half`) remain in those statements.

## 3. The seam between Quantum Chorus and its fallback consensus

Quantum Chorus's timed results that involve the fallback consensus (Lemma 4
(`lem:qv:termination`), Lemma 5 (`lem:qv:eventualhalting`), Lemma 8
(`lem:qv:acc-f`)) are proven against its contract, not against Coda. They
assume `QChorus.FbAdmissible T r`: once a correct validator has input, the
fallback's part of the run, read as a run of the fallback consensus, is
admissible in the sense of the contract's own field `Admissible`. For Coda
that field is `Coda.Admissible` of §1, on some labelling of the part's
steps by Coda's actions (`Coda.TimedAdmissible`; the instance is
`Coda.fallbackConsensusTemporal`). At the composed system the premise is
written out as `System.CodaAdmissible`
([System/Timed.lean](../QuantumCadence/System/Timed.lean)), and it is the
only thing the composed results assume about Coda. Stating Coda's premises directly on the composed
run and deriving the seam from them is not done yet
([Status.md](Status.md)).

The bounded claims of Quantum Chorus take instead
`QChorus.FbBoundedAdmissible Adm r`: once a correct validator has input,
the fallback's part of the run is in `Adm`, the runs under which the
fallback promises its latency constant, together with the hypothesis
`BoundedDecision Adm ℓ` (or, over the contract, its fields
`BoundedAdmissible`, `ℓ`, `bounded_decision`). In the composed system on
the fixed schedule the seam is `Composed.CodaBounded`, a conjunct of
per-slot admissibility: Coda's part of every started instance meets
`Coda.Admissible` and (T-bounded); with (L-rotation) at `k` of the
configuration that is Coda's `BoundedAdmissible` at `k`
(`Composed.slot_admissible` derives it; it is not assumed).

## 4. What each result assumes of its caller

These are antecedents of the individual results, never part of
admissibility:

* Coda's termination: every correct validator has started by some time
  `T₀ ≥ GST`, and no correct validator stops (Section 4.1
  (`sec:qv:description`), Step 6: "termination is required only when no
  correct validator stops taking part").
* Coda's two-delay decision: every correct validator starts at one time
  `t ≥ GST` with the same meta-block, and none stops by `t+Δ`.
* Quantum Chorus: "every correct validator participates"
  (`QChorus.AllParticipate`) where a lemma says so; (S-timely) where the
  lemma is about a timely slot.
* Quantum Chorus with `decline` ([QChorus/Schedule.lean](../QuantumCadence/QChorus/Schedule.lean)):
  "every correct validator has declined by `t`, none participates before
  `max(t, GST) + 2Δ`" (empty termination); *no start before `D − Δ`*
  (`QChorus.NoEarlyStart`) and *punctual activity*, every correct validator
  active by `max(GST, D)` (`QChorus.PunctualActivity`), for slot totality;
  *synchronized participation at tolerance `d`*
  (`QChorus.SyncParticipationWithin`), for slot halting. The slot
  contract states the same conditions on its own observables
  (`SlotConsensusSafety.NoEarlyStart`, `.PunctualActivity`,
  `.SyncParticipationWithin`).
* Coda's latency constant: every correct validator has started by
  `t ≥ GST`, and none stops by `t + ℓ_fb`.
* The gate: (R-tot), the completions of a slot whose openings are
  synchronized within `d` are synchronized within `d`
  (`OrchestratorSafety.CallerTotality`), and (R-fin), a correct validator
  that has opened such a slot at `u` has completed it by `max(u, T_s + Λ)`
  (`OrchestratorSafety.CallerFinalization`).

In the composed system none of these is assumed: the gate's are
discharged from the slot contract's `slot_totality` and `slot_halting` at
`d = 3Δ` (`Composed.caller_totality`, `Composed.caller_finalization`), the
slot consensus's from the gate's first condition, (G-decline) and the
gate's totality.

## 5. What is not a named premise

* **(L-finite)**, "each validator executes only finitely many handlers in
  any finite time interval" (Section 3 (`sec:model`)), is an assumption,
  but it is carried by the type of runs and not by a named premise: every
  run has an unbounded clock (`TLRun.clk_unbounded`, `QChorus.lFinite`),
  so only finitely many steps happen before any time. This covers every
  step of a run, not only handlers: receptions (of Byzantine validators'
  messages too), timer expiries, crashes and inputs. Every step is a step
  at one validator, so with finitely many validators it says what the
  paper's sentence says for handlers, and it says in addition that the
  environment's events at a validator are finitely many in finite time.
  "The clock reaches every time" says "finitely many steps before any
  time" only when time has no last instant, which the hypothesis `0 < Δ`
  of §2 gives.
* **Aliveness** of a message (`Coda.Alive`) is a definition: a Coda message
  of view `W` sent by `s` is alive while `s` has entered no view above
  `W+1` (Algorithm 2, line 15 (`ln:rule_abandon`)). A message of Quantum
  Chorus is alive from its send on.
* **That a rule fires only once** is proven, not assumed:
  `Coda.eager_fires_once`, `QChorus.eager_fires_once`. Without it (L-eager) could not be met by any run.

## 6. Which result uses which premise

Filled in as the proofs land; a premise a proof turns out not to need is
removed from that result's row.

| Result | Run premises used | Configuration hypotheses |
|---|---|---|
| `Coda.unanimous_fast` | (N-delivery), (L-eager), (C-none), of (T-punctual) only "not early, after GST" | finitely many validators; a correct supermajority; `0 < Δ` |
| `Coda.eager_fires_once`, `Coda.input_enabled`, `Coda.stop_enabled'` | none | none |
| `QChorus.finalize_after_halt` | (N-delivery) for `Finalized`, (L-eager) | finitely many validators; `0 < Δ` |
| `QChorus.halting_by`, `QChorus.halting_bound` | (N-delivery) for `Finalized`, (L-eager) | finitely many validators; a correct supermajority; the fallback accepts a stop; `0 < Δ` |
| `QChorus.eager_fires_once` | none | none |
| `Coda.termination`, `Coda.termination_gst`, `Coda.eventual_termination` | (N-delivery), (L-eager), (C-none), (L-rotation), of (T-punctual) "not early, after GST", "on time, after GST" and "before GST, eventually" | finitely many validators and proposers; a correct supermajority; `0 < Δ`; every entry vector is a meta-block; every view has a successor |
| `QChorus.termination`, `QChorus.eventual_halting` | (N-delivery) for votes, path votes and `Finalized`; (L-eager); of (S-clock) only "the run's clock is the model's time"; the seam (§3), of which only the contract's termination is used | finitely many validators; a correct supermajority; the vectors exist; the fallback accepts its inputs; `0 < Δ` |
| `QChorus.accountability_f` | (S-timely); (N-delivery) for votes, path votes and `Finalized`; (L-eager); (S-clock); the seam (§3), of which only the contract's two-delay decision is used | the deadlines are `D`, `D+Δ`, `D+2Δ`; finitely many validators; a correct supermajority; the vectors exist; the fallback accepts an input; `0 < Δ` |
| `QChorus.proposal_inclusion` | (S-timely); of (S-clock) only "the run's clock is the model's time"; of (L-instant) only its chunk part | `0 < Δ` (with `decline`: at `Δ = 0` a correct validator of a timely slot can decline; finding F-C2-1, [Status.md](Status.md)) |
| `QChorus.accountability_half` | (S-timely); (N-delivery) for votes, path votes and `Finalized` (not for chunks); (L-eager); of (L-instant) only its vote part, and of that only the order, not the time bound; (S-clock) | thresholds are counts at `n = 3f+1`; at most `⌊f/2⌋` Byzantine; of "the deadlines are `D`, `D+Δ`, `D+2Δ`" only the second; the vectors exist; `0 < Δ` |
| `System.proposal_inclusion`, `System.termination`, … ([System/Timed.lean](../QuantumCadence/System/Timed.lean)) | those of the `QChorus` result of the same name, with the seam as `System.CodaAdmissible` | those of the `QChorus` result of the same name, without "the vectors exist" and "the fallback accepts its inputs" (proven at the composed system); for the three results through the seam, also those of `Coda.termination` except "every entry vector is a meta-block" (proven) |
| `Coda.fallbackConsensusTemporal`, `Coda.fallbackConsensusFull` | those of `Coda.termination` and `Coda.unanimous_fast`, as the contract's `Admissible`; for the field `bounded_decision`, those of `Coda.bounded_decision` as `BoundedAdmissible` | those of `Coda.termination`; the rotation window `k` is a parameter |
| `Coda.bounded_decision` | (N-delivery), (L-eager), (C-none), (T-punctual), (L-rotation) at `k`, (T-bounded) (once, for a validator that entered the view in progress before GST) | those of `Coda.termination` |
| `QChorus.halting_totality` | (N-delivery) for `Finalized`, (L-eager) | finitely many validators; a correct supermajority; the fallback accepts a stop; `0 < Δ` |
| `QChorus.empty_termination` | (N-delivery) only for what a validator that has only declined is owed; (L-eager) | finitely many validators; a correct supermajority; the vectors exist; the fallback accepts its inputs; `0 < Δ` |
| `QChorus.slot_totality` | those of `halting_totality`, and of (S-clock) "the run's clock is the model's time" (a decline happens at `D` or later) | those of `halting_totality` |
| `QChorus.bounded_halting` | (N-delivery), (L-eager), (S-clock), `FbBoundedAdmissible` | finitely many validators; a correct supermajority; the vectors exist; the fallback accepts its inputs; (S-config); the bounded decision; `0 < Δ`; `0 ≤ ℓ_fb` |
| `QChorus.slot_halting` | those of `bounded_halting` | those of `bounded_halting`; `0 ≤ d` |
| `Gate.boundedness` | none (a state property) | the gate `B` wide |
| `Gate.totality`, `Gate.completion`, `Gate.recovery` | (O-eager), the gate's (S-clock) | those of §2 for the gate's claims; Recovery also `Δ + Λ ≤ B·τ` |
| `Composed.system_positional_log_safety`, `Composed.system_log_gapless`, `Composed.boundedConcurrency` | none (state properties) | for bounded concurrency the gate `B` wide |
| `Composed.totality` | `Composed.Premises` | those of `Composed.liveness` |
| `Composed.liveness` | `Composed.Premises` | `Composed.Configured`; `0 < Δ`; finitely many validators and proposers; a correct supermajority; every view of Coda has a successor |
| `Composed.recovery` | `Composed.Premises` | those of `Composed.liveness`; `Δ + Λ ≤ B·τ` |
| `Composed.censorship`, `Composed.block_censorship` | `Composed.Premises`, `Composed.LInstantTimely` | those of `Composed.recovery` |
