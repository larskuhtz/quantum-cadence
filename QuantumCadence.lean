import QuantumCadence.ProofPrelude
import QuantumCadence.Tooling
import QuantumCadence.Smoke
import QuantumCadence.Encoding
import QuantumCadence.QuorumCounting
import QuantumCadence.ByzQuorum
import QuantumCadence.ViewOrder
import QuantumCadence.Run
import QuantumCadence.Fairness
import QuantumCadence.Timed
import QuantumCadence.Interfaces
import QuantumCadence.PartProjection
import QuantumCadence.IdealFallback
import QuantumCadence.Coda.Compose
import QuantumCadence.Coda.NoAcceptance
import QuantumCadence.Coda.EagerOnce
import QuantumCadence.Coda.UnanimousFast
import QuantumCadence.Coda.Termination
import QuantumCadence.Coda.Temporal
import QuantumCadence.Coda.Witness
import QuantumCadence.Coda.Witness.Termination
import QuantumCadence.Coda.MessageComplexity
import QuantumCadence.Coda.ViewChangeCounts
import QuantumCadence.QChorus.Certify
import QuantumCadence.QChorus.NoCorroboration
import QuantumCadence.QChorus.Claims
import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.Termination
import QuantumCadence.QChorus.AccountabilityF
import QuantumCadence.QChorus.Inclusion
import QuantumCadence.QChorus.AccountabilityHalf
import QuantumCadence.QChorus.ConcreteQuorum
import QuantumCadence.QChorus.Witness
import QuantumCadence.System
import QuantumCadence.System.Inputs
import QuantumCadence.System.Timed
import QuantumCadence.System.Witness
import QuantumCadence.System.PaperSetting
import QuantumCadence.Coda.Latency
import QuantumCadence.Coda.Witness.Latency
import QuantumCadence.QChorus.Liveness.Empty
import QuantumCadence.QChorus.Liveness.Bounded
import QuantumCadence.QChorus.WitnessDecline
import QuantumCadence.QChorus.WitnessBounded
import QuantumCadence.QChorus.Certificate
import QuantumCadence.QChorus.SlotTemporal
import QuantumCadence.Gate.Certify
import QuantumCadence.Gate.Compose
import QuantumCadence.Gate.Boundedness
import QuantumCadence.Gate.Induction
import QuantumCadence.Gate.Temporal
import QuantumCadence.Gate.Witness
import QuantumCadence.Glue.Certify
import QuantumCadence.Glue.Log
import QuantumCadence.Composed.System
import QuantumCadence.Composed.Relies
import QuantumCadence.Composed.Liveness
import QuantumCadence.Composed.Concurrency
import QuantumCadence.Composed.Censorship
import QuantumCadence.Composed.Batching
import QuantumCadence.Composed.Blocks
import QuantumCadence.Batching
import QuantumCadence.Blocks
import QuantumCadence.Composed.Witness
import QuantumCadence.Composed.Witness.Fallback
import QuantumCadence.Composed.WitnessStall
import QuantumCadence.Gate.WitnessStall
import QuantumCadence.QChorus.WitnessMixed
import QuantumCadence.QChorus.WitnessMixed.BeforeGst
import QuantumCadence.QChorus.WitnessTimed.Empty
import QuantumCadence.QChorus.WitnessTimed.ThirdDelta
import QuantumCadence.QChorus.WitnessTimed.Behind
import QuantumCadence.QChorus.WitnessExtra.NoEarlyStart
import QuantumCadence.QChorus.WitnessExtra.ByzVote
import QuantumCadence.QChorus.WitnessExtra.LateChunk
import QuantumCadence.QChorus.WitnessExtra.TimelyNoDecline
import QuantumCadence.Coda.Witness.ViewChange
import QuantumCadence.Composed.WitnessBacklog
import QuantumCadence.Composed.WitnessMixed
import QuantumCadence.Composed.WitnessByz

/-! # Quantum Cadence — machine-checked verification: the index

This page lists every end result of the development with the paper's
statement it formalizes, and repeats its axiom pin. It imports every module
that holds a result, so building it checks all of them.

This branch carries the protocol on a **fixed schedule**: one instance of
Quantum Chorus over Coda per slot, opened by a gate on a schedule fixed from
genesis, with a validator that is behind *declining* a slot whose deadline
passes before it opens it. The paper specifies one slot; for the protocol
that schedules the slots, Section 6 (`sec:conductor`) gives an outline,
which the gate replaces. The rules and the claims are those of
[docs/FixedSchedule.md](docs/FixedSchedule.md), which says where they
depart from the paper.

## What an auditor reads

1. **The models**: [QuantumCadence/QChorus.lean](QuantumCadence/QChorus.lean)
   (Algorithm 1 (`alg:qv1`), with the input `decline`) and
   [QuantumCadence/Coda.lean](QuantumCadence/Coda.lean)
   (Algorithm 2 (`alg:fallback`)); the gate
   [QuantumCadence/Gate.lean](QuantumCadence/Gate.lean) and the glue
   [QuantumCadence/Glue.lean](QuantumCadence/Glue.lean), for which the
   paper has no algorithm (their rules are those of
   [docs/FixedSchedule.md](docs/FixedSchedule.md) §2). Each is a transition
   system of correct validators and the network; the actions are the
   handlers, and the `safety` declarations after them are the safety
   claims. The first part of
   [QuantumCadence/System.lean](QuantumCadence/System.lean) (the sorts,
   `Config`, `Config.Valid`, the observables) says how Quantum Chorus and
   Coda are put together for one slot, and the first part of
   [QuantumCadence/Composed/System.lean](QuantumCadence/Composed/System.lean)
   how the gate, the glue and one such slot per slot are.
2. **The contracts**: between the slot consensus and its fallback consensus,
   [QuantumCadence/Interfaces.lean](QuantumCadence/Interfaces.lean); between
   the glue and the orchestrator and the glue and one slot's consensus,
   [QuantumCadence/SlotInterfaces.lean](QuantumCadence/SlotInterfaces.lean).
3. **The premises of the timed results**:
   [QuantumCadence/Coda/Schedule.lean](QuantumCadence/Coda/Schedule.lean),
   [QuantumCadence/QChorus/Schedule.lean](QuantumCadence/QChorus/Schedule.lean),
   [QuantumCadence/Gate/Schedule.lean](QuantumCadence/Gate/Schedule.lean)
   and
   [QuantumCadence/Composed/Schedule.lean](QuantumCadence/Composed/Schedule.lean),
   one named definition per sentence of the paper's model (Section 3
   (`sec:model`)) or rule of the fixed schedule.
   [docs/Premises.md](docs/Premises.md) lists them on one page, with the
   hypotheses on the configuration.
4. **This page**: which statements are proven, and from what.

Everything else is proof, checked by Lean's kernel, and is not read. No
solver result is trusted: every solver-found proof is reconstructed and
kernel-checked. What is formalized, at which abstraction, and every place
where a model admits more behaviours than the pseudocode:
[docs/Design.md](docs/Design.md). What is not proven yet:
[docs/Status.md](docs/Status.md).

## The end results

"Correct" is "not Byzantine" throughout. A *reachable state* is a state of
some run of the model; a safety result holds in every reachable state, for
every behaviour of the Byzantine validators and every schedule of the
network, with no assumption on timing.

### Quantum Cadence on a fixed schedule — safety

[QuantumCadence/Composed/System.lean](QuantumCadence/Composed/System.lean)
puts the glue at the gate and at one instance of Quantum Chorus over Coda
per slot. Each result holds in every reachable state of that system
(`Composed.Reachable c th st`), and that is its only hypothesis: no
contract, no timing. A validator's *log* is the list of the meta-blocks it
has appended, in slot order (`Glue.IsLog`); a *block* is a log entry with
an entry that is not `⊥` (`Composed.IsBlock`).

| Property | Result | Statement |
|---|---|---|
| Safety of logs | `Composed.system_positional_log_safety`, `Composed.system_log_gapless`, `Composed.system_exists_log` | the logs of two correct validators agree at every position both have; a correct validator's log has an entry for a slot only if it has one for every smaller slot; and a log exists at every reachable state |
| Safety of logs, over two times | `Composed.system_run_positional_log_safety` | in every execution, the log of one correct validator at one time and that of another at another time agree at every position both have |
| Blocks | `Composed.system_positional_block_safety`, `Composed.block_number_agree`, `Composed.system_run_positional_block_safety`, `Composed.run_block_number_agree`, `Composed.isBlock_iff_fent` | the block lists of two correct validators agree position by position, and a block has the same number at both, at one state and across two times of an execution; a block is a meta-block with an entry that is not `⊥` |
| Bounded concurrency, the gate's part | `Composed.bounded_concurrency_state`, `Composed.bounded_concurrency_state_nat` | a correct validator has opened no slot `s` unless it has halted in every slot up to `s − B` |
| Bounded concurrency | `Composed.boundedConcurrency` | with a gate `B` slots wide, a correct validator participates in at most `B` instances it has not halted in, and has given the fallback consensus an input in an instance it has not halted in only if it participates in it (`Composed.BoundedConcurrencyClaim`) |
| — | `Composed.exists_reachable`, `Composed.witness_reachable` | a reachable state exists at every configuration whose slots are valid configurations of Quantum Chorus over Coda |
| — | `Glue.invariants_of_reachable`, `Gate.invariants_of_reachable` | every reachable state of the glue model, and of the gate model, satisfies every declared property of the model. `#veil_status Glue` in [Glue/Certify.lean](QuantumCadence/Glue/Certify.lean) and `#veil_status Gate` in [Gate/Certify.lean](QuantumCadence/Gate/Certify.lean) pin that every verification condition has a kernel-checked proof |

The glue's properties hold over any orchestrator and any slot consensus
that meet the contracts of
[SlotInterfaces.lean](QuantumCadence/SlotInterfaces.lean)
(`Glue.positional_log_safety`); the gate meets its contract
(`Gate.orchestratorSafety`), and Quantum Chorus over any fallback consensus
meets its own (`QChorus.slotConsensusSafety`).

### Quantum Cadence on a fixed schedule — timed results

Over every timed run of the same system that meets the premises of the
composed system (`Composed.Premises`: (G-eager), (G-decline), the gate's
(O-eager) and (S-clock), and per slot a validator is active in, the
instance stepped infinitely often (`Composed.SlotScheduled`, a condition on
the scheduler met by idle ticks), (N-delivery), (L-eager), (S-clock) for
the instance and (T-bounded) with Coda's premises for its fallback part;
[docs/Premises.md](docs/Premises.md) says what each is), at a configuration
that meets `Composed.Configured` (a gate `B ≥ 1` slots wide, starting times
`τ` apart with `0 ≤ τ`, a run that begins no later than slot 1's start,
`D_s = start(s) + Δ`, the glue's proposers the instances', a root that
passes the check, (L-rotation) at the window `k`), with
`0 < Δ`, finitely many validators and proposers, a supermajority of correct
validators, and every view of Coda with a successor. `T_s = max(GST, D_s)`;
`Λ = 9Δ + (9k + 5)Δ` (`Composed.Lam`). At `τ = 0` no run meets the premises
((G-decline) would ask infinitely many steps by one time), so the timed
claims are vacuous there; the witness below has `τ = 1`.

| Property | Result | Statement | Further premises |
|---|---|---|---|
| Totality; Section 6 (`sec:conductor`) expects openings within a constant of one another | `Composed.totality` | once a correct validator has opened slot `s` at `c`, every correct validator opens `s` by `max(c, GST) + 3Δ`, and every correct validator opens every slot by `T_s + Λ`: no slot is skipped (`Composed.TotalityClaim`) | none |
| Liveness | `Composed.liveness` | every slot `s` has its meta-block in every correct log, and every correct validator has halted in it, by `T_s + Λ` (`Composed.LivenessClaim`) | none |
| Recovery; Section 6 (`sec:conductor`) expects a grace period | `Composed.recovery` | every slot whose starting time is at least `GST + Λ` is opened, and participated in, by every correct validator by its starting time: it is timely in the sense of Section 3 (`sec:model`) (`Composed.RecoveryClaim`) | `Δ + Λ ≤ B·τ` |
| Censorship resistance | `Composed.censorship`, `Composed.block_censorship` | for every slot starting at or after `GST + Λ` and every correct proposer `p` of it, `p` has sent its chunks under a root `v ≠ ⊥`, every correct log has `v` at `p` in the entry of `s` by `T_s + Λ`, and so the slot is a block in every correct log (`Composed.CensorshipClaim`, `Composed.BlockCensorshipClaim`) | `Δ + Λ ≤ B·τ`; (L-instant) on timely slots (`Composed.LInstantTimely`) |
| The gate's relies | `Composed.caller_totality`, `Composed.caller_finalization` | the gate's caller conditions (R-tot) at `d_tot = 3Δ` and (R-fin) at `Λ` hold of the gate's part of every such run, from the slot consensus's slot totality and slot halting | none |
| Declining | `Composed.decline_window`, `Composed.run_declined_step` | a correct validator's decline of slot `s` is sent at a time in `[D_s, max(GST, D_s)]`, by its own `on_deadline` for `s` while it had not opened `s` | none |
| Range messages | `Composed.decline_votes_delivered` | over a network that delivers every wire message alive throughout a window `[τ, max(τ, GST) + Δ]` within it, and an encoding of the decline votes by wire messages (`Batching.Encodes`, ranges among them), a correct validator's decline vote for `s` arrives by `max(GST, D_s) + Δ` | the network and the encoding, as hypotheses |

(T-bounded) is the one premise here that a proof was found to need: a view
timer of Coda that is running at GST expires by `GST + 5Δ`. Without it Coda
has no latency constant, and the constants of Liveness, Recovery and
Censorship resistance rest on it ([docs/Status.md](docs/Status.md),
"Findings about the paper").

### The gate (the orchestrator on a fixed schedule)

[QuantumCadence/Gate.lean](QuantumCadence/Gate.lean): a correct validator
opens slot `s` once its starting time has come, every smaller slot is
opened, and every slot up to `s − B` is completed (halted in). The timed
claims are over runs of the gate model that meet (O-eager) (the gate's
(L-eager): it opens a slot as soon as it may, from GST) and the gate's
(S-clock), at slots `ℕ`, in rely form: (R-tot) and (R-fin) are conditions
on the caller, which the composed system discharges (above). Each timed
claim takes `1 ≤ B`, tolerances and latencies not negative, and a time
without a last instant. Statements in
[Gate/Schedule.lean](QuantumCadence/Gate/Schedule.lean).

| Property | Result | Statement | Premises |
|---|---|---|---|
| — | `Gate.orchestratorSafety` | the gate meets the orchestrator's contract (`OrchestratorSafety`) | none |
| Boundedness | `Gate.boundedness` | an opened, uncompleted slot of a correct validator has fewer than `B` opened slots above it (`Gate.BoundednessClaim`) | none |
| Totality | `Gate.totality`, `Gate.totality_eventual` | once a correct validator has opened a slot at `c`, every correct validator opens it by `max(c, GST) + d` (`Gate.TotalityClaim`) | (O-eager), (S-clock), (R-tot) at `d` |
| Completion | `Gate.completion` | every correct validator has opened and completed every slot `s` by `max(GST, start(s) + Δ) + Λ` (`Gate.CompletionClaim`) | (O-eager), (S-clock), (R-tot), (R-fin); starting times that do not decrease |
| Recovery | `Gate.opened_by`, `Gate.recovery` | every slot whose starting time is at least `GST + Λ` is opened by every correct validator by its starting time (`Gate.RecoveryClaim`) | (O-eager), (S-clock), (R-tot), (R-fin); starting times `τ` apart; `Δ + Λ ≤ B·τ` |
| — | `Gate.eager_fires_once` | `open_slot` opens a slot at most once (what makes (O-eager) satisfiable) | none |
| — | `Gate.gateFull`, `Gate.gateFull_toSafety` | the gate meets the orchestrator's whole contract, built as the join of the safety and the timed level, and hands back exactly the safety instance | those of Completion and Recovery |

### Quantum Chorus with declining, and the slot consensus contract

The safety properties of the model with the input `decline`
([QChorus.lean](QuantumCadence/QChorus.lean)): every result of the tables
below for Quantum Chorus holds over it, and in addition, for any fallback
consensus that meets the safety level of its contract:

| Property | Result | Statement |
|---|---|---|
| Quiescence | `QChorus.reachable_silent_unless_active` | a correct validator that neither participates nor has declined has sent nothing, holds no message of the slot and has finalized nothing |
| No fallback step without participating | `QChorus.reachable_nonpart_no_fallback` | a correct validator that does not participate holds no chunk, has no fallback entry, has accepted no entry, has no clean set, has adopted nothing, has not speculated and has given the fallback consensus no input |
| A decline is the empty vote | `QChorus.reachable_declined_vote_empty` | the vote of a correct validator that has declined is `⊥` for every proposer |
| Only the empty outcome without participating | `QChorus.reachable_nonpart_empty_only`, `QChorus.reachable_nonpart_finalized` | every fast entry, fast-path threshold and path vote of a correct validator that does not participate is for `⊥`, and what it finalizes is the empty meta-block or backed by `Finalized` messages from `f+1` validators |
| Exclusion | `QChorus.reachable_exclusion_if_unvoted` | if no vote sent by a correct validator names a root for proposer `p`, every meta-block finalized by a correct validator has `⊥` at `p` |
| The halted validator's collection | `QChorus.reachable_halted_holds_quorum`, `QChorus.finalized_quorum_sound`, `QChorus.held_quorum_sound`, `QChorus.halted_certificate` | a correct validator that has halted holds `Finalized` messages for its meta-block from `2f+1` validators; and `Finalized x` from every correct member of a set of `f+1` validators determines the slot's outcome: every meta-block a correct validator finalizes is `x` |
| The slot consensus contract | `QChorus.slotConsensusSafety`, `QChorus.slotConsensusTemporal`, `QChorus.slotConsensusFull_toSafety` | Quantum Chorus meets the contract the glue consumes (`SlotConsensusSafety`), and, over a fallback consensus with a latency constant, its timed level with `d_tot = 3Δ` and slot halting; the full instance is the join and hands back exactly the safety instance |

### One slot: Quantum Chorus running Coda — safety

[QuantumCadence/System.lean](QuantumCadence/System.lean) plugs Coda into
Quantum Chorus, for one slot. Each result holds in every reachable state of the composed
system (`System.Reachable c st`), and that is its only hypothesis: no
contract, no timing, no auxiliary record. A reachable state exists only at
a configuration `c` meeting `System.Config.Valid`
(`System.assumptions_iff`): distinct proposers are distinct validators,
`D ≤ D+Δ ≤ D+2Δ`, and Coda's leader schedule (at most one leader per view,
one in every view after the first, none in the first). Values, entry
vectors and meta-blocks are concrete here: a value is a root or `⊥`, a
meta-block is a function on proposers.

| Paper | Result | Statement |
|---|---|---|
| Lemma 1 (`lem:qv:agreement`) | `System.agreement` | no two correct validators finalize different meta-blocks |
| Section 4.1 (`sec:qv:description`), "finalizes at most once" | `System.finalize_once` | a correct validator finalizes at most one meta-block |
| Lemma 2 (`lem:qv:speculation`) | `System.speculation` | if no two votes held by correct validators and attributed to one validator differ, a meta-block a correct validator speculatively finalized equals every meta-block a correct validator finalized |
| Lemma 3 (`lem:qv:censorship`), after its first paragraph | `System.inclusion_if_recorded` | if a correct proposer sent the root `v` and every vote sent by a correct validator names `v` for it, every meta-block finalized by a correct validator has `v` for it |
| Claim 1 (`clm:qv:gadget`) | `System.gadget_run`, `System.gadget_backed` | in every execution, a finalization by a correct validator comes after a fast-path or a fallback-path finalization of the same meta-block by a correct validator; and in every reachable state, a finalized meta-block is backed on the fast path (for every proposer, a supermajority whose correct members hold the fast entry) or is what a decision of Coda at a correct validator strips to |
| Section 4.1 (`sec:qv:availability`) | `System.finalized_available` | a root in a meta-block finalized by a correct validator passes the encoding check, and some correct validator holds votes naming it from more than a third of the validators |
| Section 4.1 (`sec:qv:description`), "transferable proof of its misbehavior" | `System.evidence_sound` | two votes held by correct validators and attributed to one correct validator are equal, and two chunks held by correct validators for one correct proposer carry one root |
| Lemma 6 (`lem:qv:complexity`), the counts | `System.one_vote`, `System.one_pathvote`, `System.one_finalized_msg`, `System.one_chunk` | a correct validator sends at most one `Vote`, one `PathVote` and one `Finalized`; a correct proposer sends each validator at most one chunk |
| — | `System.witness_reachable` | the hypotheses can be met: a valid configuration with 4 validators, one of them Byzantine, has a reachable state |
| Algorithm 1, line 70 (`ln:qv:input`); Algorithm 1, line 76 (`ln:qv:halt`) | `System.fb_input_enabled`, `System.halt_enabled` | the model is not narrower than the paper where Quantum Chorus hands over to Coda: the input of the adopted meta-block and the halt are enabled exactly where the paper's own conditions hold, Coda never refuses them. The halt is enabled for a correct validator that participates or has declined and has not halted (`QChorus.Liveness.Listening`), the input for one that participates (`QChorus.Liveness.Running`) |
| — | `System.vectorsExist`, `System.fbAcceptsInputs` | two hypotheses of the timed results hold at this instance: the vectors the handlers build exist, and Coda accepts its inputs |

### One slot: Quantum Chorus running Coda — timed results

[QuantumCadence/System/Timed.lean](QuantumCadence/System/Timed.lean): the
timed claims of the paper about the slot consensus, for Quantum Chorus
running Coda, each statement written out. Each holds for every timed run of
the composed system that meets the premises named
([docs/Premises.md](docs/Premises.md) says what each is). Nothing is
assumed of the fallback consensus through its contract: it is Coda, and
what is assumed about Coda's part of the run is the one premise
`System.CodaAdmissible`.

| Paper | Result | Statement | Premises on the run | Hypotheses on the configuration |
|---|---|---|---|---|
| Lemma 3 (`lem:qv:censorship`) | `System.proposal_inclusion` | in a timely slot, every correct proposer has sent its chunks to all validators under one root `v ≠ ⊥`, and every meta-block finalized by a correct validator has `v` for it | (S-timely), (S-clock), (L-instant) | `0 < Δ` |
| Lemma 4 (`lem:qv:termination`) | `System.termination` | if every correct validator participates, every correct validator finalizes | (N-delivery), (L-eager), (S-clock), `CodaAdmissible` | `0 < Δ`; finitely many validators and proposers; a supermajority of correct validators; every view of Coda has a successor |
| Lemma 5 (`lem:qv:eventualhalting`), first part | `System.eventual_halting` | if every correct validator participates, every correct validator halts | as Lemma 4 | as Lemma 4 |
| Lemma 5 (`lem:qv:eventualhalting`), second part | `System.halting_by` | if every correct validator has finalized by `T`, every correct validator has halted by `max(T, GST) + Δ` | (N-delivery), (L-eager) | `0 < Δ`; finitely many validators; a supermajority of correct validators |
| Lemma 7 (`lem:qv:acc-half`) | `System.accountability_half` | in a timely slot with `n = 3f+1` validators of which at most `⌊f/2⌋` are Byzantine, if some correct validator has not finalized by `D + 2Δ`, there is a proposer for which correct validators hold two of its chunks under different roots, or hold one of its chunks and votes negative for it from at least `⌊f/2⌋ + 1` validators | (S-timely), (N-delivery), (L-eager), (L-instant), (S-clock) | `0 < Δ`; thresholds are counts at `n = 3f+1` (`QuorumCounts f`); at most `⌊f/2⌋` Byzantine (`FewFaults f`); the deadlines are `D`, `D+Δ`, `D+2Δ` |
| Lemma 8 (`lem:qv:acc-f`) | `System.accountability_f` | in a timely slot, if some correct validator has not finalized by `D + 4Δ`, there is a proposer for which some correct validator holds path votes with a fallback entry from a supermajority, or for which two correct validators hold two votes of one validator that differ | (S-timely), (N-delivery), (L-eager), (S-clock), `CodaAdmissible` | `0 < Δ`; finitely many validators and proposers; a supermajority of correct validators; the deadlines are `D`, `D+Δ`, `D+2Δ`; every view of Coda has a successor |
| Claim 2 (`clm:qv:halting`) | `System.finalize_after_halt` | if a correct validator has halted by `H`, every correct validator that participates by `S` has finalized by `max(S, H, GST) + Δ` | (N-delivery), (L-eager) | `0 < Δ`; finitely many validators |
| Section 4.1 (`sec:qv:description`), "On halting" | `System.halting_bound` | if a correct validator has halted by `H` and every correct validator participates by `T`, every correct validator has halted by `max(T, H, GST) + 2Δ` | (N-delivery), (L-eager) | `0 < Δ`; finitely many validators; a supermajority of correct validators |

`System.CodaAdmissible` (the seam, [docs/Premises.md](docs/Premises.md) §3)
says: once a correct validator has input to Coda, Coda's part of the run
meets Coda's own premises (the first paragraph of "Coda — timed results"
below), for some leader-rotation window; `System.codaAdmissible_iff` says
it is the contract's admissibility at Coda's instance, whatever the window
`k` the instance is built with. It is a premise about the run and is not
derived from premises stated on the composed run. Two runs of the composed system, under
"Supporting results", show that the premises can hold together: one on the
fast path, in which Coda receives no input and the seam premise holds for
lack of one (`QChorus.Witness.premises_satisfiable`), and one on the
fallback path, with a Byzantine proposer, in which Coda receives inputs,
decides, and its part of the run meets Coda's premises
(`System.FallbackWitness.premises_satisfiable`).

### The same results at the paper's quorum system

The results of the two tables above are stated for any quorum system of
the classes `ByzNodeSet` and `QuantumCadence.ByzNodeSetCounting`, and the
timed ones take a supermajority of correct validators, finitely many
validators and views with successors as hypotheses.
[QuantumCadence/System/PaperSetting.lean](QuantumCadence/System/PaperSetting.lean)
restates every one of them, under the same name in the namespace
`System.PaperSetting`, for the system the paper has in mind: validators
`Fin n` with `3f+1 ≤ n`, any predicate `is_byz` true of at most `f` of them,
and Coda's views numbered by `ℕ`. None of those classes and hypotheses is
left in a statement there. Nothing new is proven: each proof is one
application of the general result.

| Result | Statement |
|---|---|
| `System.PaperSetting.supermajority_iff`, `System.PaperSetting.greater_than_third_iff`, `System.PaperSetting.member_iff` | at this system, "`2f+1` validators" is a set of at least `n − f` validators, "`f+1` validators" a set of at least `f+1`, and membership is membership |
| `System.PaperSetting.correct_iff`, `System.PaperSetting.byz_bound_iff` | a validator is correct exactly when `is_byz` does not hold of it, and the bound of the setting says exactly that `is_byz` holds of at most `f` validators |
| `System.PaperSetting.agreement`, `finalize_once`, `speculation`, `inclusion_if_recorded`, `gadget_run`, `gadget_backed`, `finalized_available`, `evidence_sound`, `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk` | the safety results of the first table |
| `System.PaperSetting.proposal_inclusion`, `termination`, `eventual_halting`, `halting_by`, `accountability_half`, `accountability_f`, `finalize_after_halt`, `halting_bound` | the timed results of the second table, with the same premises on the run; of the hypotheses on the configuration there remain `0 < Δ`, finitely many proposers, the deadlines, and for Lemma 7 (`lem:qv:acc-half`) `n = 3f+1` with at most `⌊f/2⌋` Byzantine validators |

The sections that follow give the same properties module by module:
Quantum Chorus over any fallback consensus that meets the contract, and
Coda meeting the contract.

### Quantum Chorus, the slot consensus (Algorithm 1 (`alg:qv1`)) — safety

Each holds for **any** fallback consensus that meets the safety level of
the contract (`FallbackConsensusSafety`); Coda is one (next table). "Holds"
means: has received.

| Paper | Result | Statement |
|---|---|---|
| Lemma 1 (`lem:qv:agreement`) | `QChorus.reachable_agreement` | no two correct validators finalize different meta-blocks |
| Section 4.1 (`sec:qv:description`), "finalizes at most once" | `QChorus.reachable_finalize_once` | a correct validator finalizes at most one meta-block |
| Lemma 2 (`lem:qv:speculation`) | `QChorus.reachable_speculation` | if no two votes held by correct validators and attributed to one validator differ, then a meta-block that a correct validator speculatively finalized equals every meta-block a correct validator finalized. Two differing votes of one validator are the proof of misbehaviour the lemma speaks of |
| Lemma 3 (`lem:qv:censorship`), after its first paragraph | `QChorus.reachable_inclusion_if_recorded` | if a correct proposer sent the root `v` and every vote sent by a correct validator names `v` for it, every meta-block finalized by a correct validator has `v` for it. The first paragraph (all correct validators do vote for `v`) is a timed claim, stated in [QChorus/Claims.lean](QuantumCadence/QChorus/Claims.lean) |
| Claim 1 (`clm:qv:gadget`) | `QChorus.reachable_gadget_backed` | a meta-block finalized by a correct validator was finalized by a correct validator on the fast path or on the fallback path. Stated over the two records `aux_fin_fast`, `aux_fin_fb`, which `QChorus.reachable_fin_fast` (with `QChorus.reachable_fastq_backed`) and `QChorus.reachable_fin_fb` unfold into what the validators hold |
| Section 4.1 (`sec:qv:availability`) | `QChorus.reachable_finalized_available` | a root in a meta-block finalized by a correct validator passes the encoding check, and some correct validator holds `f+1` votes naming it. Stated over the record `aux_avail`, which `QChorus.reachable_avail_held` unfolds |
| Section 4.1 (`sec:qv:description`), "transferable proof of its misbehavior" | `QChorus.reachable_evidence_sound` | two votes held by correct validators and attributed to one correct validator are equal, and two chunks held by correct validators for one correct proposer carry one root: evidence never accuses a correct validator |
| Lemma 6 (`lem:qv:complexity`), the counts | `QChorus.reachable_one_vote`, `QChorus.reachable_one_pathvote`, `QChorus.reachable_one_finalized_msg`, `QChorus.reachable_one_chunk` | a correct validator sends at most one `Vote`, one `PathVote` and one `Finalized`; a correct proposer sends each validator at most one chunk |
| — | `QChorus.invariants_of_reachable` | every reachable state satisfies every declared property of the model. `#veil_status QChorus` in [QChorus/Certify.lean](QuantumCadence/QChorus/Certify.lean) pins that every verification condition has a kernel-checked proof |

[QuantumCadence/QChorus/NoCorroboration.lean](QuantumCadence/QChorus/NoCorroboration.lean)
is a mutation test: the model without the corroboration that Algorithm 1,
line 18 (`ln:qv:accept`) requires reaches a state the proven invariants
exclude, three steps short of a finalized meta-block that leaves out a
correct proposer's root. The build requires that state to be reachable.

### Quantum Chorus — timed results

Each holds for every run that meets the premises named
([docs/Premises.md](docs/Premises.md) says what each premise is), for any
fallback consensus that meets the contract: its safety level, and, where a
row lists the premise "the fallback's part of the run is admissible"
(`FbAdmissible`), its timed level too. The statement of each is the
definition named in the last column, in
[QChorus/Claims.lean](QuantumCadence/QChorus/Claims.lean).

| Paper | Result | Statement | Premises and hypotheses | Claim |
|---|---|---|---|---|
| Lemma 3 (`lem:qv:censorship`) | `QChorus.proposal_inclusion` | in a timely slot, every correct proposer has sent its chunks to all validators under one root `v ≠ ⊥`, and every meta-block finalized by a correct validator has `v` for it | (S-timely), (S-clock), (L-instant); `0 < Δ`, without which a correct validator of a timely slot can decline at `D` and vote `⊥` | `ProposalInclusionClaim` |
| Lemma 4 (`lem:qv:termination`) | `QChorus.termination` | if every correct validator participates, every correct validator finalizes | (N-delivery), (L-eager), (S-clock), `FbAdmissible`; finitely many validators; a supermajority of correct validators; the vectors exist; the fallback consensus accepts its inputs; `0 < Δ` | `TerminationClaim` |
| Lemma 5 (`lem:qv:eventualhalting`) | `QChorus.halting` (`QChorus.eventual_halting`, `QChorus.halting_by`) | if every correct validator participates, every correct validator halts; and if every correct validator has finalized by `T`, every correct validator has halted by `max(T, GST) + Δ` | first part: those of Lemma 4; second part: (N-delivery), (L-eager); finitely many validators; a supermajority of correct validators; the fallback consensus accepts a stop; `0 < Δ` | `HaltingClaim` |
| Lemma 7 (`lem:qv:acc-half`) | `QChorus.accountability_half` | in a timely slot with `n = 3f+1` validators of which at most `⌊f/2⌋` are Byzantine, if some correct validator has not finalized by `D + 2Δ`, there is a proposer for which correct validators hold two of its chunks under different roots, or hold one of its chunks and votes negative for it from at least `⌊f/2⌋ + 1` validators | (S-timely), (N-delivery), (L-eager), (L-instant), (S-clock); thresholds are counts at `n = 3f+1` (`QuorumCounts f`); at most `⌊f/2⌋` Byzantine (`FewFaults f`); the deadlines are `D`, `D+Δ`, `D+2Δ`; the vectors exist; `0 < Δ` | `AccountabilityHalfClaim` |
| Lemma 8 (`lem:qv:acc-f`) | `QChorus.accountability_f` | in a timely slot, if some correct validator has not finalized by `D + 4Δ`, there is a proposer for which some correct validator holds path votes with a fallback entry from a supermajority, or for which two correct validators hold two votes of one validator that differ | (S-timely), (N-delivery), (L-eager), (S-clock), `FbAdmissible`; the deadlines are `D`, `D+Δ`, `D+2Δ`; finitely many validators; a supermajority of correct validators; the vectors exist; the fallback consensus accepts its inputs; `0 < Δ` | `AccountabilityFClaim` |
| Claim 2 (`clm:qv:halting`), with "active" for "participating" | `QChorus.finalize_after_halt` | if a correct validator has halted by `H`, every correct validator that is active (participates or has declined) by `S` has finalized by `max(S, H, GST) + Δ` | (N-delivery), (L-eager); finitely many validators; `0 < Δ` | `FinalizeAfterHaltClaim` |
| Section 4.1 (`sec:qv:description`), "On halting" | `QChorus.halting_bound` | if a correct validator has halted by `H` and every correct validator participates by `T`, every correct validator has halted by `max(T, H, GST) + 2Δ` | those of Claim 2 and of the second part of Lemma 5 | `HaltingBoundClaim` |
| the same, with "active" | `QChorus.halting_totality` | if a correct validator has halted by `H` and every correct validator is active by `T`, every correct validator has halted by `max(T, H, GST) + 2Δ` | as `halting_bound` | `HaltingTotalityClaim` |
| Empty termination ([docs/FixedSchedule.md](docs/FixedSchedule.md) §3.1) | `QChorus.empty_termination` | if every correct validator has declined by `t` and none participates before `max(t, GST) + 2Δ`, every correct validator has finalized the empty meta-block by `max(t, GST) + 2Δ` and halted by `max(t, GST) + 3Δ` | (N-delivery), only for what a validator that has only declined is owed; (L-eager); finitely many validators; a supermajority of correct validators; the vectors exist; the fallback consensus accepts a stop; `0 < Δ` | `EmptyTerminationClaim` |
| Slot totality (the gate's (R-tot)) | `QChorus.slot_totality` | with no start before `D − Δ` and every correct validator active by `max(GST, D)` (caller conditions): if a correct validator has halted by `t`, every correct validator has halted by `max(t, GST) + 3Δ` | those of `halting_totality`, and (S-clock) | `SlotTotalityClaim` |
| Bounded halting | `QChorus.bounded_halting`, `QChorus.bounded_halting_temporal` | if every correct validator participates by `t`, every correct validator has halted by `max(t, GST, D) + 4Δ + ℓ`, for a fallback consensus that decides within `ℓ` of the last input (`BoundedDecision`) | (N-delivery), (L-eager), (S-clock), the fallback part admissible for the bound (`FbBoundedAdmissible`); those of Lemma 4 on the configuration; the deadlines are `D`, `D+Δ`, `D+2Δ`; `0 ≤ ℓ` | `BoundedHaltingClaim` |
| Slot halting (the gate's (R-fin)) | `QChorus.slot_halting`, `QChorus.slot_halting_temporal` | with synchronized participation at tolerance `d` (caller condition): if every correct validator is active by `t`, every correct validator has halted by `max(t, GST, D) + 2Δ + d + 4Δ + ℓ` | those of bounded halting and of empty termination; `0 ≤ d` | `SlotHaltingClaim` |
| — | `QChorus.eager_fires_once` | a rule action that has fired is not enabled again with the same parameters (what makes "rules fire at once" satisfiable); `decline` is not a rule action | none | `EagerFiresOnceClaim` |
| — | `QChorus.timely_none_declines` | in a timely slot no correct validator ever declines: at no point of a run that meets (S-timely) has a correct validator declined, so no run with declining meets (S-timely), nor the premises of a result that takes it | (S-timely), (S-clock); `0 < Δ`, without which a correct validator of a timely slot can decline at `D` | — |

Lemma 8 is stated in the paper for Coda; it is proven here for any fallback
consensus whose contract gives the two-delay decision of the leaderless
view (`unanimous_fast`), which is all the paper's proof uses of Coda.

The `…_temporal` forms take the bounded decision from the contract's
temporal level (`FallbackConsensusTemporal.bounded_decision`) instead of as
a hypothesis. The constants `0 ≤ ℓ` and `0 ≤ d` are conditions on the
configuration, like `0 < Δ`: the claims are generic in the time domain,
which may have negative elements, and are false without them.

Every claim stated in that file is proven. Lemma 3 and Lemma 7 are the two
that use (L-instant), the one premise that formalizes no sentence of the
paper ([docs/Premises.md](docs/Premises.md) §1).

### Coda, the fallback consensus (Algorithm 2 (`alg:fallback`)) — safety

| Paper | Result | Statement |
|---|---|---|
| Lemma 11 (`lem:coda:agreement`) | `Coda.reachable_agreement` | no two correct validators decide different meta-blocks |
| Lemma 13 (`lem:coda:strong_unanimity`) | `Coda.strong_unanimity_contract` | if every correct validator that inputs has the value `v` (not `ALLSAFE`) for a proposer, no correct validator decides `ALLSAFE` for that proposer |
| Lemma 14 (`lem:coda:obligation`) | `Coda.obligation_contract` | an entry of a decided meta-block other than `ALLSAFE` is the entry of some correct validator's input for that proposer |
| Claim 4 (`clm:coda:unique_votes`) | `Coda.reachable_one_prepare`, `Coda.reachable_one_vote1`, `Coda.reachable_one_vote2` | a correct validator sends at most one `PREPARE`, one `VOTE1` and one `VOTE2` per view |
| Claim 17 (`clm:coda:obligation_invariant`) | `Coda.reachable_echo_admissible` | a correct validator's echo carries `ALLSAFE` or the entry of a correct validator's input |
| — | `Coda.fallbackConsensusSafety` | Coda meets the safety level of the contract (`FallbackConsensusSafety`): the three lemmas above, with the model's own transitions as the contract's |
| — | `Coda.invariants_of_reachable` | every reachable state satisfies every declared property of the model. `#veil_status Coda` in [Coda/Certify.lean](QuantumCadence/Coda/Certify.lean) pins that every verification condition has a kernel-checked proof |

[QuantumCadence/Coda/NoAcceptance.lean](QuantumCadence/Coda/NoAcceptance.lean)
is a mutation test: the model without the acceptance rule of Algorithm 2,
line 17 (`ln:vc:rule_accept_vote2_lock`) reaches a state the proven
invariants exclude. The build requires that violation.

### Coda — counting results

Both hold in every reachable state, with no assumption on timing.

| Paper | Result | Statement | Hypotheses |
|---|---|---|---|
| Lemma 9 (`lem:coda:message_complexity`), first sentence | `Coda.message_complexity` | for every view `V`, the distinct messages of view `V` that a correct validator has broadcast number at most `3 + (c+1)·k`, where `k` is the number of proposers and `c` bounds, for each proposer, the number of distinct entries correct validators have input for it | finitely many proposers |
| Claim 18 (`clm:coda:echoes_per_view`) | `Coda.echoes_per_view` | a correct validator has broadcast at most `c + 1` distinct echoes for one proposer in one view | none |
| Appendix B.3 (`app:coda:count`) | `Coda.vc_rule_by_counts` | some set of accepted `VOTE2` messages on which the view-change rule fires makes it echo the entry `v` for a proposer if and only if one of the appendix's three conditions on counts of accepted messages holds | finitely many validators; thresholds are counts at `n = 3f+1` (`QuantumCadence.QuorumCounts`) |
| Algorithm 2, line 19 (`ln:vc:rule_one_vote2_per_sender`) | `Coda.one_accepted_vote2` | a validator accepts at most one `VOTE2` message per sender and view | none |

Not formalized: the second sentence of Lemma 9 (the `O(c k n²)` total, which
multiplies the bound by the recipients and senders) and Lemma 10
(`lem:coda:memory_complexity`), which counts words of an implementation's
persistent memory. The statements, with what each count is of:
[QuantumCadence/Coda/MessageComplexity.lean](QuantumCadence/Coda/MessageComplexity.lean),
[QuantumCadence/Coda/ViewChangeCounts.lean](QuantumCadence/Coda/ViewChangeCounts.lean).

### Coda — timed results

Each holds for every *admissible* run (`Coda.Admissible`: message delivery
within `Δ` after GST, rules fire at once, no crash after GST, punctual view
timers, leader rotation) and under the configuration hypotheses named. The
latency constant takes one premise more, (T-bounded), which the paper does
not state: without it Coda has no latency constant
([docs/Status.md](docs/Status.md), "Findings about the paper").

| Paper | Result | Statement | Configuration hypotheses |
|---|---|---|---|
| Lemma 12 (`lem:coda:termination`), as the paper states it | `Coda.termination_gst` | if every correct validator has started by GST and none stops, every correct validator decides by `τ(V*) + 5Δ`, where `V*` is the first view above view 1 that no correct validator enters before GST and whose leader is correct, and `τ(V*)` the time of its first entry by a correct validator | finitely many validators and proposers; a supermajority of correct validators; `0 < Δ`; every entry vector is a meta-block (`Coda.EntryVectorsAreMetaBlocks`); every view has a successor (`Coda.ViewsHaveSuccessors`) |
| Lemma 12 (`lem:coda:termination`), in the form of the remark after it (late starts) | `Coda.termination` | the same with any time `T₀ ≥ GST` in place of GST: this is the form Quantum Chorus needs, where a validator starts Coda when it adopts | as above |
| Section 5.1 (`sec:coda:description`), "If every correct validator inputs, every correct validator eventually outputs" | `Coda.eventual_termination` | if every correct validator eventually starts and none stops, every correct validator eventually decides | as above |
| Section 5 (`sec:fallback-implementation`), "The leaderless view"; used by Lemma 8 (`lem:qv:acc-f`) | `Coda.unanimous_fast` | if every correct validator starts at one time `t ≥ GST` with the same meta-block and none stops by `t+Δ`, every correct validator has decided or stopped by `t+2Δ` | finitely many validators; a supermajority of correct validators; `0 < Δ` |
| The fallback-latency constant ([docs/FixedSchedule.md](docs/FixedSchedule.md) §6); not in the paper | `Coda.bounded_decision`, `Coda.bounded_decision_timed` | in a run admissible for the bound at the rotation window `k` (`Coda.BoundedAdmissible`: admissible, (L-rotation) at `k`, and (T-bounded): a view timer running at GST expires by `GST + 5Δ`), if every correct validator has started by `t ≥ GST` and none stops by `t + (9k + 5)Δ`, every correct validator has decided by `t + (9k + 5)Δ` (`Coda.BoundedDecisionClaim`) | those of `Coda.termination` |
| Section 5.2 (`sec:coda:model`): Coda is a fallback consensus | `Coda.fallbackConsensusTemporal`, `Coda.fallbackConsensusFull`, `Coda.fallbackConsensusTemporal_bound`, `Coda.timedBoundedAdmissible_admissible` | Coda meets the timed level of the fallback-consensus contract ([QuantumCadence/Interfaces.lean](QuantumCadence/Interfaces.lean)), at every rotation window `k`: the contract's termination and two-delay decision are the rows above, its admissible runs those that some labelling of their steps by Coda's actions makes admissible in the sense above (`Coda.TimedAdmissible`), and its latency constant is `ℓ = (9k + 5)Δ` over the runs admissible for the bound (`Coda.TimedBoundedAdmissible`), which are admissible; the full instance is the join with `Coda.fallbackConsensusSafety` and hands back exactly that fragment (`Coda.fallbackConsensusFull_toSafety`) | those of `Coda.termination` |
| — | `Coda.eager_fires_once` | a rule action that has fired is not enabled again with the same parameters (what makes "rules fire at once" satisfiable) | none |
| — | `Coda.input_enabled`, `Coda.stop_enabled'` | Coda accepts an input from a correct validator that has none and has not stopped, and a stop from one that has not stopped | none |

### Supporting results

| Result | Statement |
|---|---|
| `QuantumCadence.Encoding.check_succeeds_iff_good`, `check_independent` | the decode/re-encode check on `f+1` validated chunks under a root succeeds exactly when the root is the root of some proposal's encoding, whichever chunks are used: one verdict per root, which the models write `good` |
| `Coda.TerminationWitness.termination_premises_satisfiable`, `run_decides`, `run_never_stops`, `run_enters_every_view`, `run_contract_admissible` | the premises of Coda's termination can hold together: one configuration (4 validators, one Byzantine) and one run of the Coda model meet every hypothesis and antecedent of `Coda.termination`, `Coda.termination_gst` and `Coda.eventual_termination` at once. No correct validator ever stops in it; every correct validator decides and then enters every view, one view change every `5Δ`, and the run is admissible for Coda's instance of the contract. A variant with GST at 5 exercises the timer premise for a view entered before GST ([QuantumCadence/Coda/Witness/Termination.lean](QuantumCadence/Coda/Witness/Termination.lean)) |
| `QuantumCadence.IdealFallback.idealFull` | the contract classes have an instance: they are not contradictory |
| `QChorus.Witness.premises_satisfiable`, `QChorus.Witness.run_finalizes`, `QChorus.Witness.run_halts` | the premises on Quantum Chorus's runs can hold together: one configuration of the composed system (4 validators, all correct, one proposer) and one run meet (N-delivery), (L-eager), (L-instant), (S-clock), (S-timely) and every hypothesis on the configuration at once, and in that run every validator finalizes on the fast path and halts. Coda receives no input in it, so the seam premise holds in it for lack of an input ([QuantumCadence/QChorus/Witness.lean](QuantumCadence/QChorus/Witness.lean)) |
| `System.FallbackWitness.premises_satisfiable`, `run_terminates`, `run_eventually_halts`, `run_inputs_at`, `run_decides`, `run_finalizes`, `run_halts` | the premises of the composed system's timed results can hold together while Coda runs: one configuration (4 validators, one Byzantine, which is the one proposer) and one run meet (N-delivery), (L-eager), (L-instant), (S-clock), (S-timely), `System.CodaAdmissible` and every hypothesis on the configuration at once, and a correct validator inputs to Coda in it. The proposer's chunk reaches one validator only; the correct validators vote differently, take the fallback path, input `⊥` for the proposer to Coda at `D + 2Δ`, Coda decides it in its first view, and every correct validator finalizes the meta-block that excludes the proposer and halts. `System.termination` and `System.eventual_halting` are applied to it ([QuantumCadence/System/Witness.lean](QuantumCadence/System/Witness.lean)) |
| `Coda.Witness.unanimous_fast_premises_satisfiable`, `Coda.Witness.run_decides` | the premises of Coda's two-delay decision can hold together: one configuration (4 validators, one Byzantine) and one run of the Coda model meet every hypothesis and antecedent of `Coda.unanimous_fast` at once, and in that run every correct validator decides ([QuantumCadence/Coda/Witness.lean](QuantumCadence/Coda/Witness.lean)) |
| `Composed.Witness.premises_satisfiable`, `run_totality`, `run_liveness`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`, `recovery_applies` | the premises of the composed claims can hold together: one configuration (4 validators, `n = 3f+1`, `f = 1`, nobody Byzantine; one proposer per slot; `Δ = τ = 1`, `k = 2`, `Λ = 32`, `B = 33`, the least width with `Δ + Λ ≤ B·τ`) and one run of the composed system meet `Composed.Configured`, the parameter assumption, `Composed.Premises` and `Composed.LInstantTimely` at once, and Totality, Liveness, Recovery, Censorship resistance, its block form, bounded concurrency and the gate's two relies are applied to it, Recovery's antecedent holding from slot 32 on. It is a regular run: GST is 0, every slot is opened at its starting time and ends on the fast path, nobody declines, and Coda receives no input, so its part is admissible for lack of one ([QuantumCadence/Composed/Witness.lean](QuantumCadence/Composed/Witness.lean)) |
| `Composed.Witness.Fallback.premises_satisfiable`, `Composed.Witness.Fallback.run_bounded_halting` | the premises of bounded halting can hold together with Coda's bound in use: on the run of `System.FallbackWitness` (one slot, the correct validators input to Coda at `D + 2Δ`), the fallback part is admissible for Coda's bound at `k = 2` with a correct input, and `QChorus.bounded_halting` is applied to it ([QuantumCadence/Composed/Witness/Fallback.lean](QuantumCadence/Composed/Witness/Fallback.lean)) |
| `Composed.Witness.Stall.premises_satisfiable`, `run_stall`, `run_totality`, `run_liveness`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`, `recovery_appliesS` | the premises of the composed claims can hold together with a stall before GST in which correct validators decline: at the configuration of `Composed.Witness`, a run with GST 2 in which the clock passes slot 0's starting time with its opening enabled, every correct validator declines slot 0 through the glue's `on_deadline` at its deadline (before GST), halts in it while it has only declined, appends the empty meta-block, and is then opened by the gate and participates in it; from there on the run is the regular one. Totality, Liveness, Recovery, Censorship resistance, its block form, bounded concurrency and the gate's two relies are applied to it, Recovery's antecedent holding from slot 34 on ([QuantumCadence/Composed/WitnessStall.lean](QuantumCadence/Composed/WitnessStall.lean)) |
| `Composed.Witness.Backlog.premises_satisfiable`, `width_blocks`, `run_stalled`, `run_declined`, `declined_empty`, `run_catch_up`, `run_totality`, `run_liveness`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`, `recovery_appliesB` | the premises of the composed claims can hold together with a stall over the gate's full width before GST: at the configuration of `Composed.Witness`, a run with GST 36 in which slots 0–32 are each opened at their starting time and finalized on the fast path, but their `Finalized` messages, sent before GST, are delivered only at GST, so nobody halts in them or completes them before GST; at slot 33's starting time every correct validator has `B = 33` opened, uncompleted slots, the gate blocks slot 33, and bounded concurrency is reached with equality; slots 33, 34 and 35 are declined by every correct validator through `on_deadline` at their deadlines (two of them before GST), each ending empty, every correct validator halting in it while it has only declined; at GST every correct validator halts in and completes the 33 stalled slots and then opens, participates in and completes the three declined ones, all at the same clock reading; from there on the run is the regular one. Totality, Liveness, Recovery, Censorship resistance, its block form, bounded concurrency and the gate's two relies are applied to it, Recovery's antecedent holding from slot 68 on ([QuantumCadence/Composed/WitnessBacklog.lean](QuantumCadence/Composed/WitnessBacklog.lean)) |
| `Composed.Witness.Mixed.premises_satisfiable`, `run_participants`, `run_declines`, `run_mixed_votes`, `run_fallback_entries`, `run_late_openings`, `run_inputs`, `run_decided`, `run_halts_appends`, `cR_admissible`, `slotAdmissibleM`, `run_totality`, `run_liveness`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`, `recovery_appliesM` | the premises of the composed claims can hold together with a mixed slot and Coda running inside the composed system: at the configuration of `Composed.Witness`, a run with GST 4 in which the gate opens slot 0 at validators 0 and 3, who participate and vote for the root, while validators 1 and 2 decline it through `on_deadline` at `D_0 < GST`; the gate then opens slot 0 at them and they participate; validator 0 holds two votes for `⊥` and one positive vote, every validator forms the fallback entry `⊥`, inputs to Coda, whose view is entered before GST, and Coda decides; every validator halts and appends the empty meta-block for slot 0, and the later slots' appends wait for it. Coda's part of slot 0 is admissible for the bound with (T-bounded) and (L-rotation) at `k = 2`, so the fallback part of the slot's premises holds with a correct input. Totality, Liveness, Recovery, Censorship resistance, its block form, bounded concurrency and the gate's two relies are applied to it, Recovery's antecedent holding from slot 36 on ([QuantumCadence/Composed/WitnessMixed.lean](QuantumCadence/Composed/WitnessMixed.lean)) |
| `Composed.WitnessByz.premises_satisfiable`, `run_byz_sends`, `run_byz_counted`, `bslotAdmissible`, `blInstantTimely`, `borchAdmissible`, `bgEager`, `bgDecline`, `run_totality`, `run_liveness`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`, `recovery_applies` | the premises of the composed claims can hold together with a Byzantine validator that sends: the configuration of `Composed.Witness` at the quorum system with validator 3 Byzantine (`System.witnessQuorums`), and the regular run with validator 3's steps left out; in every slot every correct validator receives a vote, a path vote and a `Finalized` message of validator 3, which the model records nowhere (the receptions go through the disjunct for a Byzantine sender), and forms its fast entry, its fast-path threshold and its halt holding them. Validator 3 sends what a correct validator would; the proposer is correct; GST is 0, nobody declines and Coda receives no input. Totality, Liveness, Recovery, Censorship resistance, its block form, bounded concurrency and the gate's two relies are applied to it, Recovery's antecedent holding from slot 32 on ([QuantumCadence/Composed/WitnessByz.lean](QuantumCadence/Composed/WitnessByz.lean)) |
| `QChorus.WitnessDecline.Empty.premises_satisfiable`, `run_empty_termination`, `run_ends_empty`, `run_slot_totality` | the premises of empty termination can hold together: a run (4 validators, all correct) in which every validator declines at the deadline, the slot ends empty on the fast path and every validator halts ([QuantumCadence/QChorus/WitnessDecline.lean](QuantumCadence/QChorus/WitnessDecline.lean)) |
| `QChorus.WitnessDecline.DeclinedHalt.premises_satisfiable`, `run_declined_halts`, `run_finalize_after_halt`, `run_halting_totality`, `run_slot_totality` | the premises of halting totality and slot totality, the caller conditions included, can hold together: a run in which three validators finalize a non-empty meta-block on the fast path and the fourth, which only declined, finalizes it and halts through the halting gadget |
| `QChorus.WitnessBounded.DeclineParticipate.premises_satisfiable`, `run_decline_participate`, `run_bounded_halting`, `run_slot_halting`, `run_bounded_halting_temporal`; `QChorus.WitnessBounded.codaBoundedDecision` | the premises of bounded halting and slot halting can hold together, with Coda's bounded decision: a run in which a validator declines and then participates, and all four finalize on the fast path and halt. Nobody inputs to Coda in it, so the fallback part is admissible for the bound for lack of an input ([QuantumCadence/QChorus/WitnessBounded.lean](QuantumCadence/QChorus/WitnessBounded.lean)) |
| `QChorus.WitnessTimed.Empty.premises_satisfiable`, `run_empty_termination`, `run_bounds_reached`, `run_receives_live`, `run_slot_totality` | the premises of empty termination can hold together with time passing: a run (4 validators, all correct, `D = 1`, GST 2) in which every validator declines at the deadline, before GST, every message is received after GST at the end of its window by a recipient that has declined and not halted, the slot ends empty on the fast path, and both bounds of empty termination (`max(t, GST) + 2Δ` and `+ 3Δ`) are reached ([QuantumCadence/QChorus/WitnessTimed/Empty.lean](QuantumCadence/QChorus/WitnessTimed/Empty.lean)) |
| `QChorus.WitnessTimed.ThirdDelta.premises_satisfiable`, `run_slot_totality`, `run_third_delta_reached`, `run_validator3`, `run_not_owed` | the bound of slot totality is reached: a run (4 validators, validator 2 Byzantine, `D = 1`) in which two correct validators open the slot at its starting time and, with the Byzantine validator, finalize on the fast path and halt before `D`, and the fourth declines at `D`, echoes at `D + Δ` and halts at `D + 2Δ = t + 3Δ`; the votes and path votes it does not read are delivered through `VoteNotOwed` and `PathVoteNotOwed` ([QuantumCadence/QChorus/WitnessTimed/ThirdDelta.lean](QuantumCadence/QChorus/WitnessTimed/ThirdDelta.lean)) |
| `QChorus.WitnessTimed.Behind.premises_satisfiable`, `run_halting_totality`, `run_slot_totality`, `run_behind` | the premises of halting totality and slot totality can hold together with a validator that is behind: it declines at `D`, starts participating one `Δ` later, receives the votes then owed to it, and halts through the halting gadget with the others' meta-block, its vote staying the decline vote ([QuantumCadence/QChorus/WitnessTimed/Behind.lean](QuantumCadence/QChorus/WitnessTimed/Behind.lean)) |
| `QChorus.WitnessMixed.premises_satisfiable`, `run_bounded_halting`, `run_slot_halting`, `run_mixed`, `run_fallback_entry`, `run_declined_wait`, `run_inputs_at`, `run_halts`, `fbBounded`, `mcrun_admissible` | the premises of bounded halting and slot halting can hold together in the mixed case, with Coda running and the fallback part admissible for the bound with a correct input: a run (4 validators, one Byzantine, the one proposer) in which two correct validators decline, the third holds `2f` votes for `⊥` and one positive vote at `D + Δ` and forms a fallback entry, the declined ones participate at `D + 2Δ`, every correct validator inputs to Coda, and the slot ends through Coda; both theorems are applied (bounds 30 and 33) ([QuantumCadence/QChorus/WitnessMixed.lean](QuantumCadence/QChorus/WitnessMixed.lean)) |
| `QChorus.WitnessMixed.BeforeGst.premises_satisfiable`, `run_bounded_halting`, `run_slot_halting`, `run_view_before_gst`, `gcrun_boundedAdmissible` | the same run with GST at 4: Coda's view 0 is entered before GST under Quantum Chorus, and (T-bounded) holds with an instance; both theorems are applied (bounds 31 and 36) ([QuantumCadence/QChorus/WitnessMixed/BeforeGst.lean](QuantumCadence/QChorus/WitnessMixed/BeforeGst.lean)) |
| `QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable`, `run_slot_totality`, `run_halting_totality`, `run_behind` | the caller condition of slot totality that nobody starts before `D − Δ` holds as a real condition: a run (4 validators, all correct, `D = 2`, `Δ = 1`) whose clock starts at 0, before the starting time 1, in which three validators open the slot exactly at the starting time, finalize on the fast path and halt before `D`, and the fourth declines at `D` and participates one `Δ` later; slot totality and halting totality are applied (bound 4) ([QuantumCadence/QChorus/WitnessExtra/NoEarlyStart.lean](QuantumCadence/QChorus/WitnessExtra/NoEarlyStart.lean)) |
| `QChorus.WitnessExtra.ByzVote.premises_satisfiable`, `run_empty_termination`, `run_slot_totality`, `run_byz_vote`, `run_no_fallback` | a Byzantine positive vote in a declined slot: a run (4 validators, validator 3 Byzantine, GST 2) in which the three correct validators decline at `D`, before GST, and each receives the Byzantine validator's vote for the root while declined; no fallback step is ever enabled, and the slot ends empty on the fast path within the bounds of empty termination ([QuantumCadence/QChorus/WitnessExtra/ByzVote.lean](QuantumCadence/QChorus/WitnessExtra/ByzVote.lean)) |
| `QChorus.WitnessExtra.LateChunk.premises_satisfiable`, `run_halting_totality`, `run_slot_totality`, `run_late_chunk`, `run_chunk_closed` | a validator that declines and then participates acts as a participant: at `D` it declines, participates, receives the proposer's chunk (its vote stays the decline vote), forms the fast entry for the root, sends its path vote and halts; after `D` no chunk is received, so this is the only shape in which a validator that declined holds a chunk. Halting totality and slot totality are applied ([QuantumCadence/QChorus/WitnessExtra/LateChunk.lean](QuantumCadence/QChorus/WitnessExtra/LateChunk.lean)) |
| `Coda.LatencyWitness.bounded_decision_premises_satisfiable`, `runG_boundedAdmissible`, `runG_bounded_decision`, `runG_contract_boundedAdmissible`, `runG_instance_boundedAdmissible` | the premises of Coda's latency constant, (T-bounded) included, can hold together in a run in which view 1 is entered before GST and its timers expire within `GST + 5Δ`; the run is admissible for the bound of Coda's contract instance at `k = 2`. Every correct validator decides at clock 0 in it, so it shows the premises consistent, not the bound tight ([QuantumCadence/Coda/Witness/Latency.lean](QuantumCadence/Coda/Witness/Latency.lean)) |
| `Coda.ViewChangeWitness.run_admissible`, `run_boundedAdmissible`, `run_termination`, `run_termination_gst`, `run_bounded_decision`, `run_view_change`, `run_instance_boundedAdmissible`, `runG_boundedAdmissible`, `runG_byzantine_view_before_gst`, `runG_termination_gst`, `runG_vstar`, `runG_bounded_decision` | the premises of Coda's termination and latency constant can hold together in a run with view changes: one configuration (4 validators, validator 3 Byzantine; view 1 without a leader, view 2 led by validator 3, every later view by validator 0, so (L-rotation) holds at `k = 3`) and a run in which the correct validators' inputs differ, view 1 ends without a decision, the Byzantine leader of view 2 sends no proposal, and every correct validator decides in view 3, which is `V*`, within `τ(V*) + 5Δ`. `Coda.termination` and `Coda.bounded_decision` are applied to it; the same run with GST 10, in which views 1 and 2 are entered before GST and their timers expire within `GST + 5Δ`, is admissible for the bound as well. The latency bound is met with slack: the run walks two views, not `k` ([QuantumCadence/Coda/Witness/ViewChange.lean](QuantumCadence/Coda/Witness/ViewChange.lean)) |
| `Gate.Witness.premises_satisfiable`, `Gate.Witness.recovery_applies`; `Gate.run_premises_satisfiable`, `Gate.admissible_exists` | the premises of the gate's timed claims, (R-tot) and (R-fin) included, can hold together: the eager run of the gate (every opening as soon as its condition holds) meets them from every initial state, and one configuration (4 validators, one Byzantine, `B = 2`) has such a run to which Recovery applies ([QuantumCadence/Gate/Witness.lean](QuantumCadence/Gate/Witness.lean)) |
| `Gate.WitnessStall.premises_satisfiable`, `stall_blocks`, `stall_delays`, `slow_before_gst`, `laggard`, `run_boundedness`, `run_totality`, `run_completion`, `run_recovery`, `recovery_applies` | the premises of the gate's timed claims can hold together in a run that is not eager (the configuration above, GST 12): before GST the clock passes a correct validator's enabled opening, every completion is withheld until GST, and at slot 2's starting time every correct validator has `B = 2` opened, uncompleted slots, so the gate blocks slot 2 and nobody opens it by its start; validator 2 lags, completing slot 0 and opening slot 2 at `GST + d`, after the others. Boundedness, totality, completion and Recovery are applied to it, Recovery's antecedent holding from slot 5 on ([QuantumCadence/Gate/WitnessStall.lean](QuantumCadence/Gate/WitnessStall.lean)) |
| `Batching.batching`, `Batching.encodes_of_extending`, `Batching.premises_satisfiable` | range messages are an encoding: over a network that delivers a wire message alive throughout `[τ, max(τ, GST) + Δ]` within that window, a per-slot message encoded by wire messages (`Batching.Encodes`; a wire message stands only for messages already sent, and from a message's send on some one wire message covering it is alive throughout every window, `Encodes.covered`) arrives no earlier than it is sent and in every such window from its send on; ranges extended as deadlines pass, and kept alive, are such an encoding ([QuantumCadence/Batching.lean](QuantumCadence/Batching.lean)) |
| `QuantumCadence.IdealFallback.boundedAdmissible_exists` | the contract's runs admissible for the bound exist at the ideal fallback consensus |
| `QChorus.Concrete.quorumCounts_halfFaulty`, `QChorus.Concrete.fewFaults_halfFaulty`, `QChorus.Concrete.correctQuorumExists_gen` | the hypotheses on the quorum system that the timed results take hold at the concrete quorum system: with `3f+1` validators, `⌊f/2⌋` of them Byzantine, thresholds are counts (`2f+1`, `f+1`); and for every `n ≥ 3f+1` with at most `f` Byzantine, the correct validators contain a supermajority |

## The trust base, re-derived

Each pin below is a `#guard_msgs` guard around Lean's own `#print axioms`:
the build fails unless the result depends on exactly the axioms listed,
which are `propext`, `Classical.choice` and `Quot.sound`, the three standard
axioms of Lean's classical logic, or two of them. In particular no
`sorryAx` (an admitted proof) and no axiom of this project. The same pins are at each result's own site.

The pins say that each proof is complete and kernel-checked. They do not say
that the statement is the right one: that the models formalize the protocol
and that the premises are sound is what the four items above are read for.
-/

/--
info: 'System.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.agreement

/--
info: 'System.finalize_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.finalize_once

/--
info: 'System.speculation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.speculation

/--
info: 'System.inclusion_if_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.inclusion_if_recorded

/--
info: 'System.gadget_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.gadget_run

/--
info: 'System.gadget_backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.gadget_backed

/--
info: 'System.finalized_available' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.finalized_available

/--
info: 'System.evidence_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.evidence_sound

/--
info: 'System.one_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_vote

/--
info: 'System.one_pathvote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_pathvote

/--
info: 'System.one_finalized_msg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_finalized_msg

/--
info: 'System.one_chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_chunk

/--
info: 'System.witness_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.witness_reachable

/--
info: 'System.vectorsExist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.vectorsExist

/--
info: 'System.fbAcceptsInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.fbAcceptsInputs

/--
info: 'System.fb_input_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.fb_input_enabled

/--
info: 'System.halt_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.halt_enabled

/--
info: 'System.assumptions_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.assumptions_iff

/--
info: 'System.proposal_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.proposal_inclusion

/--
info: 'System.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.termination

/--
info: 'System.eventual_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.eventual_halting

/--
info: 'System.halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.halting_by

/--
info: 'System.accountability_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.accountability_half

/--
info: 'System.accountability_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.accountability_f

/--
info: 'System.finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.finalize_after_halt

/--
info: 'System.halting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.halting_bound

/--
info: 'System.codaAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.codaAdmissible_iff

/--
info: 'QChorus.reachable_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_agreement

/--
info: 'QChorus.reachable_finalize_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_finalize_once

/--
info: 'QChorus.reachable_speculation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_speculation

/--
info: 'QChorus.reachable_inclusion_if_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_inclusion_if_recorded

/--
info: 'QChorus.reachable_gadget_backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_gadget_backed

/--
info: 'QChorus.reachable_fin_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_fin_fast

/--
info: 'QChorus.reachable_fastq_backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_fastq_backed

/--
info: 'QChorus.reachable_fin_fb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_fin_fb

/--
info: 'QChorus.reachable_finalized_available' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_finalized_available

/--
info: 'QChorus.reachable_avail_held' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_avail_held

/--
info: 'QChorus.reachable_evidence_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_evidence_sound

/--
info: 'QChorus.reachable_one_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_one_vote

/--
info: 'QChorus.reachable_one_pathvote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_one_pathvote

/--
info: 'QChorus.reachable_one_finalized_msg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_one_finalized_msg

/--
info: 'QChorus.reachable_one_chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_one_chunk

/--
info: 'QChorus.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.invariants_of_reachable

/--
info: 'QChorus.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.termination

/--
info: 'QChorus.eventual_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.eventual_halting

/--
info: 'QChorus.halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting

/--
info: 'QChorus.accountability_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.accountability_f

/--
info: 'QChorus.proposal_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.proposal_inclusion

/--
info: 'QChorus.accountability_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.accountability_half

/--
info: 'QChorus.finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.finalize_after_halt

/--
info: 'QChorus.halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting_by

/--
info: 'QChorus.halting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting_bound

/--
info: 'QChorus.eager_fires_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.eager_fires_once

/--
info: 'QChorus.Concrete.quorumCounts_halfFaulty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Concrete.quorumCounts_halfFaulty

/--
info: 'QChorus.Concrete.fewFaults_halfFaulty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Concrete.fewFaults_halfFaulty

/--
info: 'QChorus.Concrete.correctQuorumExists_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Concrete.correctQuorumExists_gen

/--
info: 'QChorus.Witness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Witness.premises_satisfiable

/--
info: 'QChorus.Witness.run_finalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Witness.run_finalizes

/--
info: 'QChorus.Witness.run_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Witness.run_halts

/--
info: 'Coda.reachable_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.reachable_agreement

/--
info: 'Coda.strong_unanimity_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.strong_unanimity_contract

/--
info: 'Coda.obligation_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.obligation_contract

/--
info: 'Coda.reachable_one_prepare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.reachable_one_prepare

/--
info: 'Coda.reachable_one_vote1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.reachable_one_vote1

/--
info: 'Coda.reachable_one_vote2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.reachable_one_vote2

/--
info: 'Coda.reachable_echo_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.reachable_echo_admissible

/--
info: 'Coda.fallbackConsensusSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusSafety

/--
info: 'Coda.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.invariants_of_reachable

/--
info: 'Coda.message_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.message_complexity

/--
info: 'Coda.echoes_per_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.echoes_per_view

/--
info: 'Coda.vc_rule_by_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.vc_rule_by_counts

/--
info: 'Coda.one_accepted_vote2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.one_accepted_vote2

/--
info: 'Coda.termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.termination_gst

/--
info: 'Coda.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.termination

/--
info: 'Coda.eventual_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.eventual_termination

/--
info: 'Coda.unanimous_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.unanimous_fast

/--
info: 'Coda.fallbackConsensusTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusTemporal

/--
info: 'Coda.fallbackConsensusFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusFull

/--
info: 'Coda.fallbackConsensusFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusFull_toSafety

/--
info: 'System.FallbackWitness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.FallbackWitness.premises_satisfiable

/--
info: 'System.FallbackWitness.run_terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.FallbackWitness.run_terminates

/--
info: 'System.FallbackWitness.run_eventually_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.FallbackWitness.run_eventually_halts

/--
info: 'System.FallbackWitness.run_inputs_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.FallbackWitness.run_inputs_at

/--
info: 'System.FallbackWitness.run_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.FallbackWitness.run_decides

/--
info: 'System.FallbackWitness.run_finalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.FallbackWitness.run_finalizes

/--
info: 'System.FallbackWitness.run_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.FallbackWitness.run_halts

/--
info: 'Coda.Witness.unanimous_fast_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.Witness.unanimous_fast_premises_satisfiable

/--
info: 'Coda.Witness.run_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.Witness.run_decides

/--
info: 'Coda.TerminationWitness.termination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.termination_premises_satisfiable

/--
info: 'Coda.TerminationWitness.run_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_decides

/--
info: 'Coda.TerminationWitness.run_never_stops' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_never_stops

/--
info: 'Coda.TerminationWitness.run_enters_every_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_enters_every_view

/--
info: 'Coda.TerminationWitness.run_contract_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.run_contract_admissible

/--
info: 'Coda.TerminationWitness.runG_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.TerminationWitness.runG_admissible

/--
info: 'Coda.eager_fires_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.eager_fires_once

/--
info: 'Coda.input_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.input_enabled

/--
info: 'Coda.stop_enabled'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.stop_enabled'

/--
info: 'QuantumCadence.Encoding.check_succeeds_iff_good' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.Encoding.check_succeeds_iff_good

/--
info: 'QuantumCadence.Encoding.check_independent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.Encoding.check_independent

/--
info: 'QuantumCadence.IdealFallback.idealFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.IdealFallback.idealFull

/--
info: 'System.PaperSetting.supermajority_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.supermajority_iff

/--
info: 'System.PaperSetting.greater_than_third_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.greater_than_third_iff

/--
info: 'System.PaperSetting.member_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.member_iff

/--
info: 'System.PaperSetting.correct_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.correct_iff

/--
info: 'System.PaperSetting.byz_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.byz_bound_iff

/--
info: 'System.PaperSetting.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.agreement

/--
info: 'System.PaperSetting.finalize_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.finalize_once

/--
info: 'System.PaperSetting.speculation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.speculation

/--
info: 'System.PaperSetting.inclusion_if_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.inclusion_if_recorded

/--
info: 'System.PaperSetting.gadget_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.gadget_run

/--
info: 'System.PaperSetting.gadget_backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.gadget_backed

/--
info: 'System.PaperSetting.finalized_available' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.finalized_available

/--
info: 'System.PaperSetting.evidence_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.evidence_sound

/--
info: 'System.PaperSetting.one_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_vote

/--
info: 'System.PaperSetting.one_pathvote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_pathvote

/--
info: 'System.PaperSetting.one_finalized_msg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_finalized_msg

/--
info: 'System.PaperSetting.one_chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_chunk

/--
info: 'System.PaperSetting.proposal_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.proposal_inclusion

/--
info: 'System.PaperSetting.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.termination

/--
info: 'System.PaperSetting.eventual_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.eventual_halting

/--
info: 'System.PaperSetting.halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.halting_by

/--
info: 'System.PaperSetting.accountability_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.accountability_half

/--
info: 'System.PaperSetting.accountability_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.accountability_f

/--
info: 'System.PaperSetting.finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.finalize_after_halt

/--
info: 'System.PaperSetting.halting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.halting_bound

/--
info: 'Composed.system_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_positional_log_safety

/--
info: 'Composed.system_log_gapless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_log_gapless

/--
info: 'Composed.system_exists_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_exists_log

/--
info: 'Composed.system_run_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_run_positional_log_safety

/--
info: 'Composed.system_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_positional_block_safety

/--
info: 'Composed.block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.block_number_agree

/--
info: 'Composed.system_run_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_run_positional_block_safety

/--
info: 'Composed.run_block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.run_block_number_agree

/--
info: 'Composed.isBlock_iff_fent' does not depend on any axioms
-/
#guard_msgs in
#print axioms Composed.isBlock_iff_fent

/--
info: 'Composed.bounded_concurrency_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.bounded_concurrency_state

/--
info: 'Composed.bounded_concurrency_state_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.bounded_concurrency_state_nat

/--
info: 'Composed.boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.boundedConcurrency

/--
info: 'Composed.exists_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.exists_reachable

/--
info: 'Composed.witness_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.witness_reachable

/--
info: 'Glue.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.invariants_of_reachable

/--
info: 'Gate.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.invariants_of_reachable

/--
info: 'Glue.positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.positional_log_safety

/--
info: 'Gate.orchestratorSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.orchestratorSafety

/--
info: 'QChorus.slotConsensusSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slotConsensusSafety

/--
info: 'Composed.totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.totality

/--
info: 'Composed.liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.liveness

/--
info: 'Composed.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.recovery

/--
info: 'Composed.censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.censorship

/--
info: 'Composed.block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.block_censorship

/--
info: 'Composed.caller_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.caller_totality

/--
info: 'Composed.caller_finalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.caller_finalization

/--
info: 'Composed.decline_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.decline_window

/--
info: 'Composed.run_declined_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.run_declined_step

/--
info: 'Composed.decline_votes_delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.decline_votes_delivered

/--
info: 'Gate.boundedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.boundedness

/--
info: 'Gate.totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.totality

/--
info: 'Gate.totality_eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.totality_eventual

/--
info: 'Gate.completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.completion

/--
info: 'Gate.opened_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.opened_by

/--
info: 'Gate.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.recovery

/--
info: 'Gate.eager_fires_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.eager_fires_once

/--
info: 'Gate.gateFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateFull

/--
info: 'Gate.gateFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateFull_toSafety

/--
info: 'QChorus.reachable_silent_unless_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_silent_unless_active

/--
info: 'QChorus.reachable_nonpart_no_fallback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_nonpart_no_fallback

/--
info: 'QChorus.reachable_declined_vote_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_declined_vote_empty

/--
info: 'QChorus.reachable_nonpart_empty_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_nonpart_empty_only

/--
info: 'QChorus.reachable_nonpart_finalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_nonpart_finalized

/--
info: 'QChorus.reachable_exclusion_if_unvoted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_exclusion_if_unvoted

/--
info: 'QChorus.reachable_halted_holds_quorum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.reachable_halted_holds_quorum

/--
info: 'QChorus.finalized_quorum_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.finalized_quorum_sound

/--
info: 'QChorus.held_quorum_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.held_quorum_sound

/--
info: 'QChorus.halted_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halted_certificate

/--
info: 'QChorus.slotConsensusTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slotConsensusTemporal

/--
info: 'QChorus.slotConsensusFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slotConsensusFull_toSafety

/--
info: 'QChorus.halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting_totality

/--
info: 'QChorus.empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.empty_termination

/--
info: 'QChorus.slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slot_totality

/--
info: 'QChorus.bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.bounded_halting

/--
info: 'QChorus.bounded_halting_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.bounded_halting_temporal

/--
info: 'QChorus.slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slot_halting

/--
info: 'QChorus.slot_halting_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slot_halting_temporal

/--
info: 'Coda.bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.bounded_decision

/--
info: 'Coda.bounded_decision_timed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.bounded_decision_timed

/--
info: 'Coda.fallbackConsensusTemporal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusTemporal_bound

/--
info: 'Coda.timedBoundedAdmissible_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.timedBoundedAdmissible_admissible

/--
info: 'QChorus.WitnessDecline.Empty.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.premises_satisfiable

/--
info: 'QChorus.WitnessDecline.Empty.run_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.run_empty_termination

/--
info: 'QChorus.WitnessDecline.Empty.run_ends_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.run_ends_empty

/--
info: 'QChorus.WitnessDecline.Empty.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.Empty.run_slot_totality

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.premises_satisfiable

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_declined_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_declined_halts

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_finalize_after_halt

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_halting_totality

/--
info: 'QChorus.WitnessDecline.DeclinedHalt.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessDecline.DeclinedHalt.run_slot_totality

/--
info: 'QChorus.WitnessBounded.codaBoundedDecision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.codaBoundedDecision

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.premises_satisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.premises_satisfiable

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_decline_participate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_decline_participate

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_slot_halting

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting_temporal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting_temporal

/--
info: 'Coda.LatencyWitness.bounded_decision_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.bounded_decision_premises_satisfiable

/--
info: 'Coda.LatencyWitness.runG_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_boundedAdmissible

/--
info: 'Coda.LatencyWitness.runG_bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_bounded_decision

/--
info: 'Coda.LatencyWitness.runG_contract_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_contract_boundedAdmissible

/--
info: 'Coda.LatencyWitness.runG_instance_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.LatencyWitness.runG_instance_boundedAdmissible

/--
info: 'Gate.Witness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.Witness.premises_satisfiable

/--
info: 'Gate.Witness.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.Witness.recovery_applies

/--
info: 'Gate.run_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.run_premises_satisfiable

/--
info: 'Gate.admissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.admissible_exists

/--
info: 'Batching.batching' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Batching.batching

/--
info: 'Batching.encodes_of_extending' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Batching.encodes_of_extending

/--
info: 'Batching.premises_satisfiable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Batching.premises_satisfiable

/--
info: 'QuantumCadence.IdealFallback.boundedAdmissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.IdealFallback.boundedAdmissible_exists

/--
info: 'Composed.Witness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.premises_satisfiable

/--
info: 'Composed.Witness.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_totality

/--
info: 'Composed.Witness.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_liveness

/--
info: 'Composed.Witness.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_recovery

/--
info: 'Composed.Witness.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_censorship

/--
info: 'Composed.Witness.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_block_censorship

/--
info: 'Composed.Witness.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_boundedConcurrency

/--
info: 'Composed.Witness.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_callerTotality

/--
info: 'Composed.Witness.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_callerFinalization

/--
info: 'Composed.Witness.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.recovery_applies

/--
info: 'Composed.Witness.Fallback.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Fallback.premises_satisfiable

/--
info: 'Composed.Witness.Fallback.run_bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Fallback.run_bounded_halting

/--
info: 'Composed.Witness.Stall.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.premises_satisfiable

/--
info: 'Composed.Witness.Stall.run_stall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_stall

/--
info: 'Composed.Witness.Stall.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_liveness

/--
info: 'Composed.Witness.Stall.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_totality

/--
info: 'Composed.Witness.Stall.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_recovery

/--
info: 'Composed.Witness.Stall.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_censorship

/--
info: 'Composed.Witness.Stall.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_block_censorship

/--
info: 'Composed.Witness.Stall.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_boundedConcurrency

/--
info: 'Composed.Witness.Stall.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_callerTotality

/--
info: 'Composed.Witness.Stall.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_callerFinalization

/--
info: 'Composed.Witness.Stall.recovery_appliesS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.recovery_appliesS

/--
info: 'Gate.WitnessStall.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.premises_satisfiable

/--
info: 'Gate.WitnessStall.stall_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.stall_blocks

/--
info: 'Gate.WitnessStall.stall_delays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.stall_delays

/--
info: 'Gate.WitnessStall.slow_before_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.slow_before_gst

/--
info: 'Gate.WitnessStall.laggard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.laggard

/--
info: 'Gate.WitnessStall.run_boundedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_boundedness

/--
info: 'Gate.WitnessStall.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_totality

/--
info: 'Gate.WitnessStall.run_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_completion

/--
info: 'Gate.WitnessStall.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_recovery

/--
info: 'Gate.WitnessStall.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.recovery_applies

/--
info: 'QChorus.WitnessMixed.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.premises_satisfiable

/--
info: 'QChorus.WitnessMixed.run_bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_bounded_halting

/--
info: 'QChorus.WitnessMixed.run_slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_slot_halting

/--
info: 'QChorus.WitnessMixed.run_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_mixed

/--
info: 'QChorus.WitnessMixed.run_fallback_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_fallback_entry

/--
info: 'QChorus.WitnessMixed.run_declined_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_declined_wait

/--
info: 'QChorus.WitnessMixed.run_inputs_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_inputs_at

/--
info: 'QChorus.WitnessMixed.run_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_halts

/--
info: 'QChorus.WitnessMixed.fbBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.fbBounded

/--
info: 'QChorus.WitnessMixed.mcrun_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.mcrun_admissible

/--
info: 'QChorus.WitnessMixed.BeforeGst.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.premises_satisfiable

/--
info: 'QChorus.WitnessMixed.BeforeGst.run_bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.run_bounded_halting

/--
info: 'QChorus.WitnessMixed.BeforeGst.run_slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.run_slot_halting

/--
info: 'QChorus.WitnessMixed.BeforeGst.gcrun_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.gcrun_boundedAdmissible

/--
info: 'QChorus.WitnessMixed.BeforeGst.run_view_before_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.run_view_before_gst

/--
info: 'QChorus.WitnessTimed.Empty.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.premises_satisfiable

/--
info: 'QChorus.WitnessTimed.Empty.run_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_empty_termination

/--
info: 'QChorus.WitnessTimed.Empty.run_bounds_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_bounds_reached

/--
info: 'QChorus.WitnessTimed.Empty.run_receives_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_receives_live

/--
info: 'QChorus.WitnessTimed.Empty.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Empty.run_slot_totality

/--
info: 'QChorus.WitnessTimed.ThirdDelta.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.premises_satisfiable

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_slot_totality

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_third_delta_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_third_delta_reached

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_validator3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_validator3

/--
info: 'QChorus.WitnessTimed.ThirdDelta.run_not_owed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.ThirdDelta.run_not_owed

/--
info: 'QChorus.WitnessTimed.Behind.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.premises_satisfiable

/--
info: 'QChorus.WitnessTimed.Behind.run_halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.run_halting_totality

/--
info: 'QChorus.WitnessTimed.Behind.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.run_slot_totality

/--
info: 'QChorus.WitnessTimed.Behind.run_behind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessTimed.Behind.run_behind

/--
info: 'QChorus.timely_none_declines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.timely_none_declines

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.run_slot_totality

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.run_halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.run_halting_totality

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.run_behind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.run_behind

/--
info: 'QChorus.WitnessExtra.ByzVote.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.premises_satisfiable

/--
info: 'QChorus.WitnessExtra.ByzVote.run_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_empty_termination

/--
info: 'QChorus.WitnessExtra.ByzVote.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_slot_totality

/--
info: 'QChorus.WitnessExtra.ByzVote.run_byz_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_byz_vote

/--
info: 'QChorus.WitnessExtra.ByzVote.run_no_fallback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.ByzVote.run_no_fallback

/--
info: 'QChorus.WitnessExtra.LateChunk.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.LateChunk.premises_satisfiable

/--
info: 'QChorus.WitnessExtra.LateChunk.run_halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.LateChunk.run_halting_totality

/--
info: 'QChorus.WitnessExtra.LateChunk.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.LateChunk.run_slot_totality

/--
info: 'QChorus.WitnessExtra.LateChunk.run_late_chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.LateChunk.run_late_chunk

/--
info: 'QChorus.WitnessExtra.LateChunk.run_chunk_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.LateChunk.run_chunk_closed

/--
info: 'Coda.ViewChangeWitness.run_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_admissible

/--
info: 'Coda.ViewChangeWitness.run_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_boundedAdmissible

/--
info: 'Coda.ViewChangeWitness.run_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_termination

/--
info: 'Coda.ViewChangeWitness.run_termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_termination_gst

/--
info: 'Coda.ViewChangeWitness.run_bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_bounded_decision

/--
info: 'Coda.ViewChangeWitness.run_view_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_view_change

/--
info: 'Coda.ViewChangeWitness.run_instance_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_instance_boundedAdmissible

/--
info: 'Coda.ViewChangeWitness.runG_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_boundedAdmissible

/--
info: 'Coda.ViewChangeWitness.runG_byzantine_view_before_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_byzantine_view_before_gst

/--
info: 'Coda.ViewChangeWitness.runG_termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_termination_gst

/--
info: 'Coda.ViewChangeWitness.runG_vstar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_vstar

/--
info: 'Coda.ViewChangeWitness.runG_bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_bounded_decision

/--
info: 'Composed.Witness.Backlog.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.premises_satisfiable

/--
info: 'Composed.Witness.Backlog.width_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.width_blocks

/--
info: 'Composed.Witness.Backlog.run_stalled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_stalled

/--
info: 'Composed.Witness.Backlog.run_declined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_declined

/--
info: 'Composed.Witness.Backlog.declined_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.declined_empty

/--
info: 'Composed.Witness.Backlog.run_catch_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_catch_up

/--
info: 'Composed.Witness.Backlog.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_totality

/--
info: 'Composed.Witness.Backlog.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_liveness

/--
info: 'Composed.Witness.Backlog.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_recovery

/--
info: 'Composed.Witness.Backlog.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_censorship

/--
info: 'Composed.Witness.Backlog.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_block_censorship

/--
info: 'Composed.Witness.Backlog.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_boundedConcurrency

/--
info: 'Composed.Witness.Backlog.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_callerTotality

/--
info: 'Composed.Witness.Backlog.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_callerFinalization

/--
info: 'Composed.Witness.Backlog.recovery_appliesB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.recovery_appliesB

/--
info: 'Composed.Witness.Mixed.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.premises_satisfiable

/--
info: 'Composed.Witness.Mixed.run_participants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_participants

/--
info: 'Composed.Witness.Mixed.run_declines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_declines

/--
info: 'Composed.Witness.Mixed.run_mixed_votes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_mixed_votes

/--
info: 'Composed.Witness.Mixed.run_fallback_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_fallback_entries

/--
info: 'Composed.Witness.Mixed.run_late_openings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_late_openings

/--
info: 'Composed.Witness.Mixed.run_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_inputs

/--
info: 'Composed.Witness.Mixed.run_decided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_decided

/--
info: 'Composed.Witness.Mixed.run_halts_appends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_halts_appends

/--
info: 'Composed.Witness.Mixed.cR_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.cR_admissible

/--
info: 'Composed.Witness.Mixed.slotAdmissibleM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.slotAdmissibleM

/--
info: 'Composed.Witness.Mixed.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_totality

/--
info: 'Composed.Witness.Mixed.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_liveness

/--
info: 'Composed.Witness.Mixed.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_recovery

/--
info: 'Composed.Witness.Mixed.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_censorship

/--
info: 'Composed.Witness.Mixed.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_block_censorship

/--
info: 'Composed.Witness.Mixed.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_boundedConcurrency

/--
info: 'Composed.Witness.Mixed.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_callerTotality

/--
info: 'Composed.Witness.Mixed.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_callerFinalization

/--
info: 'Composed.Witness.Mixed.recovery_appliesM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.recovery_appliesM

/--
info: 'Composed.WitnessByz.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.premises_satisfiable

/--
info: 'Composed.WitnessByz.run_byz_sends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_byz_sends

/--
info: 'Composed.WitnessByz.run_byz_counted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_byz_counted

/--
info: 'Composed.WitnessByz.bslotAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.bslotAdmissible

/--
info: 'Composed.WitnessByz.blInstantTimely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.blInstantTimely

/--
info: 'Composed.WitnessByz.borchAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.borchAdmissible

/--
info: 'Composed.WitnessByz.bgEager' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.bgEager

/--
info: 'Composed.WitnessByz.bgDecline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.bgDecline

/--
info: 'Composed.WitnessByz.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_totality

/--
info: 'Composed.WitnessByz.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_liveness

/--
info: 'Composed.WitnessByz.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_recovery

/--
info: 'Composed.WitnessByz.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_censorship

/--
info: 'Composed.WitnessByz.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_block_censorship

/--
info: 'Composed.WitnessByz.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_boundedConcurrency

/--
info: 'Composed.WitnessByz.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_callerTotality

/--
info: 'Composed.WitnessByz.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_callerFinalization

/--
info: 'Composed.WitnessByz.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.recovery_applies
