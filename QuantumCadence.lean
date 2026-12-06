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

/-! # Quantum Cadence — machine-checked verification: the index

This page lists every end result of the development with the paper's
statement it formalizes, and repeats its axiom pin. It imports every module
that holds a result, so building it checks all of them.

## What an auditor reads

1. **The models**: [QuantumCadence/QChorus.lean](QuantumCadence/QChorus.lean)
   (Algorithm 1 (`alg:qv1`)) and
   [QuantumCadence/Coda.lean](QuantumCadence/Coda.lean)
   (Algorithm 2 (`alg:fallback`)). Each is a transition system of correct
   validators and the network; the actions are the paper's handlers, and the
   `safety` declarations after them are the paper's safety claims. The
   first part of [QuantumCadence/System.lean](QuantumCadence/System.lean)
   (the sorts, `Config`, `Config.Valid`, the observables) says how the two
   are put together.
2. **The contract** between the slot consensus and its fallback consensus:
   [QuantumCadence/Interfaces.lean](QuantumCadence/Interfaces.lean).
3. **The premises of the timed results**:
   [QuantumCadence/Coda/Schedule.lean](QuantumCadence/Coda/Schedule.lean)
   and
   [QuantumCadence/QChorus/Schedule.lean](QuantumCadence/QChorus/Schedule.lean),
   one named definition per sentence of the paper's model (Section 3
   (`sec:model`)). [docs/Premises.md](docs/Premises.md) lists them on one
   page, with the hypotheses on the configuration.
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

### The composed system: Quantum Chorus running Coda — safety

[QuantumCadence/System.lean](QuantumCadence/System.lean) plugs Coda into
Quantum Chorus. Each result holds in every reachable state of the composed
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
| Algorithm 1, line 70 (`ln:qv:input`); Algorithm 1, line 76 (`ln:qv:halt`) | `System.fb_input_enabled`, `System.halt_enabled` | the model is not narrower than the paper where Quantum Chorus hands over to Coda: the input of the adopted meta-block and the halt are enabled exactly where the paper's own conditions hold, Coda never refuses them |
| — | `System.vectorsExist`, `System.fbAcceptsInputs` | two hypotheses of the timed results hold at this instance: the vectors the handlers build exist, and Coda accepts its inputs |

### The composed system: Quantum Chorus running Coda — timed results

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
| Lemma 3 (`lem:qv:censorship`) | `System.proposal_inclusion` | in a timely slot, every correct proposer has sent its chunks to all validators under one root `v ≠ ⊥`, and every meta-block finalized by a correct validator has `v` for it | (S-timely), (S-clock), (L-instant) | none |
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
below). It is a premise about the run and is not derived from premises
stated on the composed run. Two runs of the composed system, under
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
| Lemma 3 (`lem:qv:censorship`) | `QChorus.proposal_inclusion` | in a timely slot, every correct proposer has sent its chunks to all validators under one root `v ≠ ⊥`, and every meta-block finalized by a correct validator has `v` for it | (S-timely), (S-clock), (L-instant); no hypothesis on the configuration | `ProposalInclusionClaim` |
| Lemma 4 (`lem:qv:termination`) | `QChorus.termination` | if every correct validator participates, every correct validator finalizes | (N-delivery), (L-eager), (S-clock), `FbAdmissible`; finitely many validators; a supermajority of correct validators; the vectors exist; the fallback consensus accepts its inputs; `0 < Δ` | `TerminationClaim` |
| Lemma 5 (`lem:qv:eventualhalting`) | `QChorus.halting` (`QChorus.eventual_halting`, `QChorus.halting_by`) | if every correct validator participates, every correct validator halts; and if every correct validator has finalized by `T`, every correct validator has halted by `max(T, GST) + Δ` | first part: those of Lemma 4; second part: (N-delivery), (L-eager); finitely many validators; a supermajority of correct validators; the fallback consensus accepts a stop; `0 < Δ` | `HaltingClaim` |
| Lemma 7 (`lem:qv:acc-half`) | `QChorus.accountability_half` | in a timely slot with `n = 3f+1` validators of which at most `⌊f/2⌋` are Byzantine, if some correct validator has not finalized by `D + 2Δ`, there is a proposer for which correct validators hold two of its chunks under different roots, or hold one of its chunks and votes negative for it from at least `⌊f/2⌋ + 1` validators | (S-timely), (N-delivery), (L-eager), (L-instant), (S-clock); thresholds are counts at `n = 3f+1` (`QuorumCounts f`); at most `⌊f/2⌋` Byzantine (`FewFaults f`); the deadlines are `D`, `D+Δ`, `D+2Δ`; the vectors exist; `0 < Δ` | `AccountabilityHalfClaim` |
| Lemma 8 (`lem:qv:acc-f`) | `QChorus.accountability_f` | in a timely slot, if some correct validator has not finalized by `D + 4Δ`, there is a proposer for which some correct validator holds path votes with a fallback entry from a supermajority, or for which two correct validators hold two votes of one validator that differ | (S-timely), (N-delivery), (L-eager), (S-clock), `FbAdmissible`; the deadlines are `D`, `D+Δ`, `D+2Δ`; finitely many validators; a supermajority of correct validators; the vectors exist; the fallback consensus accepts its inputs; `0 < Δ` | `AccountabilityFClaim` |
| Claim 2 (`clm:qv:halting`) | `QChorus.finalize_after_halt` | if a correct validator has halted by `H`, every correct validator that participates by `S` has finalized by `max(S, H, GST) + Δ` | (N-delivery), (L-eager); finitely many validators; `0 < Δ` | `FinalizeAfterHaltClaim` |
| Section 4.1 (`sec:qv:description`), "On halting" | `QChorus.halting_bound` | if a correct validator has halted by `H` and every correct validator participates by `T`, every correct validator has halted by `max(T, H, GST) + 2Δ` | those of Claim 2 and of the second part of Lemma 5 | `HaltingBoundClaim` |
| — | `QChorus.eager_fires_once` | a rule action that has fired is not enabled again with the same parameters (what makes "rules fire at once" satisfiable) | none | `EagerFiresOnceClaim` |

Lemma 8 is stated in the paper for Coda; it is proven here for any fallback
consensus whose contract gives the two-delay decision of the leaderless
view (`unanimous_fast`), which is all the paper's proof uses of Coda.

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
timers, leader rotation) and under the configuration hypotheses named.

| Paper | Result | Statement | Configuration hypotheses |
|---|---|---|---|
| Lemma 12 (`lem:coda:termination`), as the paper states it | `Coda.termination_gst` | if every correct validator has started by GST and none stops, every correct validator decides by `τ(V*) + 5Δ`, where `V*` is the first view above view 1 that no correct validator enters before GST and whose leader is correct, and `τ(V*)` the time of its first entry by a correct validator | finitely many validators and proposers; a supermajority of correct validators; `0 < Δ`; every entry vector is a meta-block (`Coda.EntryVectorsAreMetaBlocks`); every view has a successor (`Coda.ViewsHaveSuccessors`) |
| Lemma 12 (`lem:coda:termination`), in the form of the remark after it (late starts) | `Coda.termination` | the same with any time `T₀ ≥ GST` in place of GST: this is the form Quantum Chorus needs, where a validator starts Coda when it adopts | as above |
| Section 5.1 (`sec:coda:description`), "If every correct validator inputs, every correct validator eventually outputs" | `Coda.eventual_termination` | if every correct validator eventually starts and none stops, every correct validator eventually decides | as above |
| Section 5 (`sec:fallback-implementation`), "The leaderless view"; used by Lemma 8 (`lem:qv:acc-f`) | `Coda.unanimous_fast` | if every correct validator starts at one time `t ≥ GST` with the same meta-block and none stops by `t+Δ`, every correct validator has decided or stopped by `t+2Δ` | finitely many validators; a supermajority of correct validators; `0 < Δ` |
| Section 5.2 (`sec:coda:model`): Coda is a fallback consensus | `Coda.fallbackConsensusTemporal`, `Coda.fallbackConsensusFull` | Coda meets the timed level of the fallback-consensus contract ([QuantumCadence/Interfaces.lean](QuantumCadence/Interfaces.lean)), with the contract's termination and two-delay decision being the two rows above and its admissible runs those that some labelling of their steps by Coda's actions makes admissible in the sense above (`Coda.TimedAdmissible`); the full instance is the join with `Coda.fallbackConsensusSafety` and hands back exactly that fragment (`Coda.fallbackConsensusFull_toSafety`) | those of `Coda.termination` |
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
