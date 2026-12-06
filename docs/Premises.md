# The premises

*Every assumption of every timed result, each listed once. The index page
[QuantumCadence.lean](../QuantumCadence.lean) says which results are
proven; this page says from what.*

The safety results (agreement, speculation, inclusion once recorded, the
send counts, Coda's agreement, strong unanimity and obligation) hold in
every reachable state and assume nothing on this page: no timing, no
delivery, no fairness. Their only assumptions are the quorum system (at
most `f` of `n ≥ 3f+1` validators are Byzantine, as intersection and
counting facts on quorums) and the configuration assumptions each model
declares with the keyword `assumption`.

The timed results (termination, the halting bounds, proposal inclusion,
accountability, Coda's termination and its two-delay decision) are
conditional: each holds in every run that meets its premises. The premises
are therefore what an auditor has to believe about the network and the
validators' clocks. Each is one named definition whose docstring quotes the
paper's sentence it formalizes.

**What the machine checks about the premises, and what it does not.**

* *The results follow from the premises listed and nothing else*: each
  proof is kernel-checked and its axioms are pinned.
* *The premises of a result can hold together*: a witness run meeting all
  of them at once. Four exist: for Coda's two-delay decision
  (`Coda.Witness.unanimous_fast_premises_satisfiable`); for Coda's
  termination (`Coda.TerminationWitness.termination_premises_satisfiable`,
  a run in which no correct validator ever stops); for every premise on
  Quantum Chorus's runs with every hypothesis on the configuration
  (`QChorus.Witness.premises_satisfiable`, a run of the composed system on
  the fast path, in which Coda receives no input and the seam of §3 holds
  for that reason); and for the same premises with the seam while Coda
  runs (`System.FallbackWitness.premises_satisfiable`, a run of the
  composed system on the fallback path, with a Byzantine proposer, in
  which the correct validators input to Coda and Coda decides). **Not
  witnessed**: the antecedents of the two accountability lemmas, "some
  correct validator has not finalized by `D + 2Δ`" (Lemma 7
  (`lem:qv:acc-half`)) and "… by `D + 4Δ`" (Lemma 8 (`lem:qv:acc-f`)).
  Every premise of both lemmas is met in a witness; no run exhibited makes
  a correct validator finalize that late.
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
| (N-delivery) | `Coda.Delivery`, `QChorus.NDelivery` | For every time `τ` of the run: a message that a correct validator has sent and that stays alive throughout `[τ, max(τ,GST)+Δ]` reaches every correct recipient at some time in `[max(τ,GST), max(τ,GST)+Δ]`. "Reaches" is: at some state in that interval the recipient holds the message, or its receive action for it is disabled (it does not keep such messages at that time: not participating, halted, not started, the view more than one above the message's, the deadline passed; in Quantum Chorus also when it already holds one from that sender). | Section 3 (`sec:model`), "After GST, message delays are bounded by the known `Δ` …" |
| (L-eager) | `Coda.Eager`, `QChorus.LEager` | While a rule action of a correct validator is enabled, time does not pass beyond `max(now, GST)`: from GST on the clock stands still until no rule is enabled. The rule actions are an enumerated list (`Coda.Label.IsRule`, `QChorus.IsRule`). | Section 4.1 (`sec:qv:description`), "Every rule fires as soon as its condition holds"; Section 3 (`sec:model`), "Local computation is instantaneous" |
| (C-none) | `Coda.NoCrashAfterGst` | No correct validator crashes at or after GST. (The Quantum Chorus model has no crash action: nothing of Algorithm 1 is volatile.) | Section 3 (`sec:model`), "The adversary crashes correct validators only before GST …" |
| (T-punctual) | `Coda.TimerPunctual` | A correct validator's view timer expires, for a view entered at `e ≥ GST`, exactly at `e+5Δ`; for a view entered before GST, at some time, with no bound. | Section 5.1 (`sec:coda:description`), "arbitrary drift of the local clocks before GST and … drift-free clocks after GST"; Algorithm 2, line 43 (`ln:core:on_timer_header`) |
| (L-rotation) | `Coda.LeaderRotation` | For some `k`, every `k` consecutive views contain a view with a correct leader. Weaker than round-robin, which gives `k = n`. | Section 5.1 (`sec:coda:description`), "rotates round-robin among the validators" |
| (S-clock) | `QChorus.SClock` | The run's clock is the model's global time, and no step jumps over one of the three deadlines `D`, `D+Δ`, `D+2Δ`. | Section 3 (`sec:model`), "validators have synchronized clocks"; Algorithm 1, line 46 (`ln:qv:vote`), "upon time reaches `D`" |
| (S-timely) | `QChorus.STimely` | The slot is timely: its starting time `D−Δ` is at least GST and every correct validator participates by then. | Section 3 (`sec:model`), "We call a slot timely if …" |
| (L-instant) | `QChorus.LInstant` | A chunk delivered by `max(τ,GST)+Δ` is handled before its recipient casts a vote at that time or later; a vote delivered by then is handled before its recipient computes a fallback entry at that time or later. | **None.** The paper orders nothing at one instant; the proofs of Lemma 3 (`lem:qv:censorship`) and Lemma 7 (`lem:qv:acc-half`) need this order. Finding P1 in [Status.md](Status.md) |

`Coda.Admissible` is the conjunction of Coda's five; it is what Coda's
contract instance promises its timed properties under.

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
| `QChorus.proposal_inclusion` | (S-timely); of (S-clock) only "the run's clock is the model's time"; of (L-instant) only its chunk part | none |
| `QChorus.accountability_half` | (S-timely); (N-delivery) for votes, path votes and `Finalized` (not for chunks); (L-eager); of (L-instant) only its vote part, and of that only the order, not the time bound; (S-clock) | thresholds are counts at `n = 3f+1`; at most `⌊f/2⌋` Byzantine; of "the deadlines are `D`, `D+Δ`, `D+2Δ`" only the second; the vectors exist; `0 < Δ` |
| `System.proposal_inclusion`, `System.termination`, … ([System/Timed.lean](../QuantumCadence/System/Timed.lean)) | those of the `QChorus` result of the same name, with the seam as `System.CodaAdmissible` | those of the `QChorus` result of the same name, without "the vectors exist" and "the fallback accepts its inputs" (proven at the composed system); for the three results through the seam, also those of `Coda.termination` except "every entry vector is a meta-block" (proven) |
| `Coda.fallbackConsensusTemporal`, `Coda.fallbackConsensusFull` | those of `Coda.termination` and `Coda.unanimous_fast`, as the contract's `Admissible` | those of `Coda.termination` |
