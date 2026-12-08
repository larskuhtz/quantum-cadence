# Stage report: witnesses of declining with time passing (witness stage W3)

Working note, not part of the audit surface. The reading after C4
([ReadingAfterC4.md](ReadingAfterC4.md), gap G1) found that the witnesses
of Quantum Chorus with declining ([WitnessDecline.lean](../../QuantumCadence/QChorus/WitnessDecline.lean)
`Empty`, `DeclinedHalt`; [WitnessBounded.lean](../../QuantumCadence/QChorus/WitnessBounded.lean)
`DeclineParticipate`) all run at one instant (clock 0 = `D` = GST), meet
(N-delivery) only through the disjunct for a halted recipient, and have
`D = 0`. This stage adds three runs that spread over time, one per file.
No existing file changed; no premise, claim or model changed.

## 1. What is new

| File | Content |
|---|---|
| [WitnessTimed/Empty.lean](../../QuantumCadence/QChorus/WitnessTimed/Empty.lean) | every correct validator declines before GST, deliveries after GST; `QChorus.empty_termination` and `QChorus.slot_totality` applied; both bounds of empty termination reached |
| [WitnessTimed/ThirdDelta.lean](../../QuantumCadence/QChorus/WitnessTimed/ThirdDelta.lean) | the run of [FixedSchedule.md](../FixedSchedule.md) §4.2 that needs the third `Δ`; `QChorus.slot_totality` applied and its bound reached; the weaker (N-delivery) exercised |
| [WitnessTimed/Behind.lean](../../QuantumCadence/QChorus/WitnessTimed/Behind.lean) | a validator declines at `D` and participates one `Δ` later; `QChorus.halting_totality` and `QChorus.slot_totality` applied |

All three use `Witness.cfg` ([Witness.lean](../../QuantumCadence/QChorus/Witness.lean)):
`Fin 4`, one proposer at validator 0, every root good, `Δ = 1`, time `ℕ`,
deadlines `D = 1`, `D + Δ = 2`, `D + 2Δ = 3`, so the starting time
`D − Δ = 0` exists. The quorum system is passed explicitly and checked by
an `example … = … := rfl`. Every state is a closed formula in its index over
an explicit clock reading (`stAt n c`); the clock is a step function of the
index, and it moves by at most one per step, which gives (S-clock).

## 2. The runs

### 2.1 Empty termination with time passing (`QChorus.WitnessTimed.Empty`)

`Witness.nsetW` (all correct), GST 2.

| clock | what happens |
|---|---|
| 0 | nothing; nobody opens the slot |
| 1 = `D` | every validator declines (before GST) |
| 2 = GST | nothing delivered yet; no rule enabled |
| 3 | every decline vote received (the last instant of `[max(1, GST), max(1, GST) + Δ]`); fast entries for `⊥`; path votes |
| 4 | every path vote received; fast-path threshold for `⊥`; the empty meta-block finalized |
| 5 | every `Finalized` message received; every validator halts |

Every delivery is to a recipient that has declined and not halted
(`run_receives_live`). The clock moves while a rule may be enabled only up
to GST; after GST, at indices where no rule is enabled (`quiet`).

* `premises_satisfiable`: `cfg.Valid`, `0 < Δ`, `Finite`, `CorrectQuorumExists`,
  `VectorsExist`, `FbAcceptsInputs`, `SConfig`, `NDelivery 1`, `LEager`,
  `SClock`, GST = 2, `t_dead = 0 + 1`, every correct validator `DeclinedBy … 1`,
  `NoneParticipatesBefore (max 1 GST + 2Δ)`.
* `run_empty_termination`: `FinalizedEmptyBy run i 4 ∧ HaltedBy run i 5`
  (`max(t, GST) + 2Δ`, `+ 3Δ` at `t = 1`, GST 2).
* `run_bounds_reached`: `¬ FinalizedBy run i 3 ∧ ¬ HaltedBy run i 4` — both
  bounds are tight in this run.
* `run_slot_totality`: `HaltedBy run i 8`.

### 2.2 The third `Δ` of slot totality (`QChorus.WitnessTimed.ThirdDelta`)

Quorum system `nsetB` (new, local to the file):
`byzNodeSetFinGen 4 1 _ (fun i => i.val = 2) _`, validator 2 Byzantine. GST 0.

| clock | what happens |
|---|---|
| 0 = `D − Δ` | validators 0 and 1 open the slot; with the Byzantine validator's vote, path vote and `Finalized` message (received through the `is_byz` disjunct of the receptions), they run the fast path, finalize `X` and halt, before `D`. Validator 3 is not active: every message to it meets a disabled receipt |
| 1 = `D` | validator 3 declines and receives its own vote |
| 2 | validator 3 receives the `Finalized` messages of 0 and 1 (last instant of their window counted from its decline), holds `f + 1`, echoes `X` |
| 3 | validator 3 receives its own `Finalized` message, holds `2f + 1` (0, 1, itself), halts. It never receives the Byzantine validator's `Finalized` message |

* `premises_satisfiable`: `cfg.Valid`, `0 < Δ`, `Finite`, `CorrectQuorumExists`
  (at `nsetB`), `FbAcceptsInputs`, `NDelivery 1`, `LEager`, `SClock`,
  `NoEarlyStart 1`, `PunctualActivity`, `nsetB.is_byz 2`, `t_dead = 0 + 1`,
  `HaltedBy run 0 0`, `0 < t_dead`.
* `run_slot_totality`: `Correct i → HaltedBy run i 3` (`max(0, GST) + 3Δ`).
* `run_third_delta_reached`: `HaltedBy run 0 0 ∧ ¬ HaltedBy run 3 2 ∧
  HaltedBy run 3 3` — the third `Δ` is needed.
* `run_validator3`: validator 3 never participates, declines at index 35
  (clock 1), echoes the non-empty `X` at index 40 (clock 2), and never holds
  a vote or path vote of 0 or 1.
* `run_not_owed`: validator 0's vote and path vote are sent, and at every
  index they are `VoteNotOwed`/`PathVoteNotOwed` at validator 3.
  (N-delivery) for these messages is met through that disjunct alone
  (`run_delivery`, `vote_not_owed`, `pathvote_not_owed`).

### 2.3 Decline, then participate later (`QChorus.WitnessTimed.Behind`)

`Witness.nsetW` (all correct), GST 0.

| clock | what happens |
|---|---|
| 0 = `D − Δ` | validators 0–2 run the fast path, finalize `X`, halt; validator 3 not active |
| 1 = `D` | validator 3 declines, receives its own vote; the votes and path votes of 0–2 are not owed to it |
| 2 = `D + Δ` | validator 3 starts participating, receives the votes of 0–2 (now owed, held), their `Finalized` messages, and halts finalizing `X` |

* `premises_satisfiable`: `cfg.Valid`, `0 < Δ`, `Finite`, `CorrectQuorumExists`,
  `FbAcceptsInputs`, `NDelivery 1`, `LEager`, `SClock`, `NoEarlyStart 1`,
  `PunctualActivity`, every correct validator `ActiveBy … 1`, `HaltedBy run 0 0`.
* `run_halting_totality`: `HaltedBy run i 3` (`max(1, 0, GST) + 2Δ`).
* `run_slot_totality`: `HaltedBy run i 3`.
* `run_behind`: validator 3 has declined by 1 and does not participate by 1;
  it participates at index 55, clock 2; every vote it sends has `⊥` at every
  proposer; at index 57 it participates and holds validator 0's vote for the
  root; by index 63 (clock 2) it has finalized the non-empty `X` and halted.

## 3. What these runs still do not exercise

* **`NoEarlyStart` is met by arithmetic.** At `D = Δ = 1` over `ℕ`,
  `D ≤ u + Δ` holds for every `u`; no run here could violate it. A
  configuration with `D ≥ 2` would make it a real condition (in ThirdDelta
  the participants open at exactly `D − Δ`, so it holds with equality, which
  is the tight case of §4.2).
* **Before GST only in Empty.** ThirdDelta and Behind have GST 0.
* **No path of the fallback consensus.** Nobody inputs to Coda in any of the
  three runs; `FbBoundedAdmissible` is not among the claims applied here.
  The mixed case of §4.3 (some correct validators participate, some
  decline, the outcome decided by the fallback) is not witnessed.
* **The behind validator does nothing as a participant** beyond receiving
  votes: it halts at the instant it participates; the path votes owed to it
  from then on meet a disabled receipt because it has halted. No chunk is
  ever received by it (it participates after `D`).
* **(L-instant)** is not among the premises of the claims applied, and is
  not shown for these runs.
* Each threshold is passed with the receptions it needs; a Byzantine
  message is received only where a quorum needs it.

## 4. Findings

* **The weaker (N-delivery) cannot be exercised in a run of empty
  termination.** The brief asked run 1 to use `VoteNotOwed`/`PathVoteNotOwed`
  at least once. Under `EmptyTerminationClaim`'s antecedent every correct
  validator declines before it participates, so every correct vote is the
  decline vote (`⊥` at every proposer: `decline` requires
  `∀ P, vent e P = bot`, and a validator votes once), and every correct path
  vote is fast for `⊥` (a declined, non-participating validator can send no
  other; a late participant has already sent its path vote, by (L-eager),
  once it holds the `2f + 1` correct decline votes). Neither disjunct can
  apply to a correct sender's message, and (N-delivery) says nothing about a
  Byzantine sender's (the brief's example, a Byzantine positive vote not
  delivered to a declined validator, is allowed by every premise, but it is
  no (N-delivery) obligation). Not a defect: the disjunct is for the mixed
  case, and run 2 exercises it (`run_not_owed`). Recorded in the header of
  `Empty.lean`.
* **No premise conflict.** Every premise was met as stated; nothing was
  added, changed or weakened.
* Proof technique: in a state formula, a vote field written as a disjunction
  over the vector (`(e = E ∧ …) ∨ (e = E0 ∧ …)`) defeats the step tactic
  (`simp` cannot eliminate `∃ e`, `grind` cannot instantiate it). Writing the
  vector as a function of the sender (`e = Ev s ∧ …`) avoids it.

## 5. For the documentation stage: index rows

| declarations | statement |
|---|---|
| `QChorus.WitnessTimed.Empty.premises_satisfiable`, `run_empty_termination`, `run_bounds_reached`, `run_receives_live`, `run_slot_totality` | the premises of empty termination can hold together with time passing: a run (4 validators, all correct, `D = 1`, GST 2) in which every validator declines at the deadline, before GST, every message is received after GST at the end of its window by a recipient that has declined and not halted, the slot ends empty on the fast path, and both bounds of empty termination (`max(t, GST) + 2Δ`, `+ 3Δ`) are reached ([QuantumCadence/QChorus/WitnessTimed/Empty.lean](../../QuantumCadence/QChorus/WitnessTimed/Empty.lean)) |
| `QChorus.WitnessTimed.ThirdDelta.premises_satisfiable`, `run_slot_totality`, `run_third_delta_reached`, `run_validator3`, `run_not_owed` | the bound of slot totality is reached: a run (4 validators, validator 2 Byzantine, `D = 1`) in which two correct validators open the slot at its starting time and, with the Byzantine validator, finalize on the fast path and halt before `D`, and the fourth declines at `D`, echoes at `D + Δ` and halts at `D + 2Δ = t + 3Δ`; the votes and path votes it does not read are delivered through `VoteNotOwed` and `PathVoteNotOwed` ([QuantumCadence/QChorus/WitnessTimed/ThirdDelta.lean](../../QuantumCadence/QChorus/WitnessTimed/ThirdDelta.lean)) |
| `QChorus.WitnessTimed.Behind.premises_satisfiable`, `run_halting_totality`, `run_slot_totality`, `run_behind` | the premises of halting totality and slot totality can hold together with a validator that is behind: it declines at `D`, starts participating one `Δ` later, receives the votes then owed to it, and halts through the halting gadget with the others' meta-block, its vote staying the decline vote ([QuantumCadence/QChorus/WitnessTimed/Behind.lean](../../QuantumCadence/QChorus/WitnessTimed/Behind.lean)) |

Pins, each `[propext, Classical.choice, Quot.sound]`, in the files
themselves: `Empty.{premises_satisfiable, run_empty_termination,
run_bounds_reached, run_receives_live, run_slot_totality}`,
`ThirdDelta.{premises_satisfiable, run_slot_totality,
run_third_delta_reached, run_validator3, run_not_owed}`,
`Behind.{premises_satisfiable, run_halting_totality, run_slot_totality,
run_behind}`. The root module does not import the three files yet; the
library glob builds them.

For Status and the guide's "What is not proven": the reading's G1 is closed
for the declining witnesses' "one instant" and "halted disjunct only" and
for the third-`Δ` run; open stay the mixed case of §4.3, a run with a
fallback path under declining, and §3 above.

## 6. Build

`VOLUME=qc-lake-w3 scripts/container.sh build` (the library glob) green, no
warning: ✅ 2883, ♻ 554, ❌ 0, 💥 0, ⏱ 0. `scripts/links.py`: 0 broken. No
model file changed, so the locality check, the explorer and the guide are
unaffected.
