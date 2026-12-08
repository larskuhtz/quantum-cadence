# Stage report: a Byzantine validator that sends, in the composed system (witness stage R5)

Working note, not part of the audit surface. It records what stage R5
added: a run of the whole composed system (gate, glue, Quantum Chorus over
Coda) at the quorum system with one Byzantine validator, in which the
correct validators receive and count that validator's messages, meeting
every premise of the composed claims; the claims applied to it; what it
still does not exercise; and the rows the documentation stage needs. It
closes §6 of the mixed-slot report of stage R2
([ComposedMixedWitnessReport.md](ComposedMixedWitnessReport.md)).

## 1. What is new

| File | Content |
|---|---|
| [Composed/WitnessByz.lean](../../QuantumCadence/Composed/WitnessByz.lean) | `Composed.WitnessByz.premises_satisfiable`; `configured`, `rotation`, `premises` (`Premises 1 brun`); `run_byz_sends`, `run_byz_counted` (validator 3's messages received through `is_byz` and counted); the composed claims applied: `run_liveness`, `run_totality`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`; `recovery_applies`. |
| [WitnessByz/Slot.lean](../../QuantumCadence/Composed/WitnessByz/Slot.lean) | One slot's trajectory at `System.witnessQuorums`: `bst k t` (84 steps, the composed witness's numbering), `bLbl`, `V3` (validator 3's positions, stutters here), one lemma per kind of step, `step_slot`, `step_tick`; `rule_disabled_start`/`_end`; `byz_not_sent`, `holds_byz`. |
| [WitnessByz/Run.lean](../../QuantumCadence/Composed/WitnessByz/Run.lean) | The states `bgate`, `bscAt`, `bgs`, the glue configuration `bthG`, the labels `bclbl`, `bqlbl`, `bglbl`. |
| [WitnessByz/Steps.lean](../../QuantumCadence/Composed/WitnessByz/Steps.lean) | `bgate_tr`, `bslot_tr`, `bsteps`; the run `brun`, GST `0`. |
| [WitnessByz/Orch.lean](../../QuantumCadence/Composed/WitnessByz/Orch.lean) | `borchAdmissible` (the gate's run `bgrun`: (O-eager), (S-clock)), `bgEager`, `bgDecline`. |
| [WitnessByz/Slots.lean](../../QuantumCadence/Composed/WitnessByz/Slots.lean) | Every slot's labelled run `bqrun x`: (S-clock), (L-eager), (N-delivery), (L-instant), the fallback part; `bslotAdmissible`, `blInstantTimely`. |

No existing file changed. Reused as they are: the composed witness's
configuration `cW`, `thO`, `scfg`, `scfg_valid`, `succW`, `lam_eq`,
`paramAssumption`; its schedule `TickOf`, `StepOf`, `nowOf`, `loc`, `dv`,
`nd` and their lemmas; the generic `Witness/Periodic.lean` and
`Witness/Actions.lean`; the Quantum Chorus witness's labels `lblAt` and
vectors `E`, `F`, `X`; the quorum lemmas of `System.FallbackWitness`
(`byz_w`, `member_w`, `supermajority_w`, `gtt_w`, `correct_lt`). None of
the configuration mentions the quorum system; the transition systems, the
fallback instance (`fbB`) and the correct supermajority (`honestB`) are
elaborated here at `System.witnessQuorums`. The new modules make no solver
call.

## 2. The run

* **Configuration**: the composed witness's — `B = 33`, slot `s` starts at
  `s`, `D_s = s + 1`, `Δ = τ = 1`, validator 0 the one proposer, every root
  passes the check, `k = 2`, `Λ = 32`, GST `0` — at the quorum system
  `System.witnessQuorums` (`Fin 4`, `f = 1`, **validator 3 Byzantine**),
  passed as a local instance and checked by `example : (inferInstance : …)
  = System.witnessQuorums := rfl` in every file.
* **Timeline**: the composed witness's plateaus of 102 steps, one per clock
  reading `t`. In plateau `t`, validators 0, 1, 2 open slot `t` at the gate
  (positions 4–6), validator 0 proposes and 1, 2 participate (9–11), slot
  `t` runs the fast path (12–92), validators 0–2 complete it (93–95) and
  append `X` (97–99), the clock ticks (101). In slot `t`'s trajectory every
  correct validator receives validator 3's vote `E` (trajectory step
  `15 + 4i`), path vote `F` (`43 + 4i`) and `⟨Finalized, X⟩` (`67 + 4i`)
  through the disjunct `is_byz s` of the receive actions; the model records
  no message of validator 3, so no other disjunct is available. The fast
  entry, the fast-path threshold and the halt of each correct validator
  are taken holding them.
* **Validator 3** takes no step: every action of a validator in the gate,
  the glue and Quantum Chorus requires a correct actor. The positions at
  which the composed witness has it act are stutters — the gate's `tick` in
  place (7, 96, 100) and the instance's `tick` to the time it reads (the
  21 positions `V3` of the trajectory, position 12 among them).

**Why this shape.** Keeping the composed witness's numbering (84 trajectory
steps, 102 positions per plateau) and replacing validator 3's steps by
stutters lets every arithmetic fact of the composed witness's schedule be
reused unchanged; only the states (validator 3's rows empty, the receipts
from validator 3 set) and the proofs that read them are new. The slot's
stutter is a `tick` to the time the instance already reads, which is a
transition of Quantum Chorus with no input, so the glue takes it as
`sc_step`.

## 3. What it instantiates

* `premises_satisfiable`: the tuple of `Composed.Witness.premises_satisfiable`
  — `0 < Δ`, `0 < τ`, `Configured 33 1 0 1 2`, `Δ + Λ ≤ B·τ`,
  `Premises 1 r`, `LInstantTimely 1 r` — at `System.witnessQuorums`, plus a
  correct validator holding a vote of a validator that is not correct and
  never sent one in the model.
* `Premises` with (N-delivery) and (L-instant) owed for correct senders and
  recipients (validator 3's messages are owed nothing), (L-eager) over
  correct actors, (G-eager), (G-decline) and (O-eager) over correct
  validators.
* Applied: `Composed.liveness`, `totality`, `recovery`, `censorship`,
  `block_censorship`, `boundedConcurrency`, `caller_totality`,
  `caller_finalization`; Recovery and censorship from slot 32
  (`recovery_applies`).

## 4. What it exercises that the earlier witnesses do not

* **A Byzantine validator that sends, in the composed system**: the
  `is_byz` disjunct of `recv_vote`, `recv_pathvote` and `recv_finalized`
  used in every slot (`run_byz_sends`), with the receipts counted
  (`run_byz_counted`). The earlier composed witnesses have nobody
  Byzantine; the single-instance witnesses with a Byzantine validator
  (`QChorus/WitnessTimed/ThirdDelta.lean`, the fallback witness) are not
  composed runs.
* **The composed premises with a correct supermajority that is not
  everyone**: every "correct" quantifier of the premises and claims ranges
  over three of four validators; the gate's rows and the logs of validator
  3 stay empty, and the claims hold for the others.

## 5. What it still does not exercise

* **A Byzantine proposer, or Byzantine messages that differ**: validator 3
  "sends" the same vote, path vote and `Finalized` message as the correct
  validators, and the proposer is correct. Equivocation, a Byzantine
  chunk (W2's `QChorus.WitnessMixed`) or a vote that splits the correct
  validators are not composed here.
* **Everything §4 of [ComposedWitnessReport.md](ComposedWitnessReport.md)
  lists for the regular run**: no decline, GST `0`, Coda receives no input
  (the fallback part holds vacuously), (N-delivery) and (L-instant) met by
  the disjunct "receipt disabled".
* **Validator 3 in the gate or in Coda**: it never opens, completes or
  appends, and Coda's state is the initial one apart from the correct
  validators' stops.

## 6. Findings

None against the premises: every premise of the composed claims holds as
stated on a run with a Byzantine validator whose messages the correct
validators receive and count; no premise was added or changed, no statement
weakened, no model file changed.

## 7. For the documentation stage

Index page rows (all pinned `[propext, Classical.choice, Quot.sound]` in
[Composed/WitnessByz.lean](../../QuantumCadence/Composed/WitnessByz.lean),
except `bslotAdmissible`, `blInstantTimely` in
[WitnessByz/Slots.lean](../../QuantumCadence/Composed/WitnessByz/Slots.lean)
and `borchAdmissible`, `bgEager`, `bgDecline` in
[WitnessByz/Orch.lean](../../QuantumCadence/Composed/WitnessByz/Orch.lean)):

| Declaration | Statement |
|---|---|
| `Composed.WitnessByz.premises_satisfiable` | At `System.witnessQuorums` (`n = 4`, `f = 1`, validator 3 Byzantine), the composed premises (`Configured`, `Δ + Λ ≤ B·τ`, `Premises`, `LInstantTimely`, `0 < Δ`, `0 < τ`) hold jointly on a run in which a correct validator holds a vote of a validator that is not correct and never sent one in the model. |
| `Composed.WitnessByz.run_byz_sends` | In every slot of that run, validator 3 is not correct and the model records no vote, path vote or `Finalized` message of it, yet every correct validator receives its vote, path vote and `Finalized` message (the instance's transitions `recv_vote i 3 E`, `recv_pathvote i 3 F`, `recv_finalized i 3 X`), holding none before and each after: through the disjunct `is_byz`. |
| `Composed.WitnessByz.run_byz_counted` | Every correct validator forms its fast entry, its fast-path threshold and its halt holding validator 3's vote, path vote and `Finalized` message. |
| `Composed.WitnessByz.run_liveness`, `run_totality`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization` | The composed claims applied to the run (Recovery and censorship from slot 32, `recovery_applies`). |
| `Composed.WitnessByz.bslotAdmissible`, `blInstantTimely`, `borchAdmissible`, `bgEager`, `bgDecline` | The premises on the run, one by one. |

The root module does not import `QuantumCadence.Composed.WitnessByz` (the
library glob builds it). Status: R2's §6 ("a Byzantine validator that
sends") closed; §5 above is the remaining list for Premises.md and the
guide's "What is not proven, and what was found".

## 8. Build

`scripts/container.sh build` (the library glob) green, no warning:
✅ 2883, ♻ 554, ❌ 0, 💥 0, ⏱ 0 (the new modules make no solver call, so
the counts are the previous stages'). `scripts/links.py`: no broken link.
No model file changed, so the locality check, the explorer and the guide
are unaffected.
