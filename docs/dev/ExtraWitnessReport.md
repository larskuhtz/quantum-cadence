# Stage report: small one-slot witnesses (witness stage R4)

Working note, not part of the audit surface. It closes four items of the
one-slot part of the list "What the witnesses do not exercise" in
[Status.md](../Status.md) ("Open on the fixed schedule"), building on the
runs of [TimedDeclineWitnessReport.md](TimedDeclineWitnessReport.md) (W3)
and [MixedWitnessReport.md](MixedWitnessReport.md) (W2). No model file,
premise or claim statement changed; no existing file changed.

## 1. What is new

| File | Content |
|---|---|
| [WitnessExtra/NoEarlyStart.lean](../../QuantumCadence/QChorus/WitnessExtra/NoEarlyStart.lean) | a run at `D = 2`, `Δ = 1`, whose clock starts before the starting time `D − Δ = 1`; `QChorus.slot_totality` and `QChorus.halting_totality` applied |
| [WitnessExtra/ByzVote.lean](../../QuantumCadence/QChorus/WitnessExtra/ByzVote.lean) | a declined slot in which a Byzantine validator's positive vote is received by every correct validator; `QChorus.empty_termination` and `QChorus.slot_totality` applied |
| [WitnessExtra/LateChunk.lean](../../QuantumCadence/QChorus/WitnessExtra/LateChunk.lean) | a validator declines, participates, receives the proposer's chunk, forms a fast entry and sends a path vote; `QChorus.halting_totality` and `QChorus.slot_totality` applied |
| [WitnessExtra/TimelyNoDecline.lean](../../QuantumCadence/QChorus/WitnessExtra/TimelyNoDecline.lean) | `QChorus.timely_none_declines`: in a run meeting (S-timely) with `0 < Δ`, no correct validator ever declines |

Every state of the three runs is a closed formula in its index over an
explicit clock reading, as in W3; the quorum system is passed explicitly and
checked by an `example … = … := rfl` guard.

## 2. The runs

### 2.1 `NoEarlyStart` as a real condition (`QChorus.WitnessExtra.NoEarlyStart`)

Of the claims, only `QChorus.slot_totality` takes `NoEarlyStart`
(`SlotTotalityClaim`); `halting_totality`, the bounded claims and empty
termination do not. At `D = Δ = 1` over `ℕ` the condition holds of every run
by arithmetic. This run uses a configuration of its own (`cfg`: `Witness.cfg`
with deadlines `2, 3, 4`), so the starting time is `1`, and its clock starts
at `0`. All four validators correct (`Witness.nsetW`), GST 0.

| clock | what happens |
|---|---|
| 0 | nothing; the clock moves to the starting time |
| 1 = `D − Δ` | validators 0–2 open the slot, run the fast path, finalize `X`, halt (before `D`) |
| 2 = `D` | validator 3 declines, receives its own vote |
| 3 = `D + Δ` | validator 3 participates, receives the votes and `Finalized` messages of 0–2, halts |

The run is W3's `Behind` one clock later, with one tick in front.

* `premises_satisfiable`: `cfg.Valid`, `0 < Δ`, `Finite`, `CorrectQuorumExists`,
  `FbAcceptsInputs`, `NDelivery 1`, `LEager`, `SClock`, `NoEarlyStart 1`,
  `PunctualActivity`, every validator `ActiveBy … 2`, `HaltedBy run 0 1`, and
  `run_start`.
* `run_start`: `¬ D ≤ clk 0 + Δ` (a participation at index 0 would violate
  `NoEarlyStart`), nobody participates at index 0, validator 0 participates at
  index 2 where `clk + Δ = D` (the tight case).
* `run_slot_totality`: `HaltedBy run i 4` (`max(1, GST) + 3Δ`).
* `run_halting_totality`: `HaltedBy run i 4` (`max(2, 1, GST) + 2Δ`).
* `run_behind`: validator 3 declined by 2, not participating by 2,
  participates at index 56 (clock 3), every vote it sends is `⊥`, finalized
  `X` and halted by clock 3.

### 2.2 A Byzantine positive vote (`QChorus.WitnessExtra.ByzVote`)

Quorum system `nsetB3` (local): `byzNodeSetFinGen 4 1 _ (fun i => i.val = 3) _`,
validator 3 Byzantine. `Witness.cfg` (`D = 1`), GST 2.

| clock | what happens |
|---|---|
| 0 | nothing |
| 1 = `D` | validators 0–2 decline (before GST) |
| 2 = GST | nothing delivered yet |
| 3 | each correct validator receives the three decline votes and the Byzantine vote, positive for the root `()` (through the `is_byz` disjunct of `recv_vote`); fast entry for `⊥`; path vote fast for `⊥` |
| 4 | path votes received; fast-path threshold for `⊥`; the empty meta-block finalized |
| 5 | `Finalized` messages received; halt |

* `premises_satisfiable`: those of empty termination at `nsetB3` (with
  `VectorsExist`, `SConfig`), GST 2, `nsetB3.is_byz 3`, every correct
  validator `DeclinedBy … 1`, `NoneParticipatesBefore (max 1 GST + 2Δ)`.
* `run_empty_termination`: `Correct i → FinalizedEmptyBy run i 4 ∧ HaltedBy run i 5`.
* `run_slot_totality`: `Correct i → HaltedBy run i 8`.
* `run_byz_vote`: validator 3 is not correct, its vote is positive; correct
  `i` receives it at index `15 + i` (clock 3) having declined and not halted,
  holds it from then on, and never participates.
* `run_no_fallback`: at no index is `entry_fb_root`, `entry_fb_bot`,
  `fb_input` or `fallback_finalize` enabled for any validator, and no
  validator has a fallback entry or an input.

### 2.3 A late participant that receives a chunk (`QChorus.WitnessExtra.LateChunk`)

`Witness.cfg` (`D = 1`), `Witness.nsetW`, GST 0. Indices 0–53 as W3's
`Behind`.

| clock | what happens |
|---|---|
| 0 = `D − Δ` | validators 0–2 run the fast path, finalize `X`, halt |
| 1 = `D` | validator 3 declines, receives its own vote, **participates, receives validator 0's chunk**, receives the votes of 0–2, **forms the fast entry for the root, sends its path vote** (fast for the root), receives the `Finalized` messages of 0–2, halts |

* `premises_satisfiable`: as `Behind`'s (halting totality, slot totality).
* `run_halting_totality`, `run_slot_totality`: `HaltedBy run i 3`.
* `run_late_chunk`: labels 52 (`decline 3`), 54 (`participate 3`), 55
  (`recv_chunk 3`) at clock `D`, declined and participating there; holds the
  chunk from index 56 on; every vote it sends is `⊥`; labels 59
  (`entry_fast 3 () (some ())`) and 60 (`pathvote 3 F`, fast for the root);
  finalized `X` and halted at index 65.
* `run_chunk_closed`: at every index whose clock reads after `D`,
  `recv_chunk` is disabled.

### 2.4 (S-timely) excludes declining (`QChorus.timely_none_declines`)

`0 < Δ → STimely Δ r → SClock r → ∀ n i, Correct i → ¬ Declined (r.at' n) i`.
The argument is the one inline in `QChorus.correct_votes_name_root`
([Inclusion.lean](../../QuantumCadence/QChorus/Inclusion.lean)) for the
decline step of a vote; here it is applied to the first step at which the
validator has declined (helper `QChorus.declined_new`: only `decline i e`
sets `local_declined i`). It was not a theorem before.

## 3. What this closes, and what stays open

Closed in the one-slot list of Status.md:

* "`NoEarlyStart` as a real condition" (2.1).
* "a Byzantine positive vote" — in a declined slot (2.2).
* "a late participant that receives a chunk or acts beyond receiving votes"
  (2.3: chunk, fast entry, path vote).
* "(L-instant) and (S-timely) on a run with declining" — impossible at
  `0 < Δ` (2.4); the item becomes a theorem, not an open witness.

Still not exercised:

* A Byzantine positive vote in a mixed run, where it counts toward a
  participant's fallback entry (`f + 1` positive votes); here it is received
  only by validators that cannot use it.
* `NoEarlyStart` at `D ≥ 2Δ` in a run where a participant inputs to Coda;
  only the run of 2.1 has `D = 2`.
* The late participant in 2.3 does not receive path votes (it halts first)
  and takes no fallback step; it acts at `D` only (see finding 2).
* The other one-slot items: Coda's view changes and leader rotation under
  Quantum Chorus, and `ℓ_fb` reached in a bound.

## 4. Findings

* **No premise conflict.** Every premise was met as stated.
* **Observation: a validator that has declined can record a chunk only at
  `D` exactly.** `recv_chunk` requires `now ≤ D` and `decline` requires
  `now ≥ D` ([QChorus.lean](../../QuantumCadence/QChorus.lean)), and `now`
  never decreases; so declining, participating and receiving a chunk all
  happen at the instant `D` (`run_chunk_closed`). Not a defect: a chunk
  recorded after the vote is useless to the vote, and the paper records
  chunks until `D`. Recorded for the item "late participant that receives a
  chunk": it is possible only in this shape.
* **Only `slot_totality` takes `NoEarlyStart`.** The brief named
  `halting_totality` and the bounded claims as candidates; they do not take
  it.

## 5. For the documentation stage: index rows and pins

| declarations | statement |
|---|---|
| `QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable`, `run_start`, `run_slot_totality`, `run_halting_totality`, `run_behind` | the caller condition `NoEarlyStart` holds as a real condition: a run (4 validators, all correct, `D = 2`, `Δ = 1`) whose clock starts at 0, before the starting time `D − Δ = 1`, in which three validators open the slot at exactly the starting time and halt before `D`, the fourth declines at `D` and participates one `Δ` later; slot totality and halting totality applied (bound 4) ([QuantumCadence/QChorus/WitnessExtra/NoEarlyStart.lean](../../QuantumCadence/QChorus/WitnessExtra/NoEarlyStart.lean)) |
| `QChorus.WitnessExtra.ByzVote.premises_satisfiable`, `run_empty_termination`, `run_slot_totality`, `run_byz_vote`, `run_no_fallback` | a Byzantine positive vote in a declined slot: a run (4 validators, validator 3 Byzantine, GST 2) in which the three correct validators decline at `D` and receive the Byzantine validator's vote, positive for the root, while declined; no fallback step is ever enabled; the slot ends empty on the fast path within the bounds of empty termination (4 and 5) ([QuantumCadence/QChorus/WitnessExtra/ByzVote.lean](../../QuantumCadence/QChorus/WitnessExtra/ByzVote.lean)) |
| `QChorus.WitnessExtra.LateChunk.premises_satisfiable`, `run_halting_totality`, `run_slot_totality`, `run_late_chunk`, `run_chunk_closed` | a validator that declines and then participates acts as a participant: at `D` it declines, participates, receives the proposer's chunk (its vote stays `⊥`), forms the fast entry for the root, sends its path vote and halts; after `D` no chunk is received; halting totality and slot totality applied ([QuantumCadence/QChorus/WitnessExtra/LateChunk.lean](../../QuantumCadence/QChorus/WitnessExtra/LateChunk.lean)) |
| `QChorus.timely_none_declines` | in a run meeting (S-timely) and (S-clock) with `0 < Δ`, no correct validator ever declines; so (S-timely) and (L-instant) have no witness with declining (finding F-C2-1 for `Δ = 0`) ([QuantumCadence/QChorus/WitnessExtra/TimelyNoDecline.lean](../../QuantumCadence/QChorus/WitnessExtra/TimelyNoDecline.lean)) |

Pins, each `[propext, Classical.choice, Quot.sound]`, in the files
themselves: `NoEarlyStart.{premises_satisfiable, run_slot_totality,
run_halting_totality, run_behind}`, `ByzVote.{premises_satisfiable,
run_empty_termination, run_slot_totality, run_byz_vote, run_no_fallback}`,
`LateChunk.{premises_satisfiable, run_halting_totality, run_slot_totality,
run_late_chunk, run_chunk_closed}`, `QChorus.timely_none_declines`. The root
module does not import the four files; the library glob builds them.
`timely_none_declines` is a general theorem, not a witness; the
documentation stage may prefer to move it next to `correct_votes_name_root`.

## 6. Build

`VOLUME=qc-lake-r4 scripts/container.sh build` (the library glob) green, no
warning: ✅ 2883, ♻ 554, ❌ 0, 💥 0, ⏱ 0 (the new modules contain no Veil
sweep). `scripts/links.py`: 0 broken. No model file changed, so the
locality check, the explorer and the guide are unaffected.
