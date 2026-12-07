# Stage report: the mixed witness (stage W2 of the fixed-schedule port)

Working note, not part of the audit surface. It records the run that stage W2
added for the reading after C4's gap G1 ([ReadingAfterC4.md](ReadingAfterC4.md)):
the mixed case of [FixedSchedule.md](../FixedSchedule.md) §4.3, with Coda
running under Quantum Chorus, and, as the stretch goal, a view of Coda entered
before GST in such a run.

## 1. What is new

| File | Content |
|---|---|
| [QChorus/WitnessMixed.lean](../../QuantumCadence/QChorus/WitnessMixed.lean) | The schedule as a table; `premises_satisfiable`, `run_bounded_halting`, `run_slot_halting`; what the run does: `run_mixed`, `run_fallback_entry`, `run_declined_wait`, `run_inputs_at`, `run_halts`; `fbBounded`, `fbBounded_nonvacuous`. |
| [WitnessMixed/Coda.lean](../../QuantumCadence/QChorus/WitnessMixed/Coda.lean) | The clock `mclk`; Coda's run under it, `mcrun`, and `mcrun_admissible`. |
| [WitnessMixed/Run.lean](../../QuantumCadence/QChorus/WitnessMixed/Run.lean) | The states `mst`, one lemma per kind of step, the labels `mlbl`, the run `mrun`. |
| [WitnessMixed/Quiet.lean](../../QuantumCadence/QChorus/WitnessMixed/Quiet.lean) | `mquiet4`, `mquiet15`, `mquiet22`: no rule of a correct validator enabled at the clock moves. |
| [WitnessMixed/Premises.lean](../../QuantumCadence/QChorus/WitnessMixed/Premises.lean) | (N-delivery), (L-eager), (S-clock), participation by 3, activity by 1, synchronized participation at 3, the seam. |
| [WitnessMixed/BeforeGst.lean](../../QuantumCadence/QChorus/WitnessMixed/BeforeGst.lean) | Stretch: the same run with GST at 4; (T-bounded) with an instance; `premises_satisfiable`, `run_bounded_halting`, `run_slot_halting`. |

No existing file changed. No model file, premise or claim changed. Every pin
is `[propext, Classical.choice, Quot.sound]`.

## 2. The run

The configuration is the fallback witness's
([System/Witness.lean](../../QuantumCadence/System/Witness.lean)): `Fin 4`,
validator 3 Byzantine (`System.witnessQuorums`, `n = 4`, `f = 1`, passed as a
local instance, with the `example … = System.witnessQuorums := rfl` guard);
one proposer, at validator 3; `Δ = 1`, `D = 1`, `D + Δ = 2`, `D + 2Δ = 3`;
Coda's view 0 leaderless, validator 0 the leader of every later view.

Timeline (GST 0):

* clock 0: validator 0 participates, receives the Byzantine proposer's chunk
  (sent to it alone) and votes `E1` (root `()`); validators 1 and 2 are not
  opened;
* clock 1 (`D`): validators 1 and 2 **decline**, casting `E0` (`⊥`); every
  correct validator receives the three correct votes;
* clock 2 (`D + Δ`): validator 0 holds `2f` correct `⊥` votes and one positive
  vote, forms the **fallback entry `⊥`**, path-votes `F0`, accepts its own
  entry; the declined validators receive `F0` and can do nothing more (no fast
  entry, not even for `⊥`); the clock moves to 3 with no rule enabled;
* clock 3 (`D + 2Δ`): validators 1 and 2 **participate** (the gate's catch-up),
  form the fallback entry `⊥`, path-vote; every correct validator accepts all
  entries, fixes the clean set `{0, 1, 2}`, adopts `⊥` and **inputs `A` to
  Coda**; from index 49 on the run is the fallback witness's: Coda decides `A`,
  everyone finalizes the empty meta-block through the fallback and halts at
  clock 3; Coda's timers expire at clock 8.

Coda's column is the fallback witness's `cst` unchanged (the inputs are at
the same indices 49–51); only the indices before 49 are laid out differently,
so the clock moves at 4, 15, 22 instead of 5, 17, 45, and Coda's run is
re-clocked (`mcrun`) and its admissibility re-proven on the new clock.

The positive vote is the participant's own (for a chunk of the Byzantine
proposer), not a Byzantine validator's vote, as in the example of §4.3; the
vote counts at `D + Δ` are the same (`2f` correct `⊥` votes and one positive
vote among `2f + 1`), and the Byzantine validator stays silent.

## 3. What it instantiates

* `QChorus.bounded_halting` (`run_bounded_halting`): every premise, with
  `FbBoundedAdmissible (Coda.TimedBoundedAdmissible 1 2)` holding through a
  real projection of the run onto Coda and its guard met (a correct validator
  inputs to Coda), `ParticipatesBy … 3` for every correct validator; bound
  `max(3, 0, 1) + 4Δ + ℓ_fb = 30` (`ℓ_fb = 23` at `k = 2`).
* `QChorus.slot_halting` (`run_slot_halting`): the same premises plus
  `SyncParticipationWithin 3` and `ActiveBy … 1` (validator 0 participates,
  validators 1 and 2 have declined, by clock 1); its case A applies (a correct
  validator participates before `max(1, GST) + 2Δ`); bound
  `1 + 2Δ + 3 + 4Δ + ℓ_fb = 33`.
* Coda's bounded decision as `Composed.Witness.Fallback.codaBoundedDecision 2`,
  the correct supermajority as `Composed.Witness.Fallback.cqe`.

## 4. Stretch: a view entered before GST

[BeforeGst.lean](../../QuantumCadence/QChorus/WitnessMixed/BeforeGst.lean):
the same states with GST at 4 and a different clock after the halts (3 → 4 at
index 100, Coda's timers expire at clock 4, the idle tail counts on from
there). Coda's view 0 is entered at clock 3, before GST
(`run_view_before_gst`), and its timers expire within `GST + 5Δ = 9`, so
(T-bounded) holds with an instance (`gc_bounded`); `gcrun_boundedAdmissible`;
the projection of the run onto Coda is that run, so `fbBounded` holds
non-vacuously in all three parts of `BoundedAdmissible`; `premises_satisfiable`
adds `run_view_before_gst` to the conjunction; `run_bounded_halting` (bound
`max(3, 4, 1) + 27 = 31`) and `run_slot_halting` (bound `4 + 2 + 3 + 27 = 36`).

What GST at 4 changes: (N-delivery) and Coda's delivery are measured from
`max(τ, GST)`, met at index 101 (clock 4); (L-eager) and Coda's eagerness are
met by the clock not passing GST up to index 103, so the quiet lemmas are not
used there; (T-punctual) asks of the pre-GST view only that its timers expire.

## 5. What is still not exercised

* The run is one instance of Quantum Chorus over Coda, not the composed system
  with the gate: the declined validators' participation at `D + 2Δ` is an
  input of the run, not the gate's catch-up (the composed stall run, X3's
  stretch (b), stays open).
* The Byzantine validator never sends; the positive vote is a correct
  participant's own.
* Coda runs one view and decides in it; its leader rotation and view changes
  are not exercised (as in the fallback witness).
* In the stretch run nothing of Quantum Chorus happens after GST but halted
  validators idling; (L-eager) is met before GST trivially.
* (L-instant) and (S-timely) are not premises of the two claims and are not
  proven on this run (the slot is not timely: validators 1 and 2 participate
  late).
* The third `Δ` of slot totality (a halt before `D`) remains unwitnessed
  (gap G1's last item).

## 6. Findings

None. Every premise of `QChorus.bounded_halting` and `QChorus.slot_halting`
holds as stated on a run of the mixed case; no premise or statement was
changed. One observation: the declined validators receive validator 0's
positive vote and fallback path vote although (N-delivery) does not owe them
(`VoteNotOwed`, `PathVoteNotOwed`); the run delivers them anyway, which the
model allows (`recv_vote`, `recv_pathvote` take a declined recipient).

## 7. For the documentation stage: index rows and pins

| Declarations | Statement |
|---|---|
| `QChorus.WitnessMixed.premises_satisfiable`, `run_bounded_halting`, `run_slot_halting` | the premises of bounded halting and slot halting can hold together in the mixed case of FixedSchedule.md §4.3, with Coda running and the fallback part admissible for the bound with a correct input: a run (4 validators, one Byzantine) in which two correct validators decline, the third holds `2f` `⊥` votes and one positive vote and forms a fallback entry, the declined ones participate at `D + 2Δ`, and the slot ends through Coda; both theorems applied (bounds 30 and 33) |
| `QChorus.WitnessMixed.run_mixed`, `run_fallback_entry`, `run_declined_wait`, `run_inputs_at`, `run_halts` | what that run does: the mixed state at `D + Δ`, the fallback entry, the declined validators not participating before clock 3, every correct validator's input to Coda and its halt at clock 3 |
| `QChorus.WitnessMixed.BeforeGst.premises_satisfiable`, `run_bounded_halting`, `run_slot_halting`, `run_view_before_gst`, `gcrun_boundedAdmissible` | the same with GST at 4: a view of Coda is entered before GST and (T-bounded) has an instance; both theorems applied (bounds 31 and 36) |

Pins, each `[propext, Classical.choice, Quot.sound]`, are in the files
themselves: `QChorus.WitnessMixed.{premises_satisfiable, run_bounded_halting,
run_slot_halting, run_mixed, run_fallback_entry, run_declined_wait,
run_inputs_at, run_halts, fbBounded, mcrun_admissible}` and
`QChorus.WitnessMixed.BeforeGst.{premises_satisfiable, run_bounded_halting,
run_slot_halting, gcrun_boundedAdmissible, run_view_before_gst}`. The root
module does not import them yet (built by the library glob): the
documentation stage adds `import QuantumCadence.QChorus.WitnessMixed` and
`import QuantumCadence.QChorus.WitnessMixed.BeforeGst`. Status: G1's "mixed
case" and "a view of Coda entered before GST under Quantum Chorus" closed.

## 8. Build

`scripts/container.sh build` (the library glob) green, no warning: ✅ 2883,
♻ 554, ❌ 0, 💥 0, ⏱ 0. The new modules contain no Veil sweep. No model file
changed, so the locality check, the explorer and the guide are unaffected.
`scripts/links.py`: no broken link.
