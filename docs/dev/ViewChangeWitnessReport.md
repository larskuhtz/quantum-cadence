# Coda witness with view changes (stage R3)

Working note on
[QuantumCadence/Coda/Witness/ViewChange.lean](../../QuantumCadence/Coda/Witness/ViewChange.lean)
and the files it imports (namespace `Coda.ViewChangeWitness`). Not part of
the audit surface. Every end lemma is pinned at
`[propext, Classical.choice, Quot.sound]` at the end of `ViewChange.lean`.

## Why

Every earlier Coda witness ([Witness.lean](../../QuantumCadence/Coda/Witness.lean),
[Witness/Termination.lean](../../QuantumCadence/Coda/Witness/Termination.lean),
[Witness/Latency.lean](../../QuantumCadence/Coda/Witness/Latency.lean)) decides
in view 1, so the termination bound `τ(V*) + 5Δ` and the latency constant
`(9k + 5)Δ` were met with slack, never exercised by a run that needs a view
change, and no run spent a view with a Byzantine leader.

## The run

Configuration: the termination witness's (`Fin 4` under
`byzNodeSetFinGen 4 1`, validator 3 Byzantine, passed explicitly with the
`inferInstance` guard; one proposer; entries and meta-blocks `Bool`,
`ent x _ = x`, `ALLSAFE = false`; views `ℕ`, view 1 the number `0`; time `ℕ`,
`Δ = 1`). The leader schedule differs: view 1 has no leader, **view 2 is led
by the Byzantine validator 3**, validator 0 leads every view from 3 on. So
(L-rotation) holds at `k = 3` and fails at `k = 2` (views 1 and 2 have no
correct leader). Inputs disagree: validators 0 and 1 start with `true`,
validator 2 with `false`.

| Indices | Clock | What happens |
|---|---|---|
| 0–11 | 0 | `start` ×3, every `VOTE1` received; no meta-block has 3 `VOTE1`s, nobody locks |
| 12–50 | 5 | view-1 timers expire; `timeout` ×3 (`VOTE2(NONE, own input)`), receipts, `accept_none` ×9; `vc_guard` ×3: no lock, the guards of validators 0 and 1 (`f+1`) share `true`, echo `true`; echoes received; `enter_next` into view 2 |
| 51 | 5 | view 2: the Byzantine leader sends no `PREPARE`; nothing enabled |
| 51–128 | 10 | view-2 timers expire, the same view change (all guards now `true`), `enter_next` into view 3, validator 0 broadcasts `PREPARE`, `vote1`, `lock`, `accept_lock`, `decide true` ×3 |
| `54 W + 21 + o`, `W ≥ 2` | `5W + 5` | nobody stops, so the termination witness's 54-step period (`periodLabel`) repeats for ever |

The step check is split for parallel builds:
[ViewChangeRun.lean](../../QuantumCadence/Coda/Witness/ViewChangeRun.lean)
(states, labels, clock, scoped tactics),
[ViewChangeSteps1.lean](../../QuantumCadence/Coda/Witness/ViewChangeSteps1.lean)
and [ViewChangeSteps2.lean](../../QuantumCadence/Coda/Witness/ViewChangeSteps2.lean)
(the first 129 steps, literal indices),
[ViewChangePeriod.lean](../../QuantumCadence/Coda/Witness/ViewChangePeriod.lean)
(the period at a symbolic view `W + 2`),
[ViewChangeQuiet.lean](../../QuantumCadence/Coda/Witness/ViewChangeQuiet.lean)
(no rule of a correct validator enabled at 12, 51 and every period start;
the lock guard at index 12 is refuted by a counting lemma, `three_members`).

## What is proven

On `run` (GST 0):

* `run_admissible : Admissible 1 run` — (N-delivery) (every message is held
  at the end of its clock plateau, `pend`), (L-eager), (C-none),
  (T-punctual), (L-rotation) at `k = 3`.
* `run_boundedAdmissible : BoundedAdmissible 1 3 run`.
* `run_termination` (`Coda.termination`, `T₀ = 0`), `run_termination_gst`,
  `run_bounded_decision` (`Coda.bounded_decision`, `k = 3`, `t = 0`, bound
  `0 + 32`).
* `run_view_change`: view 2's leader is validator 3 and validator 3 is
  Byzantine; no correct validator has decided at a state with clock below
  10; at state 129 (clock 10) every correct validator has decided `true`, is
  in view 3 (`InView … 2`), and has its timers of views 1 and 2 expired;
  `IsVStar run 0 2 ∧ FirstCorrectEntryAt run 2 88` with `run.clk 88 = 10`.
  So the decision happens in `V*` (view 3), at `τ(V*) = 10`, within
  `τ(V*) + 5Δ = 15`, after a full Byzantine-led view.
* `run_instance_boundedAdmissible`: the unlabelled run is
  `BoundedAdmissible` for `Coda.fallbackConsensusTemporal … 3`, whose `ℓ` is
  32.

On `runG` (same run, GST 10, so views 1 and 2 are entered before GST):

* `runG_boundedAdmissible : BoundedAdmissible 1 3 runG` — (T-bounded) has
  instances: the view-1 timers expire at clock 5 and the view-2 (Byzantine
  leader) timers at clock 10, within `GST + 5Δ = 15`; (T-punctual)
  `beforeGst` likewise; (N-delivery) measured from GST for the messages of
  views 1 and 2.
* `runG_byzantine_view_before_gst`: validator 0 enters view 2 at state 49,
  clock 5 < GST, and view 2's leader is validator 3.
* `runG_termination_gst`, `runG_vstar` (`V*` at `T₀ = GST` is view 3,
  first entered at state 88), `runG_bounded_decision` (`t = 10`, bound
  `10 + 32`).

## For the index page (documentation stage)

| Declaration | Statement | Pin |
|---|---|---|
| `Coda.ViewChangeWitness.run_boundedAdmissible` | the view-change run is `BoundedAdmissible 1 3` (all of `Admissible`, (L-rotation) at 3, (T-bounded)) | `[propext, Classical.choice, Quot.sound]` |
| `Coda.ViewChangeWitness.run_termination` | `Coda.termination` applied to it at `T₀ = 0` | same |
| `Coda.ViewChangeWitness.run_bounded_decision` | `Coda.bounded_decision` applied to it, `k = 3`, `t = 0` | same |
| `Coda.ViewChangeWitness.run_view_change` | view 2 Byzantine-led; nobody decides before clock 10; at state 129 all correct validators decided in view 3 with view-1 and view-2 timers expired; view 3 is `V*`, first entered at clock 10 | same |
| `Coda.ViewChangeWitness.runG_boundedAdmissible` | the same run with GST 10 (Byzantine view entered before GST) is `BoundedAdmissible 1 3` | same |
| `Coda.ViewChangeWitness.runG_bounded_decision` | `Coda.bounded_decision` applied to it, `t = GST = 10` | same |

Also pinned: `run_admissible`, `run_termination_gst`,
`runG_byzantine_view_before_gst`, `runG_termination_gst`, `runG_vstar`,
`run_instance_boundedAdmissible`.

## What it still does not exercise

* **Locks across views.** View 1 fails by disagreement, so the view changes
  go through `vc_guard` (no lock); `vc_lock` appears only in the periodic
  tail, `vc_allsafe`, `amplify` and `catch_up` never fire, and no view
  change carries a lock that some validators hold and others do not.
* **The latency bound is not tight.** The decision is at clock 10, the bound
  is 32 (`t = 0`) or 42 (`t = 10`): §6's chain from the greatest view entered
  by `t` to `V*` is walked for two views, not `k`.
* **Delivery uses no slack.** Every message is received in the plateau of
  its send; nobody crashes; nobody stops (termination's antecedent forces an
  infinite run).

## Findings

None. No premise was hard to meet, and none needed changing. Observations:

* (L-rotation) at the window the leader schedule gives (`k = 3`) is the
  right reading: a Byzantine leader right after the leaderless view 1 makes
  `k = 2` false, and `bounded_decision`'s constant grows to `32`.
* The Byzantine leader's silence costs nothing to model: receptions are not
  rules, so (L-eager) never forces a reception from validator 3, and
  (N-delivery) is owed only for correct senders.

## Secondary: the same under Quantum Chorus (not done)

Not cheap, so not built. What it would need:

* **A reason for Coda's view 1 to fail inside a slot.** In the composed
  witnesses the correct validators input the same entry vector to Coda at
  the same clock, after GST; with identical inputs and no slack in delivery,
  view 1 decides in two delays (`Coda.unanimous_fast`), so there is no view
  change to exercise. Whether Quantum Chorus can hand correct validators
  different Coda inputs was not established here. The candidates are GST
  after the Coda inputs (pre-GST, (T-punctual)'s `beforeGst` lets view-1
  timers expire before the `VOTE1`s arrive), or inputs spread by more than
  `4Δ` through late participation, which the slot's synchronized
  participation (tolerance `d`) may or may not allow.
* **Splicing.** The composed runs (`System.FallbackWitness`,
  `QChorus.WitnessMixed`) embed Coda's state and labels from the fallback
  witness (`cst`, `codaLbl`); a view-change Coda prefix (129 steps here)
  would replace them, and the composed run's steps, quiet states, delivery
  and the `Coda.TimedBoundedAdmissible 1 3` part would be re-proven.
  Validators halt after finalizing, so the infinite tail is not needed:
  `bounded_halting` asks only that nobody stops before `t + ℓ`.
* Estimate: comparable to `QChorus/WitnessMixed*` (about 2000 lines), plus
  the question above.

## Build

* The six new modules: `scripts/container.sh build +QuantumCadence.Coda.Witness.ViewChange`,
  no warnings; elaboration at `CPUS=3`: Steps1 323 s, Steps2 340 s,
  Period 490 s, Quiet 183 s, ViewChange 127 s.
* Full library (`scripts/container.sh build`, incremental on a built
  volume): `Build completed successfully (2091 jobs)`, 0 warnings, markers
  ✅ 2883, ❌ 0, 💥 0, ⏱ 0, ♻ 554 (replayed output of modules already built).
* `scripts/paper-cites.sh`: 0 problems; `scripts/links.py`: 0 broken.
