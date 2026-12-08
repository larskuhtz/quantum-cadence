# Independent reading after C4

Working note, not part of the audit surface. A separate session read the
theorem statements of the fixed-schedule branch against
[FixedSchedule.md](../FixedSchedule.md) §3 and tried to break §4.1, §4.3 and
§4.5 under the rules as the models state them (§9, "Readings that are not
the author's"). It read the merge `60c7afd` (stages F0, O1, O2, C2, C3, C4,
K, X1, X5). Below is its summary as delivered, then which of its points
were closed, and by which stage.

## The reading, as delivered

**Verdict: no break.** The statements match FixedSchedule.md §3; no
execution defeats §4.1, §4.3 or §4.5 under the models' rules. Locality: no
finding on the four models.

Gaps:

* **G1.** The witnesses of Quantum Chorus with declining
  ([WitnessDecline.lean](../../QuantumCadence/QChorus/WitnessDecline.lean):
  `Empty`, `DeclinedHalt`;
  [WitnessBounded.lean](../../QuantumCadence/QChorus/WitnessBounded.lean):
  `DeclineParticipate`) all run at one instant (clock 0 = `D` = GST, time
  `ℕ`, no Byzantine validator). (N-delivery) is met only through the
  disjunct for a halted recipient; `DeclineParticipate` is the degenerate
  case of declining and opening at `D`; `FbBoundedAdmissible` holds
  vacuously (nobody inputs to Coda). No witness of case A or of the mixed
  case of §4.3, or of the `ℓ_fb` term; none with the premises of Quantum
  Chorus together with a Coda part that has a correct input and is
  admissible for the bound. The run that needs the third `Δ` of slot
  totality (a halt before `D`) is not witnessed.
* **G2.** `Composed.witness_reachable` is only the initial state, at a
  configuration in which nobody can participate (`pnode := id` against
  `is_proposer := false`; the gate's `behind` is false everywhere).
  `Composed.Config` lacks: `is_proposer i s ↔ ∃ p, pnode s p = i`;
  `t_dead s = start_time s + Δ`; one clock for the gate and the instances;
  the existence of a good root other than `⊥`.
* **G3.** The positional claims take `Glue.IsLog st i L`; no theorem gives
  a log at a reachable state.
* **G4.** The vote part of `LInstant` is not weakened by `VoteNotOwed`.
  Sound under (S-timely) and `0 < Δ`, but the composed censorship claim must
  take (L-instant) only for timely slots.
* **G5.** `bounded_decision` is met vacuously when `BoundedAdmissible` is
  empty (Coda's instance at every `k`, `k = 0` included); the composed claims
  should surface (L-rotation) at `k` and (T-bounded) as named premises.
* **G6.** `Gate.Witness.run` is the eager run: no laggard, no stall.

Wording:

* **W1.** FixedSchedule.md lacks F-C4-1 and the gate's (S-clock),
  `NoMaxOrder`, sign conditions and `1 ≤ B`.
* **W2.** The header of [Glue.lean](../../QuantumCadence/Glue.lean)
  overstates "no invariant restates" a contract property:
  `finalized_agreement` is the slot consensus's agreement (proven, not
  assumed).
* **W3.** The batching lemma is not linked to (N-delivery) until
  `decline_votes_delivered`.
* **W4.** The new `sat trace`s pass thresholds with one reception (the
  existing practice).

Found sound: every claim against §3, the constants included (slot halting
is `T_s + 9Δ + ℓ` at `d = 3Δ`); the sign conditions necessary and
sufficient; (T-bounded) a reasonable premise on the environment, compatible
with (T-punctual), with a real instance in `Coda.LatencyWitness`; the
weaker (N-delivery) verbatim §5.1 and sound; the guard table as §2.2; every
fallback action needs `local_participating`; the contract discipline
(first-order safety fields, joins by `rfl`, no axiom, no `sorry`); the pins
`QChorus` 2184/2184, `Glue` 88/88, `Gate` 20/20.

## What was done with it

| | Status |
|---|---|
| G1 | **closed**. By X3: `Composed.Witness.Fallback` is a run of Quantum Chorus with a fallback path whose Coda part is admissible for the bound with a correct input, and `QChorus.bounded_halting` is applied to it ([ComposedWitnessReport.md](ComposedWitnessReport.md) §5). By W2 ([MixedWitnessReport.md](MixedWitnessReport.md)): the mixed case of §4.3 with Coda running, `QChorus.WitnessMixed.premises_satisfiable` (bounded and slot halting applied, case A of slot halting), and a view of Coda entered before GST under Quantum Chorus, `QChorus.WitnessMixed.BeforeGst.premises_satisfiable` with `run_view_before_gst`. By W3 ([TimedDeclineWitnessReport.md](TimedDeclineWitnessReport.md)): declines spread over time, before GST, with deliveries to live recipients and both bounds of empty termination reached, `QChorus.WitnessTimed.Empty.premises_satisfiable`, `run_bounds_reached`, `run_receives_live`; the third-`Δ` run, with a Byzantine validator and the weaker (N-delivery) in use, `QChorus.WitnessTimed.ThirdDelta.run_third_delta_reached`, `run_not_owed`; a validator behind that declines at `D` and participates a `Δ` later, `QChorus.WitnessTimed.Behind.run_behind`. By R2 ([ComposedMixedWitnessReport.md](ComposedMixedWitnessReport.md)): the mixed case inside the composed system, `Composed.Witness.Mixed.premises_satisfiable`. Not witnessed still: the term `ℓ_fb` in a bound that is reached ([Status.md](../Status.md) has the open list). |
| G2 | **closed** by X2: `Composed.Configured` has `OnSchedule` (`D_s = start(s) + Δ` and (S-config) per slot), `ProposersAgree` and `RootAvailable` (finding F-X2-1), and the composed run has one clock (`Composed.TSysRun`); [ComposedReport.md](ComposedReport.md) §2, §5. `Composed.witness_reachable` stays the initial state at `Composed.witnessConfig`; superseded by X3's `Composed.Witness.premises_satisfiable`, a run at a configuration that meets `Composed.Configured`. |
| G3 | **closed** by X2: `Glue.exists_log`, `Composed.system_exists_log`. |
| G4 | **closed** by X2: `Composed.LInstantTimely` asks (L-instant) of timely slots only. |
| G5 | **closed** by X2: the composed premises name (T-bounded) (`Composed.CodaBounded`) and (L-rotation) at `k` (`Composed.Configured.rotation`). |
| G6 | **closed** by W4 ([GateWitnessReport.md](GateWitnessReport.md)): `Gate.WitnessStall.premises_satisfiable`, a run with GST 12 in which the gate blocks a slot (`stall_blocks`, `stall_delays`), the clock passes an enabled opening before GST (`slow_before_gst`) and a validator lags (`laggard`); the four gate claims applied. W1 adds a stall of the composed system (`Composed.Witness.Stall.run_stall`), R1 a stall over the gate's full width in the composed system (`Composed.Witness.Backlog.width_blocks`, [BacklogWitnessReport.md](BacklogWitnessReport.md)). |
| W1 | **closed** by X2: FixedSchedule.md §3.1. |
| W2 | **closed** by X4: the header of Glue.lean names `finalized_agreement` as the one invariant with the form of a contract field, proven from it. |
| W3 | **open**, as wording: [Batching.lean](../../QuantumCadence/Batching.lean) states the network shape of (N-delivery) and stops at arrival; the link to the premise is `Composed.decline_votes_delivered`. |
| W4 | **open**, existing practice: a trace that passes a threshold with one reception per validator shows reachability, not a run with every message. |
