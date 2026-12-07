# Coda's latency constant — report (stage K, proof work)

Working note on the proof of the fallback-latency constant of
[FixedSchedule.md](../FixedSchedule.md) §6 for Coda. Plain Lean over the
runs of [Schedule.lean](../../QuantumCadence/Coda/Schedule.lean): no Veil
command, no model change, no new VC. Not part of the audit surface.

## What is proven

`Coda.bounded_decision : BoundedDecisionClaim Δ k ((9 * k + 5) • Δ) th`
([Latency.lean](../../QuantumCadence/Coda/Latency.lean)). The constant is
§6's sketch exactly: **`ℓ_fb = (9k + 5)Δ`** for the rotation window `k`.

* **Statements**, in [Schedule.lean](../../QuantumCadence/Coda/Schedule.lean),
  committed before any proof:
  * `TimerBounded Δ r` — (T-bounded): if a correct validator enters a view
    at a state before GST, `expire_timer` for it happens at a step whose
    time is at most `GST + 5Δ`.
  * `BoundedAdmissible Δ k r` — `Admissible Δ r`, `LeaderRotation k th` at
    the named window, and `TimerBounded Δ r`.
  * `TimedBoundedAdmissible Δ k tr` — the same on the contract's runs,
    through a labelling, as `TimedAdmissible` reads `Admissible`.
  * `BoundedDecisionClaim Δ k ℓ th` — `ℓ` a parameter: in a
    `BoundedAdmissible Δ k` run, if `t ≥ GST`, every correct validator has
    started with some input by `t`, and none has stopped at any state with
    clock at most `t + ℓ`, every correct validator has decided by `t + ℓ`.
* **The theorem's hypotheses** are those of `Coda.termination` and nothing
  else: `Fintype node`, `Fintype proposer`, `ByzNodeSetHonestQuorum`,
  `IsOrderedCancelAddMonoid time`, `0 < Δ`, `EntryVectorsAreMetaBlocks th`,
  `ViewsHaveSuccessors view`.
* **On the contract's runs**: `Coda.bounded_decision_timed` is the theorem
  in the shape of §6's `BoundedDecision` (over `TimedCodaRun` with
  `TimedBoundedAdmissible Δ k`, `byTime`, `TotalOrder.le`), and
  `Coda.timedBoundedAdmissible_admissible` is the law
  `boundedAdmissible_admissible`. The class fields of §6 are therefore
  `ℓ := (9 * k + 5) • Δ`, `BoundedAdmissible := TimedBoundedAdmissible Δ k`,
  and the two theorems; no definition in `Interfaces.lean` was needed for
  this stage, and `QuantumCadence/FallbackLatency.lean` was not created.
* **Witness**: [Witness/Latency.lean](../../QuantumCadence/Coda/Witness/Latency.lean),
  the termination witness's run with GST at 5 (`runG`). View 1 is entered
  at clock 0, before GST; its timers expire at clock 5, within
  `GST + 5Δ = 10` (`boundedG`). `runG_boundedAdmissible : BoundedAdmissible 1 2 runG`,
  `runG_view_before_gst`, `bounded_decision_premises_satisfiable` (every
  hypothesis and antecedent together, with a view entered before GST),
  `runG_bounded_decision` (the theorem applied, `t = 5`, bound `5 + 23`),
  `runG_contract_boundedAdmissible` (the unlabelled run, for the contract).
  In this run every correct validator decides at clock 0, so the witness
  shows the premises consistent, not the bound tight.

## The decomposition

| Step | Lemma | File |
|---|---|---|
| Claim 15 from any reference time `t ≥ GST`: a view entered by `N` (`clk N ≤ t`), nobody above it and nobody stopped up to `t + 2Δ`, is entered by every correct validator by `t + 2Δ` | `entry_by` | [GoodView.lean](../../QuantumCadence/Coda/Liveness/GoodView.lean) |
| Delivery by a deadline from `t ≥ GST`, with the time of receipt at or after GST | `deliver_by` | GoodView.lean |
| Step 3 of Claim 13 at one clock reading: the common echo | `echo_common` | [ViewChange.lean](../../QuantumCadence/Coda/Liveness/ViewChange.lean) |
| (L-eager) from any index, before GST too | `settles_ref` | [Basic.lean](../../QuantumCadence/Coda/Liveness/Basic.lean) |
| The view change in `2Δ`: all in `V` with timers expired by `t + 7Δ` ⇒ `V + 1` entered by `t + 9Δ` (VOTE2 by `t + 7Δ`, acceptance by `t + 8Δ`, common echo at `t + 8Δ`, entry by `t + 9Δ`) | `leave_by` | [Timed.lean](../../QuantumCadence/Coda/Liveness/Timed.lean) |
| §6 step 2: `τ(V + 1) ≤ τ(V) + 9Δ` for `τ(V) ≥ GST` | `view_ends_by` | Timed.lean |
| §6 step 1: the greatest view `M` entered by `t` ends by `t + 9Δ` (uses (T-bounded)) | `first_view_ends_by` | Timed.lean |
| The greatest view entered by `t`, and the last state at or before `t` | `exists_top` | Timed.lean |
| `M + d + 1` entered by `t + 9(d + 1)Δ` for `d < K` | `chain_by` | Timed.lean |
| §6 step 3: `τ(V*) ∈ [t, t + 9kΔ]` | `vstar_by` | Timed.lean |
| Lemma 12 Steps 1–3 in `V*`, with stops excluded up to `τ(V*) + 5Δ` | `good_view_decides_by` | GoodView.lean |
| The bound | `bounded_decision`, `bounded_decision_timed` | Latency.lean |

Differences from §6's sketch, none affecting the constant:

* `V*` is bounded above by the correct-leader view among `M + 1, …, M + k`
  (`LeaderRotation k` at `M + 1`), not located among `M, …, M + k`; `V*`
  can be `M` itself when `M` is first entered at exactly `t`, and then
  `τ(V*) = t`.
* In step 1 the timer of `M` of a validator that entered `M` before GST
  expires by `GST + 5Δ ≤ t + 5Δ`; the `t + 7Δ` of the sketch comes from a
  validator that enters `M` at `t + 2Δ`. Both are covered by `t + 7Δ`.
* Step 1 may start from a state before GST (`clk N ≤ t` with the clock
  jumping over `[GST, t]`); deliveries are measured from `max(clk, GST)`,
  and the timeout of step 1 settles through `settles_ref`, which bounds
  the clock by `max(clk, GST)` instead of requiring `clk ≥ GST`.

## The horizon on stopping

§6 expected the hypothesis "no correct validator ever stops" to be
restricted to a horizon "throughout the lemmas used". It was needed only in
two places, and done as follows; every theorem of `master` keeps its
statement:

* `Fresh` ([GoodView.lean](../../QuantumCadence/Coda/Liveness/GoodView.lean)),
  the internal situation structure of Claim 15 and Lemma 12's rounds: its
  field `nostop` now asks "no stop at a state with clock at most
  `τ(V) + 5Δ`" instead of "at any state". No proof looks at a later state.
  The theorems over `Fresh` (`prompt_entry`, `leader_justified`,
  `vote1_by`, `vote2_by`, `decides_by`) keep their text and become
  stronger; `good_view_decides` keeps its statement and is now the
  corollary of the new `good_view_decides_by`.
* The view-change lemmas of `master` (`Stuck`, `stuck_*`, `all_enter`) are
  eventual and are not used by the bound; they are unchanged in statement.
  Their Step 3 now goes through `echo_common`, which `stuck_echo` and
  `leave_by` share.
* The new lemmas of [Timed.lean](../../QuantumCadence/Coda/Liveness/Timed.lean)
  each take the horizon form directly.

## Findings

* **No premise beyond (T-bounded).** The proof uses `Admissible` (all of
  (N-delivery), (L-eager), (C-none), (T-punctual) `notEarly` and `onTime`),
  (L-rotation) at the named `k`, and (T-bounded), and the configuration
  hypotheses of `Coda.termination`. (T-bounded) is used once, in
  `first_view_ends_by`, for a validator that entered the view in progress
  before GST.
* **§6's statement is provable as stated**, with the constant of its
  sketch.

## Pins

Each file pins its own results at `[propext, Classical.choice, Quot.sound]`:
`entry_by`, `good_view_decides_by` (GoodView); `leave_by`, `view_ends_by`,
`first_view_ends_by`, `vstar_by` (Timed); `bounded_decision`,
`timedBoundedAdmissible_admissible`, `bounded_decision_timed` (Latency);
`runG_boundedAdmissible`, `bounded_decision_premises_satisfiable`,
`runG_bounded_decision`, `runG_contract_boundedAdmissible` (the witness).
The index page, Status, Design and the guide are X4's.
