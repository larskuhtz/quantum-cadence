# Stage report: the gate (stages O1 and O2 of the fixed-schedule port)

Working note, not part of the audit surface. It records what stages O1 and
O2 ported from the Cadence verification project, what changed and why, the
theorems and their premises, and the findings, for stage X4 to carry into
Design.md, Status.md, Premises.md and the guide.

## 1. What was ported

Source: Cadence's `Cadence/FixedSchedule.lean` and `Cadence/FixedSchedule/`
at `origin/fixed-schedule-review-x` (which includes the X1 changes to
`Schedule.lean`, `Compose.lean` and the new `Temporal.lean`), and the
orchestrator classes of its `Cadence/Interfaces.lean` at the same tip.

| Cadence | Quantum Cadence |
|---|---|
| `FixedSchedule.lean` | [Gate.lean](../../QuantumCadence/Gate.lean) |
| in-file sweep (`#check_invariants`, `#gen_theorems`) | per-action proof files [Gate/Proofs](../../QuantumCadence/Gate/Proofs), composed by [Gate/Certify.lean](../../QuantumCadence/Gate/Certify.lean) (`#veil_status Gate: 20/20 real`) |
| `FixedSchedule/Compose.lean` | [Gate/Compose.lean](../../QuantumCadence/Gate/Compose.lean) (safety instance only; the join moved to the contract file) |
| `FixedSchedule/Actions.lean` | [Gate/Actions.lean](../../QuantumCadence/Gate/Actions.lean), with `enabled_<action>_iff` |
| `FixedSchedule/Schedule.lean` | [Gate/Schedule.lean](../../QuantumCadence/Gate/Schedule.lean) |
| `FixedSchedule/Boundedness.lean` | [Gate/Boundedness.lean](../../QuantumCadence/Gate/Boundedness.lean) |
| `FixedSchedule/Induction.lean` | [Gate/Induction.lean](../../QuantumCadence/Gate/Induction.lean) |
| `FixedSchedule/EagerRun.lean` | [Gate/EagerRun.lean](../../QuantumCadence/Gate/EagerRun.lean) |
| `FixedSchedule/Temporal.lean` | [Gate/Temporal.lean](../../QuantumCadence/Gate/Temporal.lean) |
| `FixedSchedule/Witness.lean` | [Gate/Witness.lean](../../QuantumCadence/Gate/Witness.lean) |
| `Interfaces.lean`: `OrchestratorSafety`, `OrchestratorTemporal`, `Orchestrator`, `OrchestratorWithTotality`, `CallerTotality`, `CallerFinalization` | [SlotInterfaces.lean](../../QuantumCadence/SlotInterfaces.lean), imported by neither consensus model |

The rule is unchanged: open `s` once `start(s) ≤ now`, every smaller slot is
opened, and every slot behind `s` (`s' + B ≤ s`) is completed. "Completed"
reads "halted in the slot" (Section 6 of the paper, "Completion at
halting"); the model does not know what completing is, and `complete_slot`
keeps its guard "opened".

## 2. What changed relative to Cadence, and why

1. **Naming and fault pattern (locality).** The rows are `local_opened` and
   `local_completed` (Design §3.1 naming), and the fault pattern is the
   quorum system's `is_byz` (`instantiate nset : ByzNodeSet node nodeset`)
   instead of Cadence's `FaultModel`: `scripts/locality.py` requires a
   `ByzNodeSet` instance to find the validator sort, and the two consensus
   models use the same predicate. The gate reads no quorum predicate; the
   `nodeset` sort is carried along. The instance `Gate.orchestratorSafety`
   is for every quorum system and every theory, with
   `byz := fun n => nset.is_byz n`, the form `QChorus.lean` gives its
   contract. CI now runs the locality check on `Gate.lean`.

2. **The timing premise is (L-eager), not (P-open).** Cadence assumed
   punctual openings directly (`OpenPunctual`: once the local conditions
   hold at clock `c`, the opening comes by `max(c, start(s))`, also before
   GST). Here the gate uses this project's machinery: `open_slot` is the
   gate's one rule action (`Gate.IsRule`, an enumeration; `Gate.IsReception`
   is the empty enumeration), and the run premises are
   * **(L-eager)** `Gate.LEager`: the clock does not move past GST while the
     opening of a correct validator is enabled, the form of the consensus
     models' (L-eager);
   * **(S-clock)** `Gate.SClock`: the run's clock is `now`, and no `tick`
     jumps over a slot's starting time (the form of Quantum Chorus's
     (S-clock), which stops the clock at the slot's deadlines).

   Punctuality becomes a theorem, `Gate.open_punctual`: the opening comes by
   `max(c, start(s), GST)`. Before GST nothing is promised, as for the
   consensus models (a correct validator may be crashed); this is weaker
   than Cadence's premise. `Gate.eager_fires_once` proves
   `EagerFiresOnceClaim` (every rule action disables itself).

3. **Two consequences of (2) for the claims' hypotheses.**
   * **`[NoMaxOrder time]`** on the timed claims. Without a later time,
     (L-eager) forces nothing: a run can rest at the last instant forever
     with an opening enabled (the clock is unbounded, so it reaches that
     instant). The consensus models get the same from `0 < Δ` (Design §7.1,
     "0 < Δ"). It holds at `ℕ`, `ℚ`, `ℝ`.
   * **`0 ≤ Λ`** (Completion, Recovery) and **`0 ≤ Δ`** (Completion), in
     place of Cadence's `0 ≤ Δ + Λ`. The bound `T_s + Λ` (resp.
     `max(start(s), GST + Λ)`) must be at or after GST for (L-eager) to
     force the opening by it. With a negative `Λ` and openings delayed to
     GST the claims are false, so these are sign conditions on the
     constants, not premises a proof introduced: under Cadence's stronger
     (P-open) they were not needed.

4. **The contract classes**, ported to [SlotInterfaces.lean](../../QuantumCadence/SlotInterfaces.lean)
   with the fields unchanged. Doc comments cite the Quantum Cadence paper
   (Section 6 (`sec:conductor`); for (R-tot), its halting-totality sentence,
   Claim 2 and Lemma 5) instead of the Cadence paper's Module 2, Lemma 15,
   Lemma 16 and Definition 6, which have no label here. The join
   `orchestrator_of_temporal` (with `orchestrator_of_temporal_toSafety`, by
   `rfl`) is generic in the contract file, as `fallbackConsensus_of_temporal`
   is; `Gate.gateFull` is built only through it.

5. **Witness.** Four validators, the last Byzantine, through
   `byzNodeSetFinGen 4 1 … (fun i => i = 3)`, passed explicitly
   (`Gate.Witness.nsetW`). Time `ℕ`; `B = 2`, `τ = 5`, `Δ = 1`, `d = 1`,
   `Λ = 9`, GST `3`, as in Cadence.

6. **Proof structure.** The eager run needed two new lemmas for the new
   premises: `Gate.eagerRun_no_open_when_moving` (the clock moves only at a
   block's last step, when every correct validator has opened every started
   slot) and the (S-clock) half of `Gate.eagerRun_sync`. The inductions of
   `Induction.lean` are Cadence's, with `open_by` taking `GST ≤ X`.

Not ported: Cadence's `docs/` changes (Architecture, Locality, Premises
ledger §10, FixedSchedule.md); the explorer page (below).

## 3. The theorems and their premises

All pinned to `[propext, Classical.choice, Quot.sound]` in their own files.

| Theorem | Claim (`Prop`) | Premises |
|---|---|---|
| `Gate.orchestratorSafety` | `Gate ⊨ OrchestratorSafety` | none (every theory, every quorum system) |
| `Gate.eager_fires_once` | `EagerFiresOnceClaim` | none |
| `Gate.boundedness` | `BoundednessClaim B` | `GateWidth B` |
| `Gate.totality` | `TotalityClaim B d` | `GateWidth B`, `1 ≤ B`, `0 ≤ d`, `NoMaxOrder time`, `Sync` ((L-eager), (S-clock)), (R-tot) at `d` |
| `Gate.totality_eventual` | the contract's eventual Totality | as `totality` |
| `Gate.completion` | `CompletionClaim B d Δ Λ`: every slot opened and completed by `max(GST, start(s) + Δ) + Λ` | `GateWidth B`, `1 ≤ B`, `0 ≤ d`, `0 ≤ Δ`, `0 ≤ Λ`, `StartsMonotone`, `GenesisBeforeStart`, `NoMaxOrder time`, `Sync`, (R-tot) at `d`, (R-fin) at `d, Δ, Λ` |
| `Gate.opened_by`, `Gate.recovery` | `RecoveryClaim B d Δ Λ start₀ τ`: slots starting at or after `GST + Λ` opened by their starting time | `GateWidth B`, `1 ≤ B`, `0 ≤ d`, `0 ≤ Λ`, `0 ≤ τ`, `StartTimes start₀ τ`, `GenesisBeforeStart`, `Δ + Λ ≤ B • τ`, `NoMaxOrder time`, `Sync`, (R-tot), (R-fin) |
| `Gate.gateTemporal`, `Gate.gateWithTotality`, `Gate.gateFull` (`gateFull_toSafety` by `rfl`), `Gate.gateFullArch` | `OrchestratorTemporal`, `OrchestratorWithTotality`, `Orchestrator` | the configuration premises above, `StartsUnbounded` (for `admissible_exists`; discharged over an Archimedean time with `τ > 0` in `gateFullArch`), finitely many validators |
| `Gate.run_premises_satisfiable`, `Gate.admissible_exists` | the eager run meets `Sync`, (R-tot), (R-fin) from every initial state | `GateWidth B`, `1 ≤ B`, `StartsMonotone`, `GenesisBeforeStart`, `StartsUnbounded`, `0 ≤ d` |
| `Gate.Witness.premises_satisfiable` | non-vacuity: all premises of all claims in one run | none |

`Λ` is a parameter of (R-fin), the rely on the slot consensus bringing every
slot to its end (halting) by `T_s + Λ`; `d` is the tolerance of (R-tot).
Their values within Quantum Cadence are the business of the composed claims
(stage X2).

## 4. Findings and open points

* **No finding about the paper.** The gate needs nothing of the paper beyond
  Section 3's clocks and Section 6's "completion at halting".
* **Deviation from Cadence, to record in Design §7.1 / Premises.md**: the
  gate's run premises are (L-eager) and (S-clock), not (P-open); the claims
  take `NoMaxOrder time` and `0 ≤ Λ` (and `0 ≤ Δ` for Completion) in place of
  `0 ≤ Δ + Λ` (§2 items 2–3).
* **`docs/FixedSchedule.md`** (stage F0) was not available while O1/O2 ran,
  so the model was not checked against its gate section, and the doc
  comments link to [FixedSchedulePortNotes.md](FixedSchedulePortNotes.md)
  §4 where Cadence's link [FixedSchedule.md] §2.1 was. X4 should relink.
* **Explorer.** The gate has no entry in `scripts/explorer.py`'s `MODELS`
  table and no `explorerPage` in the guide; the guide build does not need
  one (the explorer reads only configured models). Adding it needs a
  `MODELS` entry (`schedule: ("QuantumCadence/Gate/Schedule.lean",
  "IsRule", "IsReception")`, `enabled: "enabled_{action}_iff"` in
  `Gate/Actions.lean`, proofs `Gate/Proofs/{Camel}.lean`, witness
  `Gate/Witness.lean`), the gate's `sat trace` output in the explorer's
  build log (`scripts/guide.sh` builds only the two consensus models for
  it), a decision for the `algorithm` key (the paper has no algorithm for
  the gate), and the `explorerPage` entry (X4).
* **Design and Status** need the gate's rows: Design §0 (scope: Section 6 is
  no longer entirely out of scope), §2 (architecture), §3.2 (a third model
  file under the locality rules), §7.1 (the gate's premises); the index page
  needs the pins of §3.
