# The final independent reading of the fixed-schedule port

Working note, not part of the audit surface. A separate session read the
composed statements of the fixed-schedule branch against
[FixedSchedule.md](../FixedSchedule.md) §3 and §3.1, the premises against
§5, and the composed witness against the end theorems. It read the merge
`4c8c6aa` (stages up to X3 and X4, before X4 folded X3's witness into the
audit surface). Below is its summary as delivered, then what stage
review-x did with each point.

## The reading, as delivered

**Verdict: no break.** The composed statements match FixedSchedule.md
§3/§3.1; the constants are right (`Λ = 9Δ + (9k+5)Δ`; `Δ + Λ ≤ B·τ` only in
Recovery, Censorship resistance and its block form); the premises are named,
and none hides a conclusion; the one-clock design weakens no conclusion
(every conclusion is `∃ n` on composed indices; `slotRun_byTime_iff` is a
genuine iff); the contract discipline is sound; the witness instantiates
exactly the end theorems' premises, with the concrete quorum system guarded;
every finding is recorded with what it led to.

Gaps:

* **G-1.** The audit surface did not know X3's witness. Read before X4's
  fold-in commit `e73df4e`; verified fixed there.
* **G-2.** An unnamed premise. `Composed.SlotAdmissible` and
  `Composed.LInstantTimely` assert `∃` a `Projection`, whose field
  `scheduled : C.Scheduled r` requires every started instance to be stepped
  infinitely often. The header of `Composed/Schedule.lean` states it as a
  fact ("a tick to its own time is always enabled"): enabled is not taken.
  It is not named in Premises.md (per-slot admissibility row), Design §7.1,
  the index page's premise list or the guide. Benign (idle ticks;
  conclusions on composed indices). Fix: name it, or prove a padding lemma.
* **G-3.** No composed Totality theorem, although the table of
  FixedSchedule.md §3 and Design §0 claim it; `Gate.totality` and
  `Composed.caller_totality` are joined only in the private step
  `Composed.gate_run` (`Composed/Liveness.lean`). Fix: a one-line corollary
  `Composed.totality`, pinned and indexed, or reword.

Wording:

* **W-1.** FixedSchedule.md §5.2 calls (G-decline) a consequence of
  (G-eager) and synchronized clocks; in Lean `Premises.decline` is an
  independent field, not derivable (an untouched slot has no (S-clock)).
  Say "assumed, stated by its effect".
* **W-2.** `Configured` admits `τ = 0`, where `Premises` is unsatisfiable;
  `Composed.liveness` is vacuous there. The index page says "`τ ≥ 0`
  apart". Document it (or require `0 < τ` where appropriate).
* **W-3.** `Composed.chunk_participating` (`Composed/Basic.lean`) is a
  reachable-state fact of Quantum Chorus proven in a consumer; its home is
  the QChorus family.
* **W-4.** `Composed/Witness/Fallback.lean` lacks the
  `example : inferInstance = … := rfl` in-scope-instance guard that
  `Witness.lean` and `Run.lean` have.

## What was done with it

Stage review-x. No theorem statement changed.

| | Status |
|---|---|
| G-1 | **closed** by X4 (`e73df4e`), before this stage. |
| G-2 | **closed** by naming. `Composed.SlotScheduled` ([Composed/Schedule.lean](../../QuantumCadence/Composed/Schedule.lean)): once a correct validator is active in slot `x`, `x`'s instance is stepped infinitely often. `Composed.SlotAdmissible.scheduled` ([Composed/Basic.lean](../../QuantumCadence/Composed/Basic.lean)) shows that per-slot admissibility includes it; `SlotAdmissible` and `LInstantTimely` are unchanged, and their doc comments say that the `Projection` they ask for carries it. The header of `Composed/Schedule.lean` states it as assumed, with why it is benign (a `tick` to the run's clock is always enabled and changes only the instance's clock, so idle ticks meet it; every conclusion is read at composed indices). Listed in [Premises.md](../Premises.md) (per-slot admissibility row), Design §7.1 and §7.3, FixedSchedule.md §5.2, the index page's premise list for the composed claims, and the guide chapter "The fixed schedule", each saying the witness meets it by a dovetail. No padding lemma: a run that is not scheduled is turned into one that is by inserting steps, which changes the run, so the statement would be about a different run; left as the documented argument. |
| G-3 | **closed**. `Composed.TotalityClaim` (stated in `Composed/Schedule.lean`) and `Composed.totality` ([Composed/Liveness.lean](../../QuantumCadence/Composed/Liveness.lean)): for every slot, once a correct validator has opened it at index `n`, every correct validator opens it by `max(clk n, GST) + 3Δ`, and every correct validator opens it by `T_s + Λ` (no slot skipped). From `Composed.gate_run`, `Gate.totality`, `Composed.openSync_of_part` and `Composed.completed_by`. Pinned in its file and on the index page (new Totality row); applied to the witness (`Composed.Witness.run_totality`, pinned); in FixedSchedule.md §3.1, Design §7.3, Status, Premises §4, the guide chapter and the front page's claims box. |
| W-1 | **closed**. FixedSchedule.md §5.2: (G-decline) is a premise, assumed and stated by its effect; the row says why it is not derived (`on_deadline` reads the instance's own clock, and (S-clock) is asked only of started instances). |
| W-2 | **closed** by documentation; no statement changed. The doc comment of `Composed.Configured`, the header of `Composed/Schedule.lean`, the index page (whose "`τ ≥ 0` apart" now reads "`τ` apart with `0 ≤ τ`"), Premises.md §2, Design §7.1, FixedSchedule.md §5.2 and the guide's "What to be sceptical about" say that at `τ = 0` no run meets the premises ((G-decline) would need infinitely many openings or declines by one time on an unbounded clock), so the timed claims are vacuous there; the witness has `τ = 1`. |
| W-3 | **closed**, a pure move: `chunk_participating` is now `QChorus.chunk_participating` in [QChorus/Compose.lean](../../QuantumCadence/QChorus/Compose.lean), with its statement and proof unchanged (`tauto` replaced by a two-case proof, since that file does not import Mathlib's tactic). Its one use in `Composed/Basic.lean` names the new home. |
| W-4 | **closed**. `Composed/Witness/Fallback.lean` has `example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = System.witnessQuorums := rfl`. |

After review-x, the witness stages W1–W4 reopened none of these points.
The reading's verdict on the witness ("instantiates exactly the end
theorems' premises") holds for the composed run with a stall as well:
`Composed.Witness.Stall.premises_satisfiable` takes the same tuple, with
`0 < GST` and a decline before GST added, and its per-slot admissibility
(`Composed.Witness.Stall.slotAdmissibleS`) carries the scheduling
condition of G-2, met by the regular witness's dovetail
([StallWitnessReport.md](StallWitnessReport.md)). The thinness of the
witnesses that the reading took as given is narrowed by those stages,
and further by R1–R5: the backlog, mixed and Byzantine composed runs
(`Composed.Witness.Backlog`, `Composed.Witness.Mixed`,
`Composed.WitnessByz`) take the same tuple, at
`System.witnessQuorums` for the last, each with its quorum-system guard;
[Status.md](../Status.md) has what stays open.
