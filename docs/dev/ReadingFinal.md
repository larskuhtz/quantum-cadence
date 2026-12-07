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
