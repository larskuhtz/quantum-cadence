# Status and plan

Read this first when resuming. The design is [Design.md](Design.md); this
file says where the work stands and what comes next. Update it at the end
of every session.

## Where things stand (2026-12-04)

* **Repository**: local only, branch `master`, no remote yet.
* **Paper target**: commit `4e799f2` of the paper repository (Design §0).
* **Design**: written ([Design.md](Design.md)); fidelity review against the
  paper pending (stage S1).
* **Scaffold**: toolchain `v4.32.0`, dependency pins identical to the
  Cadence project's manifest (Verso entries left out), Mathlib cache
  fetched, `ProofPrelude`/`Tooling`/`scripts/scratch.sh` carried over,
  `QuantumCadence/Smoke.lean` written.
* **Nothing has been built or verified yet.** Building Veil needs `npm`
  (its widget step); this machine has no Node. `clang` is at
  `/usr/lib/llvm-19/bin` and must be on `PATH` for cvc5. Once Node is
  available:
  `PATH=/usr/lib/llvm-19/bin:$PATH LEAN_NUM_THREADS=8 lake build Veil && lake build`.

## What is proven

Nothing yet.

## What will not be formalized (and why)

* "Every `Chunk`, `Vote`, `PathVote` carries exactly one signature" (Lemma
  (`lem:qv:complexity`), first sentence): a statement about message
  formats, which the model does not have. The send counts of that lemma are
  proven.
* The word count of Lemma (`lem:coda:memory_complexity`): its formal
  content here is the two-view window and the echo count.
* Section 6 (the Conductor), hiding, quiescence, the retrieval mechanism:
  Design §0.

## Stages

Each stage has an exit criterion. A stage that touches a model file bundles
its model edits into one cold re-solve.

| Stage | Content | Exit criterion |
|---|---|---|
| S0 | Scaffold and dependency build | `lake build` green; smoke model's axiom pin holds |
| S1 | Design review against the paper | every action, rule and statement of Design §4–§7 checked against the pseudocode and appendices; findings resolved in Design.md |
| S2 | Trust scaffolding: index page, locality check script, CI skeleton, `CLAUDE.md`, skill | index builds; the locality script runs on the smoke model |
| S3 | Spikes (Design §9), each with a negative control | a decision recorded in Design §9 for each of the five |
| S4 | Support files carried over: `QuorumCounting`, `ByzQuorum`, `ViewOrder`, `Run`, `Fairness`, `Timed`; `Encoding.lean`; `Interfaces.lean` | all build; each primitive class has a model instance |
| S5 | `Coda.lean` and its family: agreement, strong unanimity, obligation, the `one_*` invariants | `#veil_status Coda` n/n real at the predicted count; `Coda ⊨ FallbackConsensusSafety`; a `sat trace` or witness that a decision and an `allsafe` decision are reachable; one mutation test |
| S6 | `QChorus.lean` and its family: Design §5.4 | `#veil_status QChorus` n/n real; witness that fast, fallback and gadget finalization are each reachable; one mutation test (acceptance of fast entries without corroboration) |
| S7 | `System.lean`: Quantum Chorus at the Coda instance | every §5.4 property with no contract hypothesis; axiom pins |
| S8 | Timed layer, Quantum Chorus claims (Design §5.5) against the contract, each with its witness | claims and premises reviewed as statements before proofs; `Premises.md` |
| S9 | Paper label map and citation check; guide; README | citations checked mechanically |
| S10 | Coda liveness: `Coda.unanimous_fast`, then `Coda.termination`; `FallbackConsensusTemporal` instance; composed witness | the temporal instance from named premises; Lemma (`lem:qv:acc-f`) with no contract hypothesis |
| S11 | Counting results (Design §6.5) | pinned |
| S12 | Independent audit of statements, premises and model fidelity | findings resolved or recorded |

S8 and S10 are the bulk of the effort. S5 and S6 can run in parallel once
S4 is done; their re-solves are serialised.

## Open questions for the owner

1. Node/npm on the build machine (see above).
2. Scope: the Conductor (Section 6) is treated as out of scope because the
   paper specifies no algorithm and states no lemma for it.

## Session log

* 2026-12-04 — kickoff. Decision: separate repository. Digests of the
  Cadence project (`docs/dev/`). Scaffold written, build blocked on Node.
  Design written.
