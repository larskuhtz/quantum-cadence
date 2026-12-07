# Porting the fixed schedule to Quantum Cadence — working notes

Working notes of the session that started the port (2026-12-07). Not part of
the audit surface. They record what was read, what was found and the design
decisions proposed, so that a later session does not repeat the survey.
Nothing here is implemented or proven yet.

**Superseded by [../FixedSchedule.md](../FixedSchedule.md)**, the
specification of the change and the authority for every stage. §3 to §6
below are the proposals it started from; where the two differ, the
specification holds. It differs in: the delivery premise (its §5.1), the
totality constant and `Λ` (its §3 and §4.2), the fallback-latency constant,
which needs a premise these notes do not name (its §6), and the stage
contents (its §9). §1, §2 and §7 below are not repeated there.

## 1. Sources

* **The proposal**: the artifact "Cadence on a fixed slot schedule",
  revision 23, `https://claude.ai/artifact/MjjfcRF66192P7yAyBfTpW`. Chapter 1
  is proposal A for Cadence; chapter 2, "A for Quantum Cadence", is the
  assessment this port starts from (rules table, "A validator that is behind
  must be able to finalize any outcome", "What would need work", nine
  items).
* **Cadence's formalization of A**: repository `../cadence`, branches
  `origin/fixed-schedule` (plan only) and the stack `fixed-schedule-o1`,
  `-o2`, `-c1`, `-review-o`, `-c2` … `-c5`, `-x1`, `-x2`, `-x3`, `-x5`,
  `-x4`, `-review-x` (tip; pull requests #109 to #122, none merged). Its
  specification is `docs/FixedSchedule.md` at the tip (744 lines): the rules
  §2, the claims §3, the sketches §4, the stage plan §6, the defaults §8.
  Read a file of the tip with
  `git -C ../cadence show origin/fixed-schedule-review-x:PATH`, a stage's
  change with `git -C ../cadence diff origin/fixed-schedule-<prev>...origin/fixed-schedule-<stage>`.
* **The implementation for Cadence**: `../../monad-bft` (that is
  `~/c/monad-bft`), branch `lars/mcp/fixed-schedule-impl`; the hand-off
  document is `monad-mcp-cadence/docs/fixed-schedule-handoff.md` on branch
  `lars/mcp/fixed-schedule`. Not read yet. It is for Cadence's Chorus; of
  use here mainly for range messages (its §8).
* **The paper**: `~/c/papers/quantum-cadence` at `4e799f2`. Section 6
  (`sec:conductor`) outlines the Conductor (windows, a signature-free ACS,
  completion at halting, `FinalizedUpTo`) and specifies nothing.

## 2. Where the two formalizations differ, for this port

| | Cadence (stack tip) | Quantum Cadence (`master`) |
|---|---|---|
| Orchestrator | the gate model `FixedSchedule.lean` and its timed claims, replacing the Conductor | none; Section 6 is out of scope (Design §0) |
| Multi-slot glue | `Cadence.lean`, consuming `SlotConsensusSafety` and `OrchestratorSafety` | none; the model has one slot and no slot numbers |
| Slot-consensus contract | `SlotConsensusSafety` / `…Temporal` / `…WithTotality` | none; only `FallbackConsensus*` between Quantum Chorus and Coda |
| Recording needs participation (C1) | a change | already so: every handler but `participate` and `propose` requires `local_participating i ∧ ¬ local_halted i`, `recv_chunk` included |
| Decryption shares (C2, C5) | a rule and a theorem | nothing to do: the paper leaves hiding out |
| Certificates | all-`⊥` certificates, commit certificate | none; validators count messages; the halting gadget replaces the commit certificate |
| Fallback latency | `ℓ_MVBA`, derived | Coda has no closed-form constant: `Coda.termination` bounds the decision by `τ(V*) + 5Δ`, with `V*` depending on the run |

So the port is more than a change to existing files: the gate, a
slot-consensus contract, the glue and the composition are new here.

## 3. The rules for Quantum Chorus (proposed)

A new row `local_declined i` and a new action `decline i e`:

* `decline i e` — requires `¬ is_byz i`, `¬ local_participating i`,
  `¬ local_halted i`, no vote sent yet (`∀ E, ¬ msg_vote i E`),
  `t_dead ≤ now`, and `vent e P = bot` for every `P`. Sets
  `local_declined i` and `msg_vote i e`. It is the ordinary `Vote` with every
  entry `⊥`.

Write *active* for `local_participating i ∨ local_declined i`. A validator
that is active and not participating is *only declined*.

| Action | Guard on participation after the change |
|---|---|
| `recv_vote`, `recv_pathvote`, `recv_finalized` | active |
| `entry_fast i p v` | participating, or only declined and `v = bot` |
| `pathvote i f` | participating, or only declined and every entry of `f` is fast for `bot` |
| `note_fast i p v` | participating, or only declined and `v = bot` |
| `fast_finalize i x` | participating, or only declined and `x` is `bot` at every proposer |
| `echo_finalize i x`, `halt i x` | active, for any `x` (chapter 2: a validator that is behind must be able to finalize and halt with any outcome through the gadget) |
| `recv_chunk`, `vote`, `entry_fb_root`, `entry_fb_bot`, `speculate`, `accept_fast`, `accept_fb`, `fix_clean`, `adopt_*`, `fb_input`, `fallback_finalize` | participating, as now |
| `participate`, `propose` | unchanged; both stay enabled after a decline (`propose` for the validator that is a proposer), and the validator continues from the state it is in, with its vote cast |

A validator that is neither participating nor declined stays silent and
keeps nothing, as now.

**Why safety should be cheap.** No invariant of `QChorus.lean` mentions
`local_participating` (checked by name; to be confirmed by reading). Every
step open to a declined validator is a step of a participating one, and
`decline` is `vote` with no chunk held at `t_dead ≤ now`. So the existing
cells should re-solve with the relaxed guards, and `decline` needs the cells
`vote` has.

**New safety properties to state** (the forms of chapter 1's Quiescence and
of "no fallback step while declined"):

* a correct validator that is not participating has no fallback entry, no
  accepted entry, no clean set, no adopted value and no input to the
  fallback consensus;
* a correct validator that declined sent a vote that is `⊥` at every
  proposer; a path vote sent by a correct validator that is not
  participating is fast for `⊥` at every proposer;
* a correct validator that is not participating has finalized only the empty
  meta-block or through the gadget.

**What follows the labels.** `QChorus/Liveness/*`, `QChorus/Schedule.lean`
(the eager class and the reception class are enumerations: `decline` is in
neither until put there), `QChorus/Witness.lean`, `System*`, the locality
check and the explorer (both fail closed on a new construct), the
`#veil_status QChorus` pin, Design §5 and the guide chapters that quote the
model.

## 4. The layer above (proposed)

New files, none imported by the two model families (so an edit to them
re-checks neither):

* `QuantumCadence/SlotInterfaces.lean` — `OrchestratorSafety` /
  `…Temporal` and `SlotConsensusSafety` / `…Temporal`, ported from Cadence's
  `Interfaces.lean` at the tip. Kept out of `Interfaces.lean`, which
  `QChorus.lean` imports.
* `QuantumCadence/Gate.lean` and `Gate/` — Cadence's `FixedSchedule.lean`
  and `FixedSchedule/` (model 319 lines; `Compose`, `Schedule`, `Induction`,
  `Boundedness`, `EagerRun`, `Temporal`, `Witness`). The gate assumes only
  the contract, so it carries over with "completed" read as "halted".
  `complete_slot` keeps its guard "opened".
* `QuantumCadence/QChorus/Compose.lean` — Quantum Chorus over a fallback
  meets `SlotConsensusSafety`.
* `QuantumCadence/Glue.lean` — the glue, a Veil model over both contracts
  with slot-indexed instances. The paper has no glue algorithm; the rules:
  on `open(s)` call `S[s].participate()` (or `propose`); when `D_s` passes
  and `s` is not opened call `S[s].decline()`; append a finalized
  meta-block to the log in slot order, opened or not; call
  `orch.complete(s)` once `S[s]` has halted and `s` is opened. No
  `abandon`: halting ends the instance, and when a slot's broadcasts may
  end stays open, as in the paper.
* `QuantumCadence/Composed/` — the composed timed claims, the witness,
  blocks and batching.

## 5. The timed claims (proposed), and the constant

`D = D_s`, `T = max(GST, D)`. Punctual decline: by `T` every correct
validator is active in `s`.

* **Halting totality for active validators** — Claim 2
  (`clm:qv:halting`), Lemma 5 (`lem:qv:eventualhalting`), second part, and
  `halting_bound` with "participating" read as "active". This is what gives
  the gate its totality without `FinalizedUpTo`: a correct validator halts
  at `H`, every correct validator is active by `S` ⟹ all halt by
  `max(S, H, GST) + 2Δ`.
* **Empty termination** — every correct validator declines and none
  participates before it has finalized ⟹ all finalize the empty meta-block
  by `T + 2Δ` (votes by `T + Δ`, all-fast-`⊥` path votes by `T + 2Δ`) and
  halt by `T + 3Δ`.
* **The mixed case.** If a correct validator participates before the empty
  outcome is reached, a participant that holds `2f` correct `⊥` votes and
  one Byzantine positive vote forms a fallback entry under (L-eager), and
  the slot goes to Coda. Then, as in Cadence's case A: the opener has halted
  in every slot up to `s − B`, halting totality makes every correct
  validator halt in them and open `s` within `2Δ`, and bounded termination
  applies from the time all participate.
* **Bounded halting, in rely form** — under synchronized participation, once
  every correct validator is active by `t`, all halt by `max(t, GST) + Λ_Q`
  with `Λ_Q ≈ 7Δ + ℓ_fb` (4Δ until all participate, 2Δ to the input, `ℓ_fb`
  for the fallback, Δ to halt). To be re-derived when stated.
* **`ℓ_fb` is the open item.** It needs a contract field of
  `FallbackConsensusTemporal` ("every correct party has input by `t ≥ GST`
  and none has stopped by `t + ℓ_fb` ⟹ all have decided by `t + ℓ_fb`") and
  its proof for Coda. Coda's proofs take "no correct validator ever stops"
  and bound the decision by `τ(V*) + 5Δ`; a constant needs a bound on view
  entry times under (L-rotation) and the no-stop hypothesis restricted to an
  interval. Proposed: state everything above it over the contract field, and
  make Coda's constant a stage of its own, which can run in parallel because
  it touches only Coda's files.
* **Delivery premise.** (N-delivery) owes a message to a recipient whose
  receive action is enabled. With the change that is an active recipient.
  A weaker form (positive votes and path votes owed only to a participant)
  would cover an implementation that drops them while declined, the
  bounded-memory question of chapter 2. To be decided when the premise is
  restated.

## 6. Stages (proposed)

Stacked branches with draft pull requests, as in Cadence; `fixed-schedule`
is the integration branch (created from `origin/master` at `463059f`, with
these notes).

| Stage | Content | Needs |
|---|---|---|
| F0 | `docs/FixedSchedule.md`: rules, claims, sketches, plan; an adversarial reading of the rules | |
| O1 | the gate model, `OrchestratorSafety`, its instance | |
| O2 | the gate's timed claims in rely form, the witness | O1 |
| C2 | `decline` in `QChorus.lean`: guards, new safety properties, pins, traces; the liveness files, witnesses, scripts and documents follow | |
| C3 | restated premises; halting totality for active validators; empty termination | C2 |
| C4 | the contract field for `ℓ_fb`; bounded halting in rely form | C3 |
| K | Coda's latency constant, the instance of the new field | C4's field |
| X1 | `SlotConsensusSafety` and Quantum Chorus's instance; the glue; system safety: logs agree position by position and have no gap | O2, C2 |
| X2 | the composed timed claims: the gate's relies discharged, liveness, recovery, bounded concurrency, censorship resistance | C4, X1 |
| X3 | one composed run meeting all premises | X2 |
| X5 | range messages (batching) and blocks | X1 |
| X4 | index page, Status, Design, Premises, guide | X3 |

O and C touch disjoint files until X1; K touches only Coda's. Stage
sessions should keep their axiom pins in their own files and leave the index
page and the shared documents to X4, so that the stack rebases cleanly.

## 7. Practical

* One git worktree and one build volume per concurrent build
  (`VOLUME=qc-lake-<name> scripts/container.sh …`, cloned from
  `qc-lake-dev`; CLAUDE.md, "Build"). The machine has 16 cores and 121 GB.
* Commits are SSH-signed through the owner's forwarded agent; if
  `ssh-add -l` hangs, queue the commit in `.git/pending-commits/` and do not
  bypass signing. Work goes on branches with draft pull requests; never push
  to `master`, never merge.
* Sub-sessions: Opus at medium or high effort for work with a clear exit
  criterion (ports, proofs, builds); the most capable model only for design
  and deep review.
