# Stage C2 (declining in Quantum Chorus): report

Working note, not part of the audit surface. The stage is the C2 row of
[FixedSchedule.md](../FixedSchedule.md) §9: the input `decline`, the guards
of §2.2 and the state properties of §3.1 in
[QChorus.lean](../../QuantumCadence/QChorus.lean), and the files that
follow the model.

Lemma 3 (`lem:qv:censorship`), `QChorus.proposal_inclusion`, does not keep
its statement over the model with `decline` (§3 below); it gains `0 < Δ`
(finding F-C2-1, §3a).

## 1. The model

* The row `local_declined`, the action `decline i e` exactly as §2.2 states
  it, the action tag.
* The guards of the §2.2 table: `recv_vote`, `recv_pathvote`,
  `recv_finalized`, `echo_finalize`, `halt` require
  `local_participating i ∨ local_declined i`; `entry_fast` and `note_fast`
  `local_participating i ∨ (local_declined i ∧ v = bot)`; `pathvote`
  `… ∧ ∀ P, pfast f P = true ∧ pval f P = bot`; `fast_finalize`
  `… ∧ ∀ P, fent x P = bot`. Every other guard is unchanged.
* The seven safety properties of §3.1, as stated there:
  `silent_unless_active`, `nonpart_no_fallback` (with "has given the
  fallback consensus no input" as `¬ local_input I ∧ ∀ A, ¬ fb.hasInput
  fb_st I A`), `declined_vote_empty`, `nonpart_empty_only`,
  `nonpart_finalized`, `exclusion_if_unvoted`, `halted_holds_quorum`. Both
  of the last two closed within the budget; neither moves to C3.
* Five invariants: `excl_efast`, `excl_efb`, `excl_adopt`, `excl_input` (the
  `⊥` counterparts of the `incl_*` ones) and `declined_voted`.
* Three `sat trace`s, all satisfiable: `decline_empty_fast`,
  `decline_halt_nonempty`, `decline_participate_fallback`.
* The locality check passes on the model unchanged (27 actions, 0
  findings); `scripts/locality.py` needed no change.

## 2. The proof family

`#veil_status QChorus: 2184/2184 real` (78 properties over 28
transitions), pinned in
[Certify.lean](../../QuantumCadence/QChorus/Certify.lean).

**Cold.** Every verification condition changed statement (the state has a
new row), so the first build missed the proof cache in every file: each of
the 28 proof files reported `0 hits`, and every cell, the manual ones
included, was solved and its tactic run. That build is the cold solve.

Slowest cells, cold, at `CPUS=6`: `entry_fb_root/snap_root` 50.6 s,
`entry_fast/efast_agree` 45.9 s, `fast_finalize/speculation` 37.9 s,
`fix_clean/adopted_fb_bot` 31.5 s, `accept_fast/clean_agree` 30.1 s. The
slowest new cells: `fix_clean/nonpart_no_fallback` 18.3 s,
`accept_fb/nonpart_no_fallback` 17.5 s. No cell is near the budget of
180 s.

**Cells written by hand**, five, each narrowed to the invariants it needs
and closed by the solver (`veil_fol !; veil_solve`), the pattern of the
existing `incl_efb` cells: `adopt_fast/excl_adopt`,
`adopt_fb_root/excl_adopt`, `entry_fb_root/excl_efb`,
`fast_finalize/exclusion_if_unvoted`,
`fallback_finalize/exclusion_if_unvoted`. Written in advance by analogy
with the `incl_*` cells; whether the solver would have closed them against
the whole clump was not tried. The existing manual cells survived
unchanged.

## 3. Finding: Lemma 3 needs `0 < Δ`

`ProposalInclusionClaim` is the one claim of
[Claims.lean](../../QuantumCadence/QChorus/Claims.lean) without the
hypothesis `0 < Δ`. On `master` it did not need it. With `decline` it does:
(S-timely) says that every correct validator participates by `D − Δ`, and a
validator can decline only at `now ≥ D` while not participating; under
(S-clock) a decline step before the participation step has clock
`D ≤ clk ≤ D − Δ`, impossible exactly when `0 < Δ`. At `Δ = 0` (or `Δ < 0`
in an ordered monoid), a correct validator can decline at `D` and
participate at `D` in a timely slot; its vote is then `⊥` for the correct
proposer, and a run along the lines of §4.5 of the specification (two
correct votes for the root, the decline vote and a Byzantine `⊥` vote; a
Byzantine fast `⊥` entry corroborated by those two and accepted into a clean
set) lets a correct validator adopt and input `⊥`, so the claim's statement
is false at `Δ = 0` (argued here, not checked by a trace). (L-instant) does
not help: it speaks of steps labelled
`vote`.

So the sentence of FixedSchedule.md §2.2, "in a timely slot … every
correct validator participates before the deadline and none can decline",
holds for `0 < Δ` only.

The proof of `QChorus.proposal_inclusion` with `0 < Δ` is short: the
lemma `decline_guard`
([Liveness/Steps.lean](../../QuantumCadence/QChorus/Liveness/Steps.lean))
gives the decline's guard, and the clock argument above closes the case.
It would add `0 < Δ` to `ProposalInclusionClaim`,
`QChorus.proposal_inclusion`, `System.proposal_inclusion` and
`System.PaperSetting.proposal_inclusion`, as every sibling claim has it.
That is a change of statement, so it was not made.

## 3a. Findings

* **F-C2-1: Lemma 3 needs `0 < Δ`** (§3 above; where §3 says the change
was not made, it is now made). Decided by the
  orchestrator: the hypothesis is added, as every sibling claim has it and
  the paper's `Δ` is a positive delay bound; a strict guard `t_dead < now`
  on `decline` was the alternative and is not taken. Recorded in
  [FixedSchedule.md](../FixedSchedule.md) §2.2 and §3. The four statements
  that change: `QChorus.ProposalInclusionClaim` (and so
  `QChorus.proposal_inclusion`), `System.proposal_inclusion` and
  `System.PaperSetting.proposal_inclusion`, each gaining `0 < Δ`.

## 4. Other changes of statement, all internal or forced by the guard table

* `System.halt_enabled` (pinned on the index page) is an `iff` with the
  guard of `halt`; its left side now reads `Listening st i` (correct,
  participating or declined, not halted) for the former `Active st i`
  (correct, participating, not halted). The model changed the guard; the
  characterization follows it.
* `Liveness.Active` (correct, participating, not halted) is renamed
  `Liveness.Running`, so that `QChorus.Active` is the specification's
  "active" (participates or has declined). `System.fb_input_enabled` reads
  `Running` with the same meaning. One line of the guide
  ([Models.lean](../guide/QuantumCadenceGuide/Chapters/Models.lean)) named
  the old predicate and names the new one.
* Internal lemmas whose statements were false over the new model:
  `finalized_participating` is now `finalized_active`; `sentVote_new` and
  `vote_step_of_sent` admit `decline`; `NDelivery.finalized_delivered` and
  `NDelivery.finalized_all` take an active recipient. The enabledness
  lemmas of the changed actions state the new guards.

## 5. The mutation test

[NoCorroboration.lean](../../QuantumCadence/QChorus/NoCorroboration.lean)
stays the copy of the model before declining. Regenerated from the new
model ([mkmutant.py](../../spikes/qchorus/mkmutant.py)), its trace exceeds
the trace pipeline's `simp` step budget, the limit the file already
describes; the mutation (`accept_fast` without corroboration) does not
involve declining. Its doc comment says so. It still finds its
counterexample.

## 6. Build and checks

* Full build (`scripts/container.sh build`, the library glob) and the root
  module (`+QuantumCadence`): green, no warning. Markers of the full build:
  ✅ 3091, ❌ 0, 💥 0, ⏱ 0, ♻ 186 (replays of the proof cache stored by the
  cold run). Every pin on the index page holds as written; no pinned line of
  the index page changed. Its prose rows for Lemma 3 ("no hypothesis on the
  configuration") are X4's to update.
* The guide builds and renders; the explorer writes its pages (9 traces of
  Quantum Chorus). `scripts/explorer.py` reads an `assert` of a trace that
  spans several lines (the new traces' asserts do);
  `scripts/explorer-test.sh` names the trace line of
  `speculation_reachable`, which moved, and passes (16 cases).
* `scripts/locality.py` on both models, `scripts/links.py`,
  `scripts/paper-cites.sh`: pass.

# Stage C3 (Empty termination, halting while declined): report

The stage is the C3 row of [FixedSchedule.md](../FixedSchedule.md) §9. No
model file changed; the proof family was not re-solved.

## 1. (N-delivery) in its weaker form

`QChorus.NDelivery` ([Schedule.lean](../../QuantumCadence/QChorus/Schedule.lean))
has the form of §5.1: for votes and path votes, the delivery step may also
be one at which the recipient does not participate and the message is not
owed to it (`VoteNotOwed`: a vote with an entry that is not `⊥`;
`PathVoteNotOwed`: a path vote with an entry that is not fast for `⊥`). The
disjunct is folded into the `held` argument of `DeliveryStep`, so
`DeliveryStep` and `LInstant` keep their statements. Chunks and `Finalized`
messages are unchanged.

Every timed claim of `master` is re-proven under it with its statement
unchanged: the run library's `NDelivery.vote_delivered` and
`pathvote_delivered` take a recipient that participates when the message
is sent, and the new disjunct contradicts participation at the later
delivery step. New: `NDelivery.vote_delivered_of_owed`,
`pathvote_delivered_of_owed`, `votes_all_of_owed`, `pathvotes_all_of_owed`
([Liveness/Basic.lean](../../QuantumCadence/QChorus/Liveness/Basic.lean)),
for a recipient that is active and owed the message. The two witnesses of
`master` ([Witness.lean](../../QuantumCadence/QChorus/Witness.lean),
[System/Witness/Premises.lean](../../QuantumCadence/System/Witness/Premises.lean))
meet the weaker form (one `Or.inl` in the second).

## 2. The claims and the theorems

In [Claims.lean](../../QuantumCadence/QChorus/Claims.lean), each with its
theorem; every pin is `[propext, Classical.choice, Quot.sound]`.

| Claim | Statement | Theorem |
|---|---|---|
| `FinalizeAfterHaltClaim` | restated: `ActiveBy` for `ParticipatesBy` (a weaker antecedent) | `QChorus.finalize_after_halt` |
| `HaltingTotalityClaim` | new: `HaltingBoundClaim` with `ActiveBy`; all halted by `max(T, H, GST) + 2Δ` | `QChorus.halting_totality` |
| `HaltingBoundClaim` | unchanged; proven as the case of `halting_totality_of` in which all participate | `QChorus.halting_bound` |
| `EmptyTerminationClaim` | new: all declined by `t`, none participates before `max(t, GST) + 2Δ` ⟹ all finalized the empty meta-block by `max(t, GST) + 2Δ` and halted by `max(t, GST) + 3Δ` | `QChorus.empty_termination` |
| `SlotTotalityClaim` | new: under `NoEarlyStart` and `PunctualActivity`, one correct halt by `t` ⟹ all halted by `max(t, GST) + 3Δ` | `QChorus.slot_totality` |

The constants proven are those of §3: Claim 2 `+Δ`, halting totality
`+2Δ`, empty termination `+2Δ` (finalized) and `+3Δ` (halted), and
`d_tot = 3Δ` for slot totality.

Statement discipline. `FinalizeAfterHaltClaim` keeps its name with the
stronger reading, as §3.1 names it; the statement of `master` is a
corollary and is still proven as written by `System.finalize_after_halt`
and `System.PaperSetting.finalize_after_halt`, whose statements (quoted by
the guide and pinned on the index page) did not change. `HaltingBoundClaim`
keeps its statement; the reading with "active" has the new name
`HaltingTotalityClaim`. No statement was weakened.

New vocabulary in [Schedule.lean](../../QuantumCadence/QChorus/Schedule.lean):
`DeclinedBy`, `FinalizedEmptyBy`, `NoneParticipatesBefore`, and the two
caller conditions of §5.2, `NoEarlyStart` ("no start before `D − Δ`") and
`PunctualActivity` ("every correct validator is active by `max(GST, D)`").

Proofs. [Liveness/Halting.lean](../../QuantumCadence/QChorus/Liveness/Halting.lean):
`finalize_after_halt_of` now carries an active validator (the echo rule is
open to it); `halting_totality_of`; `halting_bound_of` from it;
`slot_totality_of`, which reads "a decline happens at `D` or later" through
the new reachability fact `declined_after`
([Liveness/Steps.lean](../../QuantumCadence/QChorus/Liveness/Steps.lean)).
[Liveness/Empty.lean](../../QuantumCadence/QChorus/Liveness/Empty.lean):
case B of §4.3. If a correct validator halts by `T + Δ`
(`T = max(t, GST)`), Claim 2 with "active"; otherwise the decline votes
are held by `T + Δ`, the path votes, fast for `⊥` everywhere, are sent by
`T + Δ` (`pathvotes_by_empty`) and held by `T + 2Δ`, and the fast path
finalizes by `T + 2Δ` (`finalized_by_empty`); the second part of Lemma 5
gives the halts by `T + 3Δ`. That the meta-block is empty is the model's
`exclusion_if_unvoted` with `declined_vote_empty` (`finalized_empty`), with
no timing. The proof uses (N-delivery) only for what a validator that has
only declined is owed.

## 3. The witnesses

[WitnessDecline.lean](../../QuantumCadence/QChorus/WitnessDecline.lean),
the closed-form method of [Witness.lean](../../QuantumCadence/QChorus/Witness.lean),
at `D = 0`, `Δ = 1`, four validators all correct:

* `Empty`: every validator declines at clock 0; the slot ends empty on the
  fast path and every validator halts (72 steps). `premises_satisfiable`
  (the premises of `empty_termination`), `run_empty_termination`,
  `run_ends_empty`, `run_slot_totality`.
* `DeclinedHalt`: validators 0–2 participate and fast-finalize a non-empty
  meta-block; validator 3 declines, never participates, receives the three
  `Finalized` messages and finalizes and halts through the gadget (56
  steps). `premises_satisfiable` (the premises of `halting_totality` and
  `slot_totality`, the caller conditions included), `run_declined_halts`,
  `run_finalize_after_halt` (Claim 2 with "active" for validator 3),
  `run_halting_totality`, `run_slot_totality`.

## 4. Findings and deviations

* **F-C3-1: `slot_totality` needs (S-clock).** §3.1 lists for it
  (N-delivery), (L-eager), the configuration and the two caller conditions.
  The sketch of §4.2 uses "if it only declined, `D ≤ t`", which is the
  guard `D ≤ now` of `decline` read on the run's clock, so the clock must be
  the model's `now`: the first field of (S-clock). The claim takes `SClock`.
  It is a premise of §5 (§5.1, unchanged), and per-slot admissibility of
  §5.2 includes it, so no new premise; §3.1's list for `slot_totality`
  needs "(S-clock)" added.
* `EmptyTerminationClaim`'s antecedent "none participates before
  `max(t, GST) + 2Δ`" is used only up to `max(t, GST) + Δ` (inclusive): a
  validator that starts participating after its path vote changes nothing.
  The theorem could take "none participates by `max(t, GST) + Δ`". The
  statement keeps §3.1's form.
* `System.finalize_after_halt` and its `PaperSetting` form keep the
  participating reading (statements quoted by the guide); X4 may lift them
  to the reading with "active".

## 5. Build and checks

Full build (`scripts/container.sh build`, the library glob) and the root
module (`+QuantumCadence`): green, no warning. Markers of the full build:
✅ 3091, ❌ 0, 💥 0, ⏱ 0, ♻ 186 (all model-level cells and traces replayed;
no model file changed). The mutation test
([NoCorroboration.lean](../../QuantumCadence/QChorus/NoCorroboration.lean))
still finds its trace. `scripts/links.py`, `scripts/paper-cites.sh`: pass.
