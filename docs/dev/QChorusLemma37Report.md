# Quantum Chorus: Lemma 3 and Lemma 7 (stage report)

Working note, not part of the audit surface. The stage: proofs of the two
timed claims about a timely slot that do not involve the fallback consensus,
`QChorus.ProposalInclusionClaim` (Lemma 3 (`lem:qv:censorship`)) and
`QChorus.AccountabilityHalfClaim` (Lemma 7 (`lem:qv:acc-half`)), stated in
[QChorus/Claims.lean](../../QuantumCadence/QChorus/Claims.lean) over the
premises of [QChorus/Schedule.lean](../../QuantumCadence/QChorus/Schedule.lean)
(both unchanged), and a run-level library for the timeline of a timely slot,
for Lemma 8 (`lem:qv:acc-f`) to use as well. No model change, no new VC, no
edit to any existing file.

Files (all new):

| File | Imports | Content |
|---|---|---|
| [QChorus/Liveness/Timely.lean](../../QuantumCadence/QChorus/Liveness/Timely.lean) | `QChorus.Certify`, `QChorus.Liveness.Halting` | the timeline of a timely slot, the fast path within `Δ`, two step lemmas |
| [QChorus/Inclusion.lean](../../QuantumCadence/QChorus/Inclusion.lean) | `QChorus.Liveness.Timely` | `QChorus.proposal_inclusion` (Lemma 3) |
| [QChorus/AccountabilityHalf.lean](../../QuantumCadence/QChorus/AccountabilityHalf.lean) | `QChorus.Halting`, `QChorus.Liveness.Timely` | the counting step, `QChorus.accountability_half` (Lemma 7) |

The state facts come from the model's certificate (`QChorus.reachable_*`);
`Timely.lean` imports it directly, so no hypothesis structure of safety
facts is needed. Every result is pinned at
`[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`
at the end of its file.

## 1. Theorems proven

Section context in all three files (as in `Halting.lean`): `Inhabited` on the
eleven sorts, `nset : ByzNodeSet`, `cnt : ByzNodeSetCounting`,
`[LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]`,
`fb : FallbackConsensusSafety …`, `open Classical`, no `DecidableEq` binder.

**`QChorus.proposal_inclusion (th) (Δ) : ProposalInclusionClaim th Δ`** — no
hypothesis beyond the claim's.

**`QChorus.accountability_half [Fintype node] (f) (th) (Δ) : AccountabilityHalfClaim f th Δ`**
— no hypothesis beyond the claim's (`[Fintype node]` is the claim's own
binder).

Supporting results:

* `QChorus.correct_votes_name_root` (Inclusion.lean): in a timely slot, every
  vote a correct validator has sent carries, for a correct proposer, the root
  of the proposer's chunks. Premises (S-timely), (S-clock), (L-instant).
* `QChorus.vote_count_evidence` (AccountabilityHalf.lean): the counting step
  of Lemma 7, at one reachable state. A correct `w` holds every correct vote
  and no supermajority of its held votes names one value for `p` ⇒ two
  correct validators hold chunks of `p` under different roots, or a correct
  validator holds a chunk of `p` and `w` holds `⌊f/2⌋ + 1` votes negative for
  `p` from distinct validators. Hypotheses `QuorumCounts f`, `FewFaults f`.
* `QChorus.card_correct_ge`, `QChorus.correctQuorumExists_of_counts`:
  `QuorumCounts f` and `FewFaults f` give at least `3f+1 − ⌊f/2⌋` correct
  validators, hence `CorrectQuorumExists`.

## 2. The timely-slot library ([Liveness/Timely.lean](../../QuantumCadence/QChorus/Liveness/Timely.lean))

Namespace `QChorus.Liveness`. Every lemma is stated generally (any slot
satisfying its premises), with a doc comment. `NoHaltBy r t` is "no correct
validator has halted at an index whose clock is at most `t`"; it is the
hypothesis under which the timeline runs (a caller settles the other case by
Claim 2), and `NoHaltBy.mono` weakens it (Lemma 8 has it up to `D + 3Δ`).
Several lemmas take a witness `hi₀ : Correct i₀` that some correct validator
exists (needed to place the starting index; `timely_participating`).

| Lemma | Statement (after the premises) | Premises / configuration |
|---|---|---|
| `sentVote_new`, `entryFb_new` | only `vote s e` sends `e`; only `entry_fb_root i p v` / `entry_fb_bot i p` (`v = ⊥`) forms `i`'s fallback entry | none (every state) |
| `exists_first_step`, `vote_step_of_sent`, `entryFb_step` | a sent vote / a fallback entry at index `n` comes from such a step `m < n` | none |
| `enabled_step`, `fallbackEntry_guard` | the fired action was enabled; at a fallback-entry step `i` is active and `t_path ≤ now` | none |
| `SClock.exists_clk_eq` | from `clk n ≤ d`, `d` a deadline, some `m ≥ n` has `clk m = d` | (S-clock), `NoMaxOrder` |
| `timely_participating` | one index `N`, `clk N ≤ s` (`s + Δ = D`, `GST ≤ s`), at which every correct validator participates | (S-timely), `Finite node` |
| `timely_chunk_at_vote` | at a step `vote j e` of a correct `j`, `j` holds a chunk of every correct proposer | (S-timely), (S-clock) `clock_is_now`, (L-instant) `chunk_before_vote` |
| `timely_voted` | one index by `D`: every correct validator participates and has voted | (S-timely), (S-clock), (L-eager), `NoHaltBy D`; `VectorsExist`, `Finite node`, `0 < Δ` |
| `timely_votes_held` | one index by `D + Δ`: every correct validator holds, from every correct validator, the vote it sent | + (N-delivery), `NoHaltBy (D+Δ)` |
| `timely_votes_before_entry` | at a fallback-entry step of a correct `w`, `w` holds every correct validator's sent vote | (S-timely), (S-clock), (L-eager), (L-instant) `vote_before_entry`, `t_path = D + Δ`, `NoHaltBy D`; `VectorsExist`, `Finite node`, `0 < Δ` |
| `timely_pathvoted` | one index by `D + Δ`: every correct validator participates and has sent its path vote (hence formed all its entries, `pathvote_entries`) | (S-timely), (S-clock), (L-eager), (N-delivery), `t_path = D + Δ`, `NoHaltBy (D+Δ)`; `VectorsExist`, `CorrectQuorumExists`, `Finite node`, `0 < Δ` |
| `timely_pathvotes_held` | one index by `D + 2Δ`: every correct validator has halted or holds every correct validator's sent path vote | as `timely_pathvoted` |
| `fast_path_by` | if at `N` every correct validator has sent an all-fast path vote, every correct validator participating at `N` has finalized by `max(clk N, GST) + Δ` | (N-delivery) `pathvote`, (L-eager); `VectorsExist`, `CorrectQuorumExists`, `Finite node`, `0 < Δ`. No timeliness, no (S-clock) |

`fast_path_by` is the "all correct entries fast ⇒ fast finalization" step in
the form Lemma 7 uses: agreement of the fast entries is not a hypothesis
(the model's `efast_agree` gives it), and the `f+1` votes the threshold needs
for a root are the ones the finalizing validator's own fast entry rests on
(`efast_backed` with `honest_third_in_supermajority`), so it needs no vote
delivery.

## 3. Premises each proof uses

**Lemma 3, `proposal_inclusion`.** Claim hypotheses: (S-timely), (S-clock),
(L-instant). Used:

* (S-timely): the starting time `s` with `s + Δ = D`, `GST ≤ s`, and
  participation by `s` of the proposer and of each voter.
* (S-clock): only `clock_is_now`. `stops_at_deadlines` is not used.
* (L-instant): only `chunk_before_vote`. `vote_before_entry` is not used.
* Configuration: nothing (no `0 < Δ`, no finiteness).
* Model facts: `proposer_chunks` (Liveness/Steps), `rcv_chunk_backed`,
  `chunk_sent`, `inclusion_if_recorded` (certificate).

Every premise the claim lists is used, as the claim's doc comment
describes.

**Lemma 7, `accountability_half`.** Claim hypotheses: `0 < Δ`,
`Finite proposer`, `QuorumCounts f`, `FewFaults f`, `SConfig`, `VectorsExist`;
(S-timely), (N-delivery), (L-eager), (L-instant), (S-clock). Used:

* `0 < Δ`: `NoMaxOrder time` for (L-eager), and `0 ≤ Δ` for the time
  bounds (`s ≤ D ≤ D + Δ`).
* **`Finite proposer`: not used** (finding 1).
* `QuorumCounts f`: `card_nodes`, `supermajority_iff`, `every_set`.
  `greater_than_third_iff` is not used (the one "`f+1`" fact needed, inside
  `fast_path_by`, comes from the abstract `honest_third_in_supermajority`).
* `FewFaults f`: in the count.
* `SConfig`: only `t_path = D + Δ`; `t_adopt = D + 2Δ` is not used
  (finding 2).
* `VectorsExist`: `vote_vectors`, `pathvote_vectors`, `finalized_vectors`;
  `input_vectors` is not used (no fallback input).
* (S-timely): `s`, `GST ≤ s`, participation by `s`.
* (N-delivery): `vote` (votes held by `D + Δ`, which the entry rules need),
  `pathvote` (fast path), `finalized` (through Claim 2). `chunk` is not used.
* (L-eager): the vote, entry, path-vote, fast-path-threshold and
  fast-finalize rules (and the echo, through Claim 2).
* (L-instant): only `vote_before_entry`. Only its ordering is used (the
  delivery step comes before the fallback-entry step); its clock bound is
  not. `chunk_before_vote` is not used.
* (S-clock): `clock_is_now`, and `stops_at_deadlines` at `D` and `D + Δ`.
* Claim 2 (`QChorus.finalize_after_halt`) for the case of a correct halt by
  `D + Δ`, at `S = D − Δ`, `H = D + Δ`.
* Model facts: `rcv_vote_backed`, `rcv_pathvote_backed`, `one_pathvote`,
  `pathvote_entries`, `efast_agree`, `efast_backed`, `vote_chunks`
  (certificate); `halted_finalized` (Liveness/Steps).

## 4. Findings

1. **`Finite proposer` is not needed by Lemma 7.** The claim lists it, but
   the proof never assembles per-proposer facts at one index: (L-eager) is
   applied per state, and at every state where a validator still lacks an
   entry (or a fast-path threshold) for some proposer, the entry rule (or
   `note_fast`) for that proposer is enabled; once none is lacking, the path
   vote (or `fast_finalize`) is. The hypothesis can be dropped from
   `AccountabilityHalfClaim` (and the claim's "How to read a claim" list
   adjusted); it is harmless as it stands. Whether the same holds for the
   other claims that list it was not checked.
2. **Lemma 7 uses only the first half of (S-config)** (`t_path = D + Δ`).
   The claim takes `SConfig` whole; the doc comment already says what it is
   used for. Not worth a change unless `SConfig` is split.
3. **Lemma 7 needs neither the chunk part of (N-delivery) nor any chunk
   delivery.** The item (2) chunk is the one a correct validator voting
   positive holds (`vote_chunks`); the fast path of the model does not wait
   for chunks. The paper's sentence "the chunks it needs having arrived with
   the `Vote`s by `D + Δ`" concerns data availability of the finalized
   block, which the model's `fast_finalize` does not have as a guard. No
   change; recorded so that nobody looks for that step in the proof.
4. **(L-instant)'s vote part is used for its order only.** At the
   fallback-entry step, the delivery of every correct vote has come first;
   the window bound of the delivery step is not needed (the time `D + Δ`
   enters only through the entry rule's guard and the vote time `≤ D`). This
   is finding P1 of [Status.md](../Status.md) at work: without (L-instant),
   the fallback entry could be formed at `D + Δ` before some correct vote
   delivered at `D + Δ` is held, and the count, which needs every correct
   vote among the held ones, does not go through.

No claim is false as stated and no premise or hypothesis was added: both
theorems prove exactly the fixed statements.

## 5. What is open

* The index page [QuantumCadence.lean](../../QuantumCadence.lean) does not
  list the two results and their pins yet, and
  [docs/Premises.md](../Premises.md) §6 still says "not proven yet" for
  Lemmas 3 and 7. Rows to add there (not edited here, the files are shared):
  `QChorus.proposal_inclusion` — (S-timely), (S-clock) (clock is `now`),
  (L-instant) (chunk part) | none; `QChorus.accountability_half` —
  (S-timely), (N-delivery) (vote, path vote, `Finalized`), (L-eager),
  (L-instant) (vote part), (S-clock) | finitely many validators, `0 < Δ`,
  `t_path = D + Δ`, `VectorsExist` (three of four fields), `QuorumCounts f`,
  `FewFaults f`.
* Status.md's findings list: findings 1 and 2 above, if the coordinator
  wants them recorded there.
* No non-vacuity witness for either claim (none exists for any timed claim
  yet, [Premises.md](../Premises.md)).

## 6. Build

Module targets only, own volume:

```
VOLUME=qc-lake-qx CPUS=4 JOBS=4 MEMORY=32g scripts/container.sh build QuantumCadence.QChorus.Inclusion QuantumCadence.QChorus.AccountabilityHalf
```

After removing the three modules' oleans (a forced re-elaboration):

```
✔ [1678/1680] Built QuantumCadence.QChorus.Liveness.Timely (6.3s)
✔ [1679/1680] Built QuantumCadence.QChorus.Inclusion (1.2s)
✔ [1680/1680] Built QuantumCadence.QChorus.AccountabilityHalf (1.5s)
Build completed successfully (1680 jobs).
```

No warning, error or `sorry` from the three files; every `#guard_msgs` pin
passes; nothing under `QChorus/Proofs` was re-solved (replayed only).
`scripts/paper-cites.sh` on the three files: 26 citations, 0 problems.
