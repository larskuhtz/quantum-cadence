# Spikes 1 and 2: nested and negative threshold conditions

Tool spikes 1 and 2 of [Design.md](../Design.md) §9, run on 2026-12-04.
They are not part of any claim. All files are under [spikes/](../../spikes/).
Each is a self-contained Veil model with **one `veil module` per file**
(see pitfall P1 for why).

## How it was run

Container image `ghcr.io/larskuhtz/cadence-dev:latest` (Veil at
`862b4e25`), private volume:

    cd /home/lkuhtz/c/fv/quantum-cadence
    VOLUME=qc-lake-s12 CPUS=4 JOBS=4 scripts/container.sh build QuantumCadence.Smoke   # once
    VOLUME=qc-lake-s12 CPUS=4 JOBS=4 scripts/container.sh scratch spikes/<file>.lean

The files were run one at a time, never two at once. Every positive model
sets, before `#gen_spec`: `veil.smt.trust false` (reconstruction on),
`veil.cache.proofs false` (cold: no ♻ replay anywhere below),
`veil.smt.timeout 180`, `veil.report.slowVCsMinMs 0` (time for every cell),
`veil.report.cheapRung true`, and `veil.gen.streamTheorems true`. Each
positive file also runs `#gen_theorems` and `#gen_composition` and pins
`#print axioms <M>.reachable_<safety>` at
`[propext, Classical.choice, Quot.sound]` with `#guard_msgs`. So a file
that exits 0 holds a real, kernel-checked theorem for every cell.

The counts are the ✅/❌/💥/⏱ markers in each file's output. "Wall" is the
whole `scratch` run: container start, elaboration and every cell. Cell
times come from Veil's slow-VC report and are local-machine numbers. CI
runs cells 3–8× slower, against the same 180 s budget.

Negative controls are kept in separate `*_negative.lean` files, which are
**expected to fail**. Their expected output is recorded below. They are
not pinned with `#guard_msgs`, because the output carries timings and
solver models.

## Spike 1: nested threshold guards

The model is a one-view sibling of Coda's `enter_next`. It has
`msg_echo s p e` (one entry per proposer and correct sender, invariant
`one_echo`) and `recv_echo i s p e` (L2, one per sender and proposer).
`ent : mb → proposer → entry` is extensional (an `assumption`). The safety
property `agreement` says that two correct validators that enter, enter
with the same `x`. Every file also has the invariant `rcv_echo_backed`
(held from a correct sender ⟹ sent).

| File | Encoding | Entry invariants | Result | Wall | Slow cells |
|---|---|---|---|---|---|
| [01_nested_thresholds_a.lean](../../spikes/01_nested_thresholds_a.lean) | (a) nested guard `∀ P, ∃ Q, supermajority Q ∧ ∀ S, member S Q → rcv_echo i S P (ent x P)` | `entered_backed`: per `P`, a supermajority whose correct members **sent** the echo | 20 ✅ | 7.1 s | `enter × agreement` 2.2 s; every other cell ≤ 0.5 s |
| [01_nested_thresholds_a2.lean](../../spikes/01_nested_thresholds_a2.lean) | (a), same guard | `entered_held`: the guard restated over the **held** echoes | 20 ✅ | 17.3 s | `enter × agreement` 12.7 s (25.5 s in an earlier context) |
| [01_nested_thresholds_b.lean](../../spikes/01_nested_thresholds_b.lean) | (b) `assemble i p e q` records `local_echoq i p e`; `enter` requires `∀ P, local_echoq i P (ent x P)` | `echoq_backed` (sent-echo quorum behind a row), `entered_assembled` | **29 ✅, 1 💥; fails** | 189 s | `enter × agreement` 180.3 s, i.e. a timeout, reproduced twice |
| [01_nested_thresholds_b2.lean](../../spikes/01_nested_thresholds_b2.lean) | (b) + helper `echoq_agree` (two correct validators' rows for one `P` agree) | as (b) + `echoq_agree` | 35 ✅ | 6.5 s | `assemble × echoq_agree` 0.7 s, `enter × agreement` 0.4 s |

The cheap rung (solver-free frame cells) closed 11/16 of the solver-eligible
cells in (a), 19/25 in (b) and a similar share in (b2).

The `b` failure looks like this. The WP query of `enter × agreement` ran
to the 180 s budget. The automatic fallback to the TR encoding then
crashed with

    agreement ... 💥
      Exceptions:
        enter_agreement_tr_0_TR
          failed to synthesize
            Nonempty proposer

(pitfall P3). The retry ladder did not turn this into a pass.

### Sensitivity

The skill warns that a cell's time can depend on SMT declaration order.
So each encoding was re-run in three semantically null copies under
[spikes/perturb/](../../spikes/perturb/): `_r` renames the module, `_d`
duplicates the first `require ¬ is_byz i` of the first action, and `_o`
swaps the first two invariants. Time of `enter × agreement`:

| Encoding | original | `_r` | `_d` | `_o` | Earlier, as 3rd module of a combined file |
|---|---|---|---|---|---|
| (a) | 2.2 s | 2.2 s | 2.3 s | 2.3 s | 2.3 s |
| (b) | **180 s (⏱)** | **180 s (⏱)** | 109 s | 2.2 s | 2.5 s |
| (b2) | 0.4 s | 0.4 s | 0.5 s | 0.5 s | — |

So (a) is stable. (b) diverges: whether its one hard cell closes depends
on the order of declarations. (b2) is stable and is the fastest of the
three.

### Negative controls (expected ❌)

In both controls the threshold is weakened from `supermajority` to
`greater_than_third`, in the guard and in the invariant that records it
(`entered_backed`, `echoq_backed`). Weakening only the guard would make the
recording invariant fail instead, which says nothing about `agreement`.

* [01_nested_thresholds_a_negative.lean](../../spikes/01_nested_thresholds_a_negative.lean):
  19 ✅, 1 ❌, exit 1, 5.2 s. The ❌ is `enter × agreement`. Solver model:
  two nodes, no Byzantine node, `greater_than_third = {{0},{1}}`
  (disjoint), node 0 echoes entry 1 and node 1 echoes entry 0 for the same
  proposer, and two validators enter with different meta-blocks.
* [01_nested_thresholds_b_negative.lean](../../spikes/01_nested_thresholds_b_negative.lean):
  29 ✅, 1 ❌, exit 1, 6.2 s. The ❌ is `enter × agreement`, with the same
  shape of model.

Both counterexamples are counterexamples to induction (CTIs), not traces,
but the states they show are plainly reachable in the weakened model. So
`agreement` is not vacuous, and it depends on the `2f+1` threshold.

### Recommendation, spike 1

Use the nested guard (a) directly in `enter_next` (and `catch_up`). It
went through first time with reconstruction on, at 2.2 s for the one cell
that does the quorum reasoning, and that time did not move under three
null edits. Its backing invariant should be stated over the **sent**
echoes ("a supermajority whose correct members sent `ent x P`"), not over
the validator's own held echoes. The held-echo form (a2) is correct but
6–12× slower, because the solver has to chain `rcv_echo_backed` inside the
nested quantifier. The assembly row (b) is not cheaper, and on its own it
is fragile: the same cell went from 2 s to a 180 s timeout depending on
declaration order. If the real model wants the row anyway, for example
because `vc_lock` and `vc_guard` need per-proposer state, add the
per-proposer agreement invariant `echoq_agree` (b2). It states the quorum
intersection once, at `assemble`, for one proposer, and leaves `enter`
with extensionality only. This is the Cadence "materialise the fact"
remedy, and it made every cell ≤ 0.7 s. Note that (b) adds a row and an
action that the paper does not have, so (a) is also the more faithful
choice.

## Spike 2: negative threshold conditions and the snapshot

The model is a one-proposer sibling of the path vote. It has `msg_vote s v`
(once per correct sender), `rcv_vote i s v` (L2, once per sender) and
`val` with `immutable individual bot`. The entry rule is: fast `v` if a
supermajority of held votes name `v`; otherwise fallback `v ≠ bot` named
by `f+1`; otherwise fallback `bot`, when
`¬ ∃ Q V, greater_than_third Q ∧ V ≠ bot ∧ ∀ S, member S Q → rcv_vote i S V`.
Every path-vote action also requires held votes from a supermajority (the
Step-3 trigger) and snapshots the held votes with
`aux_pv_seen i S V := rcv_vote i S V`. `ByzNodeSetCounting` is copied into
each file and instantiated as `cnt`.

The invariants (all files except `nosnap`) are as follows.

* (i) `one_pathvote`, plus `one_vote` and `rcv_vote_backed`.
* (ii) Snapshot facts:
  * `snap_rcv`: snapshot ⊆ held votes.
  * `snap_backed`: a snapshotted vote from a correct sender was sent.
  * `snap_held`: the snapshot covers a supermajority.
  * `snap_fast`: a fast path vote for `V` means a supermajority of the
    snapshot names `V`.
  * `snap_fallback`: a fallback for `V ≠ bot` means `f+1` of the snapshot
    name `V`, and no value has a supermajority in it.
  * `snap_bot`: a fallback `bot` means **no** non-`bot` value is named by
    `f+1` of the snapshot, and no value has a supermajority in it. This is
    the negated quorum existential, as an invariant.
* (iii) Consequences, stated as `safety`:
  * `fast_only_unanimous`: if every correct sent vote is `V`, no correct
    validator sends a path vote that is fast for another value.
  * `no_bot_if_unanimous`: if every correct sent vote is the same
    `V ≠ bot`, no correct validator sends fallback `bot`.
  * `evidence_if_split`: correct `I` sent fallback `bot` and correct `J`
    sent fast `V ≠ bot` ⟹ `∃ S W W', rcv_vote I S W ∧ rcv_vote J S W' ∧
    W ≠ W'`, i.e. evidence of an equivocating sender.

| File | Encoding | Result | Wall | Slow cells (≥ 1 s) |
|---|---|---|---|---|
| [02_negative_thresholds_3.lean](../../spikes/02_negative_thresholds_3.lean) | one action per case (`pathvote_fast`, `pathvote_fallback`, `pathvote_bot`), precedence as negated guards; rows `msg_pv_fast`, `msg_pv_fb` | 78 ✅ | 18.8 s | `pathvote_fallback × snap_fallback` 6.2 s, `pathvote_fallback × snap_bot` 2.9 s, `pathvote_fast × snap_fallback` 1.9 s, `pathvote_bot × evidence_if_split` 1.4 s, `pathvote_fast × evidence_if_split` 1.1 s |
| [02_negative_thresholds_1.lean](../../spikes/02_negative_thresholds_1.lean) | one action `pathvote i v`: guard = the rule as a 3-way disjunction, body `if (∃ Q, supermajority Q ∧ …) then msg_pv_fast i v := true else msg_pv_fb i v := true` | 52 ✅ | 65.3 s | **`pathvote × evidence_if_split` 57.3 s**, `pathvote × snap_fallback` 4.5 s, `pathvote × snap_bot` 1.1 s |
| [02_negative_thresholds_bool.lean](../../spikes/02_negative_thresholds_bool.lean) | as `_3` with the design's single row `msg_pathvote s (f : Bool) v`, `veil.smt.foldBoolAtoms false` | 78 ✅ | 17.8 s | `pathvote_fallback × snap_bot` 4.2 s, then ≤ 1.9 s |
| [02_negative_thresholds_nosnap.lean](../../spikes/02_negative_thresholds_nosnap.lean) | `_3` without any snapshot invariant and without `evidence_if_split` | 36 ✅ | 9.0 s | none (≤ 0.6 s) |

The cheap rung closed 40/72 solver-eligible cells in `_3` and `_bool`, and
31/48 in `_1`.

Sensitivity, with the same three null edits as in spike 1. The slowest
cell of `_3` ranged over 3.3–6.2 s, and `pathvote_fallback × snap_bot`
over 2.9–3.0 s. In `_1`, `pathvote × evidence_if_split` took 54.9, 55.5,
57.3 and 64.2 s. So the one-action form is consistently ~40–50× slower on
that cell. That is not a declaration-order effect.

What the runs show:

* **Negated quorum existentials go through with reconstruction on.** They
  work as guards (`pathvote_fallback`, `pathvote_bot`), as invariant
  conjuncts in both polarities (`snap_fallback`, `snap_bot`: proven at the
  action that writes them, used as a hypothesis in `evidence_if_split`),
  and as the condition of an `if` in an action body (`_1`). Every cell is
  kernel-checked, and every file's axiom pin holds. No reformulation (an
  explicit witness parameter, a flipped polarity) was needed.
* **The snapshot assignment is accepted.** The bulk assignment
  `aux_pv_seen i S V := rcv_vote i S V` (a lowercase fixed owner, capital
  universal indices) elaborates and is handled by the solver. It is not
  among the slow cells.
* **(iii-a) and (iii-b) do not need the snapshot.** In `_nosnap` they hold
  from `one_vote`, `rcv_vote_backed`, `one_pathvote` and the guards alone.
  Their premises ("every correct sent vote is `V`") only weaken as votes
  are sent, so the guard at the time of the path vote settles them. The
  snapshot is load-bearing for **cross-time** facts. In
  `evidence_if_split`, the negative fact of the earlier path vote has to
  be available when the later, other validator path-votes. The negative
  control below confirms that this is the case.

### Negative controls (expected ❌)

* [02_negative_thresholds_nosnapbot_negative.lean](../../spikes/02_negative_thresholds_nosnapbot_negative.lean)
  is `_3` without `snap_bot`: 71 ✅, 1 ❌, exit 1, 15.9 s. The ❌ is
  `pathvote_fast × evidence_if_split`. The CTI: validator 1 has sent
  fallback `bot`, but its snapshot is a one-member supermajority that
  names a non-`bot` value. That is exactly the state `snap_bot` excludes.
  Validator 0 then path-votes fast for that value.
* [02_negative_thresholds_weakbot_negative.lean](../../spikes/02_negative_thresholds_weakbot_negative.lean)
  weakens the negative condition of `pathvote_bot` from "no non-`bot`
  value named by `f+1`" to "… by a supermajority", in the guard and in
  `snap_bot`. Result: 75 ✅, 3 ❌, exit 1, 16.6 s. The ❌ are
  `pathvote_bot × no_bot_if_unanimous`, `pathvote_bot × evidence_if_split`
  and `pathvote_fast × evidence_if_split`.

### Side finding: a `Bool`-sorted relation argument

The first version of `_3` used the design's `msg_pathvote s (f : Bool) v`
with defaults. `one_pathvote` (which needs `F = F'` over two `Bool`
binders) failed with ❌ at all three path-vote actions. The printed
post-states plainly satisfy it. The probe files isolate this:

| File | Variant | `one_row` (`∀ N B B', r N B → r N B' → B = B'`) |
|---|---|---|
| [02_probe_bool_arg.lean](../../spikes/02_probe_bool_arg.lean) | once-guard `∀ B, ¬ r n B` | ❌ (also `(B = true ↔ B' = true)` and `B = B' ∧ N = N'`; `r N true → r N false → False` ✅) |
| [02_probe_bool_arg_flag.lean](../../spikes/02_probe_bool_arg_flag.lean) | no `Bool` binder in any guard | ❌ (post-state printed as `r = [[0, true]]`) |
| [02_probe_bool_arg_nofold.lean](../../spikes/02_probe_bool_arg_nofold.lean) | `_flag` + `veil.smt.foldBoolAtoms false` | ✅ |
| [02_probe_bool_arg_trust.lean](../../spikes/02_probe_bool_arg_trust.lean) | `_flag` + `veil.smt.trust true` | ✅ |
| [02_probe_bool_arg_nofmf.lean](../../spikes/02_probe_bool_arg_nofmf.lean) | `_flag` + `veil.smt.finiteModelFind false` | ❓ (unknown) |

So with reconstruction on and `foldBoolAtoms` on (the default), the query
treats a `Bool` in an argument position in a way that admits models in
which a property needing `Bool`'s two-valuedness fails. The counterexample
is spurious; with `finiteModelFind` off, the solver says "unknown" rather
than "sat". This loses completeness, not soundness: unsat answers are
still reconstructed and kernel-checked. The cause in Veil was not
investigated. `_bool` shows that the whole spike-2 model goes through with
the `Bool` row once the fold is off, at no visible cost at this size. The
fold is a reconstruction-size optimisation that Cadence measured as
several-fold on replay, so turning it off in a large model has a price.

### Recommendation, spike 2

State the entry rule as **one action per case**, with the precedence as
negated quorum guards (`_3`), and the path vote as **separate rows per
kind**, or any encoding without a `Bool` argument position. Negated
quorum existentials need no reformulation: they go through as guards and
as invariant conjuncts in both polarities, with reconstruction on, at
≤ 6 s per cell here. The single-action form with the rule as a
disjunctive guard and an `if` in the body is faithful and also verifies,
but its cross-validator cell costs 55–64 s locally. At CI's 3–8× slowdown
that is at or beyond the 180 s budget, so avoid it. Keep the
`aux_pv_seen` snapshot and the invariants that restate the rule over it
(`snap_*`, with `snap_rcv`/`snap_backed` to tie it to held and sent
votes). They are required exactly where a path vote's *negative* fact is
used after other validators have moved (`evidence_if_split`, and by
extension Lemmas 2 and 7). Consequences whose premise is anti-monotone
in the sent rows (Lemma 3's "every vote sent by a correct validator has
`v`") do not need them. The fallback in Design §9 ("derive the snapshot
facts at run level") is not needed.

## Pitfalls for the model authors

* **P1. One `veil module` per scratch file when comparing results.** With
  several modules in one file that share action and property names, the
  streamed `#check_invariants` result block of one module was lost, or
  replaced by another module's block. A combined negative-control file
  showed `NoSnapBot` passing on one run and failing with `WeakBot`'s
  verdicts on the next. Run separately, `NoSnapBot` fails as expected. The
  axiom pins (`#gen_theorems` → `#print axioms`) were not affected, and
  they are the reliable per-module evidence. Never trust a ✅ block from a
  multi-module file without them. Every file in [spikes/](../../spikes/) is
  now single-module.
* **P2. `Bool`-sorted relation arguments** together with the default
  `veil.smt.foldBoolAtoms` give spurious ❌ under reconstruction (side
  finding above). Prefer one relation per flag value, or an uninterpreted
  sort. This matters for Design §5.1's `pvec`/`pfast`, and spike 4 should
  check `Bool`-valued projections too.
* **P3. The TR fallback can crash on an uninhabited sort.** When a WP query
  times out, Veil retries in the TR encoding. That died with `failed to
  synthesize Nonempty proposer`, which turned a slow cell into a 💥. Sorts
  that only occur as binders may need a `Nonempty` instance or witness for
  that path. This was not investigated further.
* **P4. Assembled rows still need their agreement fact stated.** A
  recorded per-proposer row whose consumer quantifies over all proposers
  (`∀ P, local_echoq i P (ent x P)`) left the quorum intersection under
  that `∀`, and the cell diverged depending on declaration order. Stating
  `echoq_agree` per proposer removed it.
* **P5. CTIs, not traces.** The ❌ of an inductive check is a
  counterexample to induction. For a negative control, check by reading
  that the state is reachable in the mutant, as was done above.
