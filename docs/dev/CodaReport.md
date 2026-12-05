# Coda (S5): report of the stage

Working note, not part of the audit surface. It records what the stage
that wrote the Coda model produced, how it was checked, and what it found.
Design: [Design.md](../Design.md) §6. Invariant blueprint:
[CodaInvariants.md](CodaInvariants.md).

## 1. Files

| File | Lines | Content |
|---|---|---|
| [Coda.lean](../../QuantumCadence/Coda.lean) | 915 | the model: 21 actions, 9 `safety`, 1 `step_property`, 37 `invariant`, 4 traces |
| [Coda/Proofs/](../../QuantumCadence/Coda/Proofs) | 22 × 24 | one `#prove_action` per action, plus `Init.lean`; no manual cell |
| [Coda/Certify.lean](../../QuantumCadence/Coda/Certify.lean) | 53 | `#gen_composition Coda`, the axiom pin of `Coda.invariants_of_reachable`, the `#veil_status Coda` pin |
| [Coda/Compose.lean](../../QuantumCadence/Coda/Compose.lean) | 386 | `Coda.fallbackConsensusSafety`, the label partition, the input link, the contract forms, four axiom pins |
| [Coda/NoAcceptance.lean](../../QuantumCadence/Coda/NoAcceptance.lean) | 640 | the mutation test |

The root module [QuantumCadence.lean](../../QuantumCadence.lean) was not
edited (by the brief): it needs `import QuantumCadence.Coda.Compose` and
`import QuantumCadence.Coda.NoAcceptance`. The library's globs build both
already.

## 2. Build

```
VOLUME=qc-lake-coda CPUS=6 JOBS=6 scripts/container.sh build QuantumCadence.Coda.Certify
VOLUME=qc-lake-coda CPUS=6 JOBS=6 scripts/container.sh build QuantumCadence.Coda.Compose QuantumCadence.Coda.NoAcceptance
```

Result of the certificate build, from an empty proof cache (every cell
solved cold, `veil.smt.trust false`): 1055 ✅, 0 ❌, 0 💥, 0 ⏱; the 22 ♻
lines are the per-file cache summaries (0 hits each). No warning. The
second build, after the traces were added, re-ran the family against the
cache: 0 ❌ 💥 ⏱, four "Satisfying trace found", the mutant and Compose
built, and no warning.

`#veil_status Coda: 1055/1055 real; axioms: propext, Classical.choice,
Quot.sound`, pinned in Certify.lean. The count is 47 properties (9 safety,
1 step property, 37 invariants) over 22 transitions (21 actions and the
initializer), plus 21 `doesNotThrow` cells.

`scripts/paper-cites.sh` exits 0; `scripts/locality.py` reports 0 findings
on Coda.lean and on NoAcceptance.lean.

## 3. Properties

Safety (the paper's claims):

* `agreement`: two correct decisions are equal (Lemma 11 (`lem:coda:agreement`)).
* `strong_unanimity`: a correct decision has `ALLSAFE` at `p` only if
  `ALLSAFE` is admissible at `p` (`allsafe_admissible`: a correct input
  with `ALLSAFE` at `p`, or two correct inputs differing at `p`).
* `obligation`: a non-`ALLSAFE` decided entry at `p` is some correct
  input's entry at `p` (via `aux_inp`).
* `one_prepare`, `one_vote1`, `one_vote2`: one message of each kind per
  correct validator and view.
* `echo_admissible`: a correct echo is `ALLSAFE` or a correct input's entry.
* `views_monotone` (step property): a newly entered view is above every
  view entered before.

Invariants:

* Blocking, CodaInvariants §2: `echo_blocks` (A), `vote1_blocks` (B),
  `guard_blocks` (C).
* Received ⇒ sent: `rcv_prepare_sent`, `rcv_vote1_sent`,
  `rcv_vote2_lock_sent`, `rcv_vote2_none_sent`, `rcv_echo_sent`.
* Acceptance: `acc_lock_held` and `acc_none_held` (accepted ⇒ held),
  `acc_lock_vote1ed` (an accepted lock has a correct `VOTE1` behind it).
* Auxiliary rows record correct behaviour: `echo_recorded`,
  `vote1_recorded`, `guard_recorded`, `vote2_lock_recorded` and
  `vote2_none_recorded` (the last two also say the `VOTE2` carries the
  guard).
* Vote2 bookkeeping: `v2_sent` (recorded ⇒ some `VOTE2` sent),
  `v2lock_sent`, `v2lock_v2`, `v2lock_unique`, `none_not_lock`,
  `v2_entered`, `v2lock_vote1ed`.
* Decisions: `decided_quorum` (a supermajority whose correct members
  locked), `anydecided_view`, `decided_recorded`, `decisions_agree`.
* Views and inputs: `guard_entered`, `guard_unique`, `vote1_entered`,
  `prepare_entered`, `inp_started`, `inp_correct`.
* Admissibility (Claims 16 and 17): `echoed_admissible`,
  `vote1ed_admissible`, `guarded_admissible`, `echoed_allsafe`,
  `vote1ed_allsafe`, `guarded_allsafe`.

## 4. Proofs

No manual cell. Every cell closed under reconstruction on the first cold
run. Before that, a trusted cross-file sweep (`#check_invariants Coda`,
trust on, timeout 60 s) was all green with the same top cells, so the
invariant set was inductive as first written.

Slowest cells of the reconstruction build, 6 jobs in parallel, solver
budget 180 s:

| Cell | Time |
|---|---|
| `decide_agreement` | 34.9 s |
| `vc_allsafe_echo_blocks` | 28.7 s |
| `decide_decisions_agree` | 23.0 s |
| `enter_next_views_monotone` (step) | 22.6 s |
| `catch_up_views_monotone` (step) | 15.8 s |
| `vc_guard_echo_blocks` | 13.7 s |
| `vc_lock_echo_blocks` | 10.9 s |

Slow, not divergent, as far as two runs can show: the trusted sweep and the
reconstruction run give the same order, and nothing timed out. The top
cell is a fifth of the budget here. A 4-core CI runner at `JOBS=2` runs
cells 3–8 times slower, which puts `decide_agreement` between about 105 s
and 280 s. Watch it in CI's "Slowest discharge attempts". If it fails
there, it is the first cell to write by hand: it is the two-case argument
of CodaInvariants §2 (one view: intersection; lower view: (B)).

## 5. Non-vacuity and the mutation test

Traces in Coda.lean, all satisfiable:

* `decision_view1`: a decision in view 1 (5 steps).
* `entry_view2`: an entry into view 2 by a guard view change (8 steps).
* `lock_view2`: a correct `VOTE2` with a lock in a view above 1, after the
  leader's `PREPARE` and a first vote (12 steps).
* `allsafe_echo`: an `ALLSAFE` echo from two correct validators with
  different inputs (11 steps).

**A decision in a view ≥ 2 is not witnessed.** The run is 14 steps
(`lock_view2` then `recv_vote2_lock`, `decide`). Veil's trace tactic
`veil_bmc` stops at 14 steps with "`simp` failed: maximum number of steps
exceeded": it calls `veil_simp` with a fixed configuration, and no option
raises the limit. 12 steps pass. It is not the `if` in `enter_next`: the
same trace with the `if` removed fails the same way. `decide` itself is
witnessed in view 1, and its guard does not depend on the view. Closing
this needs a Veil change (a configurable step budget in `veil_bmc`), or an
explicit-state run at a concrete instance.

**Mutation test**, [NoAcceptance.lean](../../QuantumCadence/Coda/NoAcceptance.lean):
the model with the condition of Algorithm 2, line 17
(`ln:vc:rule_accept_vote2_lock`) deleted, so a lock is accepted with no
`f+1` first votes behind it. The pinned trace (10 steps) has one correct
validator. It starts, times out in view 1, and accepts its own `NONE` and a
Byzantine lock on a meta-block `y`. Its view change echoes `y`'s entries,
and it enters view 2 with guard `y`. The final state has a correct guard
with an entry that is neither `ALLSAFE` nor any correct input's entry. The
real model's `guarded_admissible` excludes that state, and it is one
`VOTE1` away from a decided inadmissible entry.

Why this rule is the informative one: a `VOTE2` lock is the only message
whose content a view change adopts wholesale. Every other source of an
echo goes through correct validators' guards, which carry admissible
entries by induction, so acceptance is the one filter between a Byzantine
validator and the guards of the next view. Followed further, the same run
violates obligation (a decision in view 2, 16 steps) and, with a view-1
decision first, agreement. Both are past the trace budget above.

The pin is `#guard_msgs (drop info)`. A satisfying trace prints only info,
which is dropped. An unsatisfiable query is an error ("No satisfying trace
exists", checked with a control query during development), which fails the
build. So a green build requires the violation.

## 6. Contract instance

`Coda.fallbackConsensusSafety (th) : FallbackConsensusSafety node proposer
entry mb (Coda.State …) (fun n => nset.is_byz n)`. The `byz` form is the
one Quantum Chorus's `instantiate fb` uses.

* `init` is the theory assumptions plus `init`; `step` is
  `∃ l, ¬ Label.isInput l ∧ tr`; `trans` is `next`; `reachable` is the
  model's reachable states.
* `ent` and `allsafe` come from the theory.
* The two inputs are labels: `input` is `start p x`, `stop` is `stop p`.
* `hasInput` is `aux_input`, `stopped` is `local_stopped`, `decided` is
  `local_decided`.

`Label.partition` says that every label is exactly one of `start`, `stop`,
or an internal step. `inp_link` is a plain induction over reachable states:
`aux_inp i p e` implies that `i` is correct and that some `x` has
`aux_input i x` with `ent x p = e`. With it, `strong_unanimity_contract` and
`obligation_contract` derive the contract's forms from the model's
`aux_inp` forms. The mono, frame, effect and initial lemmas evaluate every
action's transition body uniformly, in the pattern of Cadence's
`Mvba/Compose.lean`.

`#print axioms` is pinned at `[propext, Classical.choice, Quot.sound]` for:

* `Coda.fallbackConsensusSafety`;
* `Coda.reachable_agreement`;
* `Coda.strong_unanimity_contract`;
* `Coda.obligation_contract`.

The contract class lacked nothing.

## 7. Deviations from Design §6 and the blueprint

* **`aux_inp` has a validator index** (`aux_inp i p e`; the blueprint has
  `aux_inp p e`). `start` writes it as `aux_inp i P E := (E = ent x P)`,
  which overwrites `i`'s row. That is sound because `start` fires once per
  validator. An accumulating `aux_inp P E := aux_inp P E || …` reads an
  auxiliary row, which locality rule L5 forbids. `inp_started` and
  `inp_correct` carry the index through the proofs.
* **`allsafe_admissible` replaces `diverse`.** CodaInvariants §6 has
  `ALLSAFE` at `p` ⇒ `diverse p`. That is false when a correct input has
  `ALLSAFE` at `p`, which the contract allows (it does not restrict
  inputs): with every correct input `ALLSAFE` at `p`, `vc_allsafe` can
  echo `ALLSAFE` while the inputs agree. The disjunct "some correct input
  has `ALLSAFE` at `p`" repairs it, and the contract's strong unanimity
  still follows, because its premise `v ≠ ALLSAFE` excludes that disjunct.
  If the paper's Claim 16 (`clm:coda:unanimity_invariant`) has the
  `diverse` form, it needs the same disjunct or a premise that no correct
  input contains `ALLSAFE`. In Quantum Chorus no input does
  (`fb_input` inputs `ofVal` entries, and `ofVal_ne_allsafe`). So this is
  a statement-level point, not an error in the protocol.
* **A Skolem cycle the blueprint warned against.** `v2_sent` (`aux_v2 s V`
  ⇒ some `msg_vote2_*`) is needed for blueprint §5's step "a lock by `c`
  cannot be a blocking witness". Its existential closes a cycle through
  `node`, as do `anydecided_view` and the existentials of the unanimity and
  obligation properties. The solver closed every cell anyway.
* **A shorter argument for `vc_allsafe` × `echo_blocks` at `V < W`** than
  the blueprint's: take a correct third `t ⊆ q`
  (`honest_third_in_supermajority`), and instantiate the action's guard
  "no entry shared by `f+1`" at `e := ent x p`.
* **Additional invariants** beyond blueprint §4: `inp_started`,
  `inp_correct`, `v2_entered`, `guard_entered`, `vote1_entered`,
  `prepare_entered`, `decisions_agree`, `v2lock_sent`.
* **The fourth trace** is a lock in view 2, not a decision (§5).

## 8. Where the model is wider beyond Design §8

* **`vc_lock` echoes one proposer per step**, like `vc_guard` and
  `vc_allsafe`; Design §6.3 has it echo for every `P` at once. Veil's bulk
  assignment does not accept a term index (`ent x P`). Sound for the same
  reason as the §8 row "View-change echoes": each step sends an echo the
  paper's handler sends for the same set.
* **Receive actions do not require `¬ local_stopped i`**: a stopped
  validator still receives. That is more behaviours, and every handler
  that reads a receipt requires `¬ local_stopped i`.
* **`aux_inp` is written with `aux_input`** in `start`. It adds no
  behaviour: it is an auxiliary row that no action reads.

No place is narrower. `enter_next` has no explicit "`V+1` not entered"
guard: "the current view is `≤ V`" implies it.

## 9. Open

* The decision in a view ≥ 2 as a trace, and the obligation or agreement
  violation of the mutant as a pinned trace (§5): both need a configurable
  simp budget in `veil_bmc` (a Veil fork item), or explicit-state checks at
  a concrete instance.
* The root module's two imports (§1).
* Design §6.5 (`Coda.message_complexity`, `Coda.vc_rule_by_counts`) and the
  temporal level (§7.2) were not in this stage.
