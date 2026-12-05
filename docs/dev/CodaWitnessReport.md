# Coda witness: the premises of the two-delay decision are jointly satisfiable

Working note on [QuantumCadence/Coda/Witness.lean](../../QuantumCadence/Coda/Witness.lean)
(namespace `Coda.Witness`). It builds with no warnings
(`scripts/container.sh build QuantumCadence.Coda.Witness`), and every result
is pinned at `[propext, Classical.choice, Quot.sound]`.

## What is proven

* `run_admissible : Admissible 1 run`: (N-delivery), (L-eager), (C-none),
  (T-punctual) and (L-rotation, `k = 2`), at `Δ = 1`.
* `run_antecedents`: the three antecedents of `UnanimousFastClaim` at
  `x = ()`, `t = 0`, written as the claim writes them.
* `unanimous_fast_premises_satisfiable`: there are sorts, a quorum system with
  its counting facts, a view order, `Fintype node`,
  `ByzNodeSetHonestQuorum`, an ordered cancellative time, `Δ`, a theory, a
  run, `x` and `t` with `0 < Δ ∧ Admissible Δ r ∧ r.gst ≤ t ∧` the three
  antecedents. This covers every argument `Coda.unanimous_fast` takes.
* `run_unanimous_fast`: the claim's conclusion for this run, obtained by
  applying `Coda.unanimous_fast` (`hhq := hqeW`) to `Nat.one_pos`,
  `run_admissible` and `run_antecedents`.
* `run_decides`: every correct validator has decided `()` at a state with
  clock 0.

The model's `assumption`s at the configuration are proven by `holds`, and
index 0 is the initial state (`starts`).

## The model as built

* Sorts: `node = Fin 4` under `byzNodeSetFinGen 4 1 … (fun i => i.val = 3)`
  (`nsetW`, counting facts `cntW`, honest quorum `hqeW` from
  `byzNodeSetFinGen_honest`). `proposer = Unit`, `entry = Bool` with
  `allsafe = false`, `mb = Unit` with `ent _ _ = true`, so the decided entry
  is a value and not `ALLSAFE`. `view = ℕ` (`natViewOrder`). View `0` has no
  leader, and validator 0 leads every later view. Time is `ℕ`, `Δ = 1`,
  `GST = 0`.
* The run has 42 active steps, then an idle tail:
  * clock 0: `start` ×3, `recv_vote1` ×9, `lock` ×3, `recv_vote2_lock` ×9,
    `accept_lock` ×9, `decide` ×3 (indices 0–35);
  * clock 2: `stop` ×3 (steps 36–38);
  * clock 5: `expire_timer i 0` ×3 (steps 39–41);
  * from index 42 on: `expire_timer 0 0` again, one clock unit per step.
    The state does not change after index 42 (`st_stable`).
* Every state is a closed formula in its index (`st`). Each transition is
  unfolded and closed by `simp` and `omega`. The supermajority witness of
  the `lock`, `accept_lock` and `decide` guards is the set `[0, 1, 2]`. The
  clock moves only out of indices 36 and 39 and the tail, and `quiet` shows
  that no rule action of a correct validator is enabled there.

## Deviations from the brief

* **Idle step.** The tail repeats `expire_timer 0 0` (validator 0's view-1
  timer), not the Byzantine validator's timer. That step is a no-op once the
  timer has expired. It meets (T-punctual) because `afterEntry` and
  `notEarly` only bound an expiry from below, and every repetition is at
  clock ≥ 5.
* **Meta-blocks.** `mb = Unit` and `entry = Bool`, not `mb = proposer →
  entry`. This is the simplest choice that satisfies `ent_ext` and still
  makes the decision a value rather than `ALLSAFE`. For the termination
  witness see the last section.
* **Proof method.** The quiet states are shown by unfolding the transition
  system, as in the Cadence template, not through the `*_enabled_iff` lemmas
  of [Steps.lean](../../QuantumCadence/Coda/Liveness/Steps.lean). This file
  imports none of the `Coda/Liveness` files directly; it imports only
  [UnanimousFast.lean](../../QuantumCadence/Coda/UnanimousFast.lean) and
  [ViewOrder.lean](../../QuantumCadence/ViewOrder.lean).
* Otherwise the run is the one the brief describes.

## Findings

No premise was hard to meet, and none is unsatisfiable for runs of this
shape. Observations about how the premises read, none of them defects:

1. **(N-delivery) is owed to stopped validators.** The `recv_*` actions do
   not require "not stopped", so a stopped correct validator's receive
   actions stay enabled. The premise therefore asks that it hold every
   alive message of a correct sender. The run meets this because every
   message is received before the stops. The premise and the model agree
   with each other here, so this is a reading point. Whether a stopped
   validator should still be modelled as receiving is a question for
   Design §8, not for this witness.
2. **A finite-activity run needs everyone to stop.** Coda has no "halt after
   deciding". Once the view-1 timers expire, `vc_lock` over the accepted
   locks is enabled, so a decided validator changes views every `5Δ` for
   ever. (L-eager) forces this. The stops at clock 2 are what end the
   activity, and the claim's antecedent allows them because they come after
   `t + Δ`.
3. **(T-punctual) does not say "once".** An expiry may repeat at a later
   time. The run uses this for its idle step. It is harmless, because
   `env_timer` is monotone.
4. **Two parts are vacuous at `t = GST = 0` on `ℕ`.** The antecedent "no
   input at a state before `t`" and (T-punctual)'s `beforeGst` both hold
   trivially. If those parts should be exercised too, the run can be
   shifted: index 0 at clock 0, everything else one unit later, and
   `t = 1`. Nothing else changes, because no rule is enabled at index 0.
5. **(L-instant) was not needed.** Coda has no such premise, and every
   delivery in the run happens at the send instant.

## Feasibility: an infinite periodic run without stops (`TerminationClaim`)

This is feasible on the same pattern, with one change to the configuration.
`Coda.termination` also takes `Fintype proposer` (met by `Unit`),
`ViewsHaveSuccessors ℕ` (immediate) and `EntryVectorsAreMetaBlocks th`. The
last one fails at this file's configuration: no meta-block has entry
vector `fun _ => false`. Use `mb = Bool` with `ent x _ = x` (one proposer),
or `mb = proposer → entry`.

**The schedule.** View `0` takes the 36 steps of this run at clock 0 (start
through decide, no stops). Each later view `k ≥ 1` is one period of 54
steps at clock `5k`:

| Steps | Count |
|---|---|
| `expire_timer i (k−1)` | 3 |
| `vc_lock i (k−1) Q () p` | 3 |
| `recv_echo` of view `k−1` | 9 |
| `enter_next i (k−1) k ()` (validator 0 first, so that its `PREPARE` exists) | 3 |
| `recv_prepare i 0 k ()` | 3 |
| `vote1 i k ()` (justified by the held echoes of `k−1`) | 3 |
| `recv_vote1` | 9 |
| `lock` | 3 |
| `recv_vote2_lock` | 9 |
| `accept_lock` | 9 |

**Why each premise holds.**

* **(L-eager)** is met because each period ends quiet. `decide` stays
  disabled (already decided). `amplify` is disabled because each validator
  has already echoed the one entry. `enter_next` and `catch_up` are disabled
  because there are no echoes of the current or a later view. No timer of
  view `k` has expired, and every held `VOTE2` is accepted.
* **(T-punctual)** holds because view `k` is entered at `5k` and its timer
  expires at `5k + 5`.
* **(N-delivery)** holds because every message is received at its send
  instant. A message of view `W` stops being alive once its sender enters
  `W + 2`.

**The proof.** As here, a closed-formula state indexed by the view
`k(n) = (n − 36) / 54 + 1` and the phase `(n − 36) % 54`, with
`clk n = 5 · ((n − 37) / 54 + 1)` for `n > 36`. The step lemma would be
proven once per phase for a symbolic `k` (54 cases plus the 36 of view `0`).
`omega` handles division and remainder by literals. The risk is `simp` and
`omega` time on goals with symbolic views. The mitigation is to state the
rows over a decoded `(view, phase)` pair and to prove a separate decoding
lemma. Estimate: 700–1000 lines, one or two sessions.

# Termination witness: the premises of Lemma 12 are jointly satisfiable

Working note on
[QuantumCadence/Coda/Witness/Termination.lean](../../QuantumCadence/Coda/Witness/Termination.lean)
(namespace `Coda.TerminationWitness`). It builds with no warnings
(`scripts/container.sh build QuantumCadence.Coda.Witness.Termination`, 200 s
for the file at `CPUS=3`). Every theorem is pinned with `#guard_msgs`, at
`[propext, Classical.choice, Quot.sound]` or a subset of it: `delta_pos`
uses no axiom, and `entryVectorsAreMetaBlocks` uses only `propext`. The file
reports `scripts/paper-cites.sh` at 0 problems.

## What is proven

* `run_admissible : Admissible 1 run`.
* The configuration hypotheses:
  * `fintypeNode : Fintype (Fin 4)` and `fintypeProposer : Fintype Unit`
  * `hqeW : ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) nsetW`
  * `delta_pos : (0 : ℕ) < 1`
  * `entryVectorsAreMetaBlocks : EntryVectorsAreMetaBlocks theory`
  * `viewsHaveSuccessors : ViewsHaveSuccessors ℕ`, via
    `Coda.viewsHaveSuccessors_of_enum (e := natViewOrderEnum)`
* `run_antecedents`, stated the way `TerminationClaim` states it at
  `T₀ = 0`: `run.gst ≤ 0`, every correct validator has started by clock 0,
  and none has stopped at any state.
* `termination_premises_satisfiable`: one existential over the instance
  binders of the theorems, with six conjuncts: `0 < Δ`,
  `EntryVectorsAreMetaBlocks th`, `ViewsHaveSuccessors view`,
  `Admissible Δ r`, "started by `r.gst`", and "never stopped".
  * `TerminationClaim` is met at `T₀ := r.gst`.
  * `TerminationGstClaim` is met verbatim.
  * `eventual_termination` is met once the `≤ r.gst` bound is dropped from
    the start antecedent.
* The theorems applied to the run:
  * `run_termination` (`Coda.termination`, `T₀ = 0`)
  * `run_termination_gst`
  * `run_eventual_termination`
  * `run_eventual_termination_timed`, over `trW`
* `run_decides`: every correct validator has decided `true` at state 36,
  where the clock is 0.
* `run_never_stops` and `run_enters_every_view`. Each correct validator has
  entered view `V` at state `54 V + 36`, where the clock is `5 V`.
* `run_timedAdmissible : TimedAdmissible 1 trW`, with
  `trW := run.toTimedRun …`.
* `run_contract_admissible : (Coda.fallbackConsensusTemporal theory delta_pos
  entryVectorsAreMetaBlocks viewsHaveSuccessors).Admissible trW`, through
  `fallbackConsensusTemporal_admissible_iff`.
* Optional item, done as a variant with GST > 0: `runG := { run with gst :=
  5 }`, with `runG_admissible` and `runG_termination_gst`.

## The model as built

* Sorts and quorum system:
  * `Fin 4` under `byzNodeSetFinGen 4 1`, with validator 3 Byzantine.
  * Proposer `Unit`, entry `Bool`, meta-block `Bool`.
  * `theory = ⟨false, fun x _ => x, fun V l => decide (V ≠ 0 ∧ l = 0)⟩`.
  * Views `ℕ` under `natViewOrder`; time `ℕ`; `Δ = 1`; GST 0.
* Schedule:
  * View 1, indices 0–35 at clock 0: start, `VOTE1` receipts, lock,
    `VOTE2` receipts, acceptance, decide.
  * Then one 54-step period per view `W`, at indices `54 W + 36 + o`. Its
    first step moves the clock from `5 W` to `5 W + 5`.
  * The period's steps are: expire ×3, `vc_lock` ×3, `recv_echo` ×9,
    `enter_next` ×3, `recv_prepare` ×3, `vote1` ×3, `recv_vote1` ×9,
    `lock` ×3, `recv_vote2_lock` ×9, `accept_lock` ×9. The file header
    has the table, with the rule cited for each row.
* The states are closed formulas in the index.
  * The step lemma is proven at literal indices for view 1, in three
    batches of 12.
  * For the period it is proven once at a symbolic view `W`, in six
    batches of 9 literal offsets.
  * `quiet` covers every period start at a symbolic `W`.

## Findings

* **No premise was impossible.** The only real cost is that no correct
  validator ever stops. As a result, the run must carry an unbounded number
  of view changes, and (L-eager), (N-delivery) and (T-punctual) have to be
  proven for every view at once. The symbolic-view step lemmas plus `omega`
  closed this without manual per-view work.
* **`EntryVectorsAreMetaBlocks`** fails at `mb = Unit`, as noted in the
  first witness. It holds at `mb = Bool` with `ent x _ = x`. The meta-block
  type must cover every entry vector, so with one proposer it must have at
  least as many elements as the entry type.
* **Premises met only trivially at GST 0**:
  * **(T-punctual) "before GST" is vacuous**, since there is no clock below
    0. The `runG` variant (GST 5) gives the part real instances: view 1 is
    entered at clock 0, and its timers expire at clock 5, which is within
    `GST + 5Δ`.
  * **(C-none)** holds because nobody crashes.
  * **`Fintype proposer`** holds because there is one proposer.
  * **(N-delivery)** is met inside one clock plateau, without using the Δ
    slack. In `runG`, the view-1 messages are delivered within `Δ` of GST,
    measured from GST.
* **The termination bound is met with slack, not exercised.** `V*` is the
  view `1` (the paper's view 2). It is first entered at state 52, at clock
  5, so the bound is `τ(V*) + 5Δ = 10`. The decisions are at clock 0,
  already in view 1. Deciding *in* `V*` would need view 1 to fail, which
  requires non-unanimous inputs or a decision above view 1. Both were out
  of scope.
* **"None stops"** is a genuine choice of the schedule. `stop` is an
  input, not a rule, so (L-eager) never forces it.
* **Clock-1 start** (optional, not done). This would need a one-step
  prefix that moves the clock from 0 to 1. A candidate is
  `expire_timer 3 0` of the Byzantine validator: it reads nothing, so it
  is enabled at the initial state, and no rule of a correct validator
  reads it. Every `st` row would then shift by one index, and the batches
  would be re-proven. The proofs are index-generic, so this is mechanical,
  but it re-solves the whole file. It adds less coverage than the GST-5
  variant.

## Verified versus inferred

* **Verified by the build:** every statement above, and the axiom pins.
* **Inferred, not measured:**
  * The per-batch elaboration times. Only the file total was measured;
    nine heavy batches share it, about 20 s each on average.
  * The concrete values of `V*`, `m` and the bound. These are read off the
    run, not proven as theorems.

# (T-punctual) before GST: eventual expiry (audit B1)

* **What the proofs used.** The field was used in exactly one place:
  `Coda.timer_by`
  ([Liveness/Basic.lean](../../QuantumCadence/Coda/Liveness/Basic.lean)).
  That lemma's one caller is `stuck_vote2`, which proves Claim 13 step 2 in
  [ViewChange.lean](../../QuantumCadence/Coda/Liveness/ViewChange.lean),
  and it threw the time bound away (`obtain ⟨n₂, -, ht⟩`).
* **No other use.** No other lemma reaches `beforeGst`, and
  `UnanimousFast.lean` does not use it. Every timed bound (`view_floor`,
  `above_floor`, `GoodView`, the `τ(V*) + 5Δ` of Lemma 12, and the existence
  of `V*`) is proven from `notEarly` and `onTime`, both for post-GST views.
  The paper's proof has the same shape. A pre-GST view's timer appears only
  in the proof of Claim 13 (`clm:coda:all_enter`): "its clock advances at
  the rate of real time from GST onward, so the timer of line 43 eventually
  reaches `5Δ`". That is eventual expiry, with no bound.
* **The change.**
  * The field is now `beforeGst : ∀ m i V, ¬ nset.is_byz i = true →
    EntersAt r i V m → r.clk m < r.gst → ∃ n, r.lbl n = .expire_timer i V`.
  * `timer_by` is replaced by `timer_expires : ∃ n, TimerExpired (r.at' n)
    i V`.
  * The GST-5 witness's `punctualG.beforeGst` is now a label lookup with no
    clock argument.
  * The GST-0 witnesses were vacuous before and still are.
  * No theorem statement changed.
