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
