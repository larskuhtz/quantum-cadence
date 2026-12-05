# Coda termination — report

Lemma 12 (`lem:coda:termination`) of Appendix B (`app:coda`), proven in
plain Lean over the admissible runs of
[Schedule.lean](../../QuantumCadence/Coda/Schedule.lean): no Veil command,
no model change, no new VC. Four new files:

| File | Content |
|---|---|
| [Views.lean](../../QuantumCadence/Coda/Liveness/Views.lean) | the two hypotheses of this leg, view-order and time arithmetic, Claims 10, 11, 12 and 14 |
| [ViewChange.lean](../../QuantumCadence/Coda/Liveness/ViewChange.lean) | the chain of views, lock agreement, Claim 13 |
| [GoodView.lean](../../QuantumCadence/Coda/Liveness/GoodView.lean) | Claim 15 and the three rounds of Lemma 12 in a good view |
| [Termination.lean](../../QuantumCadence/Coda/Termination.lean) | `V*` exists, and the three end theorems |

Each file is under 700 lines. No existing file was edited.

## 1. The end theorems

All are in namespace `Coda` and share one hypothesis list:

```lean
[Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
[AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
(hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
```

These come on top of the claims' own variable context: the `Inhabited`
instances, `nset : ByzNodeSet`, `cnt : ByzNodeSetCounting`,
`vord : TotalOrderWithMinimum view` and `[LinearOrder time]`.

* **`Coda.termination : TerminationClaim Δ th`.** This is the
  `Schedule.lean` claim verbatim as the conclusion, but it holds **only
  under the marked hypothesis `hsucc`** (finding 1).
* **`Coda.termination_gst : TerminationGstClaim Δ th`.** Verbatim, and
  likewise only under `hsucc`. It is `termination` at `T₀ = r.gst`.
* **`Coda.eventual_termination`.** Not a `Schedule.lean` claim (there is
  none); it is the shape of the contract field
  `FallbackConsensusTemporal.termination` in Coda's vocabulary:
  ```lean
  (r : TCodaRun th time) (adm : Admissible Δ r)
  (hstart : ∀ i, ¬ nset.is_byz i = true → ∃ n x, StartedWith (r.at' n) i x)
  (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i) :
  ∀ i, ¬ nset.is_byz i = true → ∃ n x, HasDecided (r.at' n) i x
  ```
  The proof applies `termination` at
  `T₀ = max r.gst (r.clk N)`, where `N` is a common index by which every
  correct validator has started (`exists_common_eventually`).
* **`Coda.eventual_termination_timed`** (extra). The same over the
  contract's runs: `tr : TimedCodaRun th time` with
  `TimedAdmissible Δ tr`.
* **`Coda.viewsHaveSuccessors_of_enum`** (extra).
  `[ViewOrderEnum view vord] → ViewsHaveSuccessors view`. At `view := ℕ`
  (`natViewOrderEnum`) it discharges `hsucc`.

`EntryVectorsAreMetaBlocks` is a named `def` with a doc comment, in
[Views.lean](../../QuantumCadence/Coda/Liveness/Views.lean):
`∀ g : proposer → entry, ∃ x : mb, ∀ p, th.ent x p = g p`.

## 2. Findings

### Finding 1: `TerminationClaim` and `TerminationGstClaim` are false as stated

**Cause.** The view order is Veil's `TotalOrderWithMinimum`, which allows a
finite view order. Neither the model nor the claims say that every view
has an immediate successor. Design §6.1 says the model has "the successor
structure of `ViewOrder.lean` … every view has an immediate successor",
but `Coda.lean` does not instantiate it, and the claims do not assume it.

**The run.**
* **Configuration:** `view = Fin 2` (view 1 and view 2); four validators,
  all correct; one proposer; `entry = Bool`; `mb = proposer → entry`.
  Time is ℕ, with `Δ = 1` and `GST = 10`. The leader of view 2 is correct,
  so `LeaderRotation 2 th` holds.
* **Before GST:**
  * Every validator starts at time 0 with the same input.
  * The view-1 timers expire early, which (T-punctual)'s `beforeGst` allows
    since it only bounds expiry from above. Every validator times out,
    exchanges `VOTE2(none)`, accepts them and echoes through `vc_guard`.
  * The echoes are received, and by time 5 every validator has entered
    view 2 through `enter_next`.
  * The leader of view 2 prepares; every validator votes, locks and
    decides. Every message is received before GST.
* **After GST:** the remaining rules (view-change echoes of view 2) each
  fire once, and the run then becomes quiescent: every rule is disabled, and
  only no-op receptions happen while the clock advances. That satisfies
  (N-delivery), (L-eager), (C-none) and (T-punctual) (on time for no view
  entered after GST, since none is).

**Why it breaks the claims.** At `T₀ = GST`, the only view above view 1 is
view 2, and a correct validator entered it before `T₀`. So no
`VStarCandidate` exists, `IsVStar r T₀ V` holds for no `V`, and the
conclusion `∃ V m, IsVStar r T₀ V ∧ …` is false.

In this run everyone does decide, so `eventual_termination`'s conclusion
holds. It fails too in a variant of the run: every correct validator's
view-2 timer also expires early, and it times out before the leader's
`PREPARE` arrives.
* Nobody locks in view 2, because `lock` requires that no `VOTE2` was sent.
* So nobody decides.
* `enter_next` out of view 2 needs a successor, and there is none.

So no correct validator ever decides. Neither run was checked mechanically: both were
constructed by hand against the model's guards and the premises.

**Repair.** Add the hypothesis "every view has an immediate successor":
`ViewsHaveSuccessors view`, the `next_succ` field of `ViewOrderEnum`. Two
ways to do it:
1. Put it in the claim's configuration, for example as
   `[ViewOrderEnum view vord]` binders on `TerminationClaim` and
   `TerminationGstClaim`.
2. Keep it as a hypothesis of the theorem, as here. That matches
   [ViewOrder.lean](../../QuantumCadence/ViewOrder.lean)'s own header: "as a
   hypothesis of the theorems that need it, never as an axiom of the model
   and never as part of any claim's statement".

If the repair is (2), the claims' doc comments should say the theorems
carry it. Design §6.1 should either drop "the successor structure" from
the model description or the model should carry it.

**Where it is marked.** The `-- FINDING` comment at `ViewsHaveSuccessors` in
[Views.lean](../../QuantumCadence/Coda/Liveness/Views.lean). All three end
theorems take `hsucc`; no theorem holds without it.

### Observations (not gaps)

* **Unique guard entry not needed.** The paper's uniqueness of the shared
  guard entry in Claim 13 (the `2f+2 > |S*|` argument) is not needed. Any
  entry shared by `f+1` members of the honest quorum works. Each correct
  validator sees the same accepted `VOTE2`s of the quorum, so all of them
  pick the same entry.
* **(L-instant) not needed.** Every delivery has a full `Δ` of slack before
  the timer or the view change it races.
* **`TimerPunctual.afterEntry` unused.** No theorem of this leg uses it.
* **`Inhabited proposer` is used.** It supplies a witness proposer in
  invariants A and C (`entered_down`, `echo_below`). It is part of the
  model's variable context, not a new hypothesis.

## 3. Paper claims → lemma names

| Paper | Lean |
|---|---|
| Claim 10 (`clm:coda:echo_implies_entry`) | `echo_implies_entry`, resting on the reachable-state invariants `echo_sender_entered`, `entered_down`, `echo_below` |
| Claim 11 (`clm:coda:entry_downward_closed`) | `entry_downward_closed` |
| Claim 12 (`clm:coda:forever_alive`) | `alive_of_entered_le`, `keeps_of_entered_le`; delivery wrapper `deliver`, `Stuck.deliver`, `Fresh.deliver_le` |
| Claim 13 (`clm:coda:all_enter`) | `all_enter` (over `vchain`), with the steps `stuck_in_view`, `stuck_vote2`, `stuck_accept`, `stuck_echo` (with `lock_agree`), `stuck_false` |
| Claim 14 (`clm:coda:view_floor`) | `view_floor`, `above_floor`, `above_floor_two`, `Fresh.le5`, `Fresh.le10` |
| Claim 15 (`clm:coda:prompt_entry`) | `prompt_entry` |
| Lemma 12, step 1 | `leader_justified` |
| Lemma 12, step 2 | `vote1_by` (with `vote1_is_proposal`), `vote2_by` |
| Lemma 12, step 3 | `decides_by`; the three rounds composed in `good_view_decides` |
| `V*` (the remark after Lemma 12) | `exists_vstar_candidate`, `exists_vstar` |
| Lemma 12 / the remark | `termination`, `termination_gst`, `eventual_termination` |

Over an abstract view order, "every view `V ≥ 1`" of Claim 13 means every
view of the chain `vchain hsucc k` (view 1, then successors). A view off
the chain is above all of them (`vchain_or_above`), so `V*`, the least
candidate, is on the chain.

### Axiom pins

All pins are at `[propext, Classical.choice, Quot.sound]`, each a
`#guard_msgs` block at the end of its file:
* [Views.lean](../../QuantumCadence/Coda/Liveness/Views.lean):
  `echo_implies_entry`, `entry_downward_closed`, `alive_of_entered_le`,
  `view_floor`, `above_floor_two`
* [ViewChange.lean](../../QuantumCadence/Coda/Liveness/ViewChange.lean):
  `lock_agree`, `stuck_echo`, `all_enter`
* [GoodView.lean](../../QuantumCadence/Coda/Liveness/GoodView.lean):
  `prompt_entry`, `leader_justified`, `good_view_decides`
* [Termination.lean](../../QuantumCadence/Coda/Termination.lean):
  `exists_vstar`, `termination`, `termination_gst`,
  `eventual_termination`, `eventual_termination_timed`

## 4. What each end theorem uses

`termination` uses every item below. `termination_gst`,
`eventual_termination` and `eventual_termination_timed` add nothing beyond
`termination`.

**Admissibility fields:**
* `delivery`, together with `noCrash`, through `deliver` / `delivered` and
  `accLock_run` / `accNone_run`
* `eager` (`settles`)
* `punctual.notEarly` (`timer_not_before`, behind Claim 14 and `vote2_by`)
* `punctual.onTime` and `punctual.beforeGst` (`timer_by`, in
  `stuck_vote2`)
* `rotation` (`exists_vstar_candidate`)
* Not used: `punctual.afterEntry`.

**Configuration hypotheses:**
* `Fintype node`: common indices over validators
* `Fintype proposer`: per-proposer common indices
* `ByzNodeSetHonestQuorum`: the quorum every correct validator counts on
* `0 < Δ`: strict slack in every race
* `IsOrderedCancelAddMonoid time`: the time arithmetic
* `EntryVectorsAreMetaBlocks th`: Claim 13 step 4 / `stuck_false`, for the
  meta-block with the common echoed entries
* **`ViewsHaveSuccessors view`** (finding 1): the chain, `V + 1`, and Claim 13

From the model's own context: `ByzNodeSetCounting`
(`honest_third_in_supermajority`) and the `Inhabited` instances.

**Safety projections** (by name, through `#gen_composition`):
* `Coda.reachable_rcv_echo_sent`
* `reachable_rcv_vote1_sent`
* `reachable_rcv_prepare_sent`
* `reachable_rcv_vote2_lock_sent`
* `reachable_rcv_vote2_none_sent`
* `reachable_acc_lock_held`
* `reachable_acc_none_held`
* `reachable_one_vote1`
* `reachable_one_prepare`
* `reachable_one_vote2`

Also the ones used inside [Basic.lean](../../QuantumCadence/Coda/Liveness/Basic.lean)
and [Steps.lean](../../QuantumCadence/Coda/Liveness/Steps.lean)
(`reachable_guard_unique`, the input facts), and the generated `.init`
lemmas. No generated VC theorem is applied by hand.

## 5. Build

* **Command:**
  `VOLUME=qc-lake-t1 CPUS=5 JOBS=5 scripts/container.sh build QuantumCadence.Coda.Liveness.Views QuantumCadence.Coda.Liveness.ViewChange QuantumCadence.Coda.Liveness.GoodView QuantumCadence.Coda.Termination`
* **Result:** `Build completed successfully (1675 jobs)`. Built
  `QuantumCadence.ViewOrder`, `…Liveness.Views`, `…Liveness.ViewChange`,
  `…Liveness.GoodView` and `QuantumCadence.Coda.Termination`; every pin
  matches. Job cap 5.
* **Warnings:** none. `grep -c warning` over the full log is `0`, with no
  `sorry` and no error.
* **Citations:** `scripts/paper-cites.sh` reports 0 problems.

No axiom, no `sorry`, no `native_decide`, no Veil command. The scratch file
used during development (`Liveness/ScratchT1.lean`) is deleted.
