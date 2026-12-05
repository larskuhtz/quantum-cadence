# Coda liveness, first leg: proofs (stage report)

Working note, not part of the audit surface. The stage: `Coda.eager_fires_once`,
a run-level lemma library for Coda, and `Coda.unanimous_fast`, in plain Lean
over runs against the timing model
[QuantumCadence/Coda/Schedule.lean](../../QuantumCadence/Coda/Schedule.lean)
(unchanged). No Veil command, no new VC, no model change.

Files (all new):

| File | Lines | Imports | Content |
|---|---|---|---|
| [Coda/Liveness/Steps.lean](../../QuantumCadence/Coda/Liveness/Steps.lean) | 728 | `Coda.Schedule` only | one step of Coda in readable form: observables, view-order facts, enabledness `iff`s, effects, monotone rows, setters, first-echo/first-entry guards |
| [Coda/EagerOnce.lean](../../QuantumCadence/Coda/EagerOnce.lean) | 79 | `Liveness.Steps` | `Coda.eager_fires_once` |
| [Coda/Liveness/Basic.lean](../../QuantumCadence/Coda/Liveness/Basic.lean) | 523 | `Liveness.Steps`, `Coda.Compose` | the run-level library, the input facts, `input_enabled`, `stop_enabled'` |
| [Coda/UnanimousFast.lean](../../QuantumCadence/Coda/UnanimousFast.lean) | 324 | `Liveness.Basic`, `ByzQuorum` | `Coda.unanimous_fast` |

`Steps.lean` does not import the proof family, so `EagerOnce.lean` does not
either: the self-disabling claim rests on the model alone.

## 1. Theorems proven

All pinned at `[propext, Classical.choice, Quot.sound]` by `#guard_msgs` at the
end of their files. Section variables of every statement (as in
`Schedule.lean`): `Inhabited` on the six sorts, `nset : ByzNodeSet`,
`cnt : ByzNodeSetCounting`, `vord : TotalOrderWithMinimum view`.

**`Coda.eager_fires_once (th) : EagerFiresOnceClaim th`** — no further
hypothesis. Each of the twelve cases is one effect lemma against one guard of
the enabledness `iff` at the post-state; the two entries use
`vnot_le_of_lt`/`vlt_of_next`. Holds at every state.

**`Coda.unanimous_fast [Fintype node] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
[AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ) (th) :
UnanimousFastClaim Δ th`** (with `[LinearOrder time]`). Hypotheses beyond
`Admissible`, each permitted by the task and visible in the statement:
finitely many validators (assemble a quorum's deliveries at one state,
`exists_common_from_fintype`), a supermajority of correct validators (the
quorum for `lock` and `decide`), `0 < Δ` and a cancellative ordered monoid
(only for `t + 2Δ < t + 5Δ`, `uf_slack`; `IsOrderedAddMonoid` alone does not
give the strict inequality). Of `Admissible` it uses `delivery`, `eager`,
`noCrash` and `punctual.notEarly`; not `rotation`, `onTime`, `beforeGst`,
`afterEntry`. The proof is the paper's, in four steps (header of the file):
`uf_start` (every correct validator starts at exactly `t`), `uf_view1` (before
`t + 5Δ` no correct validator has entered a view other than view 1 or echoed:
induction along the run), then two rounds of delivery + `settles`. The lock
is shown to be `x` from the first-setting step of the `VOTE2` row
(`step_of_first` + `vote2Lock_set` + the lock's guard + `one_vote1`), and a
`VOTE2` without lock is excluded because `timeout` needs the view-1 timer.

**`Coda.input_enabled (th) {st} (hr : (fallbackConsensusSafety th).reachable st)
{p} (hp : ¬ nset.is_byz p = true) (hns : ¬ (fallbackConsensusSafety th).stopped st p)
(hnin : ∀ y, ¬ (fallbackConsensusSafety th).hasInput st p y) (x) :
∃ st', (fallbackConsensusSafety th).input st p x st'`**

**`Coda.stop_enabled' (th) {st} (_hr : (fallbackConsensusSafety th).reachable st)
{p} (hp) (hns : ¬ (fallbackConsensusSafety th).stopped st p) :
∃ st', (fallbackConsensusSafety th).stop st p st'`** — Design §4.2's two
fields, over the contract instance's own relations. `input_enabled` rests on
`entered_startedWith`.

**`Coda.entered_startedWith (hr : reachable th st) (h : Entered st i V) :
∃ x, StartedWith st i x`**, with `startedWith_entered` and
`startedWith_unique`, all from `inputFacts`, one induction over reachable
states (like `inp_link`).

Library theorems are listed in §3; the pinned ones are `recv_enabled_iff`,
`holds_step`, `echo_step_guard`, `entered_step_guard` (Steps) and
`entered_startedWith`, `input_enabled`, `stop_enabled'`, `exists_quiescent`,
`settles`, `delivered`, `timer_by` (Basic). Every other library theorem is
used by a pinned one or has the same proof shape, and the build fails on any
`sorry` (none in the four files).

## 2. Findings

**No claim of this stage is false or blocked, and no definition of
`Schedule.lean` needed correction.** Observations worth recording:

1. **`Inhabited proposer` is load-bearing for `unanimous_fast`.** With no
   proposers, `enter_next`'s and `catch_up`'s guards ("for every proposer, …
   echoes") are vacuous, and a validator could leave view 1 with no echo at
   all. `uf_view1` instantiates the guard at `default`. `Inhabited proposer`
   is a section variable of the model and of every statement, so this is not
   a new hypothesis, but it is a real use; Design §7.1's "finitely many
   proposers" is not needed for this claim.
2. **(L-instant) is not needed** for `unanimous_fast`, as Design §7.1
   expected: both deliveries have at least `3Δ` of slack before the view-1
   timer, which is where `0 < Δ` enters.
3. **(N-delivery)'s escape clause never applies when the recipient keeps the
   view**: `recv_enabled_iff` shows the receive action is enabled exactly
   when the recipient is correct, the message was sent (or the sender is
   Byzantine) and the recipient keeps the view. `delivered` packages this.
   The subtle point is choosing the reference index after *every* correct
   validator has started (the common index `M` in the proof): a delivery
   window that opens before the recipient's start, even at the same clock
   value, is satisfied by the disabled receive action.
4. **The time algebra.** The claims are stated over `[LinearOrder time]
   [AddCommMonoid time]`; the proof needs strictness of addition
   (`IsOrderedCancelAddMonoid`). Any instance of the contract's temporal
   class will carry it (ℕ, ℤ, ℚ, ℝ satisfy it).

## 3. The library, by purpose

**Steps.lean (one transition, any state):**

* Observables beyond Schedule's: `SentVote2`, `InPrevOrCurrent`, `Keeps`,
  `Justified`, `AccLock`, `AccNone`, `LockSet`, `NoneSet`, `GuardsShare`,
  `EchoQuorum` (enter_next's condition), `EchoThird` (catch_up's).
* View order: `vlt_of_next`, `vle_of_lt`, `vlt_irrefl`, `vnot_le_of_lt`,
  `vlt_of_le_of_lt`, `zero_vle`, `not_vlt_zero`.
* Enabledness, `iff` with the guards: `vote1_enabled_iff`,
  `lock_enabled_iff`, `timeout_enabled_iff`, `decide_enabled_iff`,
  `accept_lock_enabled_iff`, `accept_none_enabled_iff`,
  `vc_lock_enabled_iff`, `vc_guard_enabled_iff`, `vc_allsafe_enabled_iff`,
  `amplify_enabled_iff`, `enter_next_enabled_iff`, `catch_up_enabled_iff`,
  `recv_enabled_iff` (all five receptions through `Msg.recv`). `start` and
  `stop` are Schedule's `start_enabled`/`stop_enabled`. `.mpr` discharges
  enabledness at a forcing point; `.mp ⟨_, htr⟩` reads a step's guards.
* Effects: `<action>_effect` for every action except `crash` (start's also
  gives "no view entered before").
* Monotone rows: `sent_step`, `entered_step`, `guard_step`, `timer_step`,
  `startedWith_step`, `stopped_step`, `decided_step` (the generated
  `Coda.<row>.mono`, read over the observables). Received rows:
  `holds_step`, `accLock_step`, `accNone_step` (kept unless the holder
  crashes).
* Setters (which label turns a row true): `timer_set`, `startedWith_set`,
  `stopped_set`, `decided_set`, `entered_set`, `guard_set`, `echo_set`,
  `vote1_set`, `vote2Lock_set`, `vote2None_set`, `prepare_set`, `holds_set`.
* First-event guards: `echo_step_guard` (a new correct echo of view `V`
  rests on the sender being in `V` with its timer expired, or on `V` being
  its current/previous view and `f+1` held echoes), `entered_step_guard`
  (a new view is view 1 by `start`, or `V+1` on `2f+1` echoes of `V` with
  the current view `≤ V`, or `W` on `f+1` echoes of `W` with the current
  view `< W`).

**Basic.lean (runs):**

* Quorums: `correct_of_gtt`, `correct_of_supermajority`.
* Inputs: `InputFacts`, `inputFacts`, `entered_startedWith`,
  `startedWith_entered`, `startedWith_unique`, `input_enabled`,
  `stop_enabled'`.
* Generic: `first_change`, `mono_from`, `exists_common_from`,
  `exists_common_from_fintype` (index-predicate "from `n` on, by `T`"
  collection; does not need a monotone state predicate, which received rows
  are not before GST), `false_of_true_false` (a row is not both; with the
  generated `Coda.<row>.init` it discharges initial states).
* Monotone along a run: `sent_run`, `entered_run`, `guard_run`,
  `timer_run`, `startedWith_run`, `stopped_run`, `decided_run`.
* (C-none): `not_crash_of_gst_le`, `holds_run`, `accLock_run`,
  `accNone_run` (received rows persist from any index whose clock is ≥ GST).
* First events: `exists_entersAt`, `start_of_startedWith`,
  `expire_of_timer`, `step_of_first` (the step that first sets a row, with
  its transition, to feed a setter).
* (T-punctual): `timer_not_before` (entry at `e ≥ GST`: no expired timer
  before `e + 5Δ`), `timer_by` (expired by `max(e, GST) + 5Δ`).
* (L-eager): `Quiescent`, `exists_quiescent` (from any `n`, a quiescent
  index with clock `≤ max(clk n, GST)`, given some time above it),
  `exists_quiescent_of_gst_le` (from GST on: same clock), `settles` ("goal
  or the rule is enabled at every index at this clock value" ⟹ goal at one
  of them).
* (N-delivery): `delivered` (alive throughout the window and kept
  throughout ⟹ held from some index by `max(τ, GST) + Δ`, and ever after).

## 4. Plan for the termination leg

The paper's chain (Appendix B) and the lemma shapes it maps to. "Run-level"
means an induction along the run like `uf_view1`.

| Paper | Shape | Library pieces |
|---|---|---|
| Claim 10 (`clm:coda:echo_implies_entry`) | run-level: a correct echo of `V` at index `n` ⟹ some correct validator entered `V` at an index `< n`. Prove the stronger "first correct entry into a view `≥ V` is into `V`" by induction on the index | `echo_step_guard`, `entered_step_guard`, `step_of_first`, `reachable_rcv_echo_sent`, `correct_of_gtt` |
| Claim 11 (`clm:coda:entry_downward_closed`) | run-level: the first correct entry into `W > 1` is by `enter_next` from `W−1`, after a correct entry into `W−1` | same, plus Claim 10 |
| Claim 12 (`clm:coda:forever_alive`) | state-level: a correct `VOTE1`/`VOTE2`/echo of `W` is sent while the sender's view is `W` or `W+1`; so `Alive` holds while the sender has entered nothing above `W+1` | the guards via `*_enabled_iff`, `vote1_set`/`vote2Lock_set`/`vote2None_set`/`echo_step_guard`, `views_monotone` |
| Claim 13 (`clm:coda:all_enter`) | the hard one: contradiction on a maximal entered view; uses the timer before GST (`timer_by`), acceptance of all `VOTE2`s, the three `vc_*` rules on a common set, amplification and catch-up | everything; still missing: counting lemmas (two locks need two `VOTE1` supermajorities sharing a correct sender — `supermajorities_intersect_in_honest`; at most one entry shared by `f+1` guards in a supermajority — `ByzNodeSetCounting`), and a lemma "an accepted set `S*` common to all correct validators" |
| Claim 14 (`clm:coda:view_floor`) | the first correct echo of a post-GST view `V` is by a `vc_*` rule at `≥ τ(V) + 5Δ` | `echo_step_guard`, `timer_not_before`, Claim 10 |
| Claim 15 (`clm:coda:prompt_entry`) | two delivery rounds with catch-up and amplification, as `unanimous_fast` does with `VOTE1`/`VOTE2` | `delivered`, `settles`, `catch_up_enabled_iff`, `amplify_enabled_iff`, `enter_next_enabled_iff`, `exists_common_from_fintype` |
| Lemma 12 (`lem:coda:termination`) | three delivery rounds in `V*` (`PREPARE`+echoes, `VOTE1`, `VOTE2`), each closed by `settles`, as in `unanimous_fast` | as above, plus `vote1_enabled_iff`, `lock_enabled_iff`, `decide_enabled_iff`, `prepare_set` |

What is still missing, beyond the counting lemmas:

* **`τ(V)` and the first correct entry** as a run-level object
  (`FirstCorrectEntryAt` exists in Schedule; an existence lemma by `Nat.find`
  like `exists_entersAt` is the next thing to write).
* **Abstract view orders.** `TotalOrderWithMinimum` is not ℕ: a view
  without an immediate predecessor (other than view 1) is never entered by a
  correct validator (Claim 11's shape gives that directly). The termination
  proof should not prove Claim 13 for every view, only along the `next`-chain
  from view 1 to `V*`; and `IsVStar`'s minimality over an arbitrary total
  order needs the candidate to be found within `k` `next`-steps of the
  greatest view entered before `T₀` (L-rotation's window form, as the
  previous stage's report §2 item 5 anticipated).
* **Finitely many proposers** will be needed (`enter_next`/`justified` need
  echoes for every proposer at one state, `exists_common_from_fintype` over
  `proposer × node`), as the previous report §4 says.
* **Before GST**: Claim 13 runs over the whole run, so received rows can be
  lost before GST; use `holds_run` only from an index with clock `≥ GST`, and
  `exists_quiescent` (not `_of_gst_le`) for rules pending at GST.

## 5. Build

All in the container, volume `qc-lake-t1`, `CPUS=5 JOBS=5`, module targets
only.

* `scripts/container.sh build QuantumCadence.Coda.Compose QuantumCadence.Coda.Schedule`
  (to bring the volume's Coda proof family up to date before importing it):
  `Build completed successfully (1666 jobs).` The proof family was already
  built in the volume (no cold solve).
* Final: `scripts/container.sh build QuantumCadence.Coda.Liveness.Steps
  QuantumCadence.Coda.EagerOnce QuantumCadence.Coda.Liveness.Basic
  QuantumCadence.Coda.UnanimousFast`:
  `✔ Built QuantumCadence.Coda.Liveness.Steps (37s)`,
  `✔ Built QuantumCadence.Coda.EagerOnce (1.1s)`,
  `✔ Built QuantumCadence.Coda.Liveness.Basic (1.4s)`,
  `✔ Built QuantumCadence.Coda.UnanimousFast (1.4s)`,
  `Build completed successfully (1671 jobs).` No warning, error or `sorry`
  from the four files; the only messages in the log are the expected `info:`
  lines replayed from `Coda.lean`, `Coda/Proofs/*` and `Certify.lean`. All
  `#guard_msgs` axiom pins hold.
* `scripts/paper-cites.sh` on the four files: `21 citation(s) checked in 4
  file(s), 0 problem(s), map of 153 labels`.
* Not run: the locality check (no model file changed).
