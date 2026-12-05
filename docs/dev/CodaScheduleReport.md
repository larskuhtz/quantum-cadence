# Coda timed layer: statements (stage report)

Working note, not part of the audit surface. The stage: the timed
vocabulary, premises and claim statements for Coda, statements only. The file
is [QuantumCadence/Coda/Schedule.lean](../../QuantumCadence/Coda/Schedule.lean)
(669 lines, one file). It imports the model (`QuantumCadence.Coda`) and
`QuantumCadence.Timed` only, not the proofs and not `Compose.lean`.

## 1. The definitions

Time convention, stated in the file header: state `n` is at time `r.clk n`;
the step from `n` to `n + 1` happens at `r.clk (n + 1)` (the post-state's
clock, as `FiresWithin` in Timed.lean has it); `r.ref n = max (r.clk n) gst`.

### Observables (one model row each, at the field representation, `afr%` as in Compose.lean)

| Name | Reading |
|---|---|
| `ModelState` | the model's state type |
| `Entered st i V` | `i` has entered `V` (`local_entered`) |
| `Started st i` | `i` has entered some view (Algorithm 2, line 28) |
| `InView st i V` | `V` is `i`'s current view, the greatest entered one (Algorithm 2, line 6) |
| `GuardIs st i V x` | `i` entered `V` with guard `x` (`local_guard`) |
| `TimerExpired st i V` | `env_timer` |
| `StartedWith st i x` | `aux_input`: the contract's `hasInput` |
| `HasStopped st i` | `local_stopped`: the contract's `stopped` |
| `HasDecided st i x` | `local_decided`: the contract's `decided` |
| `Msg` | the five kinds of Coda message, without sender (`prepare`, `vote1`, `vote2Lock`, `vote2None`, `echo`) |
| `Msg.viewOf`, `Msg.recv i s` | a message's view; the receive action of `i` for it from `s` |
| `Sent st s msg`, `Holds st i s msg` | the `msg_*` row; the `rcv_*` row |
| `Alive st s msg` | **(N-alive)**: sent, and `s` has entered no view above `W + 1` (`W` the message's view) |
| `Label.actor` | the validator a label belongs to (first argument of every constructor) |
| `Label.IsRule` | the twelve rule actions, listed |
| `Label.IsReception` | the five `recv_*`, listed |

`StartedWith`, `HasStopped`, `HasDecided` are the same terms as Compose.lean's
`HasInput`, `Stopped`, `Decided`, renamed so that both files can be imported
together (Compose's names are taken in namespace `Coda`). The equalities are
by construction; I did not check them by `rfl`, because that needs Compose.lean
and hence the whole proof family built in my volume.

### Runs

| Name | Reading |
|---|---|
| `TCodaRun th time` | a `TLRun` of the Coda transition system at theory `th` |
| `TimedCodaRun th time` | the contract's `TimedRun` with `init = assumptions ∧ init`, `trans = next`: by definition the `init`/`trans` of `Coda.fallbackConsensusSafety th` |
| `EntersAt r i V m` | `i` has entered `V` at state `m` and at no earlier state |
| `FirstCorrectEntryAt r V m` | state `m` is the first at which a correct validator has entered `V`; `r.clk m` is the paper's `τ(V)` |
| `EnteredBefore r T V` | some correct validator has entered `V` at a state with clock `< T` |
| `CorrectLeader th V` | `V`'s leader is correct |
| `VStarCandidate r T V`, `IsVStar r T V` | `V > 1`, not entered by a correct validator before `T`, correct leader; `IsVStar` is the least such: the paper's `V*` |
| `ViewPlus V j W` | `W` is `V + j`, by `vord.next` chains |

### Premises (each with its paper sentence quoted in the doc comment)

| Name | Reading | Paper |
|---|---|---|
| `Delivery Δ r` (N-delivery) | for every state `m`, correct `s`, correct `i`, message `msg` alive at every state from `m` with clock `≤ ref m + Δ`: some state `n ≥ m` with `ref m ≤ clk n ≤ ref m + Δ` at which `i` holds `msg` from `s` or `msg.recv i s` is disabled | Section 3: "for every time `τ`, a message of a correct validator that remains alive throughout `[τ, max(τ, GST) + Δ]` is received by every correct recipient during `[max(τ, GST), max(τ, GST) + Δ]`", "including messages received and lost before `τ`" |
| `Eager r` (L-eager) | if at state `n` some `IsRule` label of a correct actor is enabled (any parameters), then `clk (n+1) ≤ ref n` | "Local computation is instantaneous"; firing-rule conventions of Section 4.1 applied to Algorithm 2 (Section 5.1) |
| (L-finite) | not a definition: `TLRun.clk_unbounded` is it | "each validator executes only finitely many handlers in any finite time interval" |
| `NoCrashAfterGst r` (C-none) | every `crash i` of a correct `i` happens at a time `< gst` | "crashes correct validators only before GST, and every crashed validator recovers before GST" |
| `TimerPunctual Δ r` (T-punctual) | structure, three fields: `notEarly` (expiry of `i,V` only after `i` entered `V`, at least `5Δ` after the entry); `onTime` (entry at `e ≥ gst` ⟹ an expiry at exactly `e + 5Δ`); `beforeGst` (entry at `e < gst` ⟹ an expiry by `gst + 5Δ`) | "arbitrary drift of the local clocks before GST and … drift-free clocks after GST" (Section 5.1); Algorithm 2, line 43; "persistent memory intact, timers included" |
| `LeaderRotation k th` (L-rotation) | from every view, one of the next `k` views (`V + j`, `j < k`) has a correct leader | "rotates round-robin among the validators" (Section 5.1) |
| `Admissible Δ r` | structure: `delivery`, `eager`, `noCrash`, `punctual`, `rotation : ∃ k, LeaderRotation k th` | Design §7.2 |
| `TimedAdmissible Δ tr` | the contract run `tr` has a labelling `r : TCodaRun` (same states, clock, gst) with `Admissible Δ r`; the form of the class field `Admissible` (as Mvba/Schedule.lean in the sibling project) | |

### Claims (definitions, asserted nowhere)

| Name | Reading | Paper |
|---|---|---|
| `TerminationClaim Δ th` | admissible run, `T₀ ≥ gst`, every correct validator has `StartedWith` some `x` at a state with clock `≤ T₀`, none ever `HasStopped` ⟹ `∃ V m, IsVStar r T₀ V ∧ FirstCorrectEntryAt r V m ∧` every correct validator has decided at a state with clock `≤ clk m + 5Δ` | Lemma 12 and the remark after it ("every correct validator decides by time `τ(V*) + 5Δ`, where `V*` is the first view greater than 1 that no correct validator enters before `T₀` and whose leader is correct") |
| `TerminationGstClaim Δ th` | the same at `T₀ = gst`, written out | Lemma 12 as stated |
| `UnanimousFastClaim Δ th` | the contract's `unanimous_fast`, antecedent for antecedent, over `TCodaRun` with `Admissible` (`¬ t ≤ r.clk n` kept literally) | Section 5, the leaderless view; Lemma 8's stop condition |
| `EagerFiresOnceClaim th` | `∀ st l st', l.IsRule → tr th st l st' → ¬ Enabled th st' l`, at every state (not only reachable ones) | Design §5.3 "fired once" |

### The two proofs

`Coda.start_enabled th st (hi : correct i) (¬ Started st i) (¬ HasStopped st i) x :
Enabled … st (.start i x)` and `Coda.stop_enabled th st (hi) (¬ HasStopped st i) :
Enabled … st (.stop i)`, at every state. Each is three lines (expose the
transition body with `trSimp`, give the guards, `rfl` for the post-state).
Both pinned at `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`.

## 2. Judgment calls, and where I deviated from or question Design §7

1. **(N-delivery): every time `τ`, not only the send time.** Design §7.1 says
   "sent at `τ`"; the paper says "for every time `τ`", which is what
   re-delivers a message lost in a crash and what reaches a late starter.
   I quantify over every state `m` at which the message is alive (`τ =
   clk m`). Times between two states' clocks are not quantified; that makes
   the premise weaker than the paper's (fewer instances), and every proof step
   of Appendix B takes `τ` at an event, so I do not expect it to matter. The
   conclusion is "a state `n ≥ m` with clock in the window". The `n ≥ m` is not
   in the paper; under C-none it is equivalent, because before GST
   `ref m = gst > clk m`, and after GST a held message is never lost.
2. **(L-eager) as `clk (n+1) ≤ max (clk n) gst`.** "Does not advance at or
   after GST" read literally on the pre-state (`gst ≤ clk n → clk (n+1) = clk n`)
   would let the clock jump from before GST to far past it while a rule is
   pending, so a rule could fire long after GST. My form forbids advancing
   past GST, and is `clk (n+1) = clk n` from GST on. I think this is what the
   design means; it is a strengthening of the literal pre-state reading.
3. **The step's time is its post-state's clock** (`clk (n+1)`), used in
   C-none and the three parts of T-punctual; a state's time is its own clock
   (used in N-delivery, the claims, `EntersAt`). This matches Timed.lean's
   `FiresWithin`.
4. **(T-punctual) `onTime` is an equality.** With `notEarly` it is equivalent to
   "by `e + 5Δ`", and `onTime`/`beforeGst` together are "by `max(e, gst) + 5Δ`".
   I kept the three parts of the design. The design's note (expiry before entry
   forbidden) is in `notEarly`: the pre-state of the expiry must have the view
   entered.
5. **(L-rotation) needs a window length; `Admissible` quantifies it (`∃ k`).**
   The model's `node` is abstract, so the paper's `n` is not available; I give
   `LeaderRotation` a parameter `k` and put `∃ k, LeaderRotation k th` in
   `Admissible`. That is weaker than "every `n` consecutive views" (that `n` is
   one such `k`), and the claims' bound does not depend on `k`. Alternative:
   make `k` a parameter of `Admissible` (as Mvba's `Schedule.k`). I chose the
   window form over the weaker "a correct-led view above every view" because
   the window form also makes `V*` exist in a view order that is not ℕ-like:
   every view a correct validator enters, and every view below it, is reached
   from view 1 by `next` steps, and the window form puts a correct leader in
   that initial segment. With the weaker form, a view order like ω + ω with all
   correct leaders in the second copy satisfies the premise and termination
   fails.
6. **(L-rotation) is a premise on the theory**, inside a run predicate. That
   follows Design §7.2 (it bundles L-rotation into `Admissible`); the sibling
   project kept it as an instance hypothesis instead. Either works for the class
   field.
7. **`TimerPunctual` binds correct validators' timers only**; Byzantine
   validators' `expire_timer` is unconstrained (their rows are read by no
   action).
8. **The claims carry no instance hypotheses.** As instructed, nothing was added.
   §4 below lists what a proof will need beyond `Admissible`; these are findings
   for the coordinator.
9. **`UnanimousFastClaim` is stated over `TCodaRun` with `Admissible`**, not over
   the contract's `TimedRun`. The shape is the field's, antecedent for
   antecedent, with `byTime` written as `∃ n, r.clk n ≤ … ∧ …`. The class field
   follows by reading `TimedAdmissible`'s labelling. The same holds for the
   termination claims. The contract's untimed `termination` field (every correct
   validator inputs at *some* index) follows from `TerminationClaim` only when
   there is a latest start, which needs finitely many correct validators.
10. **`start_enabled`'s hypothesis is "not started" (no entered view), as the
    task says.** The contract's planned `input_enabled` (Design §4.2) says "has
    no input yet" at a reachable state. To bridge them you need the
    reachable-state fact "entered a view ⟹ has an input record", which is true
    (only `start` enters a view from nothing, and it writes `aux_input`) but is
    not among the model's invariants. That takes one induction over reachable
    states in the style of Compose.lean's `inp_link`.

## 3. Self-disabling, and satisfiability of the premises

### The twelve rule actions: each disables itself (literally true, at every state)

| Action | Why it is disabled after firing with the same parameters |
|---|---|
| `vote1 i v x` | guard `∀ X, ¬ msg_vote1 i v X`; sets `msg_vote1 i v x` |
| `lock i v x g` | guard `¬ sent_vote2 i v`; sets `msg_vote2_lock i v x g` |
| `timeout i v g` | guard `¬ sent_vote2 i v`; sets `msg_vote2_none i v g` |
| `decide i v x` | guard `∀ X, ¬ local_decided i X`; sets `local_decided i x` |
| `accept_lock i s v x g` | guard: nothing accepted from `s` in `v`; sets `rcv_acc_lock i s v x g` |
| `accept_none i s v g` | same; sets `rcv_acc_none i s v g` |
| `vc_lock i v q x p` | guard `¬ msg_echo i v p (ent x p)`; sets it |
| `vc_guard i v q p e` | guard `¬ msg_echo i v p e`; sets it |
| `vc_allsafe i v q p` | guard `¬ msg_echo i v p allsafe`; sets it |
| `amplify i v p e` | guard `¬ msg_echo i v p e`; sets it |
| `enter_next i v w x` | guard `∃ C, current_view i C ∧ C ≤ v`; afterwards `i` has entered `w` with `next v w`, so any current view `C'` has `w ≤ C' ≤ v < w` |
| `catch_up i v x` | guard `∃ C, current_view i C ∧ C < v`; afterwards `i` has entered `v`, so `v ≤ C' < v` |

None depends on reachability or on a theory assumption: only on the guards and
the order axioms of `TotalOrderWithMinimum` (`next v w → v < w`). I checked this
with a throwaway proof attempt, not kept in the file. Exposing both transition
bodies and evaluating the field representation closes `vc_lock`, `vc_guard`,
`vc_allsafe` and `amplify` outright. The remaining six "not yet" cases each leave
a hypothesis whose instantiation at the action's own parameters is false. The
two entries need the order lemma. **No finding: all twelve disable themselves.**

### Satisfiability, jointly

* **One instance hypothesis is needed for (L-eager) to be satisfiable: finitely
  many proposers.** Self-disabling is per parameter instance. If the `proposer`
  sort is infinite, then at a state where `none_set i v q` holds and no entry is
  shared, `vc_allsafe i v q p` is enabled for infinitely many `p`. Each firing
  disables only its own `p`, so the clock can never advance again,
  contradicting `clk_unbounded`. So with infinitely many proposers every
  admissible run avoids such states (and no correct validator ever leaves view 1,
  since `enter_next` needs echoes for every proposer). With finitely many
  proposers the enabled rule instances at any reachable state are finitely many:
  received rows are finitely many, so so are the candidate `x`, `e` and `s`, and
  `ent_ext` bounds the `x`. Rule actions add no received rows (`accept_*` only
  marks rows already held). So a burst of rule steps at one instant is finite.
  This is the formal reason for "finitely many proposers" (the paper's `k`).
  Only the parameter `q` (a nodeset) can range over infinitely many values, and
  that is harmless: the guard it shares with every other `q` is set by the
  first firing.
* **A witness of joint satisfiability (`Admissible` alone).** All correct
  validators start at time 0 = GST and stop at once, before receiving anything
  (stopping disables every rule action, and receptions stay enabled). Then:
  receive every `VOTE1` within `Δ` (N-delivery), fire `expire_timer i 1` at
  exactly `5Δ` (T-punctual), no crash (C-none). Afterwards, repeat an idempotent
  reception of a held message, with the clock rising by 1 per step (L-finite).
  No rule is enabled after the stops (L-eager). Take any theory with a correct
  leader somewhere in every `k` views (L-rotation). Note: without starting, a
  run of all-correct validators has no infinitely repeatable step after GST.
  `expire_timer` before entry is forbidden for correct validators, `crash`
  after GST is forbidden, and receptions need a started recipient. So even the
  trivial witness needs a start.
* **Witnesses for the claims (later).** For `UnanimousFastClaim`: `Fin 4`, `f = 1`,
  all correct; all start at `t = GST` with the same `x`; `VOTE1`s delivered at
  `t + Δ`, `lock` at once, `VOTE2`s delivered at `t + 2Δ`, `decide` at once;
  then all stop after `t + 2Δ` and the run stutters on receptions. For the
  termination claims, nobody may stop, so the witness is an infinite periodic
  run. Every view takes the same schedule (enter, leader's `PREPARE`, `VOTE1`,
  lock, `VOTE2`, decide, timer at `+5Δ`, `timeout` is disabled because the
  `VOTE2` was sent, view-change echoes, enter next), built one view at a time
  like the sibling project's composed witness. It needs the view type ℕ.

## 4. What the proofs will need

**Instance hypotheses, not run premises.** These are findings. None is in
`Admissible`, and none is in the claims.

* **A supermajority of correct validators** (`ByzNodeSetHonestQuorum`). The
  abstract `ByzNodeSet` does not provide one, and all three timed claims count
  on "the `2f+1` correct validators".
* **Finitely many validators** (`Fintype node` / `ByzNodeSetEnum`). A quorum is
  held at one state only if each member's message, delivered at some state, is
  held at a common later one (`TLRun.withinFrom_forall` over a finite list).
  The same goes for the contract's untimed termination field, which needs a
  latest start.
* **Finitely many proposers.** `enter_next`/`catch_up`/`justified` need echoes
  for every proposer at one state. (L-eager) is also unsatisfiable otherwise
  (§3).
* **`0 < Δ`.** The proofs use the slack between deliveries and timers: `t + Δ <
  t + 5Δ` in `unanimous_fast`, and `T + 4Δ < T + 5Δ` in Lemma 12, Step 2. At
  `Δ = 0` the adversary orders an expiry before the deliveries at the same
  instant. I suspect the claims are then true only vacuously (a Zeno argument
  against L-eager), but I have not worked it out. The contract class has no
  positivity on `Δ`, so this would be an instance hypothesis.
* **No ℕ-like view order is needed** if (L-rotation) stays in the window form
  (§2, item 5). Views below an entered view are reached from view 1 by `next`
  steps, by `next_def`.
* **No (L-instant) analogue is needed** as far as I can see: every Appendix B step
  that relies on a delivery has at least `Δ` of slack before the timer it races.
  Lemma 12, Step 3 (decide at `T + 5Δ`) is covered because `decide` accepts the
  previous view.

**Model facts the proofs will use** (in the model, or plain inductions):

* Invariants already in the model: `rcv_*_sent` (held from a correct sender ⟹
  sent), `one_vote1` and `one_vote2` (Claim 4), `vote2_lock_recorded`,
  `v2lock_vote1ed`, `guard_unique`, `vote1_entered`, `prepare_entered`,
  `views_monotone` (Claim 3), `acc_lock_held`, `acc_none_held`.
* Not in the model, needed as plain lemmas over runs:
  * **Claim 10** (an echo ⟹ an earlier correct entry into its view) and
    **Claim 11** (the first entry into `W > 1` is by `enter_next`, after an
    entry into `W − 1`). Both are statements about the first event, so they are
    run-level lemmas (or invariants with auxiliary "first entry" history the
    model does not have).
  * **An echo of view `V` by a correct validator is sent only while its current
    view is `V` or `V + 1`.** The guards say so, and it gives the message
    lifetime in Claim 12 and Claim 15 (a message is alive while its sender is at
    most one view above).
  * **Claim 14 (view floor)**: the first correct echo of `V` is by a `vc_*`
    action, which needs `env_timer`. So it is the view-change gate, plus
    `notEarly`.
  * "Entered a view ⟹ input record", for `input_enabled` (§2, item 10).
  * Received rows only grow without a crash: per-action frame facts, Veil's
    generated `<f>.mono`/`frame` lemmas where available.
  * The quorum facts: two supermajorities of `VOTE1` share a correct sender
    (Step 3 of Claim 13); at most one value is shared by `f+1` guards in a
    supermajority (`2f+2 > 2f+1`, `ByzNodeSetCounting`).
* For enabledness at the forcing points (L-eager), a per-rule "enabled" lemma
  of the kind `start_enabled` is (`lock` enabled given a held `VOTE1`
  quorum, no `VOTE2` yet, the view current, a guard; `decide`, `amplify`,
  `catch_up`, `enter_next`, `vote1`, `accept_*`, `vc_*`, `timeout` likewise).
  Each is a short guard-by-guard proof like `start_enabled`'s.

## 5. Build and checks

* `VOLUME=qc-lake-t1 CPUS=4 JOBS=4 scripts/container.sh build QuantumCadence.Coda QuantumCadence.Timed`
  (first, to build the model in the fresh volume): `Build completed successfully
  (1639 jobs).`
* `VOLUME=qc-lake-t1 CPUS=4 JOBS=4 scripts/container.sh build QuantumCadence.Coda.Schedule`:
  `✔ [1640/1640] Built QuantumCadence.Coda.Schedule (1.3s)`, `Build completed
  successfully (1640 jobs).` The file printed no message: no warning, no
  `sorry`, and both `#guard_msgs` axiom pins hold.
* `scripts/paper-cites.sh QuantumCadence/Coda/Schedule.lean`: `31 citation(s)
  checked in 1 file(s), 0 problem(s), map of 153 labels`.
* Not run: the locality check (it reads model files, and this file has no
  actions), and a `rfl` check that the renamed observables equal Compose.lean's
  (that needs the Coda proof family built in this volume).
