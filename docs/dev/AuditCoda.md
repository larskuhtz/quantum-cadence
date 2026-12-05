# Audit: the Coda model against the paper

*Independent audit, 2026-12-05. Target: paper revision `4e799f2` (Design
§0). Scope: [Coda.lean](../../QuantumCadence/Coda.lean), the timed premises
in [Coda/Schedule.lean](../../QuantumCadence/Coda/Schedule.lean), the claims
in [Coda/Termination.lean](../../QuantumCadence/Coda/Termination.lean) and
[Coda/UnanimousFast.lean](../../QuantumCadence/Coda/UnanimousFast.lean), the
contract in [Interfaces.lean](../../QuantumCadence/Interfaces.lean) and its
instances in [Coda/Compose.lean](../../QuantumCadence/Coda/Compose.lean) and
[Coda/Temporal.lean](../../QuantumCadence/Coda/Temporal.lean) (statements
only). No proof was read or checked; nothing was built.*

Method: each line of Algorithm 2 (`alg:fallback`) and each rule sentence of
Section 5.1 (`sec:coda:description`) and Section 3 (`sec:model`) was read
in the paper source and compared with the guard and effect of the action
that claims to model it. The repository's own fidelity claims (Design §6,
§8, the model's docstrings) were read only after that comparison, to check
them. "Verified" below means read in both texts; "inferred" marks a
conclusion drawn from reasoning about them.

**Summary.** No class-A finding: I found no guard that excludes a behaviour
of a correct validator the paper allows, and no end statement weaker than
the paper's lemma. Two class-B findings, both of low severity: (T-punctual)'s
before-GST bound and (L-finite) take a natural but unstated reading of the
paper's model. Three class-C findings, all harmless: places where the model
is wider than the paper that Design §8 does not list (two of them are
mentioned elsewhere in Design). Six class-D documentation findings.

## 1. Algorithm 2, line by line

Verdicts: **faithful**, **wider** (more behaviours than the pseudocode),
**NARROWER** (fewer), **differs** (neither, e.g. a split of one handler into
steps). "n/a" marks a heading or comment line.

| Algorithm 2 | Model | Verdict | Note |
|---|---|---|---|
| line 1 (`ln:core:notation_header`) | — | n/a | heading |
| line 2 (`ln:core:notation_metablock`) | sorts `mb`, `entry`, `ent`; `ent_ext` | faithful | a meta-block is its entry vector; that every vector is a meta-block is the liveness hypothesis `EntryVectorsAreMetaBlocks` |
| line 3 (`ln:core:const_allsafe`) | `allsafe`; `start` | **wider** | `start i x` accepts any `x`, including one with `ALLSAFE` entries; the paper's inputs are in `VALUE` and `ALLSAFE ∉ VALUE` (finding C2) |
| line 4 (`ln:core:notation_none`) | separate rows `msg_vote2_lock` / `msg_vote2_none` | faithful | `NONE` is not a value of `mb`, so it cannot be proposed, voted or decided |
| line 5 (`ln:core:global_header`) | — | n/a | heading |
| line 6 (`ln:core:ps_view`) | `local_entered`, ghost `current_view` | faithful | current view = greatest entered view; equivalent because entries are monotone (`views_monotone`) |
| line 7 (no label: entry time, decided flag) | `env_timer` (environment), `local_decided` | faithful | the entry time is represented by when `expire_timer` may fire, which (T-punctual) fixes after GST; `expire_timer` itself is unguarded (finding C1) |
| line 8 (`ln:core:vs_header`) | — | n/a | heading |
| line 9 (`ln:core:pv_guard`) | `local_guard` | faithful | written only on view entry |
| line 10 (`ln:core:pv_lock`) | the lock argument of `msg_vote2_lock i V x g` | faithful | the paper sets the lock and sends the `VOTE2` carrying it in one handler (lines 39–40), so the lock is exactly what the sent `VOTE2` carries |
| line 11 (`ln:core:pv_votes`) | `msg_vote1`, `msg_vote2_lock`, `msg_vote2_none` | faithful | |
| line 12 (`ln:core:pv_echo_set`) | `msg_echo` | faithful | |
| line 13 (`ln:core:storage_rule`) | — | n/a | heading |
| line 14 (`line:persistant_memory`) | not state: rows of old views are kept, but no handler reads a row of a view below the previous one | faithful | verified per action: every guard reads own rows at the current view, at the previous view (`decide`, `amplify`, `justified`), or above it (`enter_next`, `catch_up`); `current_view` reads all of `local_entered` but only to take its maximum, i.e. `view_i` |
| line 15 (`ln:rule_abandon`) | not state; `Alive` in Schedule.lean | wider (untimed), faithful (timed) | an abandoned message stays receivable in the model (declared, Design §8 "Reception"); `Alive` is exactly "sender has entered no view above `W+1`" = not abandoned |
| line 16 (`ln:vc:rule_vote2_format`) | typed rows | faithful | a malformed `VOTE2` is not representable (Design §6.1) |
| line 17 (`ln:vc:rule_accept_vote2_lock`) | `accept_lock` | faithful | guard: holds the `VOTE2`, `f+1` held `VOTE1(V, x)`, nothing accepted from `s` in `V` |
| line 18 (`ln:vc:rule_accept_vote2_bot`) | `accept_none` | faithful | eager after GST (it is in `Label.IsRule`), which is "immediately upon reception" |
| line 19 (`ln:vc:rule_one_vote2_per_sender`) | the "none accepted from `s` in `V`" conjunct of both accept actions | faithful | which of a Byzantine sender's two `VOTE2`s is accepted is unspecified in both |
| line 20 (`ln:core:functions_header`) | — | n/a | heading |
| lines 21–23 (`ln:vc:fn_echo`–`ln:vc:fn_echo_broadcast`) | the `¬ msg_echo i V p e` guard and `msg_echo` effect of `vc_lock`, `vc_guard`, `vc_allsafe`, `amplify` | faithful | the paper's no-op re-invocation is the model's disabled action |
| lines 24–25 (`ln:core:fn_justified`–`ln:core:fn_justified_return`) | ghost `justified` | faithful | `f+1` held echoes of `V−1` for `x[j]`, every proposer; `V−1` is the previous view, which is kept |
| lines 26–28 (`ln:core:init_header`–`ln:core:init_enter_view1`) | `start` | faithful | guard: correct, not stopped, not started; one start per validator |
| lines 29–30 (`ln:core:on_enter_header`–`ln:core:on_enter_set_view`) | the entry effect of `start`, `enter_next`, `catch_up` | faithful | "record the time of entry" is the environment's `expire_timer` under (T-punctual) |
| lines 31–32 (`ln:core:on_enter_dummy_view`–`ln:core:on_enter_dummy_vote1`) | `start` (`msg_vote1 i 1 x`) | faithful | done atomically with lines 26–28, which is one handler chain in the paper |
| line 33 (`ln:core:on_enter_if_leader`) | `if leader w i then msg_prepare i w x` in `enter_next`, `catch_up` | faithful | `no_leader_view1` makes the `V = 1` branch exclusive; a leader entering by catch-up also proposes, as in the paper |
| lines 34–36 (`ln:core:on_prepare_header`–`ln:core:on_prepare_broadcast_vote1`) | `vote1` | faithful | guard: current view `V`, held `PREPARE(V, x)` from `leader V`, `justified`, no `VOTE1` in `V`; correctly *not* blocked by an earlier `VOTE2` (the commented remark in Lemma 12's proof) |
| lines 37–40 (`ln:core:on_vote1_quorum_header`–`ln:core:on_vote1_quorum_set_vote2`) | `lock` | faithful | guard: current view, `2f+1` held `VOTE1(V, x)`, no `VOTE2` in `V`; effect carries the guard of `V` |
| lines 41–42 (`ln:core:on_vote2_quorum_header`–`ln:core:on_vote2_quorum_if_undecided`) | `decide` | faithful | held, not accepted, `VOTE2`s with the same lock, any guards, of the current or previous view; not decided |
| lines 43–45 (`ln:core:on_timer_header`–`ln:core:on_timer_set_vote2`) | `timeout` (+ `expire_timer`) | faithful | `env_timer` stays set: "Time guards remain enabled after their deadline" (Section 4.1 (`sec:qv:description`)) |
| line 46 (comment) | — | n/a | |
| line 47 (`ln:vc:on_vote2_quorum_compute_approved`, `ln:rule_view_change_gate`, `ln:core:notation_every_witness`) | the `env_timer i V` guard and ghosts `lock_set` / `none_set` with `q` as a parameter of `vc_lock`, `vc_guard`, `vc_allsafe` | faithful / differs | the set `S` is a supermajority of senders (one accepted `VOTE2` each); "fires once for every `S`" is the parameter `q`; one handler is split into one step per proposer (declared, Design §8 "View-change echoes") |
| line 48 (`ln:vc:on_vote2_quorum_set_approved_lock`) | `vc_lock` | faithful | `lock_set`: every member's accepted message is lock `x` or `NONE`, and one is `x` |
| line 49 (`ln:vc:on_vote2_quorum_set_approved_allsafe`) | `none_set` in `vc_guard`, `vc_allsafe` | faithful | the `else` of line 48 is "no lock in `S`" |
| lines 50–51 (`ln:vc:on_vote2_quorum_guard_if`–`ln:vc:on_vote2_quorum_guard_echo`) | `vc_guard` with ghost `guards_share` | faithful | `f+1` members of `q` whose accepted guards have `e` at `p` |
| line 52 (`ln:vc:on_vote2_quorum_allsafe_echo`) | `vc_allsafe` | faithful | `∀ E, ¬ guards_share …` is the negated condition of line 50 |
| lines 53–55 (`ln:vc:upon_enter_next_view`–`ln:vc:upon_enter_enter`) | `enter_next` | faithful | `V ≥` current, `w = V+1`, `2f+1` held echoes per proposer; no gate, as in the paper |
| line 56 (comment) | — | n/a | |
| lines 57–59 (`ln:vc:upon_catch_up`–`ln:vc:upon_catch_up_enter`) | `catch_up` | faithful | `V >` current, `f+1` held echoes per proposer |
| line 60 (comment) | — | n/a | |
| lines 61–62 (`ln:vc:upon_echo_amplification`–`ln:vc:upon_echo_amplification_invoke`) | `amplify` | faithful | current or previous view, `f+1` held echoes; no gate, as in the paper |

The rule sentences of Section 5.1 (`sec:coda:description`) that are not
pseudocode lines:

| Section 5.1 sentence | Model | Verdict | Note |
|---|---|---|---|
| "From the time it starts Coda, a validator keeps the Coda messages it receives for its previous view and later views" | ghost `keeps` in every `recv_*` | faithful | exact: started, and `V ≥ view_i − 1` |
| "Upon entering a view, it discards the kept messages of views below its new previous view" | not modelled; the rows stay | faithful | unobservable: no handler reads a received row below the previous view (verified per action) |
| "a crash erases them all" | `crash` erases every `rcv_*` and `rcv_acc_*` row of `i` | faithful | persistent rows (`local_*`, `msg_*`, `env_timer`) survive, matching Section 5.1, State, and Section 3, "timers included" |
| "Kept messages count toward every rule whose condition they complete later, also one that a view entry completes" | rows persist across entries | faithful | |
| "Before it starts Coda, a validator executes none of its rules" | every handler requires an entered view (directly or via `keeps`) | faithful | |
| "A correct validator may also stop taking part … while its broadcasts remain alive" | `stop`; `¬ local_stopped i` in every handler; `Alive` ignores stops | faithful | receptions after a stop are allowed (declared, Design §8) |
| "Every rule fires as soon as its condition holds" (Section 4.1 (`sec:qv:description`), adopted by Section 5.1) | (L-eager) over `Label.IsRule` | faithful after GST; wider before | declared, Design §8 "Eagerness" |

## 2. Findings, most severe first

### Class A — none

I looked for every way a correct validator's behaviour could be excluded
and found none. The candidates checked and rejected:

* The reception window `keeps`: disabled exactly when the paper's validator
  would discard the message (not started, or the message's view below
  `view_i − 1`). Verified.
* `vote1` is not blocked by an earlier `VOTE2`, matching the paper; `lock`
  and `timeout` share the "no `VOTE2` yet" test of lines 38 and 44.
* `decide` counts held (not accepted) `VOTE2`s, as line 41 does, and admits
  the previous view.
* Neither `enter_next` nor `catch_up` nor `amplify` has the `5Δ` gate; only
  the three view-change actions and `timeout` do, as in lines 43 and 47.
* `start` requires `¬ local_stopped i`: a stopped validator "executes none
  of its handlers", and starting is a handler.
* Acceptance after a crash may pick a different `VOTE2` of a Byzantine
  sender than before; the paper's received messages, hence acceptance, are
  erased by a crash too.
* The leader assumptions (`leader_functional`, `leader_exists`,
  `no_leader_view1`) and `ent_ext` are satisfied by the paper's
  configuration (round-robin; meta-blocks as vectors), and every safety
  result is universally quantified over theories satisfying them, so the
  paper's instance is covered.
* Statements: see §4. None is weaker than the paper's lemma.

### Class B — premises that assume more than the paper (both low)

**B1. (T-punctual), before GST, bounds the expiry by `GST + 5Δ`.**
*Paper:* "Its proofs allow arbitrary drift of the local clocks before GST
and require only drift-free clocks after GST" (Section 5.1
(`sec:coda:description`)); the proof of Claim 13 (`clm:coda:all_enter`)
uses only "its clock advances at the rate of real time from GST onward, so
the timer of line 43 eventually reaches `5Δ`".
*Model:* `TimerPunctual.beforeGst`: a view entered before GST has its
`expire_timer` "by `GST + 5Δ`".
*Why it matters:* the bound follows from the paper's model only if a local
clock never runs backwards before GST (then at most `5Δ` of local time
remain at GST). The paper does not say "monotone", although every reading
of "drift" I know assumes it. The paper's own proof needs only eventual
expiry. Affects `Coda.termination` (and its corollaries) only through
`all_enter`. If the paper's clocks may run backwards before GST, the
premise is stronger than the paper; otherwise it is exactly the paper's.
*Confidence:* high that the gap exists; low that it matters.

**B2. (L-finite) is non-Zeno over all steps, not over handlers.**
*Paper:* "each validator executes only finitely many handlers in any finite
time interval" (Section 3 (`sec:model`)).
*Model:* a `TLRun` has an unbounded clock (`TLRun.clk_unbounded`), so only
finitely many steps of *any* kind happen before a given time: receptions,
including receptions of Byzantine messages, and environment steps too.
*Why it matters:* it excludes an adversary that delivers infinitely many
messages in a finite interval. The paper does not state that, but no
reasonable network does it, and the paper's proofs could not tolerate it
either (Lemma 12's proof uses "only finitely many views are entered before
GST", which rests on finitely many steps). Affects every timed result.
*Confidence:* high that it is a reading; very low that it matters.

The other premises were checked and match the paper (§3 below).

### Class C — wider than the paper, not listed in Design §8 (all harmless)

**C1. `expire_timer` is unguarded.**
*Paper:* "upon `5Δ` time has elapsed since entering view `view_i`"
(Algorithm 2, line 43 (`ln:core:on_timer_header`)); the same gate in
line 47 (`ln:rule_view_change_gate`).
*Model:* `expire_timer i V` has no guard, so in the untimed model the timer
of `V` can expire before `i` enters `V`, and then `timeout` and the
view-change actions are enabled at the instant of entry.
*Why it matters:* safety only, and safety in the paper holds "whatever the
timing" (Section 5.2 (`sec:coda:model`)), so harmless there. For the timed
results `TimerPunctual.notEarly` forbids every `expire_timer i V` label
before `e + 5Δ` for an entry at `e ≥ GST`, early ones included; before GST
the paper's arbitrary drift allows an arbitrarily early expiry. Mentioned in
Design §6.3 and §7.1 and in the `TimerPunctual` docstring, but not in the
§8 table. *Confidence:* high.

**C2. Correct validators may input `ALLSAFE` entries.**
*Paper:* "`VALUE` is the set of values that validators input for a proposer
(in Quantum Chorus, a root or `⊥`), and `ALLSAFE ∉ VALUE`" (Algorithm 2,
line 3 (`ln:core:const_allsafe`)).
*Model:* `start i x` takes any meta-block. `strong_unanimity` compensates
with the disjunct "some correct input has `ALLSAFE` at `p`" in
`allsafe_admissible`, and the contract form
(`Coda.strong_unanimity_contract`, field `strong_unanimity`) excludes it by
its premise `v ≠ allsafe`.
*Why it matters:* more inputs, so the safety results cover more runs; at
inputs in `VALUE` the extra disjunct is false and the statement is the
paper's. Explained in Design §6.4 and in the header of Interfaces.lean ("The
contract does not restrict what is input"), not in §8. *Confidence:* high.

**C3. `crash` has no guard.** It applies to Byzantine, unstarted and
stopped validators. For a Byzantine `i` it erases rows no recipient
action ever sets (`recv_*` requires `¬ is_byz i`); for the others it erases
volatile rows no handler of theirs will read before a start, or ever.
Harmless; trivially wider. *Confidence:* high.

### Class D — documentation

**D1. Design §8, row "Leader rotation", misstates both the model and the
premise.** It says "any assignment with a correct leader in every `n`
consecutive views". The safety model admits *any* assignment satisfying
`leader_functional`, `leader_exists`, `no_leader_view1` (no rotation at
all), and the timed premise `LeaderRotation` is "for *some* `k`". Design
§7.1 and Premises.md state the premise correctly.

**D2. "Disabled when the recipient already holds it" is not true of Coda.**
Design §7.1 ("*(N-delivery) is an existence statement*") and Premises.md §1
(N-delivery) say a receive action is disabled when the recipient "already
holds it". Coda's `recv_*` actions have no such guard; they stay enabled.
Harmless, because the `Holds` disjunct of `Delivery` covers that case, but
the description of the escape clause is inaccurate for Coda.

**D3. `Delivery`'s docstring:** "a recipient that has not started, or has
moved past the message's view, is not owed it". Precisely: one that has
entered a view above the message's view *plus one* (`keeps` admits the
previous view).

**D4. The model-level `obligation` and `echo_admissible` do not say the
inputting validator is correct.** Both conclude `∃ J, aux_inp J P …`;
their docstrings say "some correct validator". It holds because only
`start`, which requires `¬ is_byz i`, writes `aux_inp` (invariant
`inp_correct`), and the contract form `Coda.obligation_contract` states it.
A reader of the safety declaration alone does not see it.

**D5. `one_vote1`, `one_vote2` state only half of Claim 4(2)
(`item:coda-one-message`).** The claim also says each message is broadcast
"at a time at which `view_i = V`". The model has `vote1_entered` and
`v2_entered` (entered, not current) as invariants, and Claim 4(3)
(`item:coda-vote2-carries-lock`) only as the invariant
`vote2_lock_recorded`. Not a weakness of an end result, but the citation
promises more than the declaration states.

**D6. The header of Coda.lean says "A guard is the rule's condition, read
off the pseudocode; nothing is added."** Two guard conjuncts come from
Section 5.1's prose, not from the pseudocode: `keeps` in the receive
actions and `¬ local_stopped i` in `start`. Both are faithful (§1); the
sentence should say "read off the pseudocode and Section 5.1".

## 3. The adversary, the network, crashes and the timed premises

**Byzantine validators** (verified): no actions and no state; a correct
`i` may hold any message attributed to a Byzantine `s`, for any view it
keeps, at any time, with different content for different recipients
(equivocation, sending anything to anyone). A message attributed to a
*correct* `s` can be held only if `s`'s `msg_*` row is set: no forgery,
which is the paper's authenticated channels. Withholding: no reception is
forced, and `Delivery` binds correct senders only. Corruption is static, as
in the paper.

**Network** (verified): delay and reorder (receptions are free steps),
duplication (a receipt is a set), loss before GST (no reception is forced,
and `crash` erases) all match "Reliability, however, is not assumed"
(Section 3 (`sec:model`)). Reception of abandoned messages is wider and
declared.

**Crash** (verified): erases exactly the volatile state (received messages
and the acceptance records derived from them); keeps view, guards, own
votes (hence locks), echoes, decision and timers; does not abandon
broadcasts. Matches Section 5.1, State, and Section 3, "Crashes and
persistent memory".

**Timed premises** (verified sentence by sentence):

* `Alive` is the abandon rule exactly: a message of view `W` is abandoned
  by an entry into `V` with `W < V − 1`; crashes and stops abandon nothing.
* `Delivery` is the paper's sentence quantified over states rather than all
  real times (weaker). Its escape clause "or the receive action is
  disabled" fires only for a recipient that has not started or has entered
  a view above `W + 1`; the paper's validator discards the message in both
  cases (Section 5.1). Because views only grow, the second case is
  permanent; the first is covered by applying `Delivery` again at a later
  time, which is how the paper's late-start remark delivers to late
  starters. I found no way to exploit it. A stopped recipient is still owed
  delivery, which the paper also says ("every correct recipient").
* `Eager`: from GST the clock stands still while a rule action of a correct
  validator is enabled; before GST it cannot pass GST. `Label.IsRule` is
  exactly the twelve handlers (`vote1`, `lock`, `timeout`, `decide`, the two
  acceptances, the three view-change actions, `amplify`, `enter_next`,
  `catch_up`); it contains no reception, input or environment step.
  Treating acceptance as a rule is faithful: acceptance is a definition in
  the paper, so it is immediate.
* `NoCrashAfterGst`: every crash of a correct validator happens before GST.
  The model's crash is instantaneous; the paper's downtime ends before GST,
  and `Eager` stops the clock at GST for anything left enabled.
* `TimerPunctual`: after GST, expiry exactly `5Δ` after the entry and never
  earlier, which is drift-free clocks plus instantaneous computation; before
  GST, B1.
* `LeaderRotation`: some window `k`, weaker than round-robin, which gives
  one (`k = n` certainly; Design §7.1).
* Configuration hypotheses (`Fintype node`, `Fintype proposer`,
  `ByzNodeSetHonestQuorum`, `0 < Δ`, `EntryVectorsAreMetaBlocks`,
  `ViewsHaveSuccessors`) are all true of the paper's setting (`n = 3f+1`,
  `k` proposers, views `1, 2, 3, …`, meta-blocks as vectors).

## 4. The statements

**Safety** (verified):

* `agreement` vs Lemma 11 (`lem:coda:agreement`): identical, for correct
  validators; decisions are monotone, so a per-state statement covers two
  decisions at different times.
* `strong_unanimity` vs Lemma 13 (`lem:coda:strong_unanimity`): the
  contrapositive, over the inputs made by the state of the decision, which
  is at least as strong as over the whole execution. When no correct
  validator has input it forbids an `ALLSAFE` decision, as the paper's
  vacuous antecedent does. The extra disjunct is C2.
* `obligation` vs Lemma 14 (`lem:coda:obligation`): identical, with the
  input made by the time of the decision; correctness of `J` as in D4.
* Contract forms (`FallbackConsensusSafety.agreement`, `.strong_unanimity`,
  `.obligation`) match Step 6 of Section 4.1 and Section 5.2, for every
  reachable state, so also "when correct validators stop taking part,
  possibly before inputting".
* `one_prepare`, `one_vote1`, `one_vote2`: at most one per correct
  validator and view; `one_vote2` also excludes a lock and a `NONE` in the
  same view. See D5.
* `echo_admissible` vs Claim 17(1) (`item:coda-obligation-echo`): same
  content (D4).
* `views_monotone` vs Claim 3 (`clm:coda:monotonic`): same.

**Timed** (verified):

* `Coda.termination_gst` (`TerminationGstClaim`) vs Lemma 12
  (`lem:coda:termination`): same antecedents (every correct validator starts
  by GST, none stops), same bound `τ(V*) + 5Δ`, same `V*` (first view above
  1 not entered by a correct validator before GST, with a correct leader),
  `τ(V*)` the clock of the first state at which a correct validator has
  entered `V*`. `V*` and its first entry are in the conclusion, not
  assumed. The eventual decision follows.
* `Coda.termination` (`TerminationClaim`) is the late-start remark after
  Lemma 12, with `T₀ ≥ GST` any time by which all correct validators have
  started; it implies the lemma.
* `Coda.eventual_termination` matches Section 5.2's "Termination" together
  with "Termination needs every correct validator to start Coda at some
  point and none to stop taking part".
* `Coda.unanimous_fast` vs "When all correct validators start Coda at the
  same time, after GST, with the same meta-block, this view decides within
  two message delays" (Section 5 (`sec:fallback-implementation`)): the
  antecedent "started with `x` by `t`, nothing before `t`" is "at the same
  time `t`"; `t ≥ GST`; the stop condition is weaker than the paper's
  implicit "none stops" (none by `t + Δ`), and the conclusion "decided or
  stopped by `t + 2Δ`" reduces to "decided" when nobody stops. The Lean
  statement does not say that the decision is made in view 1 or that it is
  `x`; the paper's sentence says "this view decides". The value follows from
  `obligation` and `strong_unanimity` when the inputs are in `VALUE`, and no
  other view can decide by `t + 2Δ`; nothing lost for the consumer, but it
  is not in the statement. Informational.

## 5. Design §8 against the findings

Every declared row I could check is correct, apart from the leader-rotation
row (D1). "No place is narrower": confirmed, to the extent of §2's search.
Not in §8: C1 (unguarded timer), C2 (`ALLSAFE` inputs), C3 (unguarded
crash). §6.2's "Older rows stay as history" (the memory rule) is accurate
and unobservable, so it needs no §8 row.

## 6. What I could not check

* **That the premises of Coda's termination hold together.** There is no
  witness run for `Coda.termination` (Premises.md and Status.md say so). By
  my reading they are satisfiable: every rule action disables itself, a run
  has finitely many receptions before any time, so a correct validator's
  rule firings without new receptions are finite, and a run of view changes
  every `5Δ` or so, each with finitely many steps, meets `Eager`,
  `Delivery`, `TimerPunctual` and the antecedents. This is inferred, not
  checked; until the witness exists the termination theorems could in
  principle be vacuous. The unanimous-fast witness
  (`Coda.Witness.unanimous_fast_premises_satisfiable`) exists, but its
  validators stop, which the termination antecedent forbids.
* The concrete quorum family's exactness ("`2f+1` messages" is exactly
  `supermajority`): taken from Design §3.5 and the Witness header, not
  re-read in ByzQuorum.lean.
* `Coda.message_complexity` and `Coda.vc_rule_by_counts` (Lemma 9
  (`lem:coda:message_complexity`), Appendix B.3 (`app:coda:count`)); Lemma 10
  (`lem:coda:memory_complexity`) is not formalized (Design §6.5).
* How Quantum Chorus uses the contract (the seam, Premises.md §3).
