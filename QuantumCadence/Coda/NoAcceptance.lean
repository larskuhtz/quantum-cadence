import Veil
import QuantumCadence.QuorumCounting
import QuantumCadence.Tooling

/-! # CodaNoAcceptance — the acceptance rule removed, mechanically refuted

Companion to [Coda.lean](../Coda.lean) (read its header first): the same
model, its state, ghost relations and actions copied verbatim, with **one
guard deleted** — the condition of the rule that accepts a `VOTE2` with a
lock, "accept `⟨VOTE2, V, x, g⟩` once `f+1` `⟨VOTE1, V, x⟩` are held"
(Algorithm 2, line 17 (`ln:vc:rule_accept_vote2_lock`)). This is the
mutation test of the model: the invariants of [Coda.lean](../Coda.lean)
are proven, but a proof shows they are *true*, not that they are
*load-bearing*.

**Why this rule.** Acceptance is the only thing that stands between a
Byzantine validator and the view change. A `VOTE2` with a lock is the one
message whose content a view change adopts wholesale: a correct validator
that sees a lock among the `2f+1` `VOTE2`s it accepted echoes the locked
meta-block's entries (`vc_lock`), and `2f+1` such echoes are a guard for
the next view. Every other way into an echo goes through the guards of
correct validators, so they carry only admissible entries by induction.
Without the `f+1` first votes, a Byzantine validator can put any meta-block
behind a lock, and nothing else in Algorithm 2 filters it out.

**What is checked.** The trace below is a run of the mutant, found by the
solver: one correct validator starts, times out in view 1 and accepts its
own `NONE` and a Byzantine lock on a meta-block `y`; `{itself, the
Byzantine}` is the supermajority of its view change, which echoes the
entries of `y`; it enters view 2 with guard `y`. The asserted state has a
correct guard with an entry that is neither `ALLSAFE` nor any correct
validator's input — the state the model's `guarded_admissible` invariant
excludes, and one step from a correct `VOTE1` on it. Followed further (a
`PREPARE`, a first vote, a lock and a decision in view 2) the same run
decides an entry no correct validator input, against obligation; with a
decision in view 1 before it, against agreement. Those runs are longer
than Veil's trace tactic accepts (its simp step budget is fixed), so the
pin is at the guard.

**The pin.** `#guard_msgs (drop info)` drops the trace's display and
expects no other message: a green build **requires** the satisfying trace.
If a change makes the query unsatisfiable, the mutant has been repaired, or
the model narrowed, and the test has lost its meaning. -/

veil module CodaNoAcceptance

/-- Validators. -/
type node
/-- Sets of validators. "`2f+1` validators" is `nset.supermajority q`,
"`f+1` validators" is `nset.greater_than_third q` (Design §3.5). -/
type nodeset
/-- Proposers: a meta-block has one entry per proposer. -/
type proposer
/-- Entries of a meta-block: a value that validators input for a proposer
(`VALUE`), or `ALLSAFE` (Algorithm 2, line 2
(`ln:core:notation_metablock`)). Coda treats them as opaque. -/
type entry
/-- Meta-blocks, read through their entries (`ent`). -/
type mb
/-- Views. View 1 is the minimum of the order. -/
type view

/-- The quorum predicates and the fault pattern: at most `f` of the
validators are Byzantine (`is_byz`). -/
instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
/-- Three counting facts about quorums beyond intersection, proven for the
concrete family `n = 3f+1` ([QuorumCounting.lean](../QuorumCounting.lean)). -/
instantiate cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset
/-- Views are totally ordered, with view 1 as the minimum (`vord.zero`);
`vord.next V W` says that `W` is the view `V + 1`. -/
instantiate vord : TotalOrderWithMinimum view

/-- `ALLSAFE`, the primitive's own way of outputting nothing for a proposer
(Algorithm 2, line 3 (`ln:core:const_allsafe`)). -/
immutable individual allsafe : entry
/-- `x[j]`: the entry of meta-block `x` for proposer `j` (Algorithm 2,
line 2 (`ln:core:notation_metablock`)). -/
immutable function ent : mb → proposer → entry
/-- `l` is `leader(V)`, the leader of view `V` (Section 5.1, Protocol
overview). -/
immutable relation leader (v : view) (l : node)

/-! ## Messages sent

A row is set when the correct sender broadcasts the message, and it stays
set: broadcasts are retransmitted, and a crash does not abandon them. -/

/-- `s` has broadcast `⟨PREPARE, V, x⟩`, as the leader of `V`. -/
relation msg_prepare (s : node) (v : view) (x : mb)
/-- `s` has broadcast `⟨VOTE1, V, x⟩`. -/
relation msg_vote1 (s : node) (v : view) (x : mb)
/-- `s` has broadcast `⟨VOTE2, V, x, g⟩` with lock `x` and guard `g`. -/
relation msg_vote2_lock (s : node) (v : view) (x : mb) (g : mb)
/-- `s` has broadcast `⟨VOTE2, V, NONE, g⟩`: no lock, guard `g`. -/
relation msg_vote2_none (s : node) (v : view) (g : mb)
/-- `s` has broadcast `⟨ECHO, V, j, e⟩`: `e` is safe for proposer `j` in
view `V + 1`. -/
relation msg_echo (s : node) (v : view) (p : proposer) (e : entry)

/-! ## Persistent state of a validator -/

/-- `i` has entered view `V`. The current view is the greatest entered one. -/
relation local_entered (i : node) (v : view)
/-- `guard_i[V] = x`: `i` entered view `V` with the meta-block `x`
(Algorithm 2, line 9 (`ln:core:pv_guard`)). -/
relation local_guard (i : node) (v : view) (x : mb)
/-- `i` has decided `x`: the output of Coda. -/
relation local_decided (i : node) (x : mb)
/-- `i` has stopped taking part in Coda (Section 5.1, Model). -/
relation local_stopped (i : node)

/-! ## Volatile state of a validator: received messages -/

/-- `i` holds `s`'s `⟨PREPARE, V, x⟩`. -/
relation rcv_prepare (i : node) (s : node) (v : view) (x : mb)
/-- `i` holds `s`'s `⟨VOTE1, V, x⟩`. -/
relation rcv_vote1 (i : node) (s : node) (v : view) (x : mb)
/-- `i` holds `s`'s `⟨VOTE2, V, x, g⟩`. -/
relation rcv_vote2_lock (i : node) (s : node) (v : view) (x : mb) (g : mb)
/-- `i` holds `s`'s `⟨VOTE2, V, NONE, g⟩`. -/
relation rcv_vote2_none (i : node) (s : node) (v : view) (g : mb)
/-- `i` holds `s`'s `⟨ECHO, V, j, e⟩`. -/
relation rcv_echo (i : node) (s : node) (v : view) (p : proposer) (e : entry)
/-- `i` has accepted `s`'s `⟨VOTE2, V, x, g⟩` (Algorithm 2, line 17
(`ln:vc:rule_accept_vote2_lock`)). -/
relation rcv_acc_lock (i : node) (s : node) (v : view) (x : mb) (g : mb)
/-- `i` has accepted `s`'s `⟨VOTE2, V, NONE, g⟩` (Algorithm 2, line 18
(`ln:vc:rule_accept_vote2_bot`)). -/
relation rcv_acc_none (i : node) (s : node) (v : view) (g : mb)

/-! ## Environment -/

/-- `5Δ` have elapsed on `i`'s clock since it entered view `V`. A crash does
not reset it ("persistent memory intact, timers included"). -/
relation env_timer (i : node) (v : view)

/-! ## Auxiliary rows (read by no action) -/

/-- `i` started Coda with input `x`: the contract's input record. -/
relation aux_input (i : node) (x : mb)
/-- `i` started Coda with an input whose entry for `p` is `e`. -/
relation aux_inp (i : node) (p : proposer) (e : entry)
/-- A correct validator has broadcast `⟨ECHO, W, p, e⟩`. -/
relation aux_echoed (w : view) (p : proposer) (e : entry)
/-- A correct validator has broadcast `⟨VOTE1, W, y⟩`. -/
relation aux_vote1ed (w : view) (y : mb)
/-- A correct validator has entered view `W` with guard `y`. -/
relation aux_guarded (w : view) (y : mb)
/-- The correct validator `s` has broadcast its `VOTE2` of view `V`. -/
relation aux_v2 (s : node) (v : view)
/-- The correct validator `s` has broadcast a `VOTE2` of view `V` with
lock `x`. -/
relation aux_v2lock (s : node) (v : view) (x : mb)
/-- A correct validator has decided `x` on `VOTE2` messages of view `V`. -/
relation aux_decided (v : view) (x : mb)
/-- A correct validator has decided `x`. -/
relation aux_anydecided (x : mb)

#gen_state

/-- A meta-block is determined by its entries. -/
assumption [ent_ext] ∀ (X Y : mb), (∀ P, ent X P = ent Y P) → X = Y
/-- A view has at most one leader. -/
assumption [leader_functional] ∀ (V : view) (L L' : node), leader V L → leader V L' → L = L'
/-- Every view other than view 1 has a leader. -/
assumption [leader_exists] ∀ (V : view), V ≠ vord.zero → ∃ L, leader V L
/-- View 1 has no leader (Algorithm 2, line 31 (`ln:core:on_enter_dummy_view`)). -/
assumption [no_leader_view1] ∀ (L : node), ¬ leader vord.zero L

/-! ## Derived state of a validator -/

/-- `V` is `i`'s current view, `view_i` (Algorithm 2, line 6
(`ln:core:ps_view`)): the greatest view `i` has entered. -/
ghost relation current_view (i : node) (v : view) :=
  local_entered i v ∧ ∀ W, local_entered i W → vord.le W v

/-- `V` is `i`'s current view or the one below it. -/
ghost relation current_or_previous (i : node) (v : view) :=
  ∃ C, current_view i C ∧ (C = v ∨ vord.next v C)

/-- `i` has started and keeps messages of view `V`: `V` is its previous view
or a later one (Section 5.1, Model: "From the time it starts Coda, a
validator keeps the Coda messages it receives for its previous view and
later views"). -/
ghost relation keeps (i : node) (v : view) :=
  (∃ W, local_entered i W) ∧ ∀ W, local_entered i W → vord.le W v ∨ vord.next v W

/-- `justified(x)` in view `V` (Algorithm 2, line 25
(`ln:core:fn_justified_return`)): for every proposer `p_j`, `i` holds `f+1`
messages `⟨ECHO, V − 1, j, x[j]⟩`. -/
ghost relation justified (i : node) (v : view) (x : mb) :=
  ∃ U, vord.next U v ∧
    ∀ P, ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → rcv_echo i S U P (ent x P)

/-- `i` has broadcast a `VOTE2` message in view `V`: `vote2_i[V] ≠ NONE`. -/
ghost relation sent_vote2 (i : node) (v : view) :=
  (∃ X G, msg_vote2_lock i v X G) ∨ (∃ G, msg_vote2_none i v G)

/-- `q` is a set `S` of `2f+1` accepted `VOTE2` messages of view `V` whose
locks are `NONE` or `x`, with at least one `x` (Algorithm 2, lines 47–48
(`ln:vc:on_vote2_quorum_compute_approved`–`ln:vc:on_vote2_quorum_set_approved_lock`)).
At most one message per sender is accepted, so a set of messages is a set of
senders. -/
ghost relation lock_set (i : node) (v : view) (q : nodeset) (x : mb) :=
  nset.supermajority q ∧
  (∀ S, nset.member S q → (∃ G, rcv_acc_lock i S v x G) ∨ (∃ G, rcv_acc_none i S v G)) ∧
  ∃ S G, nset.member S q ∧ rcv_acc_lock i S v x G

/-- `q` is a set `S` of `2f+1` accepted `VOTE2` messages of view `V` without
a lock (Algorithm 2, line 49
(`ln:vc:on_vote2_quorum_set_approved_allsafe`)). -/
ghost relation none_set (i : node) (v : view) (q : nodeset) :=
  nset.supermajority q ∧ ∀ S, nset.member S q → ∃ G, rcv_acc_none i S v G

/-- `e` is the entry for `p` in the guards of `f+1` messages of the set `q`
(Algorithm 2, line 50 (`ln:vc:on_vote2_quorum_guard_if`)). -/
ghost relation guards_share (i : node) (v : view) (q : nodeset) (p : proposer) (e : entry) :=
  ∃ R, nset.greater_than_third R ∧
    ∀ S, nset.member S R → nset.member S q ∧ ∃ G, rcv_acc_none i S v G ∧ ent G p = e

/- Recursion depth for the initializer and the action bodies: each body
elaborates one nested state update per statement. -/
set_option maxRecDepth 8192

after_init {
  msg_prepare S V X := false
  msg_vote1 S V X := false
  msg_vote2_lock S V X G := false
  msg_vote2_none S V G := false
  msg_echo S V P E := false
  local_entered I V := false
  local_guard I V X := false
  local_decided I X := false
  local_stopped I := false
  rcv_prepare I S V X := false
  rcv_vote1 I S V X := false
  rcv_vote2_lock I S V X G := false
  rcv_vote2_none I S V G := false
  rcv_echo I S V P E := false
  rcv_acc_lock I S V X G := false
  rcv_acc_none I S V G := false
  env_timer I V := false
  aux_input I X := false
  aux_inp I P E := false
  aux_echoed V P E := false
  aux_vote1ed V X := false
  aux_guarded V X := false
  aux_v2 S V := false
  aux_v2lock S V X := false
  aux_decided V X := false
  aux_anydecided X := false
}

/-! ## Environment -/

/-- `5Δ` elapse on `i`'s clock in view `V` (Algorithm 2, line 43
(`ln:core:on_timer_header`)). It reads nothing: when it happens is the
subject of the timed premises, not of this model. -/
action expire_timer (i : node) (v : view) {
  env_timer i v := true
}

/-- `i` crashes: it loses every message it has received (Section 5.1, State:
"The Coda messages that a validator receives, echoes included, are not kept
in persistent memory, so a crash erases them"). -/
action crash (i : node) {
  rcv_prepare i S V X := false
  rcv_vote1 i S V X := false
  rcv_vote2_lock i S V X G := false
  rcv_vote2_none i S V G := false
  rcv_echo i S V P E := false
  rcv_acc_lock i S V X G := false
  rcv_acc_none i S V G := false
}

/-! ## Inputs -/

/-- `i` starts Coda with input `x` and enters view 1 (Algorithm 2,
lines 26–32 (`ln:core:init_header`–`ln:core:on_enter_dummy_vote1`)): its
guard for view 1 is its input, and it broadcasts `⟨VOTE1, 1, x⟩`. View 1
has no leader, so nobody sends a `PREPARE` for it. -/
action start (i : node) (x : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require ∀ V, ¬ local_entered i V
  aux_input i x := true
  aux_inp i P E := (E = ent x P)
  local_entered i vord.zero := true
  local_guard i vord.zero x := true
  aux_guarded vord.zero x := true
  msg_vote1 i vord.zero x := true
  aux_vote1ed vord.zero x := true
}

/-- `i` stops taking part in Coda (Section 5.1, Model: "A correct validator
may also stop taking part in Coda, that is, execute none of its handlers
from some time on while its broadcasts remain alive"). -/
action stop (i : node) {
  require ¬ is_byz i
  require ¬ local_stopped i
  local_stopped i := true
}

/-! ## Reception (Section 5.1, Model)

`i` receives a message of view `V` that it keeps: it has started, and `V`
is its previous view or a later one. -/

/-- `i` receives `s`'s `⟨PREPARE, V, x⟩`. -/
action recv_prepare (i : node) (s : node) (v : view) (x : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_prepare s v x
  require keeps i v
  rcv_prepare i s v x := true
}

/-- `i` receives `s`'s `⟨VOTE1, V, x⟩`. -/
action recv_vote1 (i : node) (s : node) (v : view) (x : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote1 s v x
  require keeps i v
  rcv_vote1 i s v x := true
}

/-- `i` receives `s`'s `⟨VOTE2, V, x, g⟩`. -/
action recv_vote2_lock (i : node) (s : node) (v : view) (x : mb) (g : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote2_lock s v x g
  require keeps i v
  rcv_vote2_lock i s v x g := true
}

/-- `i` receives `s`'s `⟨VOTE2, V, NONE, g⟩`. -/
action recv_vote2_none (i : node) (s : node) (v : view) (g : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote2_none s v g
  require keeps i v
  rcv_vote2_none i s v g := true
}

/-- `i` receives `s`'s `⟨ECHO, V, j, e⟩`. -/
action recv_echo (i : node) (s : node) (v : view) (p : proposer) (e : entry) {
  require ¬ is_byz i
  require is_byz s ∨ msg_echo s v p e
  require keeps i v
  rcv_echo i s v p e := true
}

/-! ## The steps of a view -/

/-- First vote in a view `V > 1` (Algorithm 2, lines 34–36
(`ln:core:on_prepare_header`–`ln:core:on_prepare_broadcast_vote1`)): upon
receipt of `⟨PREPARE, view_i, x⟩` from `leader(view_i)` with `x`
justified, if `vote1_i[view_i] = NONE`, broadcast `⟨VOTE1, view_i, x⟩`. -/
action vote1 (i : node) (v : view) (x : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_view i v
  require ∃ L, leader v L ∧ rcv_prepare i L v x
  require justified i v x
  require ∀ X, ¬ msg_vote1 i v X
  msg_vote1 i v x := true
  aux_vote1ed v x := true
}

/-- Lock and second vote (Algorithm 2, lines 37–40
(`ln:core:on_vote1_quorum_header`–`ln:core:on_vote1_quorum_set_vote2`)):
upon receipt of `2f+1` `⟨VOTE1, view_i, x⟩`, if `vote2_i[view_i] = NONE`,
lock `x` and broadcast `⟨VOTE2, view_i, x, g⟩` with `g = guard_i[view_i]`. -/
action lock (i : node) (v : view) (x : mb) (g : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_view i v
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_vote1 i S v x
  require ¬ sent_vote2 i v
  require local_guard i v g
  msg_vote2_lock i v x g := true
  aux_v2 i v := true
  aux_v2lock i v x := true
}

/-- Timeout (Algorithm 2, lines 43–45
(`ln:core:on_timer_header`–`ln:core:on_timer_set_vote2`)): once `5Δ` have
elapsed since entering `view_i`, if `vote2_i[view_i] = NONE`, broadcast
`⟨VOTE2, view_i, NONE, g⟩` with `g = guard_i[view_i]`. -/
action timeout (i : node) (v : view) (g : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_view i v
  require env_timer i v
  require ¬ sent_vote2 i v
  require local_guard i v g
  msg_vote2_none i v g := true
  aux_v2 i v := true
}

/-- Decision (Algorithm 2, lines 41–42
(`ln:core:on_vote2_quorum_header`–`ln:core:on_vote2_quorum_if_undecided`)):
upon receipt of `2f+1` `⟨VOTE2, V, x, ·⟩` with the same lock `x ≠ NONE`, for
`V ∈ {view_i − 1, view_i}`, if `i` has not decided, decide `x`. -/
action decide (i : node) (v : view) (x : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_or_previous i v
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ G, rcv_vote2_lock i S v x G
  require ∀ X, ¬ local_decided i X
  local_decided i x := true
  aux_decided v x := true
  aux_anydecided x := true
}

/-! ## The view change -/

/-- **The mutation.** Acceptance of a `VOTE2` with a lock, Algorithm 2,
line 17 (`ln:vc:rule_accept_vote2_lock`), *without* its condition: a held
`⟨VOTE2, V, x, g⟩` is accepted on receipt, with no `f+1` `⟨VOTE1, V, x⟩`
behind it. At most one `VOTE2` per sender and view is still accepted
(Algorithm 2, line 19 (`ln:vc:rule_one_vote2_per_sender`)). -/
action accept_lock (i : node) (s : node) (v : view) (x : mb) (g : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require keeps i v
  require rcv_vote2_lock i s v x g
  require (∀ X G, ¬ rcv_acc_lock i s v X G) ∧ (∀ G, ¬ rcv_acc_none i s v G)
  rcv_acc_lock i s v x g := true
}

/-- Acceptance of a `VOTE2` without a lock (Algorithm 2, line 18
(`ln:vc:rule_accept_vote2_bot`)): accepted upon reception, at most one per
sender and view (Algorithm 2, line 19
(`ln:vc:rule_one_vote2_per_sender`)). -/
action accept_none (i : node) (s : node) (v : view) (g : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require keeps i v
  require rcv_vote2_none i s v g
  require (∀ X G, ¬ rcv_acc_lock i s v X G) ∧ (∀ G, ¬ rcv_acc_none i s v G)
  rcv_acc_none i s v g := true
}

/-- View change, a lock in the set (Algorithm 2, lines 47–48
(`ln:vc:on_vote2_quorum_compute_approved`–`ln:vc:on_vote2_quorum_set_approved_lock`)):
once `5Δ` have elapsed since entering `view_i`, for a set `q` of `2f+1`
accepted `VOTE2` messages of `view_i` that holds the lock `x` and no other
lock, echo `x[j]`; one proposer `p_j` per step. -/
action vc_lock (i : node) (v : view) (q : nodeset) (x : mb) (p : proposer) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_view i v
  require env_timer i v
  require lock_set i v q x
  require ¬ msg_echo i v p (ent x p)
  msg_echo i v p (ent x p) := true
  aux_echoed v p (ent x p) := true
}

/-- View change, no lock in the set, a shared guard entry (Algorithm 2,
lines 49–51
(`ln:vc:on_vote2_quorum_set_approved_allsafe`–`ln:vc:on_vote2_quorum_guard_echo`)):
for a set `q` of `2f+1` accepted `VOTE2` messages of `view_i` without a
lock, if `e` is the entry for `p_j` in the guards of `f+1` of them, echo
`e`. -/
action vc_guard (i : node) (v : view) (q : nodeset) (p : proposer) (e : entry) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_view i v
  require env_timer i v
  require none_set i v q
  require guards_share i v q p e
  require ¬ msg_echo i v p e
  msg_echo i v p e := true
  aux_echoed v p e := true
}

/-- View change, no lock in the set, the guards diverge (Algorithm 2,
line 52 (`ln:vc:on_vote2_quorum_allsafe_echo`)): for a set `q` of `2f+1`
accepted `VOTE2` messages of `view_i` without a lock, if no entry for `p_j`
is shared by the guards of `f+1` of them, echo `ALLSAFE`. -/
action vc_allsafe (i : node) (v : view) (q : nodeset) (p : proposer) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_view i v
  require env_timer i v
  require none_set i v q
  require ∀ E, ¬ guards_share i v q p E
  require ¬ msg_echo i v p allsafe
  msg_echo i v p allsafe := true
  aux_echoed v p allsafe := true
}

/-- Amplification (Algorithm 2, lines 61–62
(`ln:vc:upon_echo_amplification`–`ln:vc:upon_echo_amplification_invoke`)):
upon receipt of `f+1` `⟨ECHO, V, j, e⟩` for `V ∈ {view_i − 1, view_i}`, echo
`e` for `p_j` in `V`. -/
action amplify (i : node) (v : view) (p : proposer) (e : entry) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require current_or_previous i v
  require ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → rcv_echo i S v p e
  require ¬ msg_echo i v p e
  msg_echo i v p e := true
  aux_echoed v p e := true
}

/-- Entering the next view (Algorithm 2, lines 53–55
(`ln:vc:upon_enter_next_view`–`ln:vc:upon_enter_enter`)): upon receipt, for
every proposer `p_j`, of `2f+1` `⟨ECHO, V, j, x[j]⟩` for some `V ≥ view_i`,
set `guard_i[V + 1] ← x` and enter `V + 1`; its leader broadcasts
`⟨PREPARE, V + 1, x⟩` (Algorithm 2, line 33
(`ln:core:on_enter_if_leader`)). -/
action enter_next (i : node) (v : view) (w : view) (x : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require ∃ C, current_view i C ∧ vord.le C v
  require vord.next v w
  require ∀ P, ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_echo i S v P (ent x P)
  local_entered i w := true
  local_guard i w x := true
  aux_guarded w x := true
  if leader w i then
    msg_prepare i w x := true
}

/-- Catching up (Algorithm 2, lines 57–59
(`ln:vc:upon_catch_up`–`ln:vc:upon_catch_up_enter`)): upon receipt, for
every proposer `p_j`, of `f+1` `⟨ECHO, V, j, x[j]⟩` for some `V > view_i`,
set `guard_i[V] ← x` and enter `V`; its leader broadcasts
`⟨PREPARE, V, x⟩` (Algorithm 2, line 33 (`ln:core:on_enter_if_leader`)). -/
action catch_up (i : node) (v : view) (x : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require ∃ C, current_view i C ∧ vord.lt C v
  require ∀ P, ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → rcv_echo i S v P (ent x P)
  local_entered i v := true
  local_guard i v x := true
  aux_guarded v x := true
  if leader v i then
    msg_prepare i v x := true
}

/-! ## Safety properties: the paper's claims

Copied from [Coda.lean](../Coda.lean), declared and not checked: this file
runs no invariant check, and the trace below reaches a state on the way to
violating `obligation`. -/

/-- `Q` is *blocked* for `(V, x)`: a correct member of `Q` has broadcast its
`VOTE2` of view `V`, and that `VOTE2` does not lock `x`. A correct validator
sends one `VOTE2` per view, so `Q` can never be a set of `2f+1` `VOTE2`
messages of `V` with lock `x`. -/
ghost relation blocked (q : nodeset) (v : view) (x : mb) :=
  ∃ S, nset.member S q ∧ ¬ is_byz S ∧ aux_v2 S v ∧ ¬ aux_v2lock S v x

/-- The inputs of correct validators make `ALLSAFE` admissible for `p`: some
correct validator input `ALLSAFE` for `p`, or two correct validators input
different entries for `p`. -/
ghost relation allsafe_admissible (p : proposer) :=
  (∃ I, aux_inp I p allsafe) ∨
  (∃ I J E F, aux_inp I p E ∧ aux_inp J p F ∧ E ≠ F)

/-- **Agreement** (Lemma 11 (`lem:coda:agreement`)): no two correct
validators decide different meta-blocks. -/
safety [agreement]
  ∀ (I J : node) (X Y : mb),
    ¬ is_byz I → ¬ is_byz J → local_decided I X → local_decided J Y → X = Y

/-- **Strong unanimity, per proposer** (Lemma 13
(`lem:coda:strong_unanimity`)): a correct validator decides `ALLSAFE` for
`p` only if the inputs of correct validators so far differ for `p`, or one
of them is `ALLSAFE` for `p`. -/
safety [strong_unanimity]
  ∀ (I : node) (Y : mb) (P : proposer),
    ¬ is_byz I → local_decided I Y → ent Y P = allsafe → allsafe_admissible P

/-- **Obligation, per proposer** (Lemma 14 (`lem:coda:obligation`)): if a
correct validator decides a value other than `ALLSAFE` for `p`, some
correct validator input that value for `p`. -/
safety [obligation]
  ∀ (I : node) (Y : mb) (P : proposer),
    ¬ is_byz I → local_decided I Y → ent Y P ≠ allsafe → ∃ J, aux_inp J P (ent Y P)

/-- A correct validator broadcasts at most one `PREPARE` per view
(Lemma 9 (`lem:coda:message_complexity`), from Claim 3
(`clm:coda:monotonic`)). -/
safety [one_prepare]
  ∀ (S : node) (V : view) (X Y : mb),
    ¬ is_byz S → msg_prepare S V X → msg_prepare S V Y → X = Y

/-- A correct validator broadcasts at most one `VOTE1` per view
(Claim 4(2) (`item:coda-one-message`)). -/
safety [one_vote1]
  ∀ (S : node) (V : view) (X Y : mb),
    ¬ is_byz S → msg_vote1 S V X → msg_vote1 S V Y → X = Y

/-- A correct validator broadcasts at most one `VOTE2` per view
(Claim 4(2) (`item:coda-one-message`)). -/
safety [one_vote2]
  ∀ (S : node) (V : view) (X X' G G' : mb),
    ¬ is_byz S →
      (msg_vote2_lock S V X G → msg_vote2_lock S V X' G' → X = X' ∧ G = G') ∧
      (msg_vote2_none S V G → msg_vote2_none S V G' → G = G') ∧
      (msg_vote2_lock S V X G → ¬ msg_vote2_none S V G')

/-- Every echo of a correct validator carries a value admissible for its
proposer: `ALLSAFE`, or a value some correct validator input for it
(Claim 17(1) (`item:coda-obligation-echo`)). -/
safety [echo_admissible]
  ∀ (S : node) (W : view) (P : proposer) (E : entry),
    ¬ is_byz S → msg_echo S W P E → E = allsafe ∨ ∃ I, aux_inp I P E

/- Elaboration budgets for the specification and the trace query. -/
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

/- Proof reconstruction on, for the background `doesNotThrow` checks. -/
set_option veil.smt.trust false

#gen_spec

-- A correct validator enters view 2 with a guard carrying an entry that is
-- neither `ALLSAFE` nor any correct validator's input.
#guard_msgs (drop info) in
sat trace [inadmissible_guard] {
  start
  expire_timer
  timeout
  recv_vote2_none
  recv_vote2_lock
  accept_none
  accept_lock
  vc_lock
  recv_echo
  enter_next
  assert (∃ i w y p, ¬ is_byz i ∧ local_guard i w y ∧ ent y p ≠ allsafe ∧
    ∀ J X, aux_input J X → ent X p ≠ ent y p)
}

end CodaNoAcceptance
