import Veil
import QuantumCadence.QuorumCounting
import QuantumCadence.Tooling

/-! # Coda — the fallback consensus (Algorithm 2)

The Veil model of Coda, Algorithm 2 (`alg:fallback`), the fallback consensus
of Section 5 (`sec:fallback-implementation`). The design behind it is
[Design.md](../docs/Design.md) §6; the target revision of the paper is
Design §0.

This is a **model file**: it declares the state, the actions and the
properties, and persists the statement of every verification condition. The
proofs are in one file per action under [Coda/Proofs](Coda/Proofs), composed
by [Coda/Certify.lean](Coda/Certify.lean). The contract instance
(`Coda ⊨ FallbackConsensusSafety`) is [Coda/Compose.lean](Coda/Compose.lean).

## How to read it

Each action is one rule of Algorithm 2 and cites its lines. A guard is the
rule's condition, read off the pseudocode, or, for two conjuncts, off the
rules Section 5.1 (`sec:coda:description`) states in prose: which views'
messages a validator keeps (`keeps`, in the receive actions) and that a
stopped validator takes no input (`start`). Nothing else is added. Where the model
is wider than the pseudocode (more behaviours), Design §8 lists the place.

**Validators and messages** (Design §3). A validator's handler requires that
the validator is correct (`¬ is_byz i`) and reads only its own rows. A
message row `msg_<type> s …` says that the correct validator `s` has
broadcast the message; a receipt row `rcv_<type> i s …` says that `i` holds
it. The only action that reads another validator's row is a receive action
`recv_<type> i s …`, and only in the form `is_byz s ∨ msg_<type> s …`: a
correct validator holds a message of a correct sender only if it was sent,
and any message attributed to a Byzantine sender. Byzantine validators have
no actions and no state.

**Persistent and volatile state** (Section 5.1, State). The view a validator
has entered, its guards, its decision and whether it stopped are persistent
(`local_*`), and so are its own votes, locks and echoes (its `msg_*` rows).
Received messages are volatile: `crash i` erases every `rcv_* i …` row.

**Views.** `view` is totally ordered with view 1 as its minimum
(`vord.zero`), and `vord.next V W` says that `W` is `V + 1`. A validator's
current view is the greatest view it has entered (`current_view`). Entering
a view is monotone: the entered views are kept, and "the current view" is
derived. The memory rule (Algorithm 2, line 14 (`line:persistant_memory`))
is respected by what the handlers read: no handler reads a row of a view
below the previous one.

**Auxiliary rows** (`aux_*`) are history for the statements and proofs;
no action reads them. Each says "some correct validator has …" or records an
input.

## The properties

`safety` declarations are the paper's claims: `agreement` (Lemma 11
(`lem:coda:agreement`)), `strong_unanimity` (Lemma 13
(`lem:coda:strong_unanimity`)) and `obligation` (Lemma 14
(`lem:coda:obligation`)), stated over the inputs recorded in `aux_inp`;
`one_prepare`, `one_vote1`, `one_vote2` (Claim 4 (`clm:coda:unique_votes`)),
`echo_admissible` (Claim 17 (`clm:coda:obligation_invariant`)) and the step
property `views_monotone` (Claim 3 (`clm:coda:monotonic`)). The contract's
forms of strong unanimity and obligation, over the input record, are derived
in [Coda/Compose.lean](Coda/Compose.lean).

The `invariant` declarations make the claims inductive; an auditor need not
read them. The working note [CodaInvariants.md](../docs/dev/CodaInvariants.md)
explains their shape. -/

veil module Coda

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
concrete family `n = 3f+1` ([QuorumCounting.lean](QuorumCounting.lean)). -/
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

/-- Acceptance of a `VOTE2` with a lock (Algorithm 2, line 17
(`ln:vc:rule_accept_vote2_lock`)): a held `⟨VOTE2, V, x, g⟩` is accepted
once `i` holds `f+1` `⟨VOTE1, V, x⟩`, and at most one `VOTE2` per sender and
view is accepted (Algorithm 2, line 19
(`ln:vc:rule_one_vote2_per_sender`)). -/
action accept_lock (i : node) (s : node) (v : view) (x : mb) (g : mb) {
  require ¬ is_byz i
  require ¬ local_stopped i
  require keeps i v
  require rcv_vote2_lock i s v x g
  require (∀ X G, ¬ rcv_acc_lock i s v X G) ∧ (∀ G, ¬ rcv_acc_none i s v G)
  require ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → rcv_vote1 i S v x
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

/-! ## Safety properties: the paper's claims -/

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
correct validator input that value for `p`. The input record `aux_inp J`
is written only by `start`, an action of a correct validator, so `J` is
correct (the invariant `inp_correct`). -/
safety [obligation]
  ∀ (I : node) (Y : mb) (P : proposer),
    ¬ is_byz I → local_decided I Y → ent Y P ≠ allsafe → ∃ J, aux_inp J P (ent Y P)

/-- A correct validator broadcasts at most one `PREPARE` per view
(Lemma 9 (`lem:coda:message_complexity`), from Claim 3
(`clm:coda:monotonic`)). -/
safety [one_prepare]
  ∀ (S : node) (V : view) (X Y : mb),
    ¬ is_byz S → msg_prepare S V X → msg_prepare S V Y → X = Y

/-- A correct validator broadcasts at most one `VOTE1` per view (the
uniqueness part of Claim 4(2) (`item:coda-one-message`)). -/
safety [one_vote1]
  ∀ (S : node) (V : view) (X Y : mb),
    ¬ is_byz S → msg_vote1 S V X → msg_vote1 S V Y → X = Y

/-- A correct validator broadcasts at most one `VOTE2` per view (the
uniqueness part of Claim 4(2) (`item:coda-one-message`)). -/
safety [one_vote2]
  ∀ (S : node) (V : view) (X X' G G' : mb),
    ¬ is_byz S →
      (msg_vote2_lock S V X G → msg_vote2_lock S V X' G' → X = X' ∧ G = G') ∧
      (msg_vote2_none S V G → msg_vote2_none S V G' → G = G') ∧
      (msg_vote2_lock S V X G → ¬ msg_vote2_none S V G')

/-- Every echo of a correct validator carries a value admissible for its
proposer: `ALLSAFE`, or a value some correct validator input for it
(Claim 17(1) (`item:coda-obligation-echo`)); the inputting validator is
correct by the invariant `inp_correct`. -/
safety [echo_admissible]
  ∀ (S : node) (W : view) (P : proposer) (E : entry),
    ¬ is_byz S → msg_echo S W P E → E = allsafe ∨ ∃ I, aux_inp I P E

/-- The views a correct validator enters only grow (Claim 3
(`clm:coda:monotonic`)): a view it enters is greater than every view it has
entered before. -/
step_property [views_monotone] {
  ∀ (I : node) (V W : view),
    ¬ is_byz I ∧ local_entered I W ∧ ¬ local_entered I V ∧ local_entered' I V →
      vord.lt W V }

/-! ## Inductive invariants

The three *blocking* invariants are the all-views form of Claim 9
(`clm:coda:messages_after_vdec`). What a correct validator echoes, votes for
or carries as a guard in view `W` rules out every other meta-block from
being decided in a lower view. -/

/-- (A) An echo of `e` for `p` in view `W` blocks every supermajority, in
every view `V ≤ W`, for every meta-block whose entry for `p` is not `e`. -/
invariant [echo_blocks]
  ∀ (W : view) (P : proposer) (E : entry) (V : view) (X : mb) (Q : nodeset),
    aux_echoed W P E → vord.le V W → ent X P ≠ E → nset.supermajority Q → blocked Q V X

/-- (B) A `VOTE1` for `y` in view `W` blocks every supermajority, in every
view `V < W`, for every meta-block other than `y`. -/
invariant [vote1_blocks]
  ∀ (W : view) (Y : mb) (V : view) (X : mb) (Q : nodeset),
    aux_vote1ed W Y → vord.lt V W → X ≠ Y → nset.supermajority Q → blocked Q V X

/-- (C) A guard `y` for view `W` blocks every supermajority, in every view
`V < W`, for every meta-block other than `y`. -/
invariant [guard_blocks]
  ∀ (W : view) (Y : mb) (V : view) (X : mb) (Q : nodeset),
    aux_guarded W Y → vord.lt V W → X ≠ Y → nset.supermajority Q → blocked Q V X

/-! ### Received messages were sent -/

/-- A held `PREPARE` of a correct sender was sent. -/
invariant [rcv_prepare_sent]
  ∀ (I S : node) (V : view) (X : mb),
    ¬ is_byz I → ¬ is_byz S → rcv_prepare I S V X → msg_prepare S V X
/-- A held `VOTE1` of a correct sender was sent. -/
invariant [rcv_vote1_sent]
  ∀ (I S : node) (V : view) (X : mb),
    ¬ is_byz I → ¬ is_byz S → rcv_vote1 I S V X → msg_vote1 S V X
/-- A held `VOTE2` with a lock, of a correct sender, was sent. -/
invariant [rcv_vote2_lock_sent]
  ∀ (I S : node) (V : view) (X G : mb),
    ¬ is_byz I → ¬ is_byz S → rcv_vote2_lock I S V X G → msg_vote2_lock S V X G
/-- A held `VOTE2` without a lock, of a correct sender, was sent. -/
invariant [rcv_vote2_none_sent]
  ∀ (I S : node) (V : view) (G : mb),
    ¬ is_byz I → ¬ is_byz S → rcv_vote2_none I S V G → msg_vote2_none S V G
/-- A held echo of a correct sender was sent. -/
invariant [rcv_echo_sent]
  ∀ (I S : node) (V : view) (P : proposer) (E : entry),
    ¬ is_byz I → ¬ is_byz S → rcv_echo I S V P E → msg_echo S V P E
/-- An accepted `VOTE2` with a lock is held. -/
invariant [acc_lock_held]
  ∀ (I S : node) (V : view) (X G : mb),
    ¬ is_byz I → rcv_acc_lock I S V X G → rcv_vote2_lock I S V X G
/-- An accepted `VOTE2` without a lock is held. -/
invariant [acc_none_held]
  ∀ (I S : node) (V : view) (G : mb),
    ¬ is_byz I → rcv_acc_none I S V G → rcv_vote2_none I S V G
/-- An accepted lock has a correct `VOTE1` behind it (Claim 6
(`clm:coda:accepted_lock`)). -/
invariant [acc_lock_vote1ed]
  ∀ (I S : node) (V : view) (X G : mb),
    ¬ is_byz I → rcv_acc_lock I S V X G → aux_vote1ed V X

/-! ### The auxiliary rows record what correct validators did -/

/-- An echo of a correct validator is recorded. -/
invariant [echo_recorded]
  ∀ (S : node) (W : view) (P : proposer) (E : entry),
    ¬ is_byz S → msg_echo S W P E → aux_echoed W P E
/-- A `VOTE1` of a correct validator is recorded. -/
invariant [vote1_recorded]
  ∀ (S : node) (W : view) (Y : mb),
    ¬ is_byz S → msg_vote1 S W Y → aux_vote1ed W Y
/-- A guard of a correct validator is recorded. -/
invariant [guard_recorded]
  ∀ (S : node) (W : view) (Y : mb),
    ¬ is_byz S → local_guard S W Y → aux_guarded W Y
/-- A `VOTE2` with a lock of a correct validator is recorded, and it carries
the validator's guard (Claim 4(3) (`item:coda-vote2-carries-lock`)). -/
invariant [vote2_lock_recorded]
  ∀ (S : node) (V : view) (X G : mb),
    ¬ is_byz S → msg_vote2_lock S V X G → aux_v2 S V ∧ aux_v2lock S V X ∧ local_guard S V G
/-- A `VOTE2` without a lock of a correct validator is recorded, and it
carries the validator's guard. -/
invariant [vote2_none_recorded]
  ∀ (S : node) (V : view) (G : mb),
    ¬ is_byz S → msg_vote2_none S V G → aux_v2 S V ∧ local_guard S V G
/-- A recorded `VOTE2` was sent. -/
invariant [v2_sent]
  ∀ (S : node) (V : view), ¬ is_byz S → aux_v2 S V → sent_vote2 S V
/-- A recorded lock was sent, with the validator's guard. -/
invariant [v2lock_sent]
  ∀ (S : node) (V : view) (X G : mb),
    ¬ is_byz S → aux_v2lock S V X → local_guard S V G → msg_vote2_lock S V X G
/-- A recorded lock is a recorded `VOTE2`. -/
invariant [v2lock_v2]
  ∀ (S : node) (V : view) (X : mb), aux_v2lock S V X → aux_v2 S V
/-- One lock per validator and view (Claim 4(2) (`item:coda-one-message`)). -/
invariant [v2lock_unique]
  ∀ (S : node) (V : view) (X Y : mb), aux_v2lock S V X → aux_v2lock S V Y → X = Y
/-- A `VOTE2` without a lock excludes a lock in the same view. -/
invariant [none_not_lock]
  ∀ (S : node) (V : view) (X G : mb),
    ¬ is_byz S → msg_vote2_none S V G → ¬ aux_v2lock S V X
/-- A recorded `VOTE2` is of an entered view. -/
invariant [v2_entered]
  ∀ (S : node) (V : view), aux_v2 S V → local_entered S V
/-- A lock has a correct `VOTE1` behind it. -/
invariant [v2lock_vote1ed]
  ∀ (S : node) (V : view) (X : mb), aux_v2lock S V X → aux_vote1ed V X

/-! ### Decisions -/

/-- A decision in view `V` rests on a supermajority whose correct members
locked the decided meta-block in `V`. -/
invariant [decided_quorum]
  ∀ (V : view) (X : mb),
    aux_decided V X →
      ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → is_byz S ∨ aux_v2lock S V X
/-- A decided meta-block was decided in some view. -/
invariant [anydecided_view]
  ∀ (X : mb), aux_anydecided X → ∃ V, aux_decided V X
/-- A decision of a correct validator is recorded. -/
invariant [decided_recorded]
  ∀ (I : node) (X : mb), ¬ is_byz I → local_decided I X → aux_anydecided X
/-- Decisions agree, across views. -/
invariant [decisions_agree]
  ∀ (V V' : view) (X Y : mb), aux_decided V X → aux_decided V' Y → X = Y

/-! ### Views, guards and votes of a validator -/

/-- A guard is of an entered view. -/
invariant [guard_entered]
  ∀ (S : node) (V : view) (X : mb), ¬ is_byz S → local_guard S V X → local_entered S V
/-- A view has one guard (Claim 4(1) (`item:coda-write-once`)). -/
invariant [guard_unique]
  ∀ (S : node) (V : view) (X Y : mb),
    ¬ is_byz S → local_guard S V X → local_guard S V Y → X = Y
/-- A `VOTE1` is of an entered view. -/
invariant [vote1_entered]
  ∀ (S : node) (V : view) (X : mb), ¬ is_byz S → msg_vote1 S V X → local_entered S V
/-- A `PREPARE` is of an entered view. -/
invariant [prepare_entered]
  ∀ (S : node) (V : view) (X : mb), ¬ is_byz S → msg_prepare S V X → local_entered S V
/-- A recorded input is of a validator that has started. -/
invariant [inp_started]
  ∀ (I : node) (P : proposer) (E : entry), aux_inp I P E → local_entered I vord.zero
/-- A recorded input is of a correct validator. -/
invariant [inp_correct]
  ∀ (I : node) (P : proposer) (E : entry), aux_inp I P E → ¬ is_byz I

/-! ### Obligation and strong unanimity (Claims 16 and 17)

The all-views form of Claim 17 (`clm:coda:obligation_invariant`): echoes,
first votes and guards of correct validators carry admissible values. And
the form of Claim 16 (`clm:coda:unanimity_invariant`) that needs no
universal antecedent: `ALLSAFE` appears for `p` only where it is
admissible. -/

/-- A recorded echo carries an admissible value. -/
invariant [echoed_admissible]
  ∀ (W : view) (P : proposer) (E : entry),
    aux_echoed W P E → E = allsafe ∨ ∃ I, aux_inp I P E
/-- A recorded `VOTE1` carries admissible entries. -/
invariant [vote1ed_admissible]
  ∀ (W : view) (Y : mb) (P : proposer),
    aux_vote1ed W Y → ent Y P = allsafe ∨ ∃ I, aux_inp I P (ent Y P)
/-- A recorded guard carries admissible entries. -/
invariant [guarded_admissible]
  ∀ (W : view) (Y : mb) (P : proposer),
    aux_guarded W Y → ent Y P = allsafe ∨ ∃ I, aux_inp I P (ent Y P)
/-- A recorded echo of `ALLSAFE` for `p` is admissible. -/
invariant [echoed_allsafe]
  ∀ (W : view) (P : proposer), aux_echoed W P allsafe → allsafe_admissible P
/-- A recorded `VOTE1` with `ALLSAFE` for `p` is admissible. -/
invariant [vote1ed_allsafe]
  ∀ (W : view) (Y : mb) (P : proposer),
    aux_vote1ed W Y → ent Y P = allsafe → allsafe_admissible P
/-- A recorded guard with `ALLSAFE` for `p` is admissible. -/
invariant [guarded_allsafe]
  ∀ (W : view) (Y : mb) (P : proposer),
    aux_guarded W Y → ent Y P = allsafe → allsafe_admissible P

/- Elaboration budgets for the specification of a model of this size: the
pre-simplification of the invariant clump at `#gen_spec` needs them. -/
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

/- Proof reconstruction on: captured at `#gen_spec` for the background
`doesNotThrow` checks this file runs. The proof files set it themselves. -/
set_option veil.smt.trust false

/- The VC registry: `#gen_spec` persists the statement of every verification
condition, which the proof files read back. -/
set_option veil.gen.vcRegistry true

/- Proof cache (`.lake/build/veilcache/`), captured at `#gen_spec`. Every
hit is kernel-checked. -/
set_option veil.cache.proofs true

/- Solver budget, captured at `#gen_spec` (CLAUDE.md, Build). -/
set_option veil.smt.timeout 180

/- The trace queries below exceed the default elaboration budget. -/
set_option maxHeartbeats 4000000

#gen_spec

/-! ## Non-vacuity

Each trace is a run of the model, found by the solver, that reaches the
asserted state, so the guards it passes through can be satisfied. `sat`
verdicts are trusted: a wrong one could only make a non-vacuity check
vacuous, never a safety claim wrong. -/

-- Traces come last: no `set_option … in` may follow a trace block.

-- A decision in view 1, the leaderless view.
sat trace [decision_view1] {
  start
  recv_vote1
  lock
  recv_vote2_lock
  decide
  assert (∃ i x, ¬ is_byz i ∧ aux_decided vord.zero x ∧ local_decided i x)
}

-- An entry into view 2 through a view change with guard echoes.
sat trace [entry_view2] {
  start
  expire_timer
  timeout
  recv_vote2_none
  accept_none
  vc_guard
  recv_echo
  enter_next
  assert (∃ i w, ¬ is_byz i ∧ vord.next vord.zero w ∧ local_entered i w)
}

-- A correct `VOTE2` with a lock in a view above view 1: the leader's
-- `PREPARE`, a first vote and a lock in the view entered above. The decision
-- that follows (`recv_vote2_lock`, `decide`) would make the trace 14 steps,
-- past the fixed simp step budget of Veil's trace tactic; `decide` itself is
-- witnessed in view 1 above ([CodaReport.md](../docs/dev/CodaReport.md)).
sat trace [lock_view2] {
  start
  expire_timer
  timeout
  recv_vote2_none
  accept_none
  vc_guard
  recv_echo
  enter_next
  recv_prepare
  vote1
  recv_vote1
  lock
  assert (∃ i v x g, ¬ is_byz i ∧ v ≠ vord.zero ∧ msg_vote2_lock i v x g)
}

-- An `ALLSAFE` echo: two correct validators with different inputs time out
-- in view 1, and no `f+1` of the accepted `NONE` votes share an entry.
sat trace [allsafe_echo] {
  start
  start
  expire_timer
  expire_timer
  timeout
  timeout
  recv_vote2_none
  recv_vote2_none
  accept_none
  accept_none
  vc_allsafe
  assert (∃ i v p, ¬ is_byz i ∧ msg_echo i v p allsafe)
}

end Coda
