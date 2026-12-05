import Veil

/-! # Spike 2 — negative threshold conditions and the snapshot, one action per case

Not part of any claim. Design §9, item 2. A one-proposer sibling of Quantum
Chorus's path vote (Design §5.3, `pathvote`, and the *entry rule*):
validators vote once, receive votes (rule L2, one per sender), and
path-vote once, choosing the entry by the rule

* fast `v` if a supermajority of held votes name `v`;
* otherwise fallback `v` for a non-`bot` value `v` named by `f+1` held votes;
* otherwise fallback `bot`, when **no** non-`bot` value is named by `f+1`
  held votes — the negative quorum condition.

Path-voting records the path vote and snapshots the held votes in
`aux_pv_seen` (a bulk assignment). The invariants restate the rule over the
snapshot (ii). Three consequences: (iii-a) and (iii-b) combine the path
votes with a unanimity premise on the sent votes; (iii-c) combines a
fallback-`bot` path vote with another validator's fast one.

This encoding: one action per case of the rule, the precedence as explicit
negative guards (the FallbackReceipt pattern in Cadence); the path vote is
two relations, `msg_pv_fast` and `msg_pv_fb`. Siblings:
[02_negative_thresholds_1.lean](02_negative_thresholds_1.lean) (one action),
[02_negative_thresholds_bool.lean](02_negative_thresholds_bool.lean) (the
design's `Bool`-flagged row),
[02_negative_thresholds_nosnap.lean](02_negative_thresholds_nosnap.lean)
(without the snapshot invariants); negative controls
[02_negative_thresholds_nosnapbot_negative.lean](02_negative_thresholds_nosnapbot_negative.lean),
[02_negative_thresholds_weakbot_negative.lean](02_negative_thresholds_weakbot_negative.lean).
Report: [Spikes12.md](../docs/dev/Spikes12.md). -/

namespace Spikes

/-- Copied from Cadence's `QuorumCounting.lean` (`ByzNodeSetCounting`). -/
class ByzNodeSetCounting (node nset : Type) (B : ByzNodeSet node nset) : Prop where
  honest_third_in_supermajority :
    ∀ (s : nset), B.supermajority s →
      ∃ (t : nset), B.greater_than_third t ∧
        ∀ (a : node), B.member a t → B.member a s ∧ ¬ B.is_byz a
  supermajority_meets_third :
    ∀ (s1 s2 : nset), B.supermajority s1 → B.greater_than_third s2 →
      ∃ (a : node), B.member a s1 ∧ B.member a s2
  supermajorities_share_third :
    ∀ (s1 s2 : nset), B.supermajority s1 → B.supermajority s2 →
      ∃ (t : nset), B.greater_than_third t ∧
        ∀ (a : node), B.member a t → B.member a s1 ∧ B.member a s2

end Spikes

veil module PathVote3

type node
type nodeset
/-- A value for the proposer: a root or `bot`. -/
type val

instantiate nset : ByzNodeSet node nodeset
instantiate cnt : Spikes.ByzNodeSetCounting node nodeset nset
open ByzNodeSet

/-- The negative value `⊥`. -/
immutable individual bot : val

/-- `s` sent its vote, naming `v`. -/
relation msg_vote (s : node) (v : val)
/-- `i` holds `s`'s vote naming `v`. -/
relation rcv_vote (i : node) (s : node) (v : val)
/-- `s` sent its path vote, fast for `v`. -/
relation msg_pv_fast (s : node) (v : val)
/-- `s` sent its path vote, fallback for `v`. -/
relation msg_pv_fb (s : node) (v : val)
/-- The votes `i` held when it path-voted. Read by no action. -/
relation aux_pv_seen (i : node) (s : node) (v : val)

#gen_state

after_init {
  msg_vote S V := false
  rcv_vote I S V := false
  msg_pv_fast S V := false
  msg_pv_fb S V := false
  aux_pv_seen I S V := false
}

/-- A correct validator votes once. -/
action vote (i : node) (v : val) {
  require ¬ is_byz i
  require ∀ V, ¬ msg_vote i V
  msg_vote i v := true
}

/-- Reception (L2): one vote per sender. -/
action recv_vote (i : node) (s : node) (v : val) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote s v
  require ∀ V, ¬ rcv_vote i s V
  rcv_vote i s v := true
}

/-- The entry rule, first case: fast `v`. -/
action pathvote_fast (i : node) (v : val) {
  require ¬ is_byz i
  require ∀ V, ¬ msg_pv_fast i V
  require ∀ V, ¬ msg_pv_fb i V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ V, rcv_vote i S V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_vote i S v
  msg_pv_fast i v := true
  aux_pv_seen i S V := rcv_vote i S V
}

/-- The entry rule, second case: not fast, fallback for a non-`bot` value
named by `f+1` held votes. -/
action pathvote_fallback (i : node) (v : val) {
  require ¬ is_byz i
  require ∀ V, ¬ msg_pv_fast i V
  require ∀ V, ¬ msg_pv_fb i V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ V, rcv_vote i S V
  require ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_vote i S W
  require v ≠ bot
  require ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → rcv_vote i S v
  msg_pv_fb i v := true
  aux_pv_seen i S V := rcv_vote i S V
}

/-- The entry rule, third case: not fast, and no non-`bot` value named by
`f+1` held votes: fallback `bot`. -/
action pathvote_bot (i : node) {
  require ¬ is_byz i
  require ∀ V, ¬ msg_pv_fast i V
  require ∀ V, ¬ msg_pv_fb i V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ V, rcv_vote i S V
  require ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_vote i S W
  require ¬ ∃ Q V, nset.greater_than_third Q ∧ V ≠ bot ∧ ∀ S, nset.member S Q → rcv_vote i S V
  msg_pv_fb i bot := true
  aux_pv_seen i S V := rcv_vote i S V
}

/-- (iii-a) If every vote sent by a correct validator names `V`, no correct
validator sends a path vote fast for another value. -/
safety [fast_only_unanimous]
  ∀ (V : val), (∀ (S : node) (W : val), ¬ is_byz S → msg_vote S W → W = V) →
    ∀ (I : node) (W : val), ¬ is_byz I → msg_pv_fast I W → W = V

/-- (iii-b) If every vote sent by a correct validator names the same
non-`bot` `V`, no correct validator sends a fallback-`bot` path vote. The
premise only weakens as votes are sent, so the guard at the time of the
path vote suffices; no snapshot invariant is needed
([02_negative_thresholds_nosnap.lean](02_negative_thresholds_nosnap.lean)). -/
safety [no_bot_if_unanimous]
  ∀ (V : val), V ≠ bot → (∀ (S : node) (W : val), ¬ is_byz S → msg_vote S W → W = V) →
    ∀ (I : node), ¬ is_byz I → ¬ msg_pv_fb I bot

/-- (iii-c) A fallback-`bot` path vote of one correct validator and a path
vote fast for a non-`bot` value of another imply evidence: a sender whose
votes, as held by the two, differ. Needs `snap_bot` (the negative fact of
the earlier path vote, at the time of the later one). -/
safety [evidence_if_split]
  ∀ (I J : node) (V : val), ¬ is_byz I → ¬ is_byz J →
    msg_pv_fb I bot → msg_pv_fast J V → V ≠ bot →
      ∃ S W W', rcv_vote I S W ∧ rcv_vote J S W' ∧ W ≠ W'

/-- The snapshot is part of the held votes. -/
invariant [snap_rcv]
  ∀ (I S : node) (V : val), ¬ is_byz I → aux_pv_seen I S V → rcv_vote I S V

/-- A correct validator votes once. -/
invariant [one_vote]
  ∀ (S : node) (V V' : val), ¬ is_byz S → msg_vote S V → msg_vote S V' → V = V'

/-- A vote held by a correct validator from a correct sender was sent. -/
invariant [rcv_vote_backed]
  ∀ (I S : node) (V : val), ¬ is_byz I → ¬ is_byz S → rcv_vote I S V → msg_vote S V

/-- (i) A correct validator path-votes once. -/
invariant [one_pathvote]
  ∀ (I : node) (V V' : val), ¬ is_byz I →
    (msg_pv_fast I V → msg_pv_fast I V' → V = V') ∧
    (msg_pv_fb I V → msg_pv_fb I V' → V = V') ∧
    ¬ (msg_pv_fast I V ∧ msg_pv_fb I V')

/-- A snapshotted vote from a correct sender was sent. -/
invariant [snap_backed]
  ∀ (I S : node) (V : val), ¬ is_byz I → ¬ is_byz S → aux_pv_seen I S V → msg_vote S V

/-- (ii) The snapshot holds votes from a supermajority. -/
invariant [snap_held]
  ∀ (I : node) (V : val), ¬ is_byz I → (msg_pv_fast I V ∨ msg_pv_fb I V) →
    ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ W, aux_pv_seen I S W

/-- (ii) A fast path vote for `V`: a supermajority of the snapshot names `V`. -/
invariant [snap_fast]
  ∀ (I : node) (V : val), ¬ is_byz I → msg_pv_fast I V →
    ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S V

/-- (ii) A fallback path vote for a non-`bot` `V`: `f+1` of the snapshot name
`V`, and no value has a supermajority in it. -/
invariant [snap_fallback]
  ∀ (I : node) (V : val), ¬ is_byz I → msg_pv_fb I V → V ≠ bot →
    (∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S V) ∧
    ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S W

/-- (ii) A fallback-`bot` path vote: no non-`bot` value is named by `f+1` of
the snapshot, and no value has a supermajority in it. -/
invariant [snap_bot]
  ∀ (I : node), ¬ is_byz I → msg_pv_fb I bot →
    (¬ ∃ Q V, nset.greater_than_third Q ∧ V ≠ bot ∧ ∀ S, nset.member S Q → aux_pv_seen I S V) ∧
    ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S W

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.report.slowVCsMinMs 0
set_option veil.report.slowVCs 60
set_option veil.report.cheapRung true
set_option veil.gen.streamTheorems true

#gen_spec

#check_invariants

#gen_theorems

#gen_composition PathVote3

end PathVote3

/-- info: 'PathVote3.reachable_no_bot_if_unanimous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathVote3.reachable_no_bot_if_unanimous
