import Veil

/-! # Spike 2 — the design's `Bool`-flagged path-vote row

Not part of any claim. [02_negative_thresholds_3.lean](02_negative_thresholds_3.lean)
(read its header) with the design's single row `msg_pathvote s f v`
(`f : Bool`) instead of two relations. It needs
`veil.smt.foldBoolAtoms false`: with the fold on, properties quantifying
two `Bool` arguments get spurious counterexamples
([02_probe_bool_arg.lean](02_probe_bool_arg.lean)). Report:
[Spikes12.md](../docs/dev/Spikes12.md). -/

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

/-! ## The design's `Bool`-flagged row, fold off -/

veil module PathVoteBool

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
/-- `s` sent its path vote: fast (`f = true`) or fallback, for `v`. -/
relation msg_pathvote (s : node) (f : Bool) (v : val)
/-- The votes `i` held when it path-voted. Read by no action. -/
relation aux_pv_seen (i : node) (s : node) (v : val)

#gen_state

after_init {
  msg_vote S V := false
  rcv_vote I S V := false
  msg_pathvote S F V := false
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
  require ∀ F V, ¬ msg_pathvote i F V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ V, rcv_vote i S V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_vote i S v
  msg_pathvote i true v := true
  aux_pv_seen i S V := rcv_vote i S V
}

/-- The entry rule, second case: not fast, fallback for a non-`bot` value
named by `f+1` held votes. -/
action pathvote_fallback (i : node) (v : val) {
  require ¬ is_byz i
  require ∀ F V, ¬ msg_pathvote i F V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ V, rcv_vote i S V
  require ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_vote i S W
  require v ≠ bot
  require ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → rcv_vote i S v
  msg_pathvote i false v := true
  aux_pv_seen i S V := rcv_vote i S V
}

/-- The entry rule, third case: not fast, and no non-`bot` value named by
`f+1` held votes: fallback `bot`. -/
action pathvote_bot (i : node) {
  require ¬ is_byz i
  require ∀ F V, ¬ msg_pathvote i F V
  require ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ V, rcv_vote i S V
  require ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_vote i S W
  require ¬ ∃ Q V, nset.greater_than_third Q ∧ V ≠ bot ∧ ∀ S, nset.member S Q → rcv_vote i S V
  msg_pathvote i false bot := true
  aux_pv_seen i S V := rcv_vote i S V
}

/-- (iii-a) If every vote sent by a correct validator names `V`, no correct
validator sends a path vote fast for another value. -/
safety [fast_only_unanimous]
  ∀ (V : val), (∀ (S : node) (W : val), ¬ is_byz S → msg_vote S W → W = V) →
    ∀ (I : node) (W : val), ¬ is_byz I → msg_pathvote I true W → W = V

/-- (iii-b) If every vote sent by a correct validator names the same
non-`bot` `V`, no correct validator sends a fallback-`bot` path vote. The
premise only weakens as votes are sent, so the guard at the time of the
path vote suffices; no snapshot invariant is needed
([02_negative_thresholds_nosnap.lean](02_negative_thresholds_nosnap.lean)). -/
safety [no_bot_if_unanimous]
  ∀ (V : val), V ≠ bot → (∀ (S : node) (W : val), ¬ is_byz S → msg_vote S W → W = V) →
    ∀ (I : node), ¬ is_byz I → ¬ msg_pathvote I false bot

/-- (iii-c) A fallback-`bot` path vote of one correct validator and a path
vote fast for a non-`bot` value of another imply evidence: a sender whose
votes, as held by the two, differ. Needs `snap_bot` (the negative fact of
the earlier path vote, at the time of the later one). -/
safety [evidence_if_split]
  ∀ (I J : node) (V : val), ¬ is_byz I → ¬ is_byz J →
    msg_pathvote I false bot → msg_pathvote J true V → V ≠ bot →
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
  ∀ (I : node) (F F' : Bool) (V V' : val),
    ¬ is_byz I → msg_pathvote I F V → msg_pathvote I F' V' → F = F' ∧ V = V'

/-- A snapshotted vote from a correct sender was sent. -/
invariant [snap_backed]
  ∀ (I S : node) (V : val), ¬ is_byz I → ¬ is_byz S → aux_pv_seen I S V → msg_vote S V

/-- (ii) The snapshot holds votes from a supermajority. -/
invariant [snap_held]
  ∀ (I : node) (F : Bool) (V : val), ¬ is_byz I → msg_pathvote I F V →
    ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ W, aux_pv_seen I S W

/-- (ii) A fast path vote for `V`: a supermajority of the snapshot names `V`. -/
invariant [snap_fast]
  ∀ (I : node) (V : val), ¬ is_byz I → msg_pathvote I true V →
    ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S V

/-- (ii) A fallback path vote for a non-`bot` `V`: `f+1` of the snapshot name
`V`, and no value has a supermajority in it. -/
invariant [snap_fallback]
  ∀ (I : node) (V : val), ¬ is_byz I → msg_pathvote I false V → V ≠ bot →
    (∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S V) ∧
    ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S W

/-- (ii) A fallback-`bot` path vote: no non-`bot` value is named by `f+1` of
the snapshot, and no value has a supermajority in it. -/
invariant [snap_bot]
  ∀ (I : node), ¬ is_byz I → msg_pathvote I false bot →
    (¬ ∃ Q V, nset.greater_than_third Q ∧ V ≠ bot ∧ ∀ S, nset.member S Q → aux_pv_seen I S V) ∧
    ¬ ∃ Q W, nset.supermajority Q ∧ ∀ S, nset.member S Q → aux_pv_seen I S W

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.smt.foldBoolAtoms false
set_option veil.report.slowVCsMinMs 0
set_option veil.report.slowVCs 60
set_option veil.report.cheapRung true
set_option veil.gen.streamTheorems true

#gen_spec

#check_invariants

#gen_theorems

#gen_composition PathVoteBool

end PathVoteBool

/-- info: 'PathVoteBool.reachable_no_bot_if_unanimous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathVoteBool.reachable_no_bot_if_unanimous
