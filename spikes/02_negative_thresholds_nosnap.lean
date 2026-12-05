import Veil

/-! # Spike 2 — which invariants (iii-a) and (iii-b) need

Not part of any claim. [02_negative_thresholds_3.lean](02_negative_thresholds_3.lean)
(read its header) with every snapshot invariant and (iii-c) removed. The
actions still write the snapshot. Expected to pass: (iii-a) and (iii-b)
have premises that only weaken as votes are sent, so the guard at the time
of the path vote suffices. Report: [Spikes12.md](../docs/dev/Spikes12.md). -/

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

/-! ## One action per case -/

veil module PathVoteNoSnap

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
non-`bot` `V`, no correct validator sends a fallback-`bot` path vote. -/
safety [no_bot_if_unanimous]
  ∀ (V : val), V ≠ bot → (∀ (S : node) (W : val), ¬ is_byz S → msg_vote S W → W = V) →
    ∀ (I : node), ¬ is_byz I → ¬ msg_pv_fb I bot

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

#gen_composition PathVoteNoSnap

end PathVoteNoSnap

/-- info: 'PathVoteNoSnap.reachable_no_bot_if_unanimous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathVoteNoSnap.reachable_no_bot_if_unanimous
