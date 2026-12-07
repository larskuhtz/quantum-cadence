import Veil

/-! # Locality checker — rejected example: a receive action records content it did not receive

Test input for [locality.py](../../scripts/locality.py), not part of any
claim. The module is [Good.lean](Good.lean)'s shape, cut down, with one
violation: the receive action `recv_vote2 i s x y` receives `msg_vote2 s x` and records `rcv_vote2 i s y` (L2: the channel is authenticated, the record is the message). `scripts/locality-test.sh` requires the checker to reject
it with tag `L2` and no other. -/

namespace LocalitySpike

/-- A toy stand-in for the contract `FallbackConsensusSafety`, under its
name: its operations only. -/
class FallbackConsensusSafety (party mb state : Type) where
  input : state → party → mb → state → Prop
  stop : state → party → state → Prop
  step : state → state → Prop
  hasInput : state → party → mb → Prop
  stopped : state → party → Prop
  decided : state → party → mb → Prop

end LocalitySpike

open LocalitySpike

veil module LocalityBadL2RecvContent

type node
type nodeset
type proposer
type val
type mb
type time
type fbstate

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
instantiate time_ord : TotalOrder time
instantiate fb : FallbackConsensusSafety node mb fbstate

immutable function pnode : proposer → node
immutable individual t0 : time
immutable individual fb_init : fbstate

relation msg_chunk (p : proposer) (r : node) (v : val)
relation msg_vote (s : node) (x : mb)
relation rcv_vote (i : node) (s : node) (x : mb)
relation local_participating (i : node)
relation local_finalized (i : node) (x : mb)
relation aux_seen (i : node) (x : mb)
individual now : time
individual fb_st : fbstate
relation msg_vote2 (s : node) (x : mb)
relation rcv_vote2 (i : node) (s : node) (x : mb)

#gen_state

after_init {
  msg_chunk P R V := false
  msg_vote S X := false
  rcv_vote I S X := false
  local_participating I := false
  local_finalized I X := false
  aux_seen I X := false
  now := t0
  fb_st := fb_init
  msg_vote2 S X := false
  rcv_vote2 I S X := false
}

action tick (t : time) {
  require time_ord.le now t
  now := t
}

action vote (i : node) (x : mb) {
  require ¬ is_byz i
  require local_participating i
  require ∀ y, ¬ msg_vote i y
  msg_vote i x := true
}

action recv_vote (i : node) (s : node) (x : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote s x
  require ∀ y, ¬ rcv_vote i s y
  rcv_vote i s x := true
}

action recv_vote2 (i : node) (s : node) (x : mb) (y : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote2 s x
  rcv_vote2 i s y := true
}

#gen_spec

end LocalityBadL2RecvContent
