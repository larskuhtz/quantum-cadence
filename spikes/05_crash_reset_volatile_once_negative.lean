import Veil

/-! # Spike 5 variant: the one-`Vote2` guard reads a volatile flag

Expected to FAIL: the once-guard of `vote2` reads `local_voted2 i`, which `crash` resets (an own vote not persisted); `vote2_once` ❌ at `vote2` (see docs/dev/Spikes345.md). -/

veil module Spike5VolatileOnce

type node
type nodeset
type mb

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet

/-- `s` sent `Vote1(x)`. -/
relation msg_vote1 (s : node) (x : mb)
/-- `s` sent `Vote2(x)`. -/
relation msg_vote2 (s : node) (x : mb)
/-- `i` holds `s`'s `Vote1(x)` (volatile). -/
relation rcv_vote1 (i : node) (s : node) (x : mb)
/-- `i` holds `s`'s `Vote2(x)` (volatile). -/
relation rcv_vote2 (i : node) (s : node) (x : mb)
/-- `i` has sent its `Vote2` (volatile in this variant). -/
relation local_voted2 (i : node)
/-- `i` decided `x` (persistent). -/
relation local_decided (i : node) (x : mb)

#gen_state

after_init {
  msg_vote1 S X := false
  msg_vote2 S X := false
  rcv_vote1 I S X := false
  rcv_vote2 I S X := false
  local_voted2 I := false
  local_decided I X := false
}

/-- `i` sends its `Vote1`. -/
action vote1 (i : node) (x : mb) {
  require ¬ is_byz i
  require ∀ X, ¬ msg_vote1 i X
  msg_vote1 i x := true
}

/-- `i` receives `s`'s `Vote1(x)`; at most one held per sender. -/
action recv_vote1 (i : node) (s : node) (x : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote1 s x
  require ∀ X, ¬ rcv_vote1 i s X
  rcv_vote1 i s x := true
}

/-- `i` sends `Vote2(x)` on a supermajority of held `Vote1(x)`; at most one. -/
action vote2 (i : node) (x : mb) {
  require ¬ is_byz i
  require ¬ local_voted2 i
  require ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q → rcv_vote1 i S x
  msg_vote2 i x := true
  local_voted2 i := true
}

/-- `i` receives `s`'s `Vote2(x)`; at most one held per sender. -/
action recv_vote2 (i : node) (s : node) (x : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote2 s x
  require ∀ X, ¬ rcv_vote2 i s X
  rcv_vote2 i s x := true
}

/-- `i` decides `x` on a supermajority of held `Vote2(x)`. -/
action decide (i : node) (x : mb) {
  require ¬ is_byz i
  require ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q → rcv_vote2 i S x
  local_decided i x := true
}

/-- Environment: `i` crashes and loses every received message. -/
action crash (i : node) {
  rcv_vote1 i S X := false
  rcv_vote2 i S X := false
  local_voted2 i := false
}

/-- Agreement on decisions. -/
safety [agreement] ∀ (i j : node) (x y : mb),
  ¬ is_byz i ∧ ¬ is_byz j ∧ local_decided i x ∧ local_decided j y → x = y

/-- A held `Vote1` from a correct sender was sent. -/
invariant [rcv1_sent] ∀ (i s : node) (x : mb),
  ¬ is_byz i ∧ ¬ is_byz s ∧ rcv_vote1 i s x → msg_vote1 s x

/-- A held `Vote2` from a correct sender was sent. -/
invariant [rcv2_sent] ∀ (i s : node) (x : mb),
  ¬ is_byz i ∧ ¬ is_byz s ∧ rcv_vote2 i s x → msg_vote2 s x

/-- A correct validator sends at most one `Vote2`. -/
invariant [vote2_once] ∀ (s : node) (x y : mb),
  ¬ is_byz s ∧ msg_vote2 s x ∧ msg_vote2 s y → x = y

/-- A decision is backed by the sent `Vote2`s of a supermajority's correct
members (over `msg_*`, which a crash does not touch). -/
invariant [decided_backed] ∀ (i : node) (x : mb),
  ¬ is_byz i ∧ local_decided i x →
    ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q ∧ ¬ is_byz S → msg_vote2 S x

/-- A correct `Vote2` is backed by the sent `Vote1`s of a supermajority's
correct members. -/
invariant [vote2_backed] ∀ (s : node) (x : mb),
  ¬ is_byz s ∧ msg_vote2 s x →
    ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q ∧ ¬ is_byz S → msg_vote1 S x

set_option veil.smt.trust false
set_option veil.gen.streamTheorems true
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.report.slowVCsMinMs 0

#gen_spec

#check_invariants

end Spike5VolatileOnce
