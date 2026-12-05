import Veil

/-! # Spike 5 — crash as a bulk reset

Tool spike for docs/Design.md §9, item 5. Not part of any claim.

A one-view sibling of Coda's lock/decide: `Vote1`, then at most one `Vote2`
per correct sender on a supermajority of held `Vote1`, then a persistent
decision on a supermajority of held `Vote2`. The received rows are volatile:
the environment action `crash i` resets all of `i`'s `rcv_*` rows to `false`
and nothing else, after which messages can be received again. -/

veil module Spike5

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
/-- `i` decided `x` (persistent). -/
relation local_decided (i : node) (x : mb)

#gen_state

after_init {
  msg_vote1 S X := false
  msg_vote2 S X := false
  rcv_vote1 I S X := false
  rcv_vote2 I S X := false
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
  require ∀ X, ¬ msg_vote2 i X
  require ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q → rcv_vote1 i S x
  msg_vote2 i x := true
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

#gen_theorems

#gen_composition Spike5

-- Non-vacuity: a decision after a crash and re-reception.
sat trace {
  vote1
  recv_vote1
  vote2
  recv_vote2
  crash
  recv_vote2
  decide
  assert (∃ i x, local_decided i x)
}

end Spike5

/-! ## Which step lemmas were generated -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [`Spike5.msg_vote1.mono, `Spike5.msg_vote2.mono, `Spike5.local_decided.mono,
            `Spike5.rcv_vote1.mono, `Spike5.rcv_vote2.mono,
            `Spike5.crash.frame_msg_vote2, `Spike5.crash.frame_local_decided,
            `Spike5.crash.frame_rcv_vote1, `Spike5.recv_vote1.mono_rcv_vote1,
            `Spike5.decide.frame_rcv_vote1, `Spike5.local_decided.init, `Spike5.rcv_vote1.init] do
    logInfo m!"{n}: {env.contains n}"

#print axioms Spike5.reachable_agreement
