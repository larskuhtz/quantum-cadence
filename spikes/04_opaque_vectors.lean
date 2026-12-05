import Veil

/-! # Spike 4 — opaque vectors, a Bool projection and an `if`-defined function

Tool spike for docs/Design.md §9, item 4. Not part of any claim.

Path-vote vectors `pvec` and meta-blocks `mb` are opaque sorts read through
immutable projections (`pfast` is `Bool`-valued). The checked value
`chk v = if good v then v else bot` is a ghost *relation* `chk_is v w`
(a ghost *function* does not translate; see docs/dev/Spikes345.md). The
supermajority of fast path votes per proposer is recorded in an assembly row
`local_fast i p v` (`assemble_fast`); the direct nested guard
`∀ P, ∃ v q, … ∀ S, … ∃ F, …` makes `fast_finalize × agreement` time out
([04_nested_guard_timeout.lean](04_nested_guard_timeout.lean)). -/

veil module Spike4

type node
type nodeset
type proposer
type val
type pvec
type mb

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet

/-- `⊥`. -/
immutable individual bot : val
/-- Entry `P` of path-vote vector `F` is fast. -/
immutable function pfast : pvec → proposer → Bool
/-- The value of entry `P` of `F`. -/
immutable function pval : pvec → proposer → val
/-- The entries of a meta-block. -/
immutable function ent : mb → proposer → val
/-- The encoding check's verdict for `v`. -/
immutable relation good (v : val)

/-- `s` sent its path vote `F`. -/
relation msg_pathvote (s : node) (F : pvec)
/-- `i` holds `s`'s path vote `F`. -/
relation rcv_pathvote (i : node) (s : node) (F : pvec)
/-- `i` has assembled a supermajority of held path votes fast for `v` at `P`. -/
relation local_fast (i : node) (P : proposer) (v : val)
/-- `i` finalized `x`. -/
relation local_finalized (i : node) (x : mb)

#gen_state

/-- `⊥` passes the check. -/
assumption [good_bot] good bot
/-- Meta-blocks are extensional. -/
assumption [ent_ext] ∀ (x y : mb), (∀ (P : proposer), ent x P = ent y P) → x = y


/-- `w` is the checked value of `v`: `chk v = w`. -/
ghost relation chk_is (v : val) (w : val) := w = (if good v then v else bot)

after_init {
  msg_pathvote S F := false
  rcv_pathvote I S F := false
  local_fast I P V := false
  local_finalized I X := false
}

/-- `i` sends its one path vote. -/
action pathvote (i : node) (f : pvec) {
  require ¬ is_byz i
  require ∀ G, ¬ msg_pathvote i G
  msg_pathvote i f := true
}

/-- `i` receives a path vote from `s` (one per sender). -/
action recv_pathvote (i : node) (s : node) (f : pvec) {
  require ¬ is_byz i
  require is_byz s ∨ msg_pathvote s f
  require ∀ G, ¬ rcv_pathvote i s G
  rcv_pathvote i s f := true
}

/-- `i` records that a supermajority of its held path votes is fast for `v` at `p`. -/
action assemble_fast (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require ∃ q, nset.supermajority q ∧
    ∀ S, nset.member S q → ∃ F, rcv_pathvote i S F ∧ pfast F p = true ∧ pval F p = v
  local_fast i p v := true
}

/-- `i` finalizes `x` on the fast path: at every proposer the checked fast value. -/
action fast_finalize (i : node) (x : mb) {
  require ¬ is_byz i
  require ∀ X, ¬ local_finalized i X
  require ∀ P, ∃ v, local_fast i P v ∧ chk_is v (ent x P)
  local_finalized i x := true
}

/-- Agreement. -/
safety [agreement] ∀ (i i' : node) (x x' : mb),
  ¬ is_byz i ∧ ¬ is_byz i' ∧ local_finalized i x ∧ local_finalized i' x' → x = x'

/-- A held path vote from a correct sender was sent. -/
invariant [rcv_sent] ∀ (i s : node) (F : pvec),
  ¬ is_byz i ∧ ¬ is_byz s ∧ rcv_pathvote i s F → msg_pathvote s F

/-- A correct validator sends at most one path vote. -/
invariant [msg_once] ∀ (s : node) (F G : pvec),
  ¬ is_byz s ∧ msg_pathvote s F ∧ msg_pathvote s G → F = G

/-- An assembled fast value is backed by the sent path votes of a
supermajority's correct members. -/
invariant [fast_backed] ∀ (i : node) (P : proposer) (v : val),
  ¬ is_byz i ∧ local_fast i P v →
    ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q ∧ ¬ is_byz S →
      ∃ F, msg_pathvote S F ∧ pfast F P = true ∧ pval F P = v

/-- Correct validators assemble the same fast value at a proposer. -/
invariant [fast_unique] ∀ (i i' : node) (P : proposer) (v v' : val),
  ¬ is_byz i ∧ ¬ is_byz i' ∧ local_fast i P v ∧ local_fast i' P v' → v = v'

/-- A finalized block carries the checked assembled value at every proposer. -/
invariant [fin_fast] ∀ (i : node) (x : mb), ¬ is_byz i ∧ local_finalized i x →
  ∀ P, ∃ v, local_fast i P v ∧ chk_is v (ent x P)

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.report.slowVCsMinMs 0
set_option veil.gen.streamTheorems true
-- Default `true`; the same file is green with `false` (docs/dev/Spikes345.md).
set_option veil.smt.foldBoolAtoms true

#gen_spec

#check_invariants

#gen_theorems

#gen_composition Spike4

-- Non-vacuity: a fast finalization is reachable.
sat trace {
  pathvote
  recv_pathvote
  assemble_fast
  fast_finalize
  assert (∃ i x, local_finalized i x)
}

end Spike4


#print axioms Spike4.reachable_agreement
