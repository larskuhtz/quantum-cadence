import Veil

/-! # Locality checker — the accepted example

Test input for [locality.py](../../scripts/locality.py), not part of any
claim. A small Veil module in the shape of the Quantum Chorus model
([Design.md](../../docs/Design.md) §5) that uses every construct the checker
understands and obeys every rule of Design §3.2: handlers with quorum guards
over their received rows, receive actions (one of them for a
proposer-indexed message, rule L6), the environment actions `tick`,
`expire_timer` and `crash`, the sub-protocol step, a ghost relation over the
actor's own rows, auxiliary writes (one bulk), contract inputs and outputs,
`let`, `if`/`else`. `scripts/locality-test.sh` requires the checker to accept
it; it also compiles. -/

namespace LocalitySpike

/-- A toy stand-in for the contract `FallbackConsensusSafety` (Design §4.1),
under its name, so that the checker reads its operations by their roles:
only the operations, none of the properties. -/
class FallbackConsensusSafety (party mb state : Type) where
  input : state → party → mb → state → Prop
  stop : state → party → state → Prop
  step : state → state → Prop
  hasInput : state → party → mb → Prop
  stopped : state → party → Prop
  decided : state → party → mb → Prop

end LocalitySpike

open LocalitySpike

veil module LocalityGood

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

/-- The validator that is proposer `p` (rule L6). -/
immutable function pnode : proposer → node
/-- The dissemination deadline `D`. -/
immutable individual t_dead : time
/-- The fallback consensus's initial state. -/
immutable individual fb_init : fbstate

/-- Proposer `p` sent `r` its chunk under root `v` (sender `pnode p`). -/
relation msg_chunk (p : proposer) (r : node) (v : val)
/-- `s` sent its vote for `x`. -/
relation msg_vote (s : node) (x : mb)
/-- `s` sent `Finalized x`. -/
relation msg_finalized (s : node) (x : mb)
/-- `i` holds `s`'s vote for `x`. -/
relation rcv_vote (i : node) (s : node) (x : mb)
/-- `i` holds `s`'s `Finalized x`. -/
relation rcv_finalized (i : node) (s : node) (x : mb)
/-- `i` holds the chunk of `p` under root `v`. -/
relation rcv_chunk (i : node) (p : proposer) (v : val)
/-- `i` takes part. -/
relation local_participating (i : node)
/-- `i` has given its input to the fallback consensus. -/
relation local_input (i : node)
/-- `i` has finalized `x`. -/
relation local_finalized (i : node) (x : mb)
/-- `i` has halted. -/
relation local_halted (i : node)
/-- Global time. -/
individual now : time
/-- `i`'s view timer has expired. -/
relation env_timer (i : node)
/-- The fallback consensus's state. -/
individual fb_st : fbstate
/-- Auxiliary: the votes `i` held when it input (read by no action). -/
relation aux_seen (i : node) (s : node) (x : mb)
/-- Auxiliary: `i` finalized on the fallback path. -/
relation aux_fin_fallback (i : node)

#gen_state

/-- A supermajority of the votes `i` holds name `x`: derived from `i`'s own
received rows. -/
ghost relation vote_quorum (i : node) (x : mb) :=
  ∃ q, nset.supermajority q ∧ ∀ s, nset.member s q → rcv_vote i s x

after_init {
  msg_chunk P R V := false
  msg_vote S X := false
  msg_finalized S X := false
  rcv_vote I S X := false
  rcv_finalized I S X := false
  rcv_chunk I P V := false
  local_participating I := false
  local_input I := false
  local_finalized I X := false
  local_halted I := false
  now := t_dead
  env_timer I := false
  fb_st := fb_init
  aux_seen I S X := false
  aux_fin_fallback I := false
}

/-! ## Environment -/

/-- Time advances. -/
action tick (t : time) {
  require time_ord.le now t
  now := t
}

/-- `i`'s timer expires. -/
action expire_timer (i : node) {
  env_timer i := true
}

/-- `i` crashes: its received rows are erased. -/
action crash (i : node) {
  rcv_vote i S X := false
  rcv_finalized i S X := false
}

/-- An internal step of the fallback consensus. -/
action fb_step (nxt : fbstate) {
  require fb.step fb_st nxt
  fb_st := nxt
}

/-! ## Handlers -/

/-- A proposer starts and disseminates its chunks (rule L6). -/
action propose (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require pnode p = i
  require ¬ local_participating i
  require ¬ ∃ R w, msg_chunk p R w
  local_participating i := true
  msg_chunk p R v := true
}

/-- `i` receives `p`'s chunk (rule L6: the sender is `pnode p`). -/
action recv_chunk (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require is_byz (pnode p) ∨ msg_chunk p i v
  require ∀ w, ¬ rcv_chunk i p w
  require time_ord.le now t_dead
  rcv_chunk i p v := true
}

/-- `i` votes once. -/
action vote (i : node) (x : mb) {
  require ¬ is_byz i ∧ local_participating i ∧ ¬ local_halted i
  require ∀ y, ¬ msg_vote i y
  msg_vote i x := true
}

/-- `i` receives `s`'s vote. -/
action recv_vote (i : node) (s : node) (x : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_vote s x
  require ∀ y, ¬ rcv_vote i s y
  rcv_vote i s x := true
}

/-- `i` inputs `x` to the fallback consensus once it holds a vote quorum for
it or its timer expired; it snapshots the votes it held. -/
action adopt_input (i : node) (x : mb) {
  require ¬ is_byz i
  require ¬ local_input i
  require vote_quorum i x ∨ env_timer i
  let nxt :| fb.input fb_st i x nxt
  local_input i := true
  aux_seen i S Y := rcv_vote i S Y
  fb_st := nxt
}

/-- `i` finalizes the fallback consensus's output. -/
action fallback_finalize (i : node) (x : mb) {
  require ¬ is_byz i
  require fb.decided fb_st i x
  require ∀ y, ¬ local_finalized i y
  local_finalized i x := true
  msg_finalized i x := true
  aux_fin_fallback i := true
}

/-- `i` receives `s`'s `Finalized x`. -/
action recv_finalized (i : node) (s : node) (x : mb) {
  require ¬ is_byz i
  require is_byz s ∨ msg_finalized s x
  require ∀ y, ¬ rcv_finalized i s y
  rcv_finalized i s x := true
}

/-- `i` halts on a supermajority of `Finalized x`, finalizing `x` first if it
has not, and stops the fallback consensus. -/
action halt (i : node) (x : mb) {
  require ¬ is_byz i
  require ¬ local_halted i
  require ∃ q, nset.supermajority q ∧ ∀ s, nset.member s q → rcv_finalized i s x
  let done := local_finalized i x
  if ¬ done then
    local_finalized i x := true
    msg_finalized i x := true
  else
    pure ()
  local_halted i := true
  let nxt :| fb.stop fb_st i nxt
  fb_st := nxt
}

/-- Sent `Finalized` messages of correct validators are backed by their own
finalization. -/
safety [finalized_sent] msg_finalized N X ∧ ¬ is_byz N → local_finalized N X

#gen_spec

end LocalityGood
