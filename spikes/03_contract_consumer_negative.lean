import Veil

/-! # Spike 3, negative controls

Expected to FAIL (counterexamples). Kept apart from
[03_contract_consumer.lean](03_contract_consumer.lean) so the positive file stays
green. Three variants of the same consumer:

* `Spike3NoObl` — the contract lacks `obligation`: `inclusion` must fail.
* `Spike3NoUna` — the contract lacks `unanimity`: `inclusion` must fail.
* `Spike3NoReach` — the consumer omits `invariant [fb_reachable]`: does the
  consumer get the contract state's reachability for free? -/

/-- Transition-system skeleton (a copy of Cadence's `TransitionSystemSafety`). -/
class ToyTSSafety (state : Type) where
  init : state → Prop
  step : state → state → Prop
  trans : state → state → Prop
  reachable : state → Prop
  step_trans : ∀ st st', step st st' → trans st st'
  reachable_init : ∀ st, init st → reachable st
  reachable_trans : ∀ st st', reachable st → trans st st' → reachable st'

/-- The toy fallback-consensus contract, first-order fragment. -/
class ToyFallbackNoObl (party proposer entry mb state : Type) (byz : party → Prop)
    extends ToyTSSafety state where
  ent : mb → proposer → entry
  allsafe : entry
  input : state → party → mb → state → Prop
  stop : state → party → state → Prop
  input_trans : ∀ st p x st', input st p x st' → trans st st'
  stop_trans : ∀ st p st', stop st p st' → trans st st'
  hasInput : state → party → mb → Prop
  stopped : state → party → Prop
  decided : state → party → mb → Prop
  hasInput_mono : ∀ st st' p x, trans st st' → hasInput st p x → hasInput st' p x
  stopped_mono : ∀ st st' p, trans st st' → stopped st p → stopped st' p
  decided_mono : ∀ st st' p x, trans st st' → decided st p x → decided st' p x
  input_effect : ∀ st p x st', input st p x st' → hasInput st' p x
  stop_effect : ∀ st p st', stop st p st' → stopped st' p
  hasInput_step_frame : ∀ st st' p x, step st st' → ¬ byz p →
    (hasInput st' p x ↔ hasInput st p x)
  init_decided : ∀ st p x, init st → ¬ decided st p x
  init_hasInput : ∀ st p x, init st → ¬ hasInput st p x
  init_stopped : ∀ st p, init st → ¬ stopped st p
  agreement : ∀ st, reachable st → ∀ p q x y,
    ¬ byz p → ¬ byz q → decided st p x → decided st q y → x = y
  unanimity : ∀ st, reachable st → ∀ p j v y, ¬ byz p → v ≠ allsafe →
    (∀ w x, ¬ byz w → hasInput st w x → ent x j = v) →
    decided st p y → ent y j ≠ allsafe

veil module Spike3NoObl

type node
type nodeset
type proposer
type entry
type mb
type fbstate

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
instantiate fb : ToyFallbackNoObl node proposer entry mb fbstate (fun n => nset.is_byz n)

/-- The fallback consensus's initial state. -/
immutable individual fb_init : fbstate
/-- The entry that replaces `allsafe` in a fallback output. -/
immutable individual dflt : entry

/-- The abstract fallback-consensus state. -/
individual fb_st : fbstate
/-- `i` has given its input. -/
relation local_input (i : node)
/-- `i` has finalized `x`. -/
relation local_finalized (i : node) (x : mb)

#gen_state

/-- The fallback starts in an initial state of its contract. -/
assumption [fb_init_ok] fb.init fb_init
/-- The default entry is not `allsafe`. -/
assumption [dflt_ne] dflt ≠ fb.allsafe
/-- Meta-blocks are extensional in their entries. -/
assumption [ent_ext] ∀ (x y : mb), (∀ (P : proposer), fb.ent x P = fb.ent y P) → x = y

/-- `x` is `y` with `allsafe` replaced by `dflt`. -/
ghost relation stripped (y : mb) (x : mb) :=
  ∀ (P : proposer), (fb.ent y P = fb.allsafe → fb.ent x P = dflt) ∧
    (fb.ent y P ≠ fb.allsafe → fb.ent x P = fb.ent y P)

after_init {
  fb_st := fb_init
  local_input I := false
  local_finalized I X := false
}

/-- An internal step of the fallback consensus (successor as a parameter). -/
action fb_step (nxt : fbstate) {
  require fb.step fb_st nxt
  fb_st := nxt
}

/-- `i` inputs `a`; the successor is chosen in the body. -/
action adopt_input (i : node) (a : mb) {
  require ¬ is_byz i
  require ¬ local_input i
  let nxt :| fb.input fb_st i a nxt
  local_input i := true
  fb_st := nxt
}

/-- `i` finalizes the stripped fallback output. -/
action fallback_finalize (i : node) (y : mb) (x : mb) {
  require ¬ is_byz i
  require ∀ X, ¬ local_finalized i X
  require fb.decided fb_st i y
  require stripped y x
  local_finalized i x := true
}

/-- `i` stops the fallback; the successor is chosen in the body. -/
action halt (i : node) {
  require ¬ is_byz i
  let nxt :| fb.stop fb_st i nxt
  fb_st := nxt
}

/-- Agreement of finalized blocks. -/
safety [agreement] ∀ (i i' : node) (x x' : mb),
  ¬ is_byz i ∧ ¬ is_byz i' ∧ local_finalized i x ∧ local_finalized i' x' → x = x'

/-- Toy inclusion: unanimous correct inputs at `j` are in every finalized block. -/
safety [inclusion] ∀ (i : node) (j : proposer) (v : entry) (x : mb),
  ¬ is_byz i ∧ v ≠ fb.allsafe ∧
  (∀ (w : node) (a : mb), ¬ is_byz w ∧ fb.hasInput fb_st w a → fb.ent a j = v) ∧
  local_finalized i x → fb.ent x j = v

/-- The contract state is reachable. -/
invariant [fb_reachable] fb.reachable fb_st

/-- A finalized block is the stripped form of a current fallback decision. -/
invariant [finalized_decided] ∀ (i : node) (x : mb),
  ¬ is_byz i ∧ local_finalized i x → ∃ (y : mb), fb.decided fb_st i y ∧ stripped y x

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.report.slowVCsMinMs 0

#gen_spec

#check_invariants

end Spike3NoObl

/-- The toy fallback-consensus contract, first-order fragment. -/
class ToyFallbackNoUna (party proposer entry mb state : Type) (byz : party → Prop)
    extends ToyTSSafety state where
  ent : mb → proposer → entry
  allsafe : entry
  input : state → party → mb → state → Prop
  stop : state → party → state → Prop
  input_trans : ∀ st p x st', input st p x st' → trans st st'
  stop_trans : ∀ st p st', stop st p st' → trans st st'
  hasInput : state → party → mb → Prop
  stopped : state → party → Prop
  decided : state → party → mb → Prop
  hasInput_mono : ∀ st st' p x, trans st st' → hasInput st p x → hasInput st' p x
  stopped_mono : ∀ st st' p, trans st st' → stopped st p → stopped st' p
  decided_mono : ∀ st st' p x, trans st st' → decided st p x → decided st' p x
  input_effect : ∀ st p x st', input st p x st' → hasInput st' p x
  stop_effect : ∀ st p st', stop st p st' → stopped st' p
  hasInput_step_frame : ∀ st st' p x, step st st' → ¬ byz p →
    (hasInput st' p x ↔ hasInput st p x)
  init_decided : ∀ st p x, init st → ¬ decided st p x
  init_hasInput : ∀ st p x, init st → ¬ hasInput st p x
  init_stopped : ∀ st p, init st → ¬ stopped st p
  agreement : ∀ st, reachable st → ∀ p q x y,
    ¬ byz p → ¬ byz q → decided st p x → decided st q y → x = y
  obligation : ∀ st, reachable st → ∀ p j y, ¬ byz p →
    decided st p y → ent y j ≠ allsafe →
    ∃ w x, ¬ byz w ∧ hasInput st w x ∧ ent x j = ent y j

veil module Spike3NoUna

type node
type nodeset
type proposer
type entry
type mb
type fbstate

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
instantiate fb : ToyFallbackNoUna node proposer entry mb fbstate (fun n => nset.is_byz n)

/-- The fallback consensus's initial state. -/
immutable individual fb_init : fbstate
/-- The entry that replaces `allsafe` in a fallback output. -/
immutable individual dflt : entry

/-- The abstract fallback-consensus state. -/
individual fb_st : fbstate
/-- `i` has given its input. -/
relation local_input (i : node)
/-- `i` has finalized `x`. -/
relation local_finalized (i : node) (x : mb)

#gen_state

/-- The fallback starts in an initial state of its contract. -/
assumption [fb_init_ok] fb.init fb_init
/-- The default entry is not `allsafe`. -/
assumption [dflt_ne] dflt ≠ fb.allsafe
/-- Meta-blocks are extensional in their entries. -/
assumption [ent_ext] ∀ (x y : mb), (∀ (P : proposer), fb.ent x P = fb.ent y P) → x = y

/-- `x` is `y` with `allsafe` replaced by `dflt`. -/
ghost relation stripped (y : mb) (x : mb) :=
  ∀ (P : proposer), (fb.ent y P = fb.allsafe → fb.ent x P = dflt) ∧
    (fb.ent y P ≠ fb.allsafe → fb.ent x P = fb.ent y P)

after_init {
  fb_st := fb_init
  local_input I := false
  local_finalized I X := false
}

/-- An internal step of the fallback consensus (successor as a parameter). -/
action fb_step (nxt : fbstate) {
  require fb.step fb_st nxt
  fb_st := nxt
}

/-- `i` inputs `a`; the successor is chosen in the body. -/
action adopt_input (i : node) (a : mb) {
  require ¬ is_byz i
  require ¬ local_input i
  let nxt :| fb.input fb_st i a nxt
  local_input i := true
  fb_st := nxt
}

/-- `i` finalizes the stripped fallback output. -/
action fallback_finalize (i : node) (y : mb) (x : mb) {
  require ¬ is_byz i
  require ∀ X, ¬ local_finalized i X
  require fb.decided fb_st i y
  require stripped y x
  local_finalized i x := true
}

/-- `i` stops the fallback; the successor is chosen in the body. -/
action halt (i : node) {
  require ¬ is_byz i
  let nxt :| fb.stop fb_st i nxt
  fb_st := nxt
}

/-- Agreement of finalized blocks. -/
safety [agreement] ∀ (i i' : node) (x x' : mb),
  ¬ is_byz i ∧ ¬ is_byz i' ∧ local_finalized i x ∧ local_finalized i' x' → x = x'

/-- Toy inclusion: unanimous correct inputs at `j` are in every finalized block. -/
safety [inclusion] ∀ (i : node) (j : proposer) (v : entry) (x : mb),
  ¬ is_byz i ∧ v ≠ fb.allsafe ∧
  (∀ (w : node) (a : mb), ¬ is_byz w ∧ fb.hasInput fb_st w a → fb.ent a j = v) ∧
  local_finalized i x → fb.ent x j = v

/-- The contract state is reachable. -/
invariant [fb_reachable] fb.reachable fb_st

/-- A finalized block is the stripped form of a current fallback decision. -/
invariant [finalized_decided] ∀ (i : node) (x : mb),
  ¬ is_byz i ∧ local_finalized i x → ∃ (y : mb), fb.decided fb_st i y ∧ stripped y x

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.report.slowVCsMinMs 0

#gen_spec

#check_invariants

end Spike3NoUna

/-- The toy fallback-consensus contract, first-order fragment. -/
class ToyFallbackFull (party proposer entry mb state : Type) (byz : party → Prop)
    extends ToyTSSafety state where
  ent : mb → proposer → entry
  allsafe : entry
  input : state → party → mb → state → Prop
  stop : state → party → state → Prop
  input_trans : ∀ st p x st', input st p x st' → trans st st'
  stop_trans : ∀ st p st', stop st p st' → trans st st'
  hasInput : state → party → mb → Prop
  stopped : state → party → Prop
  decided : state → party → mb → Prop
  hasInput_mono : ∀ st st' p x, trans st st' → hasInput st p x → hasInput st' p x
  stopped_mono : ∀ st st' p, trans st st' → stopped st p → stopped st' p
  decided_mono : ∀ st st' p x, trans st st' → decided st p x → decided st' p x
  input_effect : ∀ st p x st', input st p x st' → hasInput st' p x
  stop_effect : ∀ st p st', stop st p st' → stopped st' p
  hasInput_step_frame : ∀ st st' p x, step st st' → ¬ byz p →
    (hasInput st' p x ↔ hasInput st p x)
  init_decided : ∀ st p x, init st → ¬ decided st p x
  init_hasInput : ∀ st p x, init st → ¬ hasInput st p x
  init_stopped : ∀ st p, init st → ¬ stopped st p
  agreement : ∀ st, reachable st → ∀ p q x y,
    ¬ byz p → ¬ byz q → decided st p x → decided st q y → x = y
  unanimity : ∀ st, reachable st → ∀ p j v y, ¬ byz p → v ≠ allsafe →
    (∀ w x, ¬ byz w → hasInput st w x → ent x j = v) →
    decided st p y → ent y j ≠ allsafe
  obligation : ∀ st, reachable st → ∀ p j y, ¬ byz p →
    decided st p y → ent y j ≠ allsafe →
    ∃ w x, ¬ byz w ∧ hasInput st w x ∧ ent x j = ent y j

veil module Spike3NoReach

type node
type nodeset
type proposer
type entry
type mb
type fbstate

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
instantiate fb : ToyFallbackFull node proposer entry mb fbstate (fun n => nset.is_byz n)

/-- The fallback consensus's initial state. -/
immutable individual fb_init : fbstate
/-- The entry that replaces `allsafe` in a fallback output. -/
immutable individual dflt : entry

/-- The abstract fallback-consensus state. -/
individual fb_st : fbstate
/-- `i` has given its input. -/
relation local_input (i : node)
/-- `i` has finalized `x`. -/
relation local_finalized (i : node) (x : mb)

#gen_state

/-- The fallback starts in an initial state of its contract. -/
assumption [fb_init_ok] fb.init fb_init
/-- The default entry is not `allsafe`. -/
assumption [dflt_ne] dflt ≠ fb.allsafe
/-- Meta-blocks are extensional in their entries. -/
assumption [ent_ext] ∀ (x y : mb), (∀ (P : proposer), fb.ent x P = fb.ent y P) → x = y

/-- `x` is `y` with `allsafe` replaced by `dflt`. -/
ghost relation stripped (y : mb) (x : mb) :=
  ∀ (P : proposer), (fb.ent y P = fb.allsafe → fb.ent x P = dflt) ∧
    (fb.ent y P ≠ fb.allsafe → fb.ent x P = fb.ent y P)

after_init {
  fb_st := fb_init
  local_input I := false
  local_finalized I X := false
}

/-- An internal step of the fallback consensus (successor as a parameter). -/
action fb_step (nxt : fbstate) {
  require fb.step fb_st nxt
  fb_st := nxt
}

/-- `i` inputs `a`; the successor is chosen in the body. -/
action adopt_input (i : node) (a : mb) {
  require ¬ is_byz i
  require ¬ local_input i
  let nxt :| fb.input fb_st i a nxt
  local_input i := true
  fb_st := nxt
}

/-- `i` finalizes the stripped fallback output. -/
action fallback_finalize (i : node) (y : mb) (x : mb) {
  require ¬ is_byz i
  require ∀ X, ¬ local_finalized i X
  require fb.decided fb_st i y
  require stripped y x
  local_finalized i x := true
}

/-- `i` stops the fallback; the successor is chosen in the body. -/
action halt (i : node) {
  require ¬ is_byz i
  let nxt :| fb.stop fb_st i nxt
  fb_st := nxt
}

/-- Agreement of finalized blocks. -/
safety [agreement] ∀ (i i' : node) (x x' : mb),
  ¬ is_byz i ∧ ¬ is_byz i' ∧ local_finalized i x ∧ local_finalized i' x' → x = x'

/-- Toy inclusion: unanimous correct inputs at `j` are in every finalized block. -/
safety [inclusion] ∀ (i : node) (j : proposer) (v : entry) (x : mb),
  ¬ is_byz i ∧ v ≠ fb.allsafe ∧
  (∀ (w : node) (a : mb), ¬ is_byz w ∧ fb.hasInput fb_st w a → fb.ent a j = v) ∧
  local_finalized i x → fb.ent x j = v

/-- A finalized block is the stripped form of a current fallback decision. -/
invariant [finalized_decided] ∀ (i : node) (x : mb),
  ¬ is_byz i ∧ local_finalized i x → ∃ (y : mb), fb.decided fb_st i y ∧ stripped y x

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.report.slowVCsMinMs 0

#gen_spec

#check_invariants

end Spike3NoReach

