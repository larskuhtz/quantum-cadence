import Veil

/-! # Spike 1 (a) — nested threshold guard

Not part of any claim. Design §9, item 1. A one-view sibling of Coda's
echo/enter rule (Design §6.3, `enter_next`): validators echo one entry per
proposer, receive echoes (rule L2), and enter with a meta-block `x` once,
for every proposer `P`, a supermajority of held echoes names `ent x P`.
Safety: two correct validators that enter, enter with the same `x`.

Encoding (a): the nested guard `∀ P, ∃ Q, supermajority Q ∧ ∀ S, …` written
directly in `enter`. The entry invariant is stated over the *sent* echoes.
Siblings: [01_nested_thresholds_a2.lean](01_nested_thresholds_a2.lean)
(same guard, entry invariant over the held echoes),
[01_nested_thresholds_b.lean](01_nested_thresholds_b.lean) (assembly row),
negative control
[01_nested_thresholds_a_negative.lean](01_nested_thresholds_a_negative.lean).
Report: [Spikes12.md](../docs/dev/Spikes12.md). -/

/-! ## (a) The nested guard -/

veil module NestedGuardD

type node
type nodeset
type proposer
type entry
/-- A meta-block, read through its entries. -/
type mb

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet

/-- The entry of a meta-block at a proposer. -/
immutable function ent : mb → proposer → entry

/-- `s` sent an echo of `e` for proposer `p`. -/
relation msg_echo (s : node) (p : proposer) (e : entry)
/-- `i` holds `s`'s echo of `e` for `p`. -/
relation rcv_echo (i : node) (s : node) (p : proposer) (e : entry)
/-- `i` entered (the next view) with guard `x`. -/
relation local_entered (i : node) (x : mb)

#gen_state

/-- Extensionality of the entry projection. -/
assumption [ent_ext] ∀ (X Y : mb), (∀ P, ent X P = ent Y P) → X = Y

after_init {
  msg_echo S P E := false
  rcv_echo I S P E := false
  local_entered I X := false
}

/-- A correct validator echoes one entry per proposer. -/
action echo (i : node) (p : proposer) (e : entry) {
  require ¬ is_byz i
  require ¬ is_byz i
  require ∀ E, ¬ msg_echo i p E
  msg_echo i p e := true
}

/-- Reception (L2): one echo per sender and proposer. -/
action recv_echo (i : node) (s : node) (p : proposer) (e : entry) {
  require ¬ is_byz i
  require is_byz s ∨ msg_echo s p e
  require ∀ E, ¬ rcv_echo i s p E
  rcv_echo i s p e := true
}

/-- Enter with `x`: for every proposer, a supermajority of held echoes for
`ent x P` — the nested guard. -/
action enter (i : node) (x : mb) {
  require ¬ is_byz i
  require ∀ P, ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → rcv_echo i S P (ent x P)
  local_entered i x := true
}

/-- Two correct validators that enter, enter with the same meta-block. -/
safety [agreement]
  ∀ (I J : node) (X Y : mb),
    ¬ is_byz I → ¬ is_byz J → local_entered I X → local_entered J Y → X = Y

/-- A correct validator echoes at most one entry per proposer. -/
invariant [one_echo]
  ∀ (S : node) (P : proposer) (E E' : entry),
    ¬ is_byz S → msg_echo S P E → msg_echo S P E' → E = E'

/-- An echo held by a correct validator from a correct sender was sent. -/
invariant [rcv_echo_backed]
  ∀ (I S : node) (P : proposer) (E : entry),
    ¬ is_byz I → ¬ is_byz S → rcv_echo I S P E → msg_echo S P E

/-- Entry is backed, per proposer, by a supermajority whose correct members
sent the entry's echo. -/
invariant [entered_backed]
  ∀ (I : node) (X : mb) (P : proposer),
    ¬ is_byz I → local_entered I X →
      ∃ Q, nset.supermajority Q ∧
        ∀ S, nset.member S Q → is_byz S ∨ msg_echo S P (ent X P)

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.report.slowVCsMinMs 0
set_option veil.report.slowVCs 50
set_option veil.report.cheapRung true
set_option veil.gen.streamTheorems true

#gen_spec

#check_invariants

#gen_theorems

#gen_composition NestedGuardD

end NestedGuardD

/-- info: 'NestedGuardD.reachable_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NestedGuardD.reachable_agreement
