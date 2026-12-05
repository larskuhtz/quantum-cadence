import Veil

/-! # Spike 1 (b) — recorded assembly row

Not part of any claim. The model of
[01_nested_thresholds_a.lean](01_nested_thresholds_a.lean) with the nested
guard split: an extra action `assemble i p e q` checks the supermajority
for one proposer and records `local_echoq i p e`; `enter i x` requires
`∀ P, local_echoq i P (ent x P)`.

**This file is expected to fail in its present form**: `enter × agreement`
times out at the 180 s budget here (then its TR retry dies with
`failed to synthesize Nonempty proposer`), while semantically null edits of
the same model prove it in 2–110 s ([Spikes12.md](../docs/dev/Spikes12.md),
"Sensitivity"). It is kept as the record of that divergence;
[01_nested_thresholds_b2.lean](01_nested_thresholds_b2.lean) adds the one
helper invariant that removes it. Negative control
[01_nested_thresholds_b_negative.lean](01_nested_thresholds_b_negative.lean).
Report: [Spikes12.md](../docs/dev/Spikes12.md). -/

/-! ## (b) The recorded assembly row -/

veil module Assembly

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
/-- `i` has assembled a supermajority of held echoes of `e` for `p`. -/
relation local_echoq (i : node) (p : proposer) (e : entry)
/-- `i` entered (the next view) with guard `x`. -/
relation local_entered (i : node) (x : mb)

#gen_state

/-- Extensionality of the entry projection. -/
assumption [ent_ext] ∀ (X Y : mb), (∀ P, ent X P = ent Y P) → X = Y

after_init {
  msg_echo S P E := false
  rcv_echo I S P E := false
  local_echoq I P E := false
  local_entered I X := false
}

/-- A correct validator echoes one entry per proposer. -/
action echo (i : node) (p : proposer) (e : entry) {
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

/-- Record a supermajority `q` of held echoes of `e` for one proposer. -/
action assemble (i : node) (p : proposer) (e : entry) (q : nodeset) {
  require ¬ is_byz i
  require nset.supermajority q
  require ∀ S, nset.member S q → rcv_echo i S p e
  local_echoq i p e := true
}

/-- Enter with `x`: an assembled quorum for `ent x P` at every proposer. -/
action enter (i : node) (x : mb) {
  require ¬ is_byz i
  require ∀ P, local_echoq i P (ent x P)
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

/-- An assembled row is backed by a supermajority whose correct members
sent the echo. -/
invariant [echoq_backed]
  ∀ (I : node) (P : proposer) (E : entry),
    ¬ is_byz I → local_echoq I P E →
      ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → is_byz S ∨ msg_echo S P E

/-- Entry reads only assembled rows. -/
invariant [entered_assembled]
  ∀ (I : node) (X : mb) (P : proposer),
    ¬ is_byz I → local_entered I X → local_echoq I P (ent X P)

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

#gen_composition Assembly

end Assembly

/-- info: 'Assembly.reachable_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Assembly.reachable_agreement
