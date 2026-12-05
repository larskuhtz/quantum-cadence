import Veil
import QuantumCadence.Tooling

/-! # Smoke — infrastructure check for the Veil toolchain

Not part of any protocol claim. A minimal Veil model — one sort, one
relation, two actions, one `safety`, one `invariant` — that exercises the
whole pipeline the real models will use: the in-file invariant sweep with
proof reconstruction on (`veil.smt.trust false`), theorem persistence
(`#gen_theorems`), the reachability certificate (`#gen_composition`), and
axiom pins over the result. A green build of this file means the solver,
its native plugins and the kernel-checked reconstruction all work. -/

veil module Smoke

/-- The participants. -/
type node

/-- `holds n`: node `n` holds the (single) token. -/
relation holds : node -> Bool

#gen_state

after_init {
  holds N := false
}

/-- Take the token, if nobody holds it. -/
action acquire (n : node) {
  require ∀ N, ¬ holds N
  holds n := true
}

/-- Give the token back. -/
action release (n : node) {
  require holds n
  holds n := false
}

/-- Mutual exclusion: at most one node holds the token. -/
safety [mutex] holds N ∧ holds M → N = M

/-- The same fact stated from one holder's point of view: no other node
holds the token alongside it. -/
invariant [sole_holder] holds N → ∀ M, M ≠ N → ¬ holds M

/- Proof reconstruction ON: every discharge is replayed and kernel-checked,
so the persisted theorems carry no trusted solver step. -/
set_option veil.smt.trust false

/- Dischargers keep their reconstructed witnesses and `#gen_theorems`
persists them incrementally. -/
set_option veil.gen.streamTheorems true

/- Proof cache (`.lake/build/veilcache/`): every hit is kernel-checked. -/
set_option veil.cache.proofs true

/- Solver budget, file-level before `#gen_spec`, which captures it. -/
set_option veil.smt.timeout 180

#gen_spec

#check_invariants

#gen_theorems

#gen_composition Smoke

end Smoke

/-! ## Axiom pins

The reachability certificate and its projection depend only on Lean's three
standard axioms: no `sorryAx`, no trusted solver step. -/

/-- info: 'Smoke.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Smoke.invariants_of_reachable

/-- info: 'Smoke.reachable_mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Smoke.reachable_mutex
