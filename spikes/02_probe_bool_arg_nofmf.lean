import Veil

/-! # Probe: a `Bool`-sorted relation argument (spike 2 side finding)

Not part of any claim. Variant: the flag variant with `veil.smt.finiteModelFind false`. Report:
[Spikes12.md](../docs/dev/Spikes12.md). -/

veil module BoolArgNoFmf

type node

/-- A row with a `Bool` argument. -/
relation r (n : node) (b : Bool)
/-- `n` has set its row. -/
relation done (n : node)

#gen_state

after_init {
  r N B := false
  done N := false
}

/-- Set the `true` row of `n`, once. -/
action set_true (n : node) {
  require ¬ done n
  r n true := true
  done n := true
}

/-- Rows only for nodes that are done. -/
invariant [row_done] ∀ (N : node) (B : Bool), r N B → done N

/-- Only `true` rows. -/
invariant [only_true] ∀ (N : node) (B : Bool), r N B → B = true

/-- One row per node. -/
invariant [one_row] ∀ (N : node) (B B' : Bool), r N B → r N B' → B = B'

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180
set_option veil.smt.finiteModelFind false

#gen_spec

#check_invariants

end BoolArgNoFmf
