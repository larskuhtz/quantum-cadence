import Veil

/-! # Probe: a `Bool`-sorted relation argument (spike 2 side finding)

Not part of any claim. Variant: the base case: the once-guard reads the `Bool` argument. Report:
[Spikes12.md](../docs/dev/Spikes12.md). -/

veil module BoolArg

type node

/-- A row with a `Bool` argument. -/
relation r (n : node) (b : Bool)

#gen_state

after_init {
  r N B := false
}

/-- Set the `true` row of `n`, once. -/
action set_true (n : node) {
  require ∀ B, ¬ r n B
  r n true := true
}

/-- Only `true` rows. -/
invariant [only_true] ∀ (N : node) (B : Bool), r N B → B = true

/-- One row per node. -/
invariant [one_row] ∀ (N : node) (B B' : Bool), r N B → r N B' → B = B'

/-- Variant: no `Bool` equality, the two rows named. -/
invariant [one_row_lit] ∀ (N : node), r N true → r N false → False

/-- Variant: the equality as an equivalence of `= true` atoms. -/
invariant [one_row_iff] ∀ (N : node) (B B' : Bool), r N B → r N B' → (B = true ↔ B' = true)

/-- Variant: the `Bool` equality next to a `node` equality. -/
invariant [one_row_pair] ∀ (N N' : node) (B B' : Bool), r N B → r N' B' → N = N' → B = B' ∧ N = N'

set_option veil.smt.trust false
set_option veil.cache.proofs false
set_option veil.smt.timeout 180

#gen_spec

#check_invariants

end BoolArg
