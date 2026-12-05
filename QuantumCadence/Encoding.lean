import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-! # Encoding — the decode check is one verdict per root

The Quantum Chorus model treats the proposal encoding abstractly: it has one
immutable verdict `good v` per Merkle root `v`, and the checked value
`chk v := if good v then v else bot` ([Design.md](../docs/Design.md) §5.1).
The protocol itself runs the check on chunks. A validator holding `f+1`
validated chunks under a root decodes a proposal from them, re-encodes it,
and keeps the root only if the recomputed root equals it: for a fallback
entry, Algorithm 1, line 51 (`ln:qv:decode`); for adoption off a fast entry,
Algorithm 1, line 26 (`ln:qv:adoptcheck`); before a speculative and a
fast-path finalization, Algorithm 1, line 60 (`ln:qv:speccheck`) and
Algorithm 1, line 64 (`ln:qv:fastcheck`). Different validators hold
different chunks. The model is faithful only if the outcome does not depend
on which chunks are used. The paper states it in one sentence (Section 4.1
(`sec:qv:description`), finalizing on the fast path): "a valid encoding
decodes to the same proposal from any `f+1` of its symbols, and an invalid
one never re-encodes to the root, whichever symbols are used". Appendix A
(`app:slot`) relies on it where it defines the checked value.

This file proves that sentence from two primitive classes, stated at the
abstraction of Section 4.1 (`sec:qv:description`), Setting: "Proposals are
encoded with an erasure code, any `f+1` of whose `n` symbols suffice to
decode, and committed to with Merkle trees over the hash function."

* `ErasureCode`: any `f+1` symbols of a codeword, at distinct positions,
  decode to its proposal.
* `VectorCommitment`: the Merkle tree. Honest proofs verify; and under one
  root, at one position, at most one symbol verifies (`binding`, the
  idealized collision-resistant hash of Section 3 (`sec:model`)).

What a reader has to check: the two classes, `Chunks.Validated`,
`Chunks.Distinct`, `check`, `good`, and the statements of the theorems in
§3. The model instances in §4 show the two classes are not contradictory.

The theorem needs one hypothesis the paper's sentence leaves implicit: the
`f+1` chunks sit at **distinct positions** (`Chunks.Distinct`). Algorithm 1
provides it when a chunk is validated at its sender's position: a validator
accepts its own chunk only if "`π` proves that `c` is the `i`-th symbol"
(Algorithm 1, line 37 (`ln:qv:chunk`)), and a vote carries "`p_r`'s symbol
with a valid Merkle proof" (Algorithm 1, line 15 (`ln:qv:allornothing`)), so
`f+1` votes from different validators carry symbols at `f+1` different
positions. A Merkle proof that does not fix the position would not suffice:
two chunks could then be the same symbol twice. -/

namespace QuantumCadence.Encoding

/-! ## 1. The two primitives -/

/-- An erasure code for `n` validators with threshold `f+1`. `encode P` is
the codeword of proposal `P`, one symbol per validator (Algorithm 1, line 36
(`ln:qv:disseminate`): "Encode the proposal into `n` erasure-coded symbols").
`decode pos sym` decodes from `f+1` symbols, the `k`-th being `sym k` at
position `pos k`; it returns `none` if decoding fails. On symbols that are not
taken from one codeword nothing is assumed: it may fail or return any
proposal. -/
structure ErasureCode (n f : ℕ) (proposal symbol : Type) where
  /-- The `n` symbols of a proposal. -/
  encode : proposal → (Fin n → symbol)
  /-- Decoding from `f+1` positioned symbols; `none` when it fails. -/
  decode : (Fin (f+1) → Fin n) → (Fin (f+1) → symbol) → Option proposal
  /-- "Any `f+1` of whose `n` symbols suffice to decode": `f+1` symbols of
  the codeword of `P`, at distinct positions, decode to `P`. -/
  decode_encode : ∀ (P : proposal) (pos : Fin (f+1) → Fin n),
    Function.Injective pos → decode pos (fun k => encode P (pos k)) = some P

/-- A vector commitment over `n` symbols: the Merkle tree. `root w` is the
root of the tree over the vector `w`, `prove w i` the Merkle proof of its
`i`-th symbol, and `verify r i s π` holds when `π` proves that `s` is the
`i`-th symbol under the root `r`. -/
structure VectorCommitment (n : ℕ) (symbol rt proof : Type) where
  /-- The Merkle root of a vector of `n` symbols. -/
  root : (Fin n → symbol) → rt
  /-- The Merkle proof of the `i`-th symbol of a vector. -/
  prove : (Fin n → symbol) → Fin n → proof
  /-- `π` proves that `s` is the `i`-th symbol under the root `r`. -/
  verify : rt → Fin n → symbol → proof → Prop
  /-- Completeness: the honest proof of each symbol of `w` verifies under the
  root of `w`. -/
  complete : ∀ (w : Fin n → symbol) (i : Fin n), verify (root w) i (w i) (prove w i)
  /-- Binding: under one root, at one position, at most one symbol verifies.
  **This is where the cryptographic assumption enters.** The paper's model
  assumes "a collision-resistant hash function" (Section 3 (`sec:model`));
  two different symbols verifying at one position under one Merkle root would
  exhibit a hash collision. Stating it as an exact law, rather than as "hard
  to violate", is the usual symbolic idealization of a collision-resistant
  hash. It is a law of this structure, not an axiom of the development: §4
  gives a commitment that satisfies it. -/
  binding : ∀ (r : rt) (i : Fin n) (s s' : symbol) (π π' : proof),
    verify r i s π → verify r i s' π' → s = s'

variable {n f : ℕ} {proposal symbol rt proof : Type}

/-! ## 2. Chunks, the check, the verdict -/

/-- `f+1` chunks a validator holds for one proposer: the `k`-th is the symbol
`sym k`, claimed to sit at position `pos k`, with the Merkle proof `prf k`. -/
structure Chunks (n f : ℕ) (symbol proof : Type) where
  /-- The position (validator index) of each chunk. -/
  pos : Fin (f+1) → Fin n
  /-- The symbol of each chunk. -/
  sym : Fin (f+1) → symbol
  /-- The Merkle proof of each chunk. -/
  prf : Fin (f+1) → proof

/-- The chunks are validated under the root `r`: each chunk's Merkle proof
verifies its symbol at its position under `r`. -/
def Chunks.Validated (M : VectorCommitment n symbol rt proof) (r : rt)
    (C : Chunks n f symbol proof) : Prop :=
  ∀ k, M.verify r (C.pos k) (C.sym k) (C.prf k)

/-- The chunks sit at `f+1` distinct positions (they come from `f+1`
different validators, each chunk at its sender's position). -/
def Chunks.Distinct (C : Chunks n f symbol proof) : Prop :=
  Function.Injective C.pos

/-- The decode check of Algorithm 1, line 51 (`ln:qv:decode`), as the paper
runs it on the chunks under a root `r`: decode the proposal from the chunks,
re-encode it, and compare the recomputed root with `r`. The result is
`some P`, the rebuilt proposal, if the roots match, and `none` (the root is
replaced by `⊥`) if decoding fails or the roots differ. -/
def check [DecidableEq rt] (E : ErasureCode n f proposal symbol)
    (M : VectorCommitment n symbol rt proof) (r : rt)
    (C : Chunks n f symbol proof) : Option proposal :=
  match E.decode C.pos C.sym with
  | some P => if M.root (E.encode P) = r then some P else none
  | none => none

/-- The verdict the model calls `good r`: `r` is the Merkle root of the
encoding of some proposal, that is, `r` commits to a valid encoding. -/
def good (E : ErasureCode n f proposal symbol)
    (M : VectorCommitment n symbol rt proof) (r : rt) : Prop :=
  ∃ P, M.root (E.encode P) = r

/-- The validator's result for a root `r` (Algorithm 1, line 64
(`ln:qv:fastcheck`)): `r` itself if the check succeeds, `⊥` (here `none`)
if it fails. -/
def checkedRoot [DecidableEq rt] (E : ErasureCode n f proposal symbol)
    (M : VectorCommitment n symbol rt proof) (r : rt)
    (C : Chunks n f symbol proof) : Option rt :=
  if (check E M r C).isSome then some r else none

/-! ## 3. The theorems -/

section Theorems

variable (E : ErasureCode n f proposal symbol) (M : VectorCommitment n symbol rt proof)

/-- A validated symbol under the root of a codeword is that codeword's
symbol (binding against completeness). -/
theorem symbol_of_verify {P : proposal} {r : rt} {i : Fin n} {s : symbol} {π : proof}
    (hP : M.root (E.encode P) = r) (h : M.verify r i s π) : s = E.encode P i := by
  subst hP
  exact M.binding _ i s _ π _ h (M.complete _ i)

/-- "Valid encoding": a root is good exactly when the vector it commits to is
a codeword. -/
theorem good_iff_codeword (w : Fin n → symbol) :
    good E M (M.root w) ↔ ∃ P, E.encode P = w := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, funext fun i => (symbol_of_verify E M hP (M.complete w i)).symm⟩
  · rintro ⟨P, rfl⟩
    exact ⟨P, rfl⟩

/-- **Main theorem.** On `f+1` chunks at distinct positions, validated under
the root `r`, the check returns the proposal `P` exactly when `r` is the root
of the encoding of `P`. -/
theorem check_eq_some_iff [DecidableEq rt] {r : rt} {C : Chunks n f symbol proof}
    (hd : C.Distinct) (hv : C.Validated M r) (P : proposal) :
    check E M r C = some P ↔ M.root (E.encode P) = r := by
  constructor
  · intro h
    unfold check at h
    cases hdec : E.decode C.pos C.sym with
    | none => simp [hdec] at h
    | some Q =>
      simp only [hdec] at h
      split_ifs at h with hQ
      · cases h; exact hQ
  · intro hP
    have hsym : C.sym = fun k => E.encode P (C.pos k) :=
      funext fun k => symbol_of_verify E M hP (hv k)
    unfold check
    rw [hsym, E.decode_encode P C.pos hd]
    simp [hP]

/-- **Main theorem, the verdict.** On `f+1` chunks at distinct positions,
validated under the root `r`, the check succeeds exactly when `r` is good. -/
theorem check_succeeds_iff_good [DecidableEq rt] {r : rt} {C : Chunks n f symbol proof}
    (hd : C.Distinct) (hv : C.Validated M r) :
    (∃ P, check E M r C = some P) ↔ good E M r := by
  simp only [check_eq_some_iff E M hd hv, good]

/-- **Main theorem, the proposal.** When the check succeeds, the proposal it
rebuilds is the only proposal whose encoding has the root `r`. -/
theorem check_unique [DecidableEq rt] {r : rt} {C : Chunks n f symbol proof}
    (hd : C.Distinct) (hv : C.Validated M r) {P Q : proposal}
    (hP : check E M r C = some P) (hQ : M.root (E.encode Q) = r) : Q = P := by
  rw [(check_eq_some_iff E M hd hv Q).mpr hQ] at hP
  exact Option.some.inj hP

/-- **The model's `chk`.** The validator's result for a root, computed from
its chunks, is the model's checked value: `r` if `r` is good, `⊥` otherwise. -/
theorem checkedRoot_eq [DecidableEq rt] {r : rt} {C : Chunks n f symbol proof}
    (hd : C.Distinct) (hv : C.Validated M r) :
    open Classical in checkedRoot E M r C = if good E M r then some r else none := by
  classical
  have h := check_succeeds_iff_good E M hd hv
  unfold checkedRoot
  by_cases hg : good E M r
  · obtain ⟨P, hP⟩ := h.mpr hg
    simp [hP, hg]
  · have : check E M r C = none := by
      cases hc : check E M r C with
      | none => rfl
      | some P => exact absurd (h.mp ⟨P, hc⟩) hg
    simp [this, hg]

/-- **Corollary: the check does not depend on the chunks.** Two validators
running the check under the same root, on different sets of `f+1` validated
chunks at distinct positions, get the same answer and the same proposal. -/
theorem check_independent [DecidableEq rt] {r : rt} {C C' : Chunks n f symbol proof}
    (hd : C.Distinct) (hv : C.Validated M r)
    (hd' : C'.Distinct) (hv' : C'.Validated M r) :
    check E M r C = check E M r C' := by
  cases hc : check E M r C with
  | some P =>
    have hP := (check_eq_some_iff E M hd hv P).mp hc
    exact ((check_eq_some_iff E M hd' hv' P).mpr hP).symm
  | none =>
    cases hc' : check E M r C' with
    | none => rfl
    | some P =>
      have hP := (check_eq_some_iff E M hd' hv' P).mp hc'
      rw [(check_eq_some_iff E M hd hv P).mpr hP] at hc
      cases hc

/-- The chunks a correct proposer of `P` sends (Algorithm 1, line 36
(`ln:qv:disseminate`)) to the validators at the positions `pos`: the
codeword's symbols with their honest Merkle proofs. -/
def honestChunks (P : proposal) (pos : Fin (f+1) → Fin n) : Chunks n f symbol proof where
  pos := pos
  sym := fun k => E.encode P (pos k)
  prf := fun k => M.prove (E.encode P) (pos k)

/-- **Corollary: a correct proposer's root is good.** -/
theorem correct_proposer_good (P : proposal) : good E M (M.root (E.encode P)) :=
  ⟨P, rfl⟩

/-- **Corollary: a correct proposer's chunks validate** under its root. -/
theorem honestChunks_validated (P : proposal) (pos : Fin (f+1) → Fin n) :
    (honestChunks E M P pos).Validated M (M.root (E.encode P)) :=
  fun k => M.complete (E.encode P) (pos k)

/-- **Corollary: the check on a correct proposer's root returns its
proposal**, from any `f+1` validated chunks at distinct positions, its own or
any others. -/
theorem check_correct_proposer [DecidableEq rt] (P : proposal) {C : Chunks n f symbol proof}
    (hd : C.Distinct) (hv : C.Validated M (M.root (E.encode P))) :
    check E M (M.root (E.encode P)) C = some P :=
  (check_eq_some_iff E M hd hv P).mpr rfl

end Theorems

/-! ## 4. Model instances

A repetition code and the identity commitment satisfy every law, so neither
structure is contradictory. -/

/-- The repetition code: every symbol is the proposal itself; decoding reads
the first chunk. -/
def repetition (n f : ℕ) (α : Type) : ErasureCode n f α α where
  encode P := fun _ => P
  decode _ sym := some (sym 0)
  decode_encode _ _ _ := rfl

/-- The identity commitment: the root is the vector itself, the proof is
empty, and a symbol verifies at position `i` when it is the root's `i`-th
entry. -/
def identity (n : ℕ) (α : Type) : VectorCommitment n α (Fin n → α) Unit where
  root w := w
  prove _ _ := ()
  verify r i s _ := r i = s
  complete _ _ := rfl
  binding _ _ _ _ _ _ h h' := h.symm.trans h'

/-- The main theorem at the instances, with `n = 4` validators and `f = 1`. -/
theorem check_succeeds_iff_good_instance {r : Fin 4 → ℕ} {C : Chunks 4 1 ℕ Unit}
    (hd : C.Distinct) (hv : C.Validated (identity 4 ℕ) r) :
    (∃ P, check (repetition 4 1 ℕ) (identity 4 ℕ) r C = some P) ↔
      good (repetition 4 1 ℕ) (identity 4 ℕ) r :=
  check_succeeds_iff_good _ _ hd hv

/-- Two chunks at positions 0 and 1. -/
def chunks01 (s₀ s₁ : ℕ) : Chunks 4 1 ℕ Unit := ⟨![0, 1], ![s₀, s₁], fun _ => ()⟩

-- The hypotheses are satisfiable, and the check tells the two cases apart:
-- a valid encoding passes, an invalid one under the same chunks' positions fails.
example : (chunks01 7 7).Distinct := by unfold Chunks.Distinct chunks01; decide
example : (chunks01 7 7).Validated (identity 4 ℕ) (fun _ => 7) := fun
  | 0 => rfl
  | 1 => rfl
example : check (repetition 4 1 ℕ) (identity 4 ℕ) (fun _ => 7) (chunks01 7 7) = some 7 := by
  decide
example : (chunks01 7 8).Validated (identity 4 ℕ) ![7, 8, 8, 8] := fun
  | 0 => rfl
  | 1 => rfl
example : check (repetition 4 1 ℕ) (identity 4 ℕ) ![7, 8, 8, 8] (chunks01 7 8) = none := by
  decide

/-! ## 5. Axiom pins -/

/-- info: 'QuantumCadence.Encoding.good_iff_codeword' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms good_iff_codeword

/-- info: 'QuantumCadence.Encoding.check_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_eq_some_iff

/-- info: 'QuantumCadence.Encoding.check_succeeds_iff_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_succeeds_iff_good

/-- info: 'QuantumCadence.Encoding.check_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_unique

/-- info: 'QuantumCadence.Encoding.checkedRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkedRoot_eq

/-- info: 'QuantumCadence.Encoding.check_independent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_independent

/-- info: 'QuantumCadence.Encoding.correct_proposer_good' does not depend on any axioms -/
#guard_msgs in #print axioms correct_proposer_good

/-- info: 'QuantumCadence.Encoding.honestChunks_validated' does not depend on any axioms -/
#guard_msgs in #print axioms honestChunks_validated

/-- info: 'QuantumCadence.Encoding.check_correct_proposer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_correct_proposer

/-- info: 'QuantumCadence.Encoding.check_succeeds_iff_good_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_succeeds_iff_good_instance

end QuantumCadence.Encoding
