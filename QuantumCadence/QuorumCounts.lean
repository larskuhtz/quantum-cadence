import QuantumCadence.ByzQuorum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Sort

/-! # The quorum predicates as counts

The models keep thresholds first-order: "`2f+1` validators" is
`B.supermajority q` and "`f+1` validators" is `B.greater_than_third q`, for
an abstract quorum system `B : ByzNodeSet node nodeset`. A statement that
counts needs the other reading. `QuorumCounts B f` is that reading: there
are `3f+1` validators, a supermajority is a set of at least `2f+1` of them,
a "greater than a third" set one of at least `f+1`, and every finite set of
validators is a quorum set. `members B q` is the finite set of validators in
the quorum set `q`.

The quorum system is an explicit argument everywhere. At `Fin (3 * f + 1)`
Veil declares a global `ByzNodeSet` instance, which instance search would
pick silently.

`QuantumCadence.quorumCounts_gen` proves `QuorumCounts` for the concrete
quorum family `byzNodeSetFinGen` of [ByzQuorum.lean](ByzQuorum.lean)
(validators `Fin (3f+1)`, quorum sets sorted lists), and
`QuantumCadence.quorumCounts_tight` for Veil's own `byzNodeSetFin`, each for
every choice of at most `f` Byzantine validators, so a theorem that assumes
it is not vacuous. -/

namespace QuantumCadence

section Counts

variable {node nodeset : Type}

/-- The members of the quorum set `q` of the quorum system `B`, as a finite
set of validators. -/
def members [Fintype node] (B : ByzNodeSet node nodeset) (q : nodeset) : Finset node :=
  Finset.univ.filter (fun a => B.member a q = true)

/-- **The quorum predicates are counts, at `n = 3f+1` validators**: there
are `3f+1` validators, a supermajority of `B` is a set of at least `2f+1` of
them, a "greater than a third" set one of at least `f+1`, and every finite
set of validators is the member set of a quorum set (`nodeset`).

This is the reading of "`2f+1` messages" and "`f+1` messages" that the
paper's counting arguments use: Lemma 7 (`lem:qv:acc-half`) counts votes
with it, and Appendix B.3 (`app:coda:count`) counts accepted `VOTE2`
messages. The models keep thresholds first-order over the abstract quorum
sort (Design §1, principle 8); this structure ties them to counts where a
statement counts. The concrete family and Veil's `byzNodeSetFin` at
`Fin (3f+1)` meet it (`quorumCounts_gen`, `quorumCounts_tight`). -/
structure QuorumCounts [Fintype node] (B : ByzNodeSet node nodeset) (f : Nat) : Prop where
  /-- There are `n = 3f+1` validators. -/
  card_nodes : Fintype.card node = 3 * f + 1
  /-- "`2f+1` validators". -/
  supermajority_iff : ∀ q, B.supermajority q ↔ 2 * f + 1 ≤ (members B q).card
  /-- "`f+1` validators". -/
  greater_than_third_iff : ∀ q, B.greater_than_third q ↔ f + 1 ≤ (members B q).card
  /-- Every finite set of validators is a quorum set. -/
  every_set : ∀ S : Finset node, ∃ q, members B q = S

/-- A validator is a member of `q` exactly when it is in `members B q`. -/
theorem mem_members [Fintype node] (B : ByzNodeSet node nodeset) (q : nodeset) (a : node) :
    a ∈ members B q ↔ B.member a q = true := by
  simp [members]

end Counts

/-! ## The concrete quorum family -/

section Concrete

variable (f : Nat)
  (is_byz : Fin (3 * f + 1) → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := 3 * f + 1) id |>.filter (fun i => decide (is_byz i))).length ≤ f)

/-- The concrete quorum family at `3f+1` validators with the Byzantine
validators `is_byz` (at most `f` of them). -/
local notation "Bgen" => byzNodeSetFinGen (3 * f + 1) f (Nat.le_refl _) is_byz hbyz

/-- At the concrete family, the members of a quorum set are the elements of
its list. -/
theorem members_gen (q : ByzNSet (3 * f + 1)) : members (Bgen) q = q.val.toFinset := by
  ext a
  simp +instances [members, byzNodeSetFinGen]

/-- At the concrete family, a quorum set has as many members as its list has
entries. -/
theorem card_members_gen (q : ByzNSet (3 * f + 1)) : (members (Bgen) q).card = q.val.length := by
  rw [members_gen, List.toFinset_card_of_nodup q.property.nodup]

omit [DecidablePred is_byz] in
/-- Every finite set of validators `Fin n` is the element set of a quorum
set `ByzNSet n`: its sorted list of elements. -/
theorem exists_byzNSet_of_finset {n : Nat} (S : Finset (Fin n)) :
    ∃ q : ByzNSet n, q.val.toFinset = S :=
  ⟨⟨S.sort, (Finset.sortedLT_sort S).pairwise⟩, Finset.sort_toFinset S _⟩

/-- **The quorum predicates are counts at the concrete family with `3f+1`
validators**, for every choice of at most `f` Byzantine validators. -/
theorem quorumCounts_gen : QuorumCounts (Bgen) f where
  card_nodes := Fintype.card_fin _
  supermajority_iff q := by
    rw [card_members_gen]
    dsimp +instances [byzNodeSetFinGen]
    omega
  greater_than_third_iff q := by
    rw [card_members_gen]
    dsimp +instances [byzNodeSetFinGen]
    rfl
  every_set S := by
    obtain ⟨q, hq⟩ := exists_byzNSet_of_finset S
    exact ⟨q, by rw [members_gen, hq]⟩

end Concrete

/-! ## Veil's tight instance

Veil's `byzNodeSetFin` fixes `n = 3f+1` and the supermajority threshold at
`2f+1`; the same argument applies. -/

section VeilTight

variable (f : Nat)
  (is_byz : Fin (3 * f + 1) → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := 3 * f + 1) id |>.filter (fun i => decide (is_byz i))).length ≤ f)

/-- Veil's tight quorum system at `3f+1` validators with the Byzantine
validators `is_byz` (at most `f` of them). -/
local notation "Btight" => byzNodeSetFin (3 * f + 1) f rfl is_byz hbyz

/-- At Veil's tight instance, the members of a quorum set are the elements of
its list. -/
theorem members_tight (q : ByzNSet (3 * f + 1)) : members (Btight) q = q.val.toFinset := by
  ext a
  simp +instances [members, byzNodeSetFin]

/-- **The quorum predicates are counts at Veil's tight instance** with `3f+1`
validators, for every choice of at most `f` Byzantine validators. -/
theorem quorumCounts_tight : QuorumCounts (Btight) f where
  card_nodes := Fintype.card_fin _
  supermajority_iff q := by
    rw [members_tight, List.toFinset_card_of_nodup q.property.nodup]
    dsimp +instances [byzNodeSetFin]
    rfl
  greater_than_third_iff q := by
    rw [members_tight, List.toFinset_card_of_nodup q.property.nodup]
    dsimp +instances [byzNodeSetFin]
    rfl
  every_set S := by
    obtain ⟨q, hq⟩ := exists_byzNSet_of_finset S
    exact ⟨q, by rw [members_tight, hq]⟩

end VeilTight

end QuantumCadence

/-! ## The pinned trust base -/

/--
info: 'QuantumCadence.quorumCounts_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.quorumCounts_gen

/--
info: 'QuantumCadence.quorumCounts_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.quorumCounts_tight
