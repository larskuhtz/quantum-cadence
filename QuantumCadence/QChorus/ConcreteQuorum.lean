import QuantumCadence.QChorus.Schedule
import QuantumCadence.ByzQuorum
import Mathlib.Data.Fintype.Fin

/-! # The quorum hypotheses of the timed claims, at the concrete quorum family

The timed claims of Quantum Chorus take three conditions on the quorum
system as hypotheses, stated in [Schedule.lean](Schedule.lean) (section
`Configuration`): `CorrectQuorumExists` (some supermajority has only correct
members), `QuorumCounts f` (there are `3f+1` validators and the quorum
predicates are the counts `2f+1` and `f+1`) and `FewFaults f` (at most
`⌊f/2⌋` validators are Byzantine). This file proves that each holds at the
concrete quorum family `byzNodeSetFinGen` of [ByzQuorum.lean](../ByzQuorum.lean)
(validators `Fin n`, quorum sets sorted lists), and the first two also at
Veil's tight instance `byzNodeSetFin`, so a theorem assuming them is not
vacuous. `FewFaults` is met both with no Byzantine validator and with exactly
`⌊f/2⌋` of them.
-/

namespace QChorus

open QuantumCadence

/-- **The two spellings of "a supermajority of correct validators exists" are
the same hypothesis.** `CorrectQuorumExists` asserts that some supermajority
has only correct members; the class `ByzNodeSetHonestQuorum` hands such a
quorum over. For any quorum system one holds exactly when the other can be
built. -/
theorem correctQuorumExists_iff_honestQuorum {node nodeset : Type} (B : ByzNodeSet node nodeset) :
    @CorrectQuorumExists node nodeset B ↔ Nonempty (ByzNodeSetHonestQuorum node nodeset B) :=
  ⟨fun ⟨q, hq, hc⟩ => ⟨⟨q, hq, hc⟩⟩,
   fun ⟨h⟩ => ⟨h.honestQuorum, h.honestQuorum_supermajority, h.honestQuorum_correct⟩⟩

namespace Concrete

/-- In a list of the validators `Fin n`, the number satisfying a predicate is
the number of validators satisfying it. -/
theorem length_filter_ofFn {n : Nat} (p : Fin n → Bool) :
    ((List.ofFn (n := n) id).filter p).length = (Finset.univ.filter (fun a => p a = true)).card := by
  have hnd : ((List.ofFn (n := n) id).filter p).Nodup :=
    List.Nodup.filter _ (List.nodup_ofFn.mpr Function.injective_id)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp

section Gen

variable (n f : Nat) (hf : 3 * f + 1 ≤ n)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)

/-- At the concrete family, the members of a quorum set are the elements of
its list. -/
theorem members_gen (q : ByzNSet n) :
    @members (Fin n) (ByzNSet n) (byzNodeSetFinGen n f hf is_byz hbyz) _ q = q.val.toFinset := by
  ext a
  simp +instances [members, byzNodeSetFinGen]

/-- At the concrete family, a quorum set has as many members as its list has
entries. -/
theorem card_members_gen (q : ByzNSet n) :
    (@members (Fin n) (ByzNSet n) (byzNodeSetFinGen n f hf is_byz hbyz) _ q).card = q.val.length := by
  rw [members_gen, List.toFinset_card_of_nodup q.property.nodup]

/-- **A supermajority of correct validators exists at the concrete family**,
for every committee size `n ≥ 3f+1` and every admissible choice of at most
`f` Byzantine validators: the correct validators themselves are one. -/
theorem correctQuorumExists_gen :
    @CorrectQuorumExists (Fin n) (ByzNSet n) (byzNodeSetFinGen n f hf is_byz hbyz) :=
  (correctQuorumExists_iff_honestQuorum _).mpr ⟨byzNodeSetFinGen_honest n f hf is_byz hbyz⟩

end Gen

section Tight

variable (f : Nat)
  (is_byz : Fin (3 * f + 1) → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := 3 * f + 1) id |>.filter (fun i => decide (is_byz i))).length ≤ f)

/-- Every set of validators `Fin n` is the element set of a quorum set
`ByzNSet n`: its sorted list of elements. -/
theorem exists_list_of_finset {n : Nat} (S : Finset (Fin n)) :
    ∃ q : ByzNSet n, q.val.toFinset = S :=
  ⟨⟨S.sort, (Finset.sortedLT_sort S).pairwise⟩, Finset.sort_toFinset S _⟩

/-- **The quorum predicates are counts at the concrete family with `3f+1`
validators**: there are `3f+1` validators, a supermajority is a set of at
least `2f+1` of them, a "greater than a third" set one of at least `f+1`,
and every set of validators is a quorum set. This holds for every admissible
choice of at most `f` Byzantine validators. -/
theorem quorumCounts_gen :
    @QuorumCounts (Fin (3 * f + 1)) (ByzNSet (3 * f + 1))
      (byzNodeSetFinGen (3 * f + 1) f (Nat.le_refl _) is_byz hbyz) _ f :=
  -- Explicit `@…mk`: Veil's global instance `insByzNodeSetFinSimple` lives at
  -- the same type and would otherwise be synthesized for the instance slot.
  @QuorumCounts.mk (Fin (3 * f + 1)) (ByzNSet (3 * f + 1))
    (byzNodeSetFinGen (3 * f + 1) f (Nat.le_refl _) is_byz hbyz) _ f
    (Fintype.card_fin _)
    (fun q => by
      rw [card_members_gen]
      dsimp +instances [byzNodeSetFinGen]
      omega)
    (fun q => by
      rw [card_members_gen]
      dsimp +instances [byzNodeSetFinGen]
      rfl)
    (fun S => by
      obtain ⟨q, hq⟩ := exists_list_of_finset S
      exact ⟨q, by rw [members_gen, hq]⟩)

end Tight

/-! ## Few faults

`FewFaults f` bounds the number of Byzantine validators by `⌊f/2⌋`. It is a
condition on the Byzantine predicate alone, so it is met at the concrete
family for the predicates below: no Byzantine validator at all, and the
first `⌊f/2⌋` validators Byzantine. -/

section FewFaults

variable (n f : Nat) (hf : 3 * f + 1 ≤ n)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)

/-- At the concrete family, the validators the quorum system marks Byzantine
are exactly those the predicate `is_byz` marks. -/
theorem byz_set_gen :
    (Finset.univ.filter
        (fun a => (byzNodeSetFinGen n f hf is_byz hbyz).is_byz a = true)) =
      Finset.univ.filter is_byz := by
  ext a
  simp +instances [byzNodeSetFinGen]

/-- At the concrete family, "at most `⌊k/2⌋` validators are Byzantine" means
that at most `⌊k/2⌋` validators satisfy the predicate `is_byz`. -/
theorem fewFaults_gen_iff (k : Nat) :
    @FewFaults (Fin n) (ByzNSet n) (byzNodeSetFinGen n f hf is_byz hbyz) _ k ↔
      (Finset.univ.filter is_byz).card ≤ k / 2 := by
  unfold FewFaults
  exact Iff.of_eq (congrArg (fun s : Finset (Fin n) => s.card ≤ k / 2) (byz_set_gen n f hf is_byz hbyz))

end FewFaults

/-- The concrete quorum system at `3f+1` validators with **no Byzantine
validator**. -/
@[implicit_reducible]
def allCorrect (f : Nat) : ByzNodeSet (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) :=
  byzNodeSetFinGen (3 * f + 1) f (Nat.le_refl _) (fun _ => False) (by simp)

/-- The predicate "one of the first `⌊f/2⌋` validators". -/
def firstHalfF (f : Nat) (i : Fin (3 * f + 1)) : Prop := i.val < f / 2

instance (f : Nat) : DecidablePred (firstHalfF f) := fun i => inferInstanceAs (Decidable (i.val < f / 2))

/-- Exactly `⌊f/2⌋` of the `3f+1` validators are among the first `⌊f/2⌋`. -/
theorem card_firstHalfF (f : Nat) :
    (Finset.univ.filter (firstHalfF f)).card = f / 2 := by
  exact (Fin.card_filter_val_lt (n := 3 * f + 1) (m := f / 2)).trans (by omega)

/-- The predicate "one of the first `⌊f/2⌋` validators" marks at most `f`
validators, so it is an admissible Byzantine predicate of the concrete
family. -/
theorem firstHalfF_admissible (f : Nat) :
    (List.ofFn (n := 3 * f + 1) id |>.filter (fun i => decide (firstHalfF f i))).length ≤ f := by
  rw [length_filter_ofFn]
  simp only [decide_eq_true_eq]
  rw [card_firstHalfF]
  omega

/-- The concrete quorum system at `3f+1` validators in which **the first
`⌊f/2⌋` validators are Byzantine**. -/
@[implicit_reducible]
def halfFaulty (f : Nat) : ByzNodeSet (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) :=
  byzNodeSetFinGen (3 * f + 1) f (Nat.le_refl _) (firstHalfF f) (firstHalfF_admissible f)

/-- **The quorum predicates are counts at the all-correct concrete quorum
system** with `3f+1` validators. -/
theorem quorumCounts_allCorrect (f : Nat) :
    @QuorumCounts (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) (allCorrect f) _ f :=
  quorumCounts_gen f _ _

/-- **At most `⌊f/2⌋` validators are Byzantine at the all-correct concrete
quorum system** with `3f+1` validators: there are none. -/
theorem fewFaults_allCorrect (f : Nat) :
    @FewFaults (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) (allCorrect f) _ f :=
  (fewFaults_gen_iff _ _ _ _ _ f).mpr (by simp)

/-- **The quorum predicates are counts at the concrete quorum system with
`⌊f/2⌋` Byzantine validators** and `3f+1` validators in all. -/
theorem quorumCounts_halfFaulty (f : Nat) :
    @QuorumCounts (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) (halfFaulty f) _ f :=
  quorumCounts_gen f _ _

/-- **At most `⌊f/2⌋` validators are Byzantine at the concrete quorum system
with `⌊f/2⌋` Byzantine validators**: the bound is met with equality, so for
`f ≥ 2` the hypothesis holds with Byzantine validators present. -/
theorem fewFaults_halfFaulty (f : Nat) :
    @FewFaults (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) (halfFaulty f) _ f :=
  (fewFaults_gen_iff _ _ _ _ _ f).mpr (le_of_eq (card_firstHalfF f))

/-- **The concrete quorum system `halfFaulty f` has exactly `⌊f/2⌋`
Byzantine validators**, at least one as soon as `f ≥ 2`; so `FewFaults` is
met there with Byzantine validators present, not only because nobody is
faulty. -/
theorem byz_card_halfFaulty (f : Nat) :
    (Finset.univ.filter (fun a => (halfFaulty f).is_byz a = true)).card = f / 2 := by
  unfold halfFaulty
  rw [byz_set_gen, card_firstHalfF]

/-- **A supermajority of correct validators exists at the all-correct
concrete quorum system.** -/
theorem correctQuorumExists_allCorrect (f : Nat) :
    @CorrectQuorumExists (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) (allCorrect f) :=
  correctQuorumExists_gen _ _ _ _ _

/-- **A supermajority of correct validators exists at the concrete quorum
system with `⌊f/2⌋` Byzantine validators.** -/
theorem correctQuorumExists_halfFaulty (f : Nat) :
    @CorrectQuorumExists (Fin (3 * f + 1)) (ByzNSet (3 * f + 1)) (halfFaulty f) :=
  correctQuorumExists_gen _ _ _ _ _

/-! ## Veil's tight instance

Veil's `byzNodeSetFin` fixes `n = 3f+1` and the supermajority threshold at
`2f+1`, which is `n − f` there, so the same arguments apply. -/

section VeilTight

variable (f : Nat)
  (is_byz : Fin (3 * f + 1) → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := 3 * f + 1) id |>.filter (fun i => decide (is_byz i))).length ≤ f)

/-- At Veil's tight instance, the members of a quorum set are the elements of
its list. -/
theorem members_tight (q : ByzNSet (3 * f + 1)) :
    @members (Fin (3 * f + 1)) (ByzNSet (3 * f + 1))
      (byzNodeSetFin (3 * f + 1) f rfl is_byz hbyz) _ q = q.val.toFinset := by
  ext a
  simp +instances [members, byzNodeSetFin]

/-- **The quorum predicates are counts at Veil's tight instance** with `3f+1`
validators, for every admissible Byzantine predicate. -/
theorem quorumCounts_tight :
    @QuorumCounts (Fin (3 * f + 1)) (ByzNSet (3 * f + 1))
      (byzNodeSetFin (3 * f + 1) f rfl is_byz hbyz) _ f :=
  @QuorumCounts.mk (Fin (3 * f + 1)) (ByzNSet (3 * f + 1))
    (byzNodeSetFin (3 * f + 1) f rfl is_byz hbyz) _ f
    (Fintype.card_fin _)
    (fun q => by
      rw [members_tight, List.toFinset_card_of_nodup q.property.nodup]
      dsimp +instances [byzNodeSetFin]
      rfl)
    (fun q => by
      rw [members_tight, List.toFinset_card_of_nodup q.property.nodup]
      dsimp +instances [byzNodeSetFin]
      rfl)
    (fun S => by
      obtain ⟨q, hq⟩ := exists_list_of_finset S
      exact ⟨q, by rw [members_tight, hq]⟩)

/-- **A supermajority of correct validators exists at Veil's tight
instance**, for every admissible Byzantine predicate: the correct validators
themselves are one. -/
theorem correctQuorumExists_tight :
    @CorrectQuorumExists (Fin (3 * f + 1)) (ByzNSet (3 * f + 1))
      (byzNodeSetFin (3 * f + 1) f rfl is_byz hbyz) := by
  let H := byzNodeSetFinGen_honest (3 * f + 1) f (Nat.le_refl _) is_byz hbyz
  refine ⟨H.honestQuorum, ?_, H.honestQuorum_correct⟩
  have h : 3 * f + 1 ≤ H.honestQuorum.val.length + f := H.honestQuorum_supermajority
  show 2 * f + 1 ≤ H.honestQuorum.val.length
  omega

end VeilTight

end Concrete

end QChorus

/-! ## Axiom pins

Each theorem rests on Lean's three standard axioms at most, and on no
`sorry`. -/

/-- info: 'QChorus.correctQuorumExists_iff_honestQuorum' does not depend on any axioms -/
#guard_msgs in
#print axioms QChorus.correctQuorumExists_iff_honestQuorum
/-- info: 'QChorus.Concrete.correctQuorumExists_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.correctQuorumExists_gen
/-- info: 'QChorus.Concrete.quorumCounts_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.quorumCounts_gen
/-- info: 'QChorus.Concrete.quorumCounts_allCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.quorumCounts_allCorrect
/-- info: 'QChorus.Concrete.fewFaults_allCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.fewFaults_allCorrect
/-- info: 'QChorus.Concrete.correctQuorumExists_allCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.correctQuorumExists_allCorrect
/-- info: 'QChorus.Concrete.quorumCounts_halfFaulty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.quorumCounts_halfFaulty
/-- info: 'QChorus.Concrete.fewFaults_halfFaulty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.fewFaults_halfFaulty
/-- info: 'QChorus.Concrete.byz_card_halfFaulty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.byz_card_halfFaulty
/-- info: 'QChorus.Concrete.correctQuorumExists_halfFaulty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.correctQuorumExists_halfFaulty
/-- info: 'QChorus.Concrete.quorumCounts_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.quorumCounts_tight
/-- info: 'QChorus.Concrete.correctQuorumExists_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QChorus.Concrete.correctQuorumExists_tight
