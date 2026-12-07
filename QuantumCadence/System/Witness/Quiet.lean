import QuantumCadence.System.Witness.Run

/-! # The fallback witness, the quiet states

(L-eager) asks, at every step where the clock moves past GST, that no rule of
a correct validator be enabled. The clock of the composed run
([Run.lean](Run.lean)) moves at indices 5, 17 and 45, and from 100 on, after
every correct validator has halted. This file proves the first three:
`quiet5`, `quiet17`, `quiet45`. Each takes the eighteen rule actions of
Algorithm 1 (`alg:qv1`) one by one, through their enabledness lemmas in
[Liveness/Enabled.lean](../../QChorus/Liveness/Enabled.lean), and refutes the
guard at the state: at index 5 (clock 0) validators 1 and 2 hold no chunk
and `D` has not come; at 17 (clock 1) no supermajority of the held votes
agrees, so no fast entry, and `D + Δ` has not come; at 45 (clock 2) every
entry, path vote, acceptance and clean set is in, `D + 2Δ` has not come, and
Coda has not decided.

A guard that quantifies over a quorum is turned into a statement about
members by `sm_exists` and `gtt_exists`: at `n = 4`, `f = 1` a supermajority
is three members and more than a third is two, so "some quorum all of whose
members satisfy `P`" is a finite disjunction. -/

namespace System.FallbackWitness

open QuantumCadence QChorus QChorus.Liveness
open scoped QuantumCadence.Timed

attribute [local instance] witnessQuorums witnessCounting natViewOrder fbW
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The correct validators are `0, 1, 2`. -/
theorem correct_iff (i : Fin 4) : Correct i ↔ i.val < 3 := by
  have := i.isLt
  simp only [Correct, byz_w, decide_eq_true_eq]; omega

/-- A supermajority misses at most one validator: of any two, it contains
one. -/
theorem pair_of (q : ByzNSet 4) (hq : 3 ≤ q.val.length) (a b : Fin 4) (T : Finset (Fin 4))
    (hT : T.card = 2) (hab : ∀ z, z ∉ T → z = a ∨ z = b) : a ∈ q.val ∨ b ∈ q.val := by
  obtain ⟨z, hz, hzT⟩ := exists_mem_not q.val q.property T (by omega)
  rcases hab z hzT with rfl | rfl <;> simp [hz]

/-- More than a third misses at most two validators: of any three, it
contains one. -/
theorem triple_of (q : ByzNSet 4) (hq : 2 ≤ q.val.length) (a b c : Fin 4) (T : Finset (Fin 4))
    (hT : T.card = 1) (hab : ∀ z, z ∉ T → z = a ∨ z = b ∨ z = c) :
    a ∈ q.val ∨ b ∈ q.val ∨ c ∈ q.val := by
  obtain ⟨z, hz, hzT⟩ := exists_mem_not q.val q.property T (by omega)
  rcases hab z hzT with rfl | rfl | rfl <;> simp [hz]

/-- A supermajority contains one of every pair. -/
theorem sm_pairs (q : ByzNSet 4) (hq : 3 ≤ q.val.length) :
    (0 ∈ q.val ∨ 1 ∈ q.val) ∧ (0 ∈ q.val ∨ 2 ∈ q.val) ∧ (0 ∈ q.val ∨ 3 ∈ q.val) ∧
    (1 ∈ q.val ∨ 2 ∈ q.val) ∧ (1 ∈ q.val ∨ 3 ∈ q.val) ∧ (2 ∈ q.val ∨ 3 ∈ q.val) :=
  ⟨pair_of q hq 0 1 {2, 3} rfl (by decide), pair_of q hq 0 2 {1, 3} rfl (by decide),
   pair_of q hq 0 3 {1, 2} rfl (by decide), pair_of q hq 1 2 {0, 3} rfl (by decide),
   pair_of q hq 1 3 {0, 2} rfl (by decide), pair_of q hq 2 3 {0, 1} rfl (by decide)⟩

/-- More than a third contains one of every triple. -/
theorem gtt_triples (q : ByzNSet 4) (hq : 2 ≤ q.val.length) :
    (0 ∈ q.val ∨ 1 ∈ q.val ∨ 2 ∈ q.val) ∧ (0 ∈ q.val ∨ 1 ∈ q.val ∨ 3 ∈ q.val) ∧
    (0 ∈ q.val ∨ 2 ∈ q.val ∨ 3 ∈ q.val) ∧ (1 ∈ q.val ∨ 2 ∈ q.val ∨ 3 ∈ q.val) :=
  ⟨triple_of q hq 0 1 2 {3} rfl (by decide), triple_of q hq 0 1 3 {2} rfl (by decide),
   triple_of q hq 0 2 3 {1} rfl (by decide), triple_of q hq 1 2 3 {0} rfl (by decide)⟩

/-- **Some supermajority satisfies `P` throughout** iff some three
validators do. -/
theorem sm_exists (P : Fin 4 → Prop) :
    (∃ q : ByzNSet 4, 3 ≤ q.val.length ∧ ∀ S, S ∈ q.val → P S) ↔
      (P 0 ∧ P 1 ∧ P 2) ∨ (P 0 ∧ P 1 ∧ P 3) ∨ (P 0 ∧ P 2 ∧ P 3) ∨ (P 1 ∧ P 2 ∧ P 3) := by
  constructor
  · rintro ⟨q, hq, hP⟩
    obtain ⟨_, _, _, _, _, _⟩ := sm_pairs q hq
    have := hP 0; have := hP 1; have := hP 2; have := hP 3
    tauto
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨⟨[0, 1, 2], by decide⟩, by decide, fun S hS => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
        rcases hS with rfl | rfl | rfl <;> assumption⟩
    · exact ⟨⟨[0, 1, 3], by decide⟩, by decide, fun S hS => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
        rcases hS with rfl | rfl | rfl <;> assumption⟩
    · exact ⟨⟨[0, 2, 3], by decide⟩, by decide, fun S hS => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
        rcases hS with rfl | rfl | rfl <;> assumption⟩
    · exact ⟨⟨[1, 2, 3], by decide⟩, by decide, fun S hS => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
        rcases hS with rfl | rfl | rfl <;> assumption⟩

/-- **Some set of more than a third satisfies `P` throughout** iff some two
validators do. -/
theorem gtt_exists (P : Fin 4 → Prop) :
    (∃ q : ByzNSet 4, 2 ≤ q.val.length ∧ ∀ S, S ∈ q.val → P S) ↔
      (P 0 ∧ P 1) ∨ (P 0 ∧ P 2) ∨ (P 0 ∧ P 3) ∨ (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨ (P 2 ∧ P 3) := by
  constructor
  · rintro ⟨q, hq, hP⟩
    obtain ⟨_, _, _, _⟩ := gtt_triples q hq
    have := hP 0; have := hP 1; have := hP 2; have := hP 3
    tauto
  · have mk : ∀ a b : Fin 4, a < b → P a → P b →
        ∃ q : ByzNSet 4, 2 ≤ q.val.length ∧ ∀ S, S ∈ q.val → P S := fun a b hab ha hb =>
      ⟨⟨[a, b], by simp [hab]⟩, by simp, fun S hS => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
        rcases hS with rfl | rfl <;> assumption⟩
    rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) <;>
      exact mk _ _ (by decide) h0 h1

/-- Coda's decisions at `cst n`: correct `i` has decided `A` from index
`83 + i` on, and nothing else. -/
theorem cdecided (n : Nat) (i : Fin 4) (y : FbBlock Unit Unit) :
    fbW.decided (cst n) i y ↔ (i.val < 3 ∧ y = A ∧ 82 + i.val < n) := by
  show Coda.Decided (cst n) i y ↔ _
  simp +unfoldPartialApp [Coda.Decided, Veil.FieldRepresentation.get, cst]
  grind

/-- A statement about every proposer is one about `()`. -/
theorem unit_forall (P : Unit → Prop) : (∀ u, P u) ↔ P () := ⟨fun h => h (), fun h _ => h⟩
/-- A statement about some proposer is one about `()`. -/
theorem unit_exists (P : Unit → Prop) : (∃ u, P u) ↔ P () := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- Evaluate guards at a state `st n` in the given hypotheses and refute
them. -/
local macro "wq" "[" hs:ident,* "]" : tactic =>
  `(tactic| (
    simp (config := {decide := true}) only [Running, Listening, RunningOrDeclined, Active, Declined,
      Correct, Participating, Halted, HoldsChunk,
      HoldsVote, HoldsPathVote,
      HoldsFinalized, SentChunk, SentVote, SentPathVote, SentFinalized, FinalizedAs,
      SpecFinalized, Now, EntryFast, EntryFb, FastQuorum, AcceptedFast, AcceptedFb,
      CleanSet, Adopted, InputGiven, st, thW, System.qtheory, cfg, decide_eq_true_eq, byz_w,
      member_w, supermajority_w, gtt_w, tle, clkAt, E1_apply, E0_apply, F0_apply, Xb_apply,
      System.good, forall_const, exists_const, ↓reduceIte, sm_exists, gtt_exists,
      false_and, and_false, true_and, and_true, false_or, or_false, not_false_eq_true,
      not_true_eq_false, exists_false, unit_forall, unit_exists, Fin.isValue, and_assoc,
      exists_and_left, exists_eq_left, exists_eq_right] at $(hs.getElems)*
    all_goals grind [E1_apply, E0_apply, F0_apply, Xb_apply]))

/-- At index 5 no rule of a correct validator is enabled. -/
theorem quiet5 {l : L} {i : Fin 4} (hi : Correct i) (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (st 5) l := by
  rw [correct_iff] at hi
  intro he
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote =>
    have h := enabled_vote_iff.mp he
    have a := h.2.1 E1; have b := h.2.1 E0
    wq [h, a, b]
  case entry_fast => have h := enabled_entry_fast_iff.mp he; wq [h]
  case entry_fb_root => have h := enabled_entry_fb_root_iff.mp he; wq [h]
  case entry_fb_bot => have h := enabled_entry_fb_bot_iff.mp he; wq [h]
  case pathvote => have h := enabled_pathvote_iff.mp he; wq [h]
  case speculate => have h := enabled_speculate_iff.mp he; wq [h]
  case note_fast => have h := enabled_note_fast_iff.mp he; wq [h]
  case fast_finalize => have h := enabled_fast_finalize_iff.mp he; wq [h]
  case accept_fast => have h := enabled_accept_fast_iff.mp he; wq [h]
  case accept_fb => have h := enabled_accept_fb_iff.mp he; wq [h]
  case fix_clean =>
    have h := enabled_fix_clean_iff.mp he
    obtain ⟨_, _, _, _, _, _⟩ := sm_pairs _ ((supermajority_w _).mp h.2.2.1)
    have h0 := h.2.2.2.1 0; have h1 := h.2.2.2.1 1; have h2 := h.2.2.2.1 2
    have h3 := h.2.2.2.1 3
    wq [h, h0, h1, h2, h3]
  case adopt_fast => have h := enabled_adopt_fast_iff.mp he; wq [h]
  case adopt_fb_root => have h := enabled_adopt_fb_root_iff.mp he; wq [h]
  case adopt_fb_bot => have h := enabled_adopt_fb_bot_iff.mp he; wq [h]
  case fb_input => have h := enabled_fb_input_iff.mp he; wq [h]
  case fallback_finalize =>
    have h := enabled_fallback_finalize_iff.mp he
    have hd := (cdecided _ _ _).mp h.2.2.1
    wq [h, hd]
  case echo_finalize => have h := enabled_echo_finalize_iff.mp he; wq [h]
  case halt => have h := enabled_halt_iff.mp he; wq [h]

/-- At index 17 no rule of a correct validator is enabled. -/
theorem quiet17 {l : L} {i : Fin 4} (hi : Correct i) (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (st 17) l := by
  rw [correct_iff] at hi
  intro he
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote =>
    have h := enabled_vote_iff.mp he
    have a := h.2.1 E1; have b := h.2.1 E0
    wq [h, a, b]
  case entry_fast => have h := enabled_entry_fast_iff.mp he; wq [h]
  case entry_fb_root => have h := enabled_entry_fb_root_iff.mp he; wq [h]
  case entry_fb_bot => have h := enabled_entry_fb_bot_iff.mp he; wq [h]
  case pathvote => have h := enabled_pathvote_iff.mp he; wq [h]
  case speculate => have h := enabled_speculate_iff.mp he; wq [h]
  case note_fast => have h := enabled_note_fast_iff.mp he; wq [h]
  case fast_finalize => have h := enabled_fast_finalize_iff.mp he; wq [h]
  case accept_fast => have h := enabled_accept_fast_iff.mp he; wq [h]
  case accept_fb => have h := enabled_accept_fb_iff.mp he; wq [h]
  case fix_clean =>
    have h := enabled_fix_clean_iff.mp he
    obtain ⟨_, _, _, _, _, _⟩ := sm_pairs _ ((supermajority_w _).mp h.2.2.1)
    have h0 := h.2.2.2.1 0; have h1 := h.2.2.2.1 1; have h2 := h.2.2.2.1 2
    have h3 := h.2.2.2.1 3
    wq [h, h0, h1, h2, h3]
  case adopt_fast => have h := enabled_adopt_fast_iff.mp he; wq [h]
  case adopt_fb_root => have h := enabled_adopt_fb_root_iff.mp he; wq [h]
  case adopt_fb_bot => have h := enabled_adopt_fb_bot_iff.mp he; wq [h]
  case fb_input => have h := enabled_fb_input_iff.mp he; wq [h]
  case fallback_finalize =>
    have h := enabled_fallback_finalize_iff.mp he
    have hd := (cdecided _ _ _).mp h.2.2.1
    wq [h, hd]
  case echo_finalize => have h := enabled_echo_finalize_iff.mp he; wq [h]
  case halt => have h := enabled_halt_iff.mp he; wq [h]

/-- At index 45 no rule of a correct validator is enabled. -/
theorem quiet45 {l : L} {i : Fin 4} (hi : Correct i) (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (st 45) l := by
  rw [correct_iff] at hi
  intro he
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote =>
    have h := enabled_vote_iff.mp he
    have a := h.2.1 E1; have b := h.2.1 E0
    wq [h, a, b]
  case entry_fast => have h := enabled_entry_fast_iff.mp he; wq [h]
  case entry_fb_root => have h := enabled_entry_fb_root_iff.mp he; wq [h]
  case entry_fb_bot => have h := enabled_entry_fb_bot_iff.mp he; wq [h]
  case pathvote => have h := enabled_pathvote_iff.mp he; wq [h]
  case speculate => have h := enabled_speculate_iff.mp he; wq [h]
  case note_fast => have h := enabled_note_fast_iff.mp he; wq [h]
  case fast_finalize => have h := enabled_fast_finalize_iff.mp he; wq [h]
  case accept_fast => have h := enabled_accept_fast_iff.mp he; wq [h]
  case accept_fb => have h := enabled_accept_fb_iff.mp he; wq [h]
  case fix_clean =>
    have h := enabled_fix_clean_iff.mp he
    obtain ⟨_, _, _, _, _, _⟩ := sm_pairs _ ((supermajority_w _).mp h.2.2.1)
    have h0 := h.2.2.2.1 0; have h1 := h.2.2.2.1 1; have h2 := h.2.2.2.1 2
    have h3 := h.2.2.2.1 3
    wq [h, h0, h1, h2, h3]
  case adopt_fast => have h := enabled_adopt_fast_iff.mp he; wq [h]
  case adopt_fb_root => have h := enabled_adopt_fb_root_iff.mp he; wq [h]
  case adopt_fb_bot => have h := enabled_adopt_fb_bot_iff.mp he; wq [h]
  case fb_input => have h := enabled_fb_input_iff.mp he; wq [h]
  case fallback_finalize =>
    have h := enabled_fallback_finalize_iff.mp he
    have hd := (cdecided _ _ _).mp h.2.2.1
    wq [h, hd]
  case echo_finalize => have h := enabled_echo_finalize_iff.mp he; wq [h]
  case halt => have h := enabled_halt_iff.mp he; wq [h]

end System.FallbackWitness
