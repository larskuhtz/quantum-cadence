import QuantumCadence.Glue.Certify
import Mathlib.Data.Nat.Init

/-! # Glue.Log — logs as lists

The glue ([Glue.lean](../Glue.lean)) keeps a validator's log as a relation
`local_appended i s x`, indexed by the slot. This file reads it as the
paper reads a log, a list of meta-blocks in slot order, and proves that two
correct validators' logs agree position by position: plain Lean, from the
glue's `log_agreement` and `log_gapless`, for every orchestrator and every
slot consensus that meet their contracts.

A validator's log is any list that enumerates its appended pairs in
strictly increasing slot order (`IsLog`). That such a list exists is a
finiteness fact about a reachable state (each step appends at most one
entry), which nothing here needs: the theorem is about every such list. -/

/-! ## Sorted lists that agree on keys agree by position -/

/-- **Positional agreement of sorted association lists.** If two lists are
strictly sorted by key, agree on every key they share, and each is closed
downwards against the other (a key of one below some key of the other
occurs in the other), they agree at every position both have. -/
theorem sorted_prefix_agreement {α β : Type} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (hasym : ∀ a b, r a b → r b a → False)
    (rtotal : ∀ a b, r a b ∨ a = b ∨ r b a)
    {L₁ L₂ : List (α × β)}
    (hs₁ : L₁.Pairwise (fun a b => r a.1 b.1)) (hs₂ : L₂.Pairwise (fun a b => r a.1 b.1))
    (agree : ∀ s v v', (s, v) ∈ L₁ → (s, v') ∈ L₂ → v = v')
    (down₁₂ : ∀ s v s' v', (s, v) ∈ L₁ → (s', v') ∈ L₂ → r s s' → ∃ u, (s, u) ∈ L₂)
    (down₂₁ : ∀ s v s' v', (s, v) ∈ L₂ → (s', v') ∈ L₁ → r s s' → ∃ u, (s, u) ∈ L₁) :
    ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro h₁ h₂
    have mono₁ := List.pairwise_iff_getElem.mp hs₁
    have mono₂ := List.pairwise_iff_getElem.mp hs₂
    have hm₁ : L₁[k]'h₁ ∈ L₁ := List.getElem_mem h₁
    have hm₂ : L₂[k]'h₂ ∈ L₂ := List.getElem_mem h₂
    -- The key at position k of one list is not below the key at position k
    -- of the other: otherwise it occurs in the other list at a smaller
    -- position, where the induction hypothesis puts it back into the first
    -- list, below position k, against strict sortedness.
    have not_lt₁₂ : ¬ r (L₁[k]'h₁).1 (L₂[k]'h₂).1 := by
      intro hr
      obtain ⟨u, hu⟩ := down₁₂ (L₁[k]'h₁).1 (L₁[k]'h₁).2 (L₂[k]'h₂).1 (L₂[k]'h₂).2
        hm₁ hm₂ hr
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hu
      have hjk : j < k := by
        rcases Nat.lt_trichotomy j k with h | h | h
        · exact h
        · exfalso; subst h; rw [hje] at hr; exact hirr _ hr
        · exfalso
          have := mono₂ k j h₂ hj h
          rw [hje] at this
          exact hasym _ _ hr this
      have hIH := IH j hjk (by omega) (by omega)
      have : (L₁[j]'(by omega)).1 = (L₁[k]'h₁).1 := by
        rw [hIH, hje]
      have hmono := mono₁ j k (by omega) h₁ hjk
      rw [this] at hmono
      exact hirr _ hmono
    have not_lt₂₁ : ¬ r (L₂[k]'h₂).1 (L₁[k]'h₁).1 := by
      intro hr
      obtain ⟨u, hu⟩ := down₂₁ (L₂[k]'h₂).1 (L₂[k]'h₂).2 (L₁[k]'h₁).1 (L₁[k]'h₁).2
        hm₂ hm₁ hr
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hu
      have hjk : j < k := by
        rcases Nat.lt_trichotomy j k with h | h | h
        · exact h
        · exfalso; subst h; rw [hje] at hr; exact hirr _ hr
        · exfalso
          have := mono₁ k j h₁ hj h
          rw [hje] at this
          exact hasym _ _ hr this
      have hIH := IH j hjk (by omega) (by omega)
      have : (L₂[j]'(by omega)).1 = (L₂[k]'h₂).1 := by
        rw [← hIH, hje]
      have hmono := mono₂ j k (by omega) h₂ hjk
      rw [this] at hmono
      exact hirr _ hmono
    have hslots : (L₁[k]'h₁).1 = (L₂[k]'h₂).1 := by
      rcases rtotal (L₁[k]'h₁).1 (L₂[k]'h₂).1 with h | h | h
      · exact absurd h not_lt₁₂
      · exact h
      · exact absurd h not_lt₂₁
    have hvals : (L₁[k]'h₁).2 = (L₂[k]'h₂).2 := by
      apply agree (L₁[k]'h₁).1
      · exact List.getElem_mem h₁
      · rw [hslots]; exact List.getElem_mem h₂
    exact Prod.ext hslots hvals

namespace Glue

variable {node nodeset slot proposal mb time ostate scstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [orch : OrchestratorSafety node slot ostate time (fun n => nset.is_byz n)]
  [sc : SlotConsensusSafety slot node proposal mb scstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A state of the glue. -/
local notation "GState" => Glue.State (Glue.FieldAbstractType node nodeset slot proposal mb time ostate scstate)

set_option hygiene false in
/-- The transition system of the glue. -/
local notation "GSys" => Glue.relationalTransitionSystem node nodeset slot proposal mb time ostate scstate

/-- `i`'s log holds the meta-block `x` for slot `s`. -/
abbrev AppendedIn (st : GState) (i : node) (s : slot) (x : mb) : Prop :=
  st.local_appended i s x = true

/-- `L` is `i`'s log in state `st`: the pairs of a slot and its meta-block
that `i` has appended, listed in strictly increasing slot order. -/
def IsLog (st : GState) (i : node) (L : List (slot × mb)) : Prop :=
  L.Pairwise (fun a b => TotalOrder.le a.1 b.1 ∧ a.1 ≠ b.1) ∧
  ∀ s x, ((s, x) ∈ L ↔ AppendedIn st i s x)

/-- **Logs agree position by position**: in every reachable state of the
glue, the logs of two correct validators have the same entry at every
position both have, for every orchestrator and every slot consensus that
meet their contracts. -/
theorem positional_log_safety
    {th : Glue.Theory node nodeset slot proposal mb time ostate scstate} {st : GState}
    (hreach : (GSys).reachable th st)
    {i j : node} (hi : ¬ nset.is_byz i = true) (hj : ¬ nset.is_byz j = true)
    {Li Lj : List (slot × mb)} (hLi : IsLog st i Li) (hLj : IsLog st j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ := by
  have hla := reachable_log_agreement hreach
  have hgl := reachable_log_gapless hreach
  apply sorted_prefix_agreement (r := fun a b : slot => TotalOrder.le a b ∧ a ≠ b)
  · intro a ⟨_, hne⟩; exact hne rfl
  · intro a b ⟨hab, hne⟩ ⟨hba, _⟩; exact hne (TotalOrder.le_antisymm _ _ hab hba)
  · intro a b
    by_cases he : a = b
    · exact Or.inr (Or.inl he)
    · rcases TotalOrder.le_total a b with h | h
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr (Or.inr ⟨h, fun hba => he hba.symm⟩)
  · exact hLi.1
  · exact hLj.1
  · intro s x y hx hy
    exact hla i j s x y ⟨hi, hj, (hLi.2 s x).mp hx, (hLj.2 s y).mp hy⟩
  · intro s _ s' x' _ hx' hr
    obtain ⟨u, hu⟩ := hgl j s' s x' ⟨hj, (hLj.2 s' x').mp hx', hr⟩
    exact ⟨u, (hLj.2 s u).mpr hu⟩
  · intro s _ s' x' _ hx' hr
    obtain ⟨u, hu⟩ := hgl i s' s x' ⟨hi, (hLi.2 s' x').mp hx', hr⟩
    exact ⟨u, (hLi.2 s u).mpr hu⟩

end Glue

/-! ## The pinned trust base -/

/--
info: 'Glue.positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.positional_log_safety
