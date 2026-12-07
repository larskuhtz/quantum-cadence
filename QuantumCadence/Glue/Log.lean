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

/-- Expose one glue action's transition body. -/
local macro "glue_tr" h:ident : tactic =>
  `(tactic| (simp only [Glue.relationalTransitionSystem, Glue.Next, Glue.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "glue_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

set_option maxHeartbeats 2000000 in
/-- `append j s x` appends nothing for `j` at `s` before, and adds exactly
`(j, s, x)`. -/
theorem append_eff {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
    {st st' : GState} {j : node} {s : slot} {x : mb}
    (htr : (GSys).tr th st (.append j s x) st') :
    (∀ X, ¬ AppendedIn st j s X) ∧
      ∀ i s' x', AppendedIn st' i s' x' ↔ AppendedIn st i s' x' ∨ (i = j ∧ s' = s ∧ x' = x) := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  refine ⟨by simpa using ‹∀ X, _›, fun i s' x' => ?_⟩
  by_cases h : i = j ∧ s' = s ∧ x' = x
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AppendedIn]
  · simp only [h, or_false]
    aesop

/-- **A log exists**: in every reachable state of the glue, every
validator's appended meta-blocks form a log (`IsLog`): finitely many, at
most one per slot, listed in slot order. So the positional theorems are
about a list that exists. -/
theorem exists_log {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
    {st : GState} (hreach : (GSys).reachable th st) (i : node) (hi : ¬ nset.is_byz i = true) :
    ∃ L, IsLog st i L := by
  induction hreach with
  | init st _ hinit =>
    refine ⟨[], List.Pairwise.nil, fun s x => ?_⟩
    simp [AppendedIn, Glue.local_appended.init hinit i s x]
  | step st st' hr hn ih =>
    obtain ⟨L, hsort, hmem⟩ := ih
    obtain ⟨l, htr⟩ := hn
    have keep : st'.local_appended = st.local_appended → ∃ L, IsLog st' i L := fun he =>
      ⟨L, hsort, fun s x => by rw [hmem s x]; simp only [AppendedIn, he]⟩
    cases l with
    | orch_step => exact keep (Glue.orch_step.frame_local_appended htr)
    | sc_step => exact keep (Glue.sc_step.frame_local_appended htr)
    | on_open => exact keep (Glue.on_open.frame_local_appended htr)
    | on_propose => exact keep (Glue.on_propose.frame_local_appended htr)
    | on_deadline => exact keep (Glue.on_deadline.frame_local_appended htr)
    | on_halt => exact keep (Glue.on_halt.frame_local_appended htr)
    | append j s x =>
      obtain ⟨hnone, heff⟩ := append_eff htr
      by_cases hij : i = j
      · subst hij
        refine ⟨L ++ [(s, x)], ?_, fun s' x' => ?_⟩
        · refine List.pairwise_append.mpr ⟨hsort, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          have hap := (hmem a.1 a.2).mp ha
          have hne : a.1 ≠ s := fun he => hnone a.2 (he ▸ hap)
          refine ⟨?_, hne⟩
          rcases TotalOrder.le_total a.1 s with h | h
          · exact h
          · exfalso
            obtain ⟨u, hu⟩ := reachable_log_gapless hr i a.1 s a.2 ⟨hi, hap, h, fun he => hne he.symm⟩
            exact hnone u hu
        · rw [heff, List.mem_append, List.mem_singleton, hmem]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr ⟨rfl, rfl, rfl⟩
          · rintro (h | ⟨-, rfl, rfl⟩)
            · exact Or.inl h
            · exact Or.inr rfl
      · refine ⟨L, hsort, fun s' x' => ?_⟩
        rw [hmem, heff]
        simp [hij]

end Glue

/-! ## The pinned trust base -/

/--
info: 'Glue.positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.positional_log_safety

/--
info: 'Glue.exists_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.exists_log
