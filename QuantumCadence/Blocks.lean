import QuantumCadence.Composed.System
import QuantumCadence.Fairness

/-! # Blocks — the ledger's view of the logs

[FixedSchedule.md](../docs/FixedSchedule.md) §2.5. A *block* is a slot whose
finalized meta-block has an entry that is not `⊥`; blocks are numbered
consecutively, and a ledger and execution see blocks only. Here:

* **a block** (`Composed.IsBlock`) is a meta-block with an entry that is
  not `⊥`, read off the finalized entries (`Composed.isBlock_iff_fent` says
  it in the model's vocabulary, `fent x p ≠ bot`). A log's meta-block of a
  slot is the one the slot finalized, so a slot is a block or not for every
  correct validator alike;
* **a validator's blocks** (`Composed.blocks`) are its log filtered to the
  blocks, and a block's number is its position in that list: consecutive
  by construction, in slot order (`Glue.filter_pairwise`), with every entry
  of the log that is a block among them (`Composed.mem_blocks`).

**What is proven.** Two correct validators' block lists agree position by
position (`Composed.system_positional_block_safety`), and a block has the
same number at both (`Composed.block_number_agree`), in every reachable
state of the composed system. Both rest on positional log safety and
gapless logs ([Glue/Log.lean](Glue/Log.lean)) and on two facts about lists:
lists that agree at every common position are prefixes of one another, and
filtering keeps that. The glue-level forms (`Glue.positional_filter_safety`
and the others) hold for every filter, every orchestrator and every slot
consensus that meet their contracts.

**Across two times.** Safety of logs, as a client of the ledger relies on
it, compares the log of one correct validator at one time with the log of
another at any other time (the paper states no safety of logs, since it
treats one slot; [FixedSchedule.md](../docs/FixedSchedule.md) §3).
`Composed.system_positional_log_safety` compares two logs at one state; the
run forms here (`Composed.system_run_positional_log_safety`,
`Composed.system_run_positional_block_safety`,
`Composed.run_block_number_agree`) compare two indices of one execution,
which is that comparison. They use the same two invariants, each
at its own index, and that an appended meta-block stays appended.

**Below the model.** A finalized root passes the decode check and some
correct validator holds the proposal (`finalized_available`), so every
block has a proposal behind each of its roots. Whether a validator has
obtained it is the retrieval mechanism's (Section 4.1
(`sec:qv:availability`)); execution, which sees blocks only, is outside the
model. -/

open QuantumCadence

/-! ## Lists that agree position by position -/

/-- Two lists that agree at every common position: one is a prefix of the
other. -/
theorem prefix_of_positional {α : Type} {L₁ L₂ : List α}
    (h : ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂) :
    L₁ <+: L₂ ∨ L₂ <+: L₁ := by
  rcases le_total L₁.length L₂.length with hl | hl
  · left
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem (by simp [hl])
    intro k h₁ h₂
    rw [List.getElem_take]
    exact h k h₁ (by omega)
  · right
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem (by simp [hl])
    intro k h₁ h₂
    rw [List.getElem_take]
    exact (h k (by omega) h₁).symm

/-- Filtering two lists that agree position by position keeps them agreeing
position by position. -/
theorem filter_positional {α : Type} {L₁ L₂ : List α} (p : α → Bool)
    (h : ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂) :
    ∀ k (h₁ : k < (L₁.filter p).length) (h₂ : k < (L₂.filter p).length),
      (L₁.filter p)[k]'h₁ = (L₂.filter p)[k]'h₂ := by
  intro k h₁ h₂
  rcases prefix_of_positional h with hp | hp
  · exact (hp.filter p).getElem h₁
  · exact ((hp.filter p).getElem h₂).symm

/-- In two lists strictly sorted by key that agree position by position, an
entry with the same key sits at the same position, with the same value. -/
theorem index_agree_of_positional {α β : Type} {r : α → α → Prop} (hirr : ∀ a, ¬ r a a)
    {L₁ L₂ : List (α × β)}
    (hs₁ : L₁.Pairwise (fun a b => r a.1 b.1)) (hs₂ : L₂.Pairwise (fun a b => r a.1 b.1))
    (h : ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂)
    {k k' : Nat} {s : α} {v v' : β} (hk : L₁[k]? = some (s, v)) (hk' : L₂[k']? = some (s, v')) :
    k = k' ∧ v = v' := by
  -- In a list strictly sorted by key, two positions holding the same key are one.
  have uniq : ∀ {L : List (α × β)}, L.Pairwise (fun a b => r a.1 b.1) →
      ∀ {a b : Nat} (ha : a < L.length) (hb : b < L.length), (L[a]'ha).1 = (L[b]'hb).1 → a = b := by
    intro L hL a b ha hb he
    have mono := List.pairwise_iff_getElem.mp hL
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · have hr := mono a b ha hb hab
      rw [he] at hr
      exact absurd hr (hirr _)
    · exact hab
    · have hr := mono b a hb ha hab
      rw [he] at hr
      exact absurd hr (hirr _)
  obtain ⟨hk1, hkv⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hk2, hkv'⟩ := List.getElem?_eq_some_iff.mp hk'
  by_cases hkl : k < L₂.length
  · have e : L₂[k]'hkl = (s, v) := (h k hk1 hkl).symm.trans hkv
    have hkk : k = k' := uniq hs₂ hkl hk2 (by rw [e, hkv'])
    subst hkk
    refine ⟨rfl, ?_⟩
    have hvv := e.symm.trans hkv'
    simpa using hvv
  · have hk'1 : k' < L₁.length := by omega
    have e : L₁[k']'hk'1 = (s, v') := (h k' hk'1 hk2).trans hkv'
    have hkk : k' = k := uniq hs₁ hk'1 hk1 (by rw [e, hkv])
    omega

/-! ## Filtered logs, for the glue over any contract instances -/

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

omit [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate] nset time_ord orch sc in
/-- **A filtered log is in slot order**: its entries are strictly increasing
by slot. -/
theorem filter_pairwise {st : GState} {i : node} {L : List (slot × mb)} (hL : IsLog st i L)
    (p : slot × mb → Bool) :
    (L.filter p).Pairwise (fun a b => TotalOrder.le a.1 b.1 ∧ a.1 ≠ b.1) :=
  hL.1.sublist (List.filter_sublist ..)

/-- **Filtered logs agree position by position**: in every reachable state
of the glue, the same filter applied to the logs of two correct validators
gives lists that agree at every position both have. -/
theorem positional_filter_safety
    {th : Glue.Theory node nodeset slot proposal mb time ostate scstate} {st : GState}
    (hreach : (GSys).reachable th st)
    {i j : node} (hi : ¬ nset.is_byz i = true) (hj : ¬ nset.is_byz j = true)
    {Li Lj : List (slot × mb)} (hLi : IsLog st i Li) (hLj : IsLog st j Lj)
    (p : slot × mb → Bool) :
    ∀ k (h₁ : k < (Li.filter p).length) (h₂ : k < (Lj.filter p).length),
      (Li.filter p)[k]'h₁ = (Lj.filter p)[k]'h₂ :=
  filter_positional p (positional_log_safety hreach hi hj hLi hLj)

/-- **Logs agree position by position across two times**: in one execution
of the glue, the log of a correct
validator at one index and the log of another correct validator at any
other index agree at every position both have. -/
theorem run_positional_log_safety
    {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
    (r : LRun (GSys) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ nset.is_byz i = true) (hj : ¬ nset.is_byz j = true)
    {Li Lj : List (slot × mb)} (hLi : IsLog (r.at' m₁) i Li) (hLj : IsLog (r.at' m₂) j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ := by
  have hla := reachable_log_agreement (r.reachable (max m₁ m₂))
  have hgl₁ := reachable_log_gapless (r.reachable m₁)
  have hgl₂ := reachable_log_gapless (r.reachable m₂)
  -- An appended meta-block stays appended.
  have up : ∀ {m : Nat} {a : node} {s : slot} {x : mb}, AppendedIn (r.at' m) a s x →
      ∀ m', m ≤ m' → AppendedIn (r.at' m') a s x := fun h =>
    r.mono (P := fun st => AppendedIn st _ _ _)
      (fun n hn => Glue.local_appended.mono (r.steps n) _ _ _ hn) h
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
  · -- same-slot agreement, at the later of the two indices
    intro s x y hx hy
    exact hla i j s x y ⟨hi, hj, up ((hLi.2 s x).mp hx) _ (le_max_left _ _),
      up ((hLj.2 s y).mp hy) _ (le_max_right _ _)⟩
  · -- downward closure into j's log, at j's index
    intro s _ s' x' _ hx' hr
    obtain ⟨u, hu⟩ := hgl₂ j s' s x' ⟨hj, (hLj.2 s' x').mp hx', hr⟩
    exact ⟨u, (hLj.2 s u).mpr hu⟩
  · -- downward closure into i's log, at i's index
    intro s _ s' x' _ hx' hr
    obtain ⟨u, hu⟩ := hgl₁ i s' s x' ⟨hi, (hLi.2 s' x').mp hx', hr⟩
    exact ⟨u, (hLi.2 s u).mpr hu⟩

/-- **Filtered logs agree position by position across two times**: in one
execution of the glue, the same filter applied to the log of a correct
validator at one index and to the log of another at any other index gives
lists that agree at every position both have. -/
theorem run_positional_filter_safety
    {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
    (r : LRun (GSys) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ nset.is_byz i = true) (hj : ¬ nset.is_byz j = true)
    {Li Lj : List (slot × mb)} (hLi : IsLog (r.at' m₁) i Li) (hLj : IsLog (r.at' m₂) j Lj)
    (p : slot × mb → Bool) :
    ∀ k (h₁ : k < (Li.filter p).length) (h₂ : k < (Lj.filter p).length),
      (Li.filter p)[k]'h₁ = (Lj.filter p)[k]'h₂ :=
  filter_positional p (run_positional_log_safety r hi hj hLi hLj)

omit [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate] nset time_ord orch sc in
/-- **An entry of two filtered logs has one position**: if two filtered logs
of correct validators agree position by position and both hold slot `s`,
they hold it at the same position, with the same meta-block. -/
theorem filter_index_agree {st₁ st₂ : GState} {i j : node}
    {Li Lj : List (slot × mb)} (hLi : IsLog st₁ i Li) (hLj : IsLog st₂ j Lj)
    (p : slot × mb → Bool)
    (h : ∀ k (h₁ : k < (Li.filter p).length) (h₂ : k < (Lj.filter p).length),
      (Li.filter p)[k]'h₁ = (Lj.filter p)[k]'h₂)
    {k k' : Nat} {s : slot} {x x' : mb}
    (hk : (Li.filter p)[k]? = some (s, x)) (hk' : (Lj.filter p)[k']? = some (s, x')) :
    k = k' ∧ x = x' :=
  index_agree_of_positional (r := fun a b : slot => TotalOrder.le a b ∧ a ≠ b)
    (fun _ h => h.2 rfl) (filter_pairwise hLi p) (filter_pairwise hLj p) h hk hk'

end Glue

/-! ## Blocks of the composed system -/

namespace Composed

open scoped QuantumCadence.Timed
open System (Val Block)

section Blocks

variable {node nodeset slot proposer root time view : Type}

/-- **A block** ([FixedSchedule.md](../docs/FixedSchedule.md) §2.5): a
meta-block with an entry that is not `⊥`, some proposer's root. The
definition reads the finalized entries only. -/
def IsBlock (x : Block proposer root) : Prop := ∃ p, x p ≠ none

open Classical in
/-- **A validator's blocks**: its log filtered to the entries whose
meta-block is a block. A block's number is its position in this list. -/
noncomputable def blocks (L : List (slot × Block proposer root)) : List (slot × Block proposer root) :=
  L.filter (fun e => decide (IsBlock e.2))

/-- The blocks are exactly the log entries whose meta-block is a block. -/
theorem mem_blocks {e : slot × Block proposer root} {L : List (slot × Block proposer root)} :
    e ∈ blocks L ↔ e ∈ L ∧ IsBlock e.2 := by
  simp [blocks]

/-- **In the model's vocabulary**: a meta-block is a block exactly when its
finalized entry `fent x p` is not `⊥` for some proposer `p`, at every slot's
configuration of Quantum Chorus. -/
theorem isBlock_iff_fent [Inhabited node] [Inhabited nodeset] [Inhabited proposer]
    [Inhabited time] [Inhabited view] [nset : ByzNodeSet node nodeset]
    [ByzNodeSetCounting node nodeset nset] [LinearOrder time] [TotalOrderWithMinimum view]
    (c : Config node nodeset slot proposer root time view) (s : slot) (x : Block proposer root) :
    IsBlock x ↔ ∃ p, (System.qtheory (c.slotCfg s)).fent x p ≠ (System.qtheory (c.slotCfg s)).bot :=
  Iff.rfl

end Blocks

section System

variable {node nodeset slot proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposer] [Inhabited time]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [slot_ord : TotalOrder slot] [LinearOrder time] [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset slot proposer root time view}
  {th : GTheory node nodeset slot proposer root time view}

/-- **An execution of the composed system** at configuration `c` and glue
configuration `th`: a sequence of states from an initial state, with the
action taken at each step. -/
abbrev Run (c : Config node nodeset slot proposer root time view)
    (th : GTheory node nodeset slot proposer root time view) :=
  LRun (rts c) th

/-- **Blocks agree position by position**: in every reachable state of the
composed system, two correct validators' block lists have the same entry —
the same slot and the same meta-block — at every position both have. -/
theorem system_positional_block_safety {st : State node nodeset slot proposer root time view}
    (hr : Reachable c th st) {i j : node} (hi : QChorus.Correct i) (hj : QChorus.Correct j)
    {Li Lj : List (slot × Block proposer root)}
    (hLi : Glue.IsLog st i Li) (hLj : Glue.IsLog st j Lj) :
    ∀ k (h₁ : k < (blocks Li).length) (h₂ : k < (blocks Lj).length),
      (blocks Li)[k]'h₁ = (blocks Lj)[k]'h₂ :=
  Glue.positional_filter_safety (orch := orchOf c) (sc := scOf c) hr hi hj hLi hLj _

/-- **A block has one number**: in every reachable state of the composed
system, if slot `s` is block `k` of one correct validator and block `k'` of
another, then `k = k'` and the two hold the same meta-block. -/
theorem block_number_agree {st : State node nodeset slot proposer root time view}
    (hr : Reachable c th st) {i j : node} (hi : QChorus.Correct i) (hj : QChorus.Correct j)
    {Li Lj : List (slot × Block proposer root)}
    (hLi : Glue.IsLog st i Li) (hLj : Glue.IsLog st j Lj)
    {k k' : Nat} {s : slot} {x x' : Block proposer root}
    (hk : (blocks Li)[k]? = some (s, x)) (hk' : (blocks Lj)[k']? = some (s, x')) :
    k = k' ∧ x = x' :=
  Glue.filter_index_agree hLi hLj _ (system_positional_block_safety hr hi hj hLi hLj) hk hk'

/-- **Logs agree position by position across two times**: in one execution
of the composed system, the log of a
correct validator at one index and the log of another correct validator at
any other index have the same entry at every position both have. -/
theorem system_run_positional_log_safety (r : Run c th)
    {m₁ m₂ : Nat} {i j : node} (hi : QChorus.Correct i) (hj : QChorus.Correct j)
    {Li Lj : List (slot × Block proposer root)}
    (hLi : Glue.IsLog (r.at' m₁) i Li) (hLj : Glue.IsLog (r.at' m₂) j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ :=
  Glue.run_positional_log_safety (orch := orchOf c) (sc := scOf c) r hi hj hLi hLj

/-- **Blocks agree position by position across two times**: in one
execution of the composed system, the blocks of a correct validator at one
index and the blocks of another correct validator at any other index have
the same entry at every position both have. -/
theorem system_run_positional_block_safety (r : Run c th)
    {m₁ m₂ : Nat} {i j : node} (hi : QChorus.Correct i) (hj : QChorus.Correct j)
    {Li Lj : List (slot × Block proposer root)}
    (hLi : Glue.IsLog (r.at' m₁) i Li) (hLj : Glue.IsLog (r.at' m₂) j Lj) :
    ∀ k (h₁ : k < (blocks Li).length) (h₂ : k < (blocks Lj).length),
      (blocks Li)[k]'h₁ = (blocks Lj)[k]'h₂ :=
  Glue.run_positional_filter_safety (orch := orchOf c) (sc := scOf c) r hi hj hLi hLj _

/-- **A block has one number across two times**: in one execution of the
composed system, if slot `s` is block `k` of one correct validator at one
index and block `k'` of another at any other index, then `k = k'` and the
two hold the same meta-block. -/
theorem run_block_number_agree (r : Run c th)
    {m₁ m₂ : Nat} {i j : node} (hi : QChorus.Correct i) (hj : QChorus.Correct j)
    {Li Lj : List (slot × Block proposer root)}
    (hLi : Glue.IsLog (r.at' m₁) i Li) (hLj : Glue.IsLog (r.at' m₂) j Lj)
    {k k' : Nat} {s : slot} {x x' : Block proposer root}
    (hk : (blocks Li)[k]? = some (s, x)) (hk' : (blocks Lj)[k']? = some (s, x')) :
    k = k' ∧ x = x' :=
  Glue.filter_index_agree hLi hLj _ (system_run_positional_block_safety r hi hj hLi hLj) hk hk'

end System

end Composed

/-! ## The pinned trust base -/

/--
info: 'Glue.positional_filter_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.positional_filter_safety

/--
info: 'Glue.run_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.run_positional_log_safety

/--
info: 'Composed.isBlock_iff_fent' does not depend on any axioms
-/
#guard_msgs in
#print axioms Composed.isBlock_iff_fent

/--
info: 'Composed.system_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_positional_block_safety

/--
info: 'Composed.block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.block_number_agree

/--
info: 'Composed.system_run_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_run_positional_log_safety

/--
info: 'Composed.system_run_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_run_positional_block_safety

/--
info: 'Composed.run_block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.run_block_number_agree
