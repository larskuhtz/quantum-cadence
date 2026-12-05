import QuantumCadence.Coda.Liveness.Basic
import QuantumCadence.ByzQuorum

/-! # Coda.Liveness.Views — views, echoes and entries along a run

The view structure that Coda's termination proof rests on, Claims 10, 11,
12 and 14 of Appendix B (`app:coda`), with the run-level helpers that the
rest of the proof ([ViewChange.lean](ViewChange.lean),
[GoodView.lean](GoodView.lean), [Termination.lean](../Termination.lean))
uses. Plain Lean over runs of the model ([Coda.lean](../../Coda.lean)),
against the timing model ([Schedule.lean](../Schedule.lean)); the step-level
and run-level library is [Steps.lean](Steps.lean) and
[Basic.lean](Basic.lean).

## Contents

* **The two configuration hypotheses** this leg names: every entry vector is
  a meta-block (`EntryVectorsAreMetaBlocks`, Design §7.1), and every view has
  an immediate successor (`ViewsHaveSuccessors`).
* **The view order**: the immediate successor and predecessor are unique,
  and nothing lies between a view and the next.
* **Reachable states**: a validator that has entered a view has a current
  view (`inView_exists`) and a guard for it (`guard_exists`); the views
  entered at a step are one view (`entered_new_unique`).
* **Echoes and entries**, three invariants over reachable states by one
  induction each: a correct echo of `V` comes from a sender that has entered
  a view `≥ V` (`echo_sender_entered`); the views correct validators have
  entered are closed downward (`entered_down`); a correct entry above `V`
  rests on a correct echo of `V` (`echo_below`). From them Claim 10
  (`echo_implies_entry`) and Claim 11 (`entry_downward_closed`).
* **Aliveness and keeping** (Claim 12): a message whose sender, and a
  recipient, have entered no view above a bound stays alive and is kept
  (`alive_of_entered_le`, `keeps_of_entered_le`), and so is delivered
  (`deliver`).
* **The view floor** (Claim 14): no correct echo of a view first entered at
  or after GST before `5Δ` later (`view_floor`), so no correct entry above it
  (`above_floor`), and none two views above it before `10Δ` later
  (`above_floor_two`).
* **Generic**: `exists_common_eventually` (finitely many "from some index
  on" facts hold together from one index on), the time arithmetic, the
  finiteness of the views entered at a state (`entered_finite`), the first
  correct entry into a view (`exists_firstCorrectEntry`). -/

namespace Coda

open Classical
open QuantumCadence

/-! ## The two configuration hypotheses of this leg -/

/-- **Every entry vector is a meta-block** (Design §7.1, "the vectors
exist"): for every choice of an entry per proposer there is a meta-block
with exactly those entries. The model takes the meta-block a validator
enters a view with as an action parameter, so `enter_next` is enabled only if
a meta-block with the echoed entries exists. Not first-order, so the model
does not state it; true by computation where meta-blocks are functions. -/
def EntryVectorsAreMetaBlocks {node nodeset proposer entry mb view : Type}
    (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ g : proposer → entry, ∃ x : mb, ∀ p, th.ent x p = g p

/-- **Every view has an immediate successor**: the views are 1, 2, 3, … and
never run out ("The protocol unfolds in views 1, 2, 3, …", Section 5.1
(`sec:coda:description`)). The model's view order
(`TotalOrderWithMinimum`) also has finite instances, and with a last view
termination fails: a run that enters the last view before GST, with timers
that expire early, has no later view with a correct leader to decide in. So
the termination theorems take this as a hypothesis on the configuration;
the safety results do not need it. `viewsHaveSuccessors_of_enum` derives it
from `ViewOrderEnum` ([ViewOrder.lean](../../ViewOrder.lean)), so it holds
at `view := ℕ`. -/
def ViewsHaveSuccessors (view : Type) [vord : TotalOrderWithMinimum view] : Prop :=
  ∀ V : view, ∃ W, vord.next V W

/-! ## The view order -/

section ViewOrder

variable {view : Type} [vord : TotalOrderWithMinimum view]

/-- Totality, as `≤` or `>`. -/
theorem vle_or_lt (V W : view) : vord.le V W ∨ vord.lt W V := by
  rcases vord.le_total V W with h | h
  · exact Or.inl h
  · by_cases he : W = V
    · subst he; exact Or.inl (vord.le_refl _)
    · exact Or.inr ((vord.le_lt W V).mpr ⟨h, he⟩)

/-- Not above is at most. -/
theorem vle_of_not_lt {V W : view} (h : ¬ vord.lt W V) : vord.le V W :=
  (vle_or_lt V W).resolve_right h

/-- `≤` and different is `<`. -/
theorem vlt_of_le_of_ne {V W : view} (h : vord.le V W) (hne : V ≠ W) : vord.lt V W :=
  (vord.le_lt V W).mpr ⟨h, hne⟩

/-- `<` followed by `≤` is `<`. -/
theorem vlt_of_lt_of_le {U V W : view} (h₁ : vord.lt U V) (h₂ : vord.le V W) : vord.lt U W := by
  refine (vord.le_lt U W).mpr ⟨vord.le_trans _ _ _ (vle_of_lt h₁) h₂, ?_⟩
  rintro rfl
  exact vnot_le_of_lt h₁ h₂

/-- `V + 1` is the least view above `V`. -/
theorem vnext_le {V U W : view} (h : vord.next V U) (hW : vord.lt V W) : vord.le U W :=
  ((vord.next_def V U).mp h).2 W hW

/-- The immediate successor is unique. -/
theorem vnext_unique {V W W' : view} (h : vord.next V W) (h' : vord.next V W') : W = W' :=
  vord.le_antisymm _ _ (vnext_le h (vlt_of_next h')) (vnext_le h' (vlt_of_next h))

/-- The immediate predecessor is unique. -/
theorem vprev_unique {v v' V : view} (h : vord.next v V) (h' : vord.next v' V) : v = v' := by
  rcases vle_or_lt v v' with hle | hlt
  · by_cases he : v = v'
    · exact he
    · exact absurd (vnext_le h (vlt_of_le_of_ne hle he)) (vnot_le_of_lt (vlt_of_next h'))
  · exact absurd (vnext_le h' hlt) (vnot_le_of_lt (vlt_of_next h))

/-- Below `v + 1` is at most `v`. -/
theorem vle_of_lt_next {v V W : view} (h : vord.next v V) (hW : vord.lt W V) : vord.le W v :=
  vle_of_not_lt (fun hvW => vnot_le_of_lt hW (vnext_le h hvW))

/-- Between `v` and `v + 1` there is nothing else. -/
theorem veq_or_eq_of_between {v V C : view} (h : vord.next v V) (h₁ : vord.le v C)
    (h₂ : vord.le C V) : C = v ∨ C = V := by
  by_cases hCV : C = V
  · exact Or.inr hCV
  · exact Or.inl (vord.le_antisymm _ _ (vle_of_lt_next h (vlt_of_le_of_ne h₂ hCV)) h₁)

/-- At most view 1 is view 1. -/
theorem veq_zero_of_le {V : view} (h : vord.le V vord.zero) : V = vord.zero :=
  vord.le_antisymm _ _ h (zero_vle V)

end ViewOrder

/-! ## Time arithmetic

Deadlines are written `τ + k • Δ` for a numeral `k`. -/

section Arith

variable {time : Type} [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]

/-- `k • Δ` is not negative. -/
theorem t_nsmul_nonneg {Δ : time} (h : 0 ≤ Δ) : ∀ n : ℕ, 0 ≤ n • Δ
  | 0 => by rw [zero_nsmul]
  | n + 1 => by rw [succ_nsmul]; exact add_nonneg (t_nsmul_nonneg h n) h

/-- `a • Δ < b • Δ` for `a < b` and `0 < Δ`. -/
theorem t_nsmul_strict {Δ : time} (h : 0 < Δ) {a b : ℕ} (hab : a < b) : a • Δ < b • Δ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [add_nsmul, add_nsmul, one_nsmul, add_assoc]
  exact lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (t_nsmul_nonneg h.le c) h)

/-- `a • Δ ≤ b • Δ` for `a ≤ b` and `0 ≤ Δ`. -/
theorem t_nsmul_mono {Δ : time} (h : 0 ≤ Δ) {a b : ℕ} (hab : a ≤ b) : a • Δ ≤ b • Δ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_nsmul]
  exact le_add_of_nonneg_right (t_nsmul_nonneg h c)

/-- An earlier deadline is earlier. -/
theorem t_lt {Δ : time} (h : 0 < Δ) (τ : time) {a b : ℕ} (hab : a < b) : τ + a • Δ < τ + b • Δ :=
  add_lt_add_of_le_of_lt le_rfl (t_nsmul_strict h hab)

/-- An earlier deadline is not later. -/
theorem t_le {Δ : time} (h : 0 ≤ Δ) (τ : time) {a b : ℕ} (hab : a ≤ b) : τ + a • Δ ≤ τ + b • Δ :=
  add_le_add le_rfl (t_nsmul_mono h hab)

/-- One delay after a deadline is the next deadline. -/
theorem t_step {Δ x τ : time} {a : ℕ} (h : x ≤ τ + a • Δ) : x + Δ ≤ τ + (a + 1) • Δ := by
  rw [succ_nsmul, ← add_assoc]
  exact add_le_add h le_rfl

/-- A deadline is not before its reference. -/
theorem t_self {Δ : time} (h : 0 ≤ Δ) (τ : time) (a : ℕ) : τ ≤ τ + a • Δ :=
  le_add_of_nonneg_right (t_nsmul_nonneg h a)

/-- Some time lies above every time. -/
theorem t_above {Δ : time} (h : 0 < Δ) (τ : time) : ∃ T, τ < T :=
  ⟨τ + Δ, lt_add_of_pos_right _ h⟩

end Arith

/-- **Finitely many facts that each hold from some index on hold together
from one index on.** The untimed form of `exists_common_from_fintype`
([Basic.lean](Basic.lean)), for the "eventually" arguments of Claim 13. -/
theorem exists_common_eventually {α : Type} [Fintype α] (C : α → Prop) (P : α → ℕ → Prop)
    (h : ∀ a, C a → ∃ n, ∀ k, n ≤ k → P a k) : ∃ n, ∀ a, C a → ∀ k, n ≤ k → P a k := by
  have key : ∀ xs : List α, ∃ n, ∀ a ∈ xs, C a → ∀ k, n ≤ k → P a k := by
    intro xs
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
      obtain ⟨nx, hx⟩ := ih
      by_cases ha : C a
      · obtain ⟨na, hna⟩ := h a ha
        refine ⟨max na nx, fun b hb hC k hk => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hna k (le_trans (le_max_left _ _) hk)
        · exact hx b hb' hC k (le_trans (le_max_right _ _) hk)
      · refine ⟨nx, fun b hb hC k hk => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd hC ha
        · exact hx b hb' hC k hk
  obtain ⟨n, hn⟩ := key (Finset.univ : Finset α).toList
  exact ⟨n, fun a ha k hk => hn a (by simp) ha k hk⟩

section Views

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}

/-- The Coda transition system, at the six sorts in scope. -/
local notation "CodaSys" => Coda.relationalTransitionSystem node nodeset proposer entry mb view

/-- Expose an action's transition body in `h` (as in [Steps.lean](Steps.lean)). -/
local macro "coda_tr" h:ident : tactic =>
  `(tactic| (simp only [Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair, everywhere (as in
[Steps.lean](Steps.lean)). -/
local macro "coda_effect" : tactic =>
  `(tactic| simp +unfoldPartialApp [Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Entered, InView, GuardIs, TimerExpired, StartedWith, HasStopped, HasDecided, Sent, Holds,
      AccLock, AccNone, Msg.recv] at *)

/-! ## Two facts about one step and the theory -/

/-- **The leader's entry broadcasts its `PREPARE`** (Algorithm 2, line 33
(`ln:core:on_enter_if_leader`)): if the leader of `w` enters `w` with `x` by
`enter_next`, it has broadcast `PREPARE(w, x)`. -/
theorem enter_next_prepare {st st' : ModelState node nodeset proposer entry mb view}
    {i : node} {v w : view} {x : mb}
    (htr : (CodaSys).tr th st (.enter_next i v w x) st') (hL : th.leader w i = true) :
    Sent st' i (.prepare w x) := by
  coda_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  split at htr
  · subst htr; coda_effect
  · simp_all [instIsSubReaderOfRefl.readFrom_id]

/-- A view has at most one leader (the model's assumption
`leader_functional`). -/
theorem leader_unique (h : (CodaSys).assumptions th) {V : view} {L L' : node}
    (h₁ : th.leader V L = true) (h₂ : th.leader V L' = true) : L = L' := by
  have hf := h.2.1
  simp only [Coda.leader_functional, instIsSubReaderOfRefl.readFrom_id] at hf
  exact hf V L L' h₁ h₂

/-! ## Reachable states: current view, guard, new entries -/

/-- **The views entered at one step are one view**, whoever enters it: the
step's label names it. -/
theorem entered_new_unique {st st' : ModelState node nodeset proposer entry mb view}
    {l : Coda.Label node nodeset proposer entry mb view} (htr : (CodaSys).tr th st l st')
    {i i' : node} {W W' : view} (h0 : ¬ Entered st i W) (h1 : Entered st' i W)
    (h0' : ¬ Entered st i' W') (h1' : Entered st' i' W') : W = W' := by
  rcases entered_set htr h0 h1 with ⟨x, rfl, rfl⟩ | ⟨v, x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases entered_set htr h0' h1' with ⟨x', hl, rfl⟩ | ⟨v', x', hl⟩ | ⟨x', hl⟩ <;>
    first | rfl | (cases hl <;> rfl)

/-- **A validator that has entered a view has a current view** (in every
reachable state): the greatest view it has entered. -/
theorem inView_exists {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) : ∀ i V, Entered st i V → ∃ C, InView st i C := by
  induction hr with
  | init st _ hinit =>
    intro i V h
    exact (false_of_true_false h (Coda.local_entered.init hinit i V)).elim
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro i V h
    by_cases hnew : ∃ W, ¬ Entered st i W ∧ Entered st' i W
    · obtain ⟨W, hW0, hW1⟩ := hnew
      refine ⟨W, hW1, fun U hU => ?_⟩
      by_cases hU0 : Entered st i U
      · rcases entered_step_guard htr hW0 hW1 with
          ⟨x, hl, rfl⟩ | ⟨v, x, hnx, -, C, ⟨-, hCmax⟩, hCv⟩ | ⟨x, -, C, ⟨-, hCmax⟩, hCW⟩
        · rw [hl] at htr
          exact absurd hU0 ((start_effect htr).1 U)
        · exact vle_of_lt (vlt_of_le_of_lt (vord.le_trans _ _ _ (hCmax U hU0) hCv) (vlt_of_next hnx))
        · exact vle_of_lt (vlt_of_le_of_lt (hCmax U hU0) hCW)
      · rw [entered_new_unique htr hU0 hU hW0 hW1]
        exact vord.le_refl _
    · have hold : ∀ W, Entered st' i W → Entered st i W := fun W hW =>
        by_contra (fun h0 => hnew ⟨W, h0, hW⟩)
      obtain ⟨C, hC, hCmax⟩ := ih i V (hold V h)
      exact ⟨C, entered_step htr hC, fun U hU => hCmax U (hold U hU)⟩

/-- **An entered view has a guard** (in every reachable state): each of the
three entries sets one. -/
theorem guard_exists {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) : ∀ i V, Entered st i V → ∃ g, GuardIs st i V g := by
  induction hr with
  | init st _ hinit =>
    intro i V h
    exact (false_of_true_false h (Coda.local_entered.init hinit i V)).elim
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro i V h
    by_cases h0 : Entered st i V
    · obtain ⟨g, hg⟩ := ih i V h0
      exact ⟨g, guard_step htr hg⟩
    · rcases entered_set htr h0 h with ⟨x, rfl, rfl⟩ | ⟨v, x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨x, (start_effect htr).2.2.2.1⟩
      · exact ⟨x, (enter_next_effect htr).2⟩
      · exact ⟨x, (catch_up_effect htr).2⟩

/-! ## Echoes and entries: three invariants -/

/-- **A correct echo of `V` comes from a sender that has entered a view
`≥ V`** (in every reachable state): the view-change rules echo for the
sender's current view, amplification for its current or previous one
(the first observation in the proof of Claim 10
(`clm:coda:echo_implies_entry`)). -/
theorem echo_sender_entered {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) :
    ∀ s V p e, ¬ nset.is_byz s = true → Sent st s (.echo V p e) →
      ∃ Y, Entered st s Y ∧ vord.le V Y := by
  induction hr with
  | init st _ hinit =>
    intro s V p e _ h
    exact (false_of_true_false h (Coda.msg_echo.init hinit s V p e)).elim
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro s V p e hs h
    by_cases h0 : Sent st s (.echo V p e)
    · obtain ⟨Y, hY, hle⟩ := ih s V p e hs h0
      exact ⟨Y, entered_step htr hY, hle⟩
    · obtain ⟨-, -, hg⟩ := echo_step_guard htr h0 h
      rcases hg with ⟨⟨hV, -⟩, -⟩ | ⟨⟨C, ⟨hC, -⟩, hCV⟩, -⟩
      · exact ⟨V, entered_step htr hV, vord.le_refl V⟩
      · rcases hCV with rfl | hnx
        · exact ⟨C, entered_step htr hC, vord.le_refl _⟩
        · exact ⟨C, entered_step htr hC, vle_of_lt (vlt_of_next hnx)⟩

/-- **The views correct validators have entered are closed downward** (in
every reachable state): if a correct validator has entered `Y` and `V ≤ Y`,
some correct validator has entered `V`. An entry above `V` rests on held
echoes, one from a correct sender, who had entered a view at least as high
before; the start enters view 1. This is the "first entry into a view
`≥ V` is into `V`" of the proof of Claim 10 (`clm:coda:echo_implies_entry`),
as an invariant. -/
theorem entered_down {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) :
    ∀ j V Y, ¬ nset.is_byz j = true → Entered st j Y → vord.le V Y →
      ∃ j', ¬ nset.is_byz j' = true ∧ Entered st j' V := by
  induction hr with
  | init st _ hinit =>
    intro j V Y _ h
    exact (false_of_true_false h (Coda.local_entered.init hinit j Y)).elim
  | step st st' hr' hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro j V Y hj h hle
    by_cases h0 : Entered st j Y
    · obtain ⟨j', hj', h'⟩ := ih j V Y hj h0 hle
      exact ⟨j', hj', entered_step htr h'⟩
    · by_cases hVY : V = Y
      · subst hVY
        exact ⟨j, hj, h⟩
      have hlt : vord.lt V Y := vlt_of_le_of_ne hle hVY
      rcases entered_step_guard htr h0 h with ⟨x, -, rfl⟩ | ⟨v, x, hnx, hq, -⟩ | ⟨x, hq, -⟩
      · exact absurd hlt (not_vlt_zero V)
      · obtain ⟨Q, hQ, hall⟩ := hq default
        obtain ⟨S, hSQ, hS⟩ := correct_of_supermajority hQ
        have hsent := Coda.reachable_rcv_echo_sent hr' j S v default _ hj hS (hall S hSQ)
        obtain ⟨Y', hY', hvY'⟩ := echo_sender_entered hr' S v default _ hS hsent
        obtain ⟨j', hj', h'⟩ :=
          ih S V Y' hS hY' (vord.le_trans _ _ _ (vle_of_lt_next hnx hlt) hvY')
        exact ⟨j', hj', entered_step htr h'⟩
      · obtain ⟨Q, hQ, hall⟩ := hq default
        obtain ⟨S, hSQ, hS⟩ := correct_of_gtt hQ
        have hsent := Coda.reachable_rcv_echo_sent hr' j S Y default _ hj hS (hall S hSQ)
        obtain ⟨Y', hY', hYY'⟩ := echo_sender_entered hr' S Y default _ hS hsent
        obtain ⟨j', hj', h'⟩ := ih S V Y' hS hY' (vord.le_trans _ _ _ hle hYY')
        exact ⟨j', hj', entered_step htr h'⟩

/-- **A correct entry above `V` rests on a correct echo of `V`** (in every
reachable state): if a correct validator has entered a view above `V`, some
correct validator has broadcast an echo of view `V`. The step that Claim 14
(`clm:coda:view_floor`) turns into a time bound. -/
theorem echo_below {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) :
    ∀ j V Y, ¬ nset.is_byz j = true → Entered st j Y → vord.lt V Y →
      ∃ s p e, ¬ nset.is_byz s = true ∧ Sent st s (.echo V p e) := by
  induction hr with
  | init st _ hinit =>
    intro j V Y _ h
    exact (false_of_true_false h (Coda.local_entered.init hinit j Y)).elim
  | step st st' hr' hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro j V Y hj h hlt
    by_cases h0 : Entered st j Y
    · obtain ⟨s, p, e, hs, h'⟩ := ih j V Y hj h0 hlt
      exact ⟨s, p, e, hs, sent_step htr h'⟩
    · rcases entered_step_guard htr h0 h with ⟨x, -, rfl⟩ | ⟨v, x, hnx, hq, -⟩ | ⟨x, hq, -⟩
      · exact absurd hlt (not_vlt_zero V)
      · obtain ⟨Q, hQ, hall⟩ := hq default
        obtain ⟨S, hSQ, hS⟩ := correct_of_supermajority hQ
        have hsent := Coda.reachable_rcv_echo_sent hr' j S v default _ hj hS (hall S hSQ)
        by_cases hVv : V = v
        · subst hVv
          exact ⟨S, default, _, hS, sent_step htr hsent⟩
        · obtain ⟨Y', hY', hvY'⟩ := echo_sender_entered hr' S v default _ hS hsent
          obtain ⟨s, p, e, hs, h'⟩ :=
            ih S V Y' hS hY' (vlt_of_lt_of_le (vlt_of_le_of_ne (vle_of_lt_next hnx hlt) hVv) hvY')
          exact ⟨s, p, e, hs, sent_step htr h'⟩
      · obtain ⟨Q, hQ, hall⟩ := hq default
        obtain ⟨S, hSQ, hS⟩ := correct_of_gtt hQ
        have hsent := Coda.reachable_rcv_echo_sent hr' j S Y default _ hj hS (hall S hSQ)
        obtain ⟨Y', hY', hYY'⟩ := echo_sender_entered hr' S Y default _ hS hsent
        obtain ⟨s, p, e, hs, h'⟩ := ih S V Y' hS hY' (vlt_of_lt_of_le hlt hYY')
        exact ⟨s, p, e, hs, sent_step htr h'⟩

/-- **Claim 10 (`clm:coda:echo_implies_entry`)**: if a correct validator
has broadcast an echo of view `V`, some correct validator has entered `V`
(in every reachable state, so before or at the broadcast). -/
theorem echo_implies_entry {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) {s : node} {V : view} {p : proposer} {e : entry}
    (hs : ¬ nset.is_byz s = true) (h : Sent st s (.echo V p e)) :
    ∃ j, ¬ nset.is_byz j = true ∧ Entered st j V := by
  obtain ⟨Y, hY, hle⟩ := echo_sender_entered hr s V p e hs h
  exact entered_down hr s V Y hs hY hle

/-! ## Aliveness and keeping (Claim 12) -/

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] nset cnt in
/-- **Claim 12 (`clm:coda:forever_alive`), at one state**: a message of a
correct sender whose view is `B` or the view below `B` is alive while its
sender has entered no view above `B`. A message of view `W` is abandoned only
by an entry above `W + 1`. -/
theorem alive_of_entered_le {st : ModelState node nodeset proposer entry mb view} {s : node}
    {msg : Msg proposer entry mb view} {B : view} (hsent : Sent st s msg)
    (hB : msg.viewOf = B ∨ vord.next msg.viewOf B) (hle : ∀ W, Entered st s W → vord.le W B) :
    Alive st s msg := by
  refine ⟨hsent, fun U W hU hW => ?_⟩
  rcases hB with hB | hB
  · rw [hB] at hU
    exact vord.le_trans _ _ _ (hle W hW) (vle_of_lt (vlt_of_next hU))
  · rw [← vnext_unique hB hU]
    exact hle W hW

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] nset cnt in
/-- **A validator keeps the messages of views `B` and `B − 1`** while it has
started and entered no view above `B` (Section 5.1
(`sec:coda:description`): "a validator keeps the Coda messages it receives
for its previous view and later views"). -/
theorem keeps_of_entered_le {st : ModelState node nodeset proposer entry mb view} {i : node}
    {v B : view} (hst : Started st i) (hB : v = B ∨ vord.next v B)
    (hle : ∀ W, Entered st i W → vord.le W B) : Keeps st i v := by
  refine ⟨hst, fun W hW => ?_⟩
  rcases hB with rfl | hB
  · exact Or.inl (hle W hW)
  · by_cases hWB : W = B
    · subst hWB
      exact Or.inr hB
    · exact Or.inl (vle_of_lt_next hB (vlt_of_le_of_ne (hle W hW) hWB))

/-! ## Runs -/

variable {time : Type} [LinearOrder time]

/-- **Delivery under a view bound** (N-delivery, Claim 12). If the correct
`s` has sent `msg` by index `j₀`, its view is `B` or the one below, and
throughout the delivery window from `j₀` neither `s` nor the correct `i` has
entered a view above `B` and `i` has started, then `i` holds `msg` from some
index of the window on. -/
theorem deliver [AddCommMonoid time] {Δ : time} (r : TCodaRun th time) (adm : Admissible Δ r)
    {s i : node} (hs : ¬ nset.is_byz s = true) (hi : ¬ nset.is_byz i = true)
    {msg : Msg proposer entry mb view} {j₀ : Nat} {B : view} (hsent : Sent (r.at' j₀) s msg)
    (hB : msg.viewOf = B ∨ vord.next msg.viewOf B)
    (hbound : ∀ n, j₀ ≤ n → r.clk n ≤ r.ref j₀ + Δ →
      (∀ W, Entered (r.at' n) s W → vord.le W B) ∧ Started (r.at' n) i ∧
        ∀ W, Entered (r.at' n) i W → vord.le W B) :
    ∃ n, j₀ ≤ n ∧ r.clk n ≤ r.ref j₀ + Δ ∧ ∀ k, n ≤ k → Holds (r.at' k) i s msg :=
  delivered r adm.delivery adm.noCrash hs hi
    (fun n hn hc => alive_of_entered_le (sent_run r hsent hn) hB (hbound n hn hc).1)
    (fun n hn hc => keeps_of_entered_le (hbound n hn hc).2.1 hB (hbound n hn hc).2.2)

/-- **Finitely many views are entered at each state**: each step enters at
most one view. -/
theorem entered_finite (r : TCodaRun th time) :
    ∀ n, ∃ L : List view, ∀ j Y, Entered (r.at' n) j Y → Y ∈ L
  | 0 => ⟨[], fun j Y h => (false_of_true_false h (Coda.local_entered.init r.starts j Y)).elim⟩
  | n + 1 => by
    obtain ⟨L, hL⟩ := entered_finite r n
    by_cases hnew : ∃ j W, ¬ Entered (r.at' n) j W ∧ Entered (r.at' (n + 1)) j W
    · obtain ⟨j₀, W₀, h0, h1⟩ := hnew
      refine ⟨W₀ :: L, fun j Y h => ?_⟩
      by_cases hY : Entered (r.at' n) j Y
      · exact List.mem_cons_of_mem _ (hL j Y hY)
      · rw [entered_new_unique (r.steps n) hY h h0 h1]
        exact List.mem_cons_self
    · refine ⟨L, fun j Y h => hL j Y (by_contra (fun hY => hnew ⟨j, Y, hY, h⟩))⟩

/-- **The first correct entry into a view**, if some correct validator ever
enters it: the paper's `τ(V)` is the clock at that state. -/
theorem exists_firstCorrectEntry (r : TCodaRun th time) {V : view}
    (h : ∃ n j, ¬ nset.is_byz j = true ∧ Entered (r.at' n) j V) :
    ∃ m, FirstCorrectEntryAt r V m := by
  have hP : ∃ m, ∃ j, ¬ nset.is_byz j = true ∧ Entered (r.at' m) j V := by
    obtain ⟨n, j, hj, hn⟩ := h
    exact ⟨n, j, hj, hn⟩
  exact ⟨Nat.find hP, Nat.find_spec hP, fun k hk i hi hk' => Nat.find_min hP hk ⟨i, hi, hk'⟩⟩

/-- The first correct entry is not after any correct entry. -/
theorem firstCorrectEntry_le (r : TCodaRun th time) {V : view} {m : Nat}
    (hfirst : FirstCorrectEntryAt r V m) {n : Nat} {j : node} (hj : ¬ nset.is_byz j = true)
    (h : Entered (r.at' n) j V) : m ≤ n :=
  Nat.le_of_not_lt (fun hlt => hfirst.2 n hlt j hj h)

/-- **Claim 11 (`clm:coda:entry_downward_closed`)**: the first correct entry
into a view `W` other than view 1 is by `enter_next` from the view `v` below
`W`, on `2f+1` held echoes of `v` for every entry of the meta-block it
enters with, and some correct validator had entered `v` before. Catching up
is excluded: it needs a correct echo of `W`, hence (Claim 10) an earlier
correct entry into `W`. -/
theorem entry_downward_closed (r : TCodaRun th time) {W : view} {m : Nat}
    (hfirst : FirstCorrectEntryAt r W m) (hW : W ≠ vord.zero) :
    ∃ k j v x, m = k + 1 ∧ ¬ nset.is_byz j = true ∧ r.lbl k = .enter_next j v W x ∧
      vord.next v W ∧ EchoQuorum th (r.at' k) j v x ∧
        ∃ j', ¬ nset.is_byz j' = true ∧ Entered (r.at' k) j' v := by
  obtain ⟨⟨j, hj, hm⟩, hmin⟩ := hfirst
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    rcases m with _ | k
    · exact absurd hm (fun h => false_of_true_false h (Coda.local_entered.init r.starts j W))
    · exact ⟨k, rfl⟩
  have h0 : ¬ Entered (r.at' k) j W := hmin k (Nat.lt_succ_self k) j hj
  have htr := r.steps k
  rcases entered_set htr h0 hm with ⟨x, -, rfl⟩ | ⟨v, x, hl⟩ | ⟨x, hl⟩
  · exact absurd rfl hW
  · rw [hl] at htr
    obtain ⟨-, -, -, hnx, hq⟩ := (enter_next_enabled_iff _ j v W x).mp ⟨_, htr⟩
    obtain ⟨Q, hQ, hall⟩ := hq default
    obtain ⟨S, hSQ, hS⟩ := correct_of_supermajority hQ
    have hsent := Coda.reachable_rcv_echo_sent (r.reachable k) j S v default _ hj hS (hall S hSQ)
    exact ⟨k, j, v, x, rfl, hj, hl, hnx, hq, echo_implies_entry (r.reachable k) hS hsent⟩
  · rw [hl] at htr
    obtain ⟨-, -, -, hq⟩ := (catch_up_enabled_iff _ j W x).mp ⟨_, htr⟩
    obtain ⟨Q, hQ, hall⟩ := hq default
    obtain ⟨S, hSQ, hS⟩ := correct_of_gtt hQ
    have hsent := Coda.reachable_rcv_echo_sent (r.reachable k) j S W default _ hj hS (hall S hSQ)
    obtain ⟨j', hj', h'⟩ := echo_implies_entry (r.reachable k) hS hsent
    exact absurd h' (hmin k (Nat.lt_succ_self k) j' hj')

/-! ## The view floor (Claim 14) -/

section Floor

variable [AddCommMonoid time] [IsOrderedCancelAddMonoid time]

/-- **Claim 14 (`clm:coda:view_floor`)**: if the first correct entry into
`V` is at a state `m` at or after GST, no correct validator has broadcast an
echo of `V` at any state before `τ(V) + 5Δ`, where `τ(V) = r.clk m`. The
first correct echo of `V` is not an amplification (which needs an earlier
one); it is a view-change rule, which needs the sender's timer of `V`, and
that sender entered `V` at or after `τ(V) ≥ GST`, so its timer expires no
earlier than `5Δ` later (T-punctual). -/
theorem view_floor {Δ : time} (r : TCodaRun th time) (hp : TimerPunctual Δ r) {V : view} {m : Nat}
    (hfirst : FirstCorrectEntryAt r V m) (hg : r.gst ≤ r.clk m) :
    ∀ n s p e, ¬ nset.is_byz s = true → Sent (r.at' n) s (.echo V p e) →
      r.clk m + 5 • Δ ≤ r.clk n := by
  intro n
  induction n with
  | zero =>
    intro s p e _ h
    exact (false_of_true_false h (Coda.msg_echo.init r.starts s V p e)).elim
  | succ n ih =>
    intro s p e hs h
    by_cases h0 : Sent (r.at' n) s (.echo V p e)
    · exact le_trans (ih s p e hs h0) (r.clk_mono n)
    · obtain ⟨-, -, hg'⟩ := echo_step_guard (r.steps n) h0 h
      rcases hg' with ⟨⟨hV, -⟩, ht⟩ | ⟨-, Q, hQ, hall⟩
      · obtain ⟨e', -, hent⟩ := exists_entersAt r hV
        have hc : r.clk m ≤ r.clk e' := r.clk_le_of_le (firstCorrectEntry_le r hfirst hs hent.1)
        have h5 := timer_not_before r hp hs hent (le_trans hg hc) ht
        exact le_trans (add_le_add hc le_rfl) (le_trans h5 (r.clk_mono n))
      · obtain ⟨S, hSQ, hS⟩ := correct_of_gtt hQ
        exact le_trans (ih S p e hS (Coda.reachable_rcv_echo_sent (r.reachable n) s S V p e hs hS
          (hall S hSQ))) (r.clk_mono n)

/-- **No correct entry above a view before `5Δ` after its first entry**
(Claim 14 (`clm:coda:view_floor`), "hence `τ(V + 1) ≥ τ(V) + 5Δ`"): a correct
entry above `V` rests on a correct echo of `V`. -/
theorem above_floor {Δ : time} (r : TCodaRun th time) (hp : TimerPunctual Δ r) {V : view} {m : Nat}
    (hfirst : FirstCorrectEntryAt r V m) (hg : r.gst ≤ r.clk m) {n : Nat} {j : node} {W : view}
    (hj : ¬ nset.is_byz j = true) (h : Entered (r.at' n) j W) (hlt : vord.lt V W) :
    r.clk m + 5 • Δ ≤ r.clk n := by
  obtain ⟨s, p, e, hs, hsent⟩ := echo_below (r.reachable n) j V W hj h hlt
  exact view_floor r hp hfirst hg n s p e hs hsent

/-- **No correct entry two views above a view before `10Δ` after its first
entry** (Claim 14 (`clm:coda:view_floor`) twice: "`τ(V* + 2) ≥ T + 10Δ`" in
the proof of Lemma 12 (`lem:coda:termination`)). -/
theorem above_floor_two {Δ : time} (hΔ : 0 ≤ Δ) (r : TCodaRun th time) (hp : TimerPunctual Δ r)
    {V U : view} {m : Nat} (hfirst : FirstCorrectEntryAt r V m) (hg : r.gst ≤ r.clk m)
    (hU : vord.next V U) {n : Nat} {j : node} {W : view} (hj : ¬ nset.is_byz j = true)
    (h : Entered (r.at' n) j W) (hlt : vord.lt U W) : r.clk m + 10 • Δ ≤ r.clk n := by
  obtain ⟨j', hj', hU'⟩ := entered_down (r.reachable n) j U W hj h (vle_of_lt hlt)
  obtain ⟨m', hm'⟩ := exists_firstCorrectEntry r ⟨n, j', hj', hU'⟩
  obtain ⟨j'', hj'', hU''⟩ := hm'.1
  have h1 : r.clk m + 5 • Δ ≤ r.clk m' := above_floor r hp hfirst hg hj'' hU'' (vlt_of_next hU)
  have hg' : r.gst ≤ r.clk m' := le_trans hg (le_trans (t_self hΔ _ 5) h1)
  have h2 := above_floor r hp hm' hg' hj h hlt
  calc r.clk m + 10 • Δ = r.clk m + 5 • Δ + 5 • Δ := by rw [add_assoc, ← add_nsmul]
    _ ≤ r.clk m' + 5 • Δ := add_le_add h1 le_rfl
    _ ≤ r.clk n := h2

end Floor

end Views

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.echo_implies_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.echo_implies_entry

/--
info: 'Coda.entry_downward_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.entry_downward_closed

/--
info: 'Coda.alive_of_entered_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.alive_of_entered_le

/--
info: 'Coda.view_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.view_floor

/--
info: 'Coda.above_floor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.above_floor_two
