import QuantumCadence.Composed.Schedule
import QuantumCadence.Gate.Actions

/-! # Composed.Witness.Actions — the glue's and the gate's actions, by their effects

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3. A run is
built one transition at a time, and a transition of a Veil model is its
action's guards together with the post-state its update computes. This file
states that, once per action of the glue ([Glue.lean](../../Glue.lean)) and
of the gate ([Gate.lean](../../Gate.lean)) that the composed witness takes:
if the guards hold and every field of a candidate post-state is what the
update makes of it, the candidate is the transition's post-state
(`tr_<action>`). Each is proven by unfolding the action's generated
transition, so nothing here is assumed. The glue's `on_deadline` has none:
the witness never declines.

Conversely, `<action>_guards` reads guards off an enabled handler of the
glue: what (G-eager) needs to show that no handler is enabled when the
clock moves. -/

namespace Composed.Witness

open QuantumCadence

/-! ## The glue -/

section Glue

open Classical

variable {node nodeset slot proposal mb time ostate scstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [orch : OrchestratorSafety node slot ostate time (fun n => nset.is_byz n)]
  [sc : SlotConsensusSafety slot node proposal mb scstate (fun n => nset.is_byz n)]
  {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
  {st st' : Glue.State (Glue.FieldAbstractType node nodeset slot proposal mb time ostate scstate)}

set_option hygiene false in
/-- The transition system of the glue. -/
local notation "GSys" => Glue.relationalTransitionSystem node nodeset slot proposal mb time ostate scstate

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "glue_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id])

/-- Unfold a glue action's transition to its guards and update. -/
local macro "glue_mk" : tactic =>
  `(tactic| (simp only [Glue.relationalTransitionSystem, Glue.Next, Glue.NextAct, trSimp]
             glue_field_simp))

/-- Turn an enabledness hypothesis of the glue into the action's guards. -/
local macro "glue_enabled" h:ident : tactic =>
  `(tactic| (simp only [Enabled, Glue.relationalTransitionSystem, Glue.Next, Glue.NextAct] at $h:ident
             simp only [trSimp] at $h:ident
             simp +unfoldPartialApp [
               Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
               Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
               Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
               instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
               instIsSubReaderOfRefl.readFrom_id, and_assoc] at $h:ident))

set_option maxHeartbeats 2000000

/-- The orchestrator's internal step, as a glue transition. -/
theorem tr_orch_step {a : ostate} (h : orch.step st.os a) (hos : st'.os = a)
    (hsc : st'.sc_state = st.sc_state) (hap : st'.local_appended = st.local_appended) :
    (GSys).tr th st (.orch_step a) st' := by
  obtain ⟨_, _, _⟩ := st'
  simp only at hos hsc hap
  subst hos hsc hap
  glue_mk
  exact h

/-- Slot `x`'s internal step, as a glue transition. -/
theorem tr_sc_step {x : slot} {a : scstate} (h : sc.step (st.sc_state x) a) (hos : st'.os = st.os)
    (hsc : ∀ y, st'.sc_state y = if y = x then a else st.sc_state y)
    (hap : st'.local_appended = st.local_appended) :
    (GSys).tr th st (.sc_step x a) st' := by
  obtain ⟨_, _, _⟩ := st'
  simp only at hos hsc hap
  subst hos hap
  glue_mk
  refine ⟨h, ?_⟩
  intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]

/-- The `open(s)` handler's `participate()`, as a glue transition. -/
theorem tr_on_open {i : node} {x : slot} {a : scstate} (hi : ¬ nset.is_byz i = true)
    (ho : orch.opened st.os i x) (hnp : ¬ th.is_proposer i x = true)
    (hp : ¬ sc.participating (st.sc_state x) i)
    (h : sc.participate (st.sc_state x) i a) (hos : st'.os = st.os)
    (hsc : ∀ y, st'.sc_state y = if y = x then a else st.sc_state y)
    (hap : st'.local_appended = st.local_appended) :
    (GSys).tr th st (.on_open i x a) st' := by
  obtain ⟨_, _, _⟩ := st'
  simp only at hos hsc hap
  subst hos hap
  glue_mk
  simp only [Bool.not_eq_true] at hi hnp
  refine ⟨hi, ho, hnp, hp, h, ?_⟩
  intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]

/-- A proposer's `propose(p)`, as a glue transition. -/
theorem tr_on_propose {i : node} {x : slot} {p : proposal} {a : scstate} (hi : ¬ nset.is_byz i = true)
    (ho : orch.opened st.os i x) (hprop : th.is_proposer i x = true)
    (hp : ¬ sc.participating (st.sc_state x) i)
    (h : sc.propose (st.sc_state x) i p a) (hos : st'.os = st.os)
    (hsc : ∀ y, st'.sc_state y = if y = x then a else st.sc_state y)
    (hap : st'.local_appended = st.local_appended) :
    (GSys).tr th st (.on_propose i x p a) st' := by
  obtain ⟨_, _, _⟩ := st'
  simp only at hos hsc hap
  subst hos hap
  glue_mk
  simp only [Bool.not_eq_true] at hi
  refine ⟨hi, ho, hprop, hp, h, ?_⟩
  intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]

/-- The halt handler's `complete(s)`, as a glue transition. -/
theorem tr_on_halt {i : node} {x : slot} {a : ostate} (hi : ¬ nset.is_byz i = true)
    (ho : orch.opened st.os i x) (hh : sc.halted (st.sc_state x) i)
    (hnc : ¬ orch.completed st.os i x) (h : orch.complete st.os i x a) (hos : st'.os = a)
    (hsc : st'.sc_state = st.sc_state) (hap : st'.local_appended = st.local_appended) :
    (GSys).tr th st (.on_halt i x a) st' := by
  obtain ⟨_, _, _⟩ := st'
  simp only at hos hsc hap
  subst hos hsc hap
  glue_mk
  simp only [Bool.not_eq_true] at hi
  exact ⟨hi, ho, hh, hnc, h⟩

/-- The append of a finalized meta-block, as a glue transition. -/
theorem tr_append {i : node} {x : slot} {v : mb} (hi : ¬ nset.is_byz i = true)
    (hf : sc.finalized (st.sc_state x) i v) (hna : ∀ v', st.local_appended i x v' = false)
    (hready : ∀ y, slot_ord.le y x → y ≠ x → ∃ w, st.local_appended i y w = true)
    (hos : st'.os = st.os) (hsc : st'.sc_state = st.sc_state)
    (hap : ∀ j y w, st'.local_appended j y w = true ↔ ((j = i ∧ y = x ∧ w = v) ∨ st.local_appended j y w = true)) :
    (GSys).tr th st (.append i x v) st' := by
  obtain ⟨_, _, _⟩ := st'
  simp only at hos hsc hap
  subst hos hsc
  glue_mk
  simp only [Bool.not_eq_true] at hi
  refine ⟨hi, hf, hna, fun y hy hne => hready y hy hne, ?_⟩
  intro j y w
  rw [Bool.eq_iff_iff, hap j y w]
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : y = x
    · subst h2
      by_cases h3 : w = v
      · subst h3; simp
      · simp [h3, Ne.symm h3]
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-! ### Guards of an enabled handler -/

/-- An enabled `on_open` has its slot opened and not participated in. -/
theorem on_open_guards {i : node} {x : slot} {a : scstate}
    (h : Enabled (GSys) th st (.on_open i x a)) :
    orch.opened st.os i x ∧ ¬ sc.participating (st.sc_state x) i := by
  glue_enabled h
  obtain ⟨_, h2, _, h4, _⟩ := h
  exact ⟨h2, h4⟩

/-- An enabled `on_propose` has its slot opened and not participated in. -/
theorem on_propose_guards {i : node} {x : slot} {p : proposal} {a : scstate}
    (h : Enabled (GSys) th st (.on_propose i x p a)) :
    orch.opened st.os i x ∧ ¬ sc.participating (st.sc_state x) i := by
  glue_enabled h
  obtain ⟨_, h2, _, h4, _⟩ := h
  exact ⟨h2, h4⟩

/-- An enabled `on_deadline` has its slot not opened and its deadline
passed. -/
theorem on_deadline_guards {i : node} {x : slot} {a : scstate}
    (h : Enabled (GSys) th st (.on_deadline i x a)) :
    ¬ orch.opened st.os i x ∧ sc.deadline_passed (st.sc_state x) := by
  glue_enabled h
  obtain ⟨_, h2, h3, _⟩ := h
  exact ⟨h2, h3⟩

/-- An enabled `on_halt` has its slot opened and not completed. -/
theorem on_halt_guards {i : node} {x : slot} {a : ostate}
    (h : Enabled (GSys) th st (.on_halt i x a)) :
    orch.opened st.os i x ∧ ¬ orch.completed st.os i x := by
  glue_enabled h
  obtain ⟨_, h2, _, h4, _⟩ := h
  exact ⟨h2, h4⟩

/-- An enabled `append` has its meta-block finalized and its slot not
appended. -/
theorem append_guards {i : node} {x : slot} {v : mb}
    (h : Enabled (GSys) th st (.append i x v)) :
    sc.finalized (st.sc_state x) i v ∧ ∀ w, st.local_appended i x w = false := by
  glue_enabled h
  obtain ⟨_, h2, h3, _⟩ := h
  exact ⟨h2, fun w => by simpa using h3 w⟩

end Glue

/-! ## The gate -/

section Gate

open Classical

variable {node nodeset slot time : Type} [Inhabited node] [Inhabited nodeset] [Inhabited slot]
  [Inhabited time] [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot]
  [time_ord : TotalOrder time]
  {th : Gate.Theory node nodeset slot time}
  {st st' : Gate.State (Gate.FieldAbstractType node nodeset slot time)}

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "gfs" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id])

/-- Split the candidate post-state into its fields, substitute the
unchanged ones, and unfold the transition to its guards and update. -/
local macro "gstruct" : tactic =>
  `(tactic| (obtain ⟨_, _, _⟩ := st'
             simp only at *
             subst_vars
             simp only [Gate.relationalTransitionSystem, Gate.Next, Gate.NextAct, trSimp]
             gfs))

set_option maxHeartbeats 2000000

/-- The clock's `tick` to `t`, as a gate transition. -/
theorem tr_tick {t : time} (h : TotalOrder.le st.now t) (hnow : st'.now = t)
    (ho : st'.local_opened = st.local_opened) (hc : st'.local_completed = st.local_completed) :
    (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.tick t) st' := by
  gstruct
  exact h

/-- `i`'s opening of `s`, as a gate transition. -/
theorem tr_open_slot {i : node} {s : slot} (hi : ¬ nset.is_byz i = true)
    (hno : st.local_opened i s = false)
    (hnow : TotalOrder.le (th.start_time s) st.now)
    (hbelow : ∀ s', TotalOrder.le s' s → s' ≠ s → st.local_opened i s' = true)
    (hgate : ∀ s', th.behind s' s = true → st.local_completed i s' = true)
    (hnow' : st'.now = st.now)
    (hop : ∀ j x, st'.local_opened j x = true ↔ ((j = i ∧ x = s) ∨ st.local_opened j x = true))
    (hc : st'.local_completed = st.local_completed) :
    (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.open_slot i s) st' := by
  gstruct
  simp only [Bool.not_eq_true] at hi
  refine ⟨hi, hno, hnow, fun s' h1 h2 => hbelow s' h1 h2, hgate, ?_⟩
  intro j x
  rw [Bool.eq_iff_iff, hop j x]
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : x = s
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- `i`'s `complete(s)`, as a gate transition. -/
theorem tr_complete_slot {i : node} {s : slot} (hi : ¬ nset.is_byz i = true)
    (ho : st.local_opened i s = true)
    (hnc : st.local_completed i s = false) (hnow : st'.now = st.now)
    (hop : st'.local_opened = st.local_opened)
    (hc : ∀ j x, st'.local_completed j x = true ↔ ((j = i ∧ x = s) ∨ st.local_completed j x = true)) :
    (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.complete_slot i s) st' := by
  gstruct
  simp only [Bool.not_eq_true] at hi
  refine ⟨hi, ho, hnc, ?_⟩
  intro j x
  rw [Bool.eq_iff_iff, hc j x]
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : x = s
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

end Gate

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.tr_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.tr_append

/--
info: 'Composed.Witness.on_deadline_guards' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.on_deadline_guards

/--
info: 'Composed.Witness.tr_open_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.tr_open_slot
