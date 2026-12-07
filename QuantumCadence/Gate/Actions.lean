import QuantumCadence.Gate.Compose
import QuantumCadence.Fairness

/-! # Gate.Actions — the gate's three actions, read off their transition bodies

What each action of the gate ([Gate.lean](../Gate.lean)) needs in order to
fire, and what it changes, as plain-Lean lemmas over the model's generated
transition system. The timed claims ([Induction.lean](Induction.lean)) and
the run that shows their premises satisfiable ([EagerRun.lean](EagerRun.lean))
use them; nothing here is assumed.

* **The guards are the enabledness.** `enabled_tick_iff`,
  `enabled_open_slot_iff` and `enabled_complete_slot_iff` say that an
  action's label is enabled ([Fairness.lean](../Fairness.lean)) exactly when
  its `require` lines hold. `open_slot`'s three conditions are the rule's,
  in its order.
* **The effects.** `tick` sets the clock (`tick_clock`), `open_slot` adds one
  pair to `local_opened` (`open_slot_opened`), `complete_slot` one pair to
  `local_completed` (`complete_slot_completed`). Every other row is framed by
  the lemmas Veil generates at `#gen_spec` (`Gate.tick.frame_local_opened`
  and its siblings), restated here over the contract's observables
  (`Opened`, `Completed`, `Clock`).
* **The initial state.** Every configuration has one (`init_exists`), and
  its clock reads the configured genesis time (`init_clock`); that nothing
  is opened or completed is [Compose.lean](Compose.lean)'s
  `init_not_opened` and `init_not_completed`.
* **The assumptions.** The model has none (`assumptions_trivial`). -/

/- Maintainer notes. The macros are the ones of [Compose.lean](Compose.lean),
which keeps them local. -/

open Veil QuantumCadence

namespace Gate
open Classical

variable {node nodeset slot time : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited time]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  {th : Gate.Theory node nodeset slot time}
  {st st' : Gate.State (Gate.FieldAbstractType node nodeset slot time)}

/-- Expose one action's transition body. -/
local macro "gate_tr" h:ident : tactic =>
  `(tactic| (simp only [Gate.relationalTransitionSystem, Gate.Next, Gate.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation, in every hypothesis and the goal. -/
local macro "gate_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [Opened, Completed, Clock,
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

/-- Turn an enabledness goal into the action's guards. -/
local macro "gate_enabled" : tactic =>
  `(tactic| simp only [Enabled, Gate.relationalTransitionSystem, Gate.Next,
      Gate.NextAct, trSimp])

/-! ## The assumptions and the initial state -/

/-- The gate assumes nothing of its configuration. -/
theorem assumptions_trivial :
    (Gate.relationalTransitionSystem node nodeset slot time).assumptions th := by
  simp only [Gate.relationalTransitionSystem, Gate.Assumptions]

/-- Every configuration has an initial state. -/
theorem init_exists (th : Gate.Theory node nodeset slot time) :
    ∃ st, (Gate.relationalTransitionSystem node nodeset slot time).init th st := by
  simp only [Gate.relationalTransitionSystem, Gate.Init, trSimp]
  exact ⟨_, rfl⟩

/-- Initially the clock reads the configured genesis time. -/
theorem init_clock
    (hi : (Gate.relationalTransitionSystem node nodeset slot time).init th st) :
    Clock st = th.genesis_time := by
  simp only [Gate.relationalTransitionSystem, Gate.Init,
    Gate.initializer.ext.tr] at hi
  subst_vars
  gate_field_simp

/-! ## `tick` -/

/-- **`tick t` is enabled exactly when `t` is not before the clock.** -/
theorem enabled_tick_iff {t : time} :
    Enabled (Gate.relationalTransitionSystem node nodeset slot time) th st (.tick t) ↔
      TotalOrder.le (Clock st) t := by
  gate_enabled
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- The clock can advance to any later time, or stay where it is. -/
theorem enabled_tick {t : time} (h : TotalOrder.le (Clock st) t) :
    Enabled (Gate.relationalTransitionSystem node nodeset slot time) th st (.tick t) :=
  enabled_tick_iff.2 h

/-- **What `tick t` does** to the clock: it reads `t`. -/
theorem tick_clock {t : time}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.tick t) st') :
    Clock st' = t := by
  gate_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  gate_field_simp

/-- `tick` opens nothing. -/
theorem tick_opened {t : time}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.tick t) st')
    (j : node) (x : slot) : Opened st' j x ↔ Opened st j x := by
  simp only [Opened, Gate.tick.frame_local_opened htr]

/-- `tick` completes nothing. -/
theorem tick_completed {t : time}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.tick t) st')
    (j : node) (x : slot) : Completed st' j x ↔ Completed st j x := by
  simp only [Completed, Gate.tick.frame_local_completed htr]

/-! ## `open_slot` -/

/-- **The opening's guards are its enabledness**: `open_slot i s` is enabled
exactly when `i` is correct, has not opened `s`, `s` has started, `i` has
opened every smaller slot, and `i` has completed every slot behind `s`. -/
theorem enabled_open_slot_iff {i : node} {s : slot} :
    Enabled (Gate.relationalTransitionSystem node nodeset slot time) th st (.open_slot i s) ↔
      (¬ nset.is_byz i ∧ ¬ Opened st i s ∧ TotalOrder.le (th.start_time s) (Clock st) ∧
        (∀ s', TotalOrder.le s' s → s' ≠ s → Opened st i s') ∧
        (∀ s', th.behind s' s = true → Completed st i s')) := by
  gate_enabled
  exact ⟨fun ⟨_, h1, h2, h3, h4, h5, _⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨_, h1, h2, h3, h4, h5, rfl⟩⟩

/-- The opening is enabled once its guards hold. -/
theorem enabled_open_slot {i : node} {s : slot}
    (hi : ¬ nset.is_byz i) (hno : ¬ Opened st i s)
    (hnow : TotalOrder.le (th.start_time s) (Clock st))
    (hbelow : ∀ s', TotalOrder.le s' s → s' ≠ s → Opened st i s')
    (hgate : ∀ s', th.behind s' s = true → Completed st i s') :
    Enabled (Gate.relationalTransitionSystem node nodeset slot time) th st (.open_slot i s) :=
  enabled_open_slot_iff.2 ⟨hi, hno, hnow, hbelow, hgate⟩

/-- **What the opening does** to `local_opened`: it adds the one pair. -/
theorem open_slot_opened {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.open_slot i s) st')
    (j : node) (x : slot) : Opened st' j x ↔ (Opened st j x ∨ (j = i ∧ x = s)) := by
  gate_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  gate_field_simp
  exact ⟨fun h => h.elim (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩) Or.inl,
    fun h => h.elim Or.inr (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)⟩

/-- The opening completes nothing. -/
theorem open_slot_completed {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.open_slot i s) st')
    (j : node) (x : slot) : Completed st' j x ↔ Completed st j x := by
  simp only [Completed, Gate.open_slot.frame_local_completed htr]

/-- The opening leaves the clock where it is. -/
theorem open_slot_clock {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.open_slot i s) st') :
    Clock st' = Clock st := by
  simp only [Clock, Gate.open_slot.frame_now htr]

/-! ## `complete_slot` -/

/-- **The completion's guards are its enabledness**: `complete_slot i s` is
enabled exactly when `i` is correct, has opened `s` and has not completed
it. -/
theorem enabled_complete_slot_iff {i : node} {s : slot} :
    Enabled (Gate.relationalTransitionSystem node nodeset slot time) th st (.complete_slot i s) ↔
      (¬ nset.is_byz i ∧ Opened st i s ∧ ¬ Completed st i s) := by
  gate_enabled
  exact ⟨fun ⟨_, h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨_, h1, h2, h3, rfl⟩⟩

/-- The completion is enabled once its guards hold. -/
theorem enabled_complete_slot {i : node} {s : slot}
    (hi : ¬ nset.is_byz i) (hop : Opened st i s) (hno : ¬ Completed st i s) :
    Enabled (Gate.relationalTransitionSystem node nodeset slot time) th st (.complete_slot i s) :=
  enabled_complete_slot_iff.2 ⟨hi, hop, hno⟩

/-- **What the completion does** to `local_completed`: it adds the one pair. -/
theorem complete_slot_completed {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.complete_slot i s) st')
    (j : node) (x : slot) : Completed st' j x ↔ (Completed st j x ∨ (j = i ∧ x = s)) := by
  gate_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  gate_field_simp
  exact ⟨fun h => h.elim (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩) Or.inl,
    fun h => h.elim Or.inr (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)⟩

/-- The completion opens nothing. -/
theorem complete_slot_opened {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.complete_slot i s) st')
    (j : node) (x : slot) : Opened st' j x ↔ Opened st j x := by
  simp only [Opened, Gate.complete_slot.frame_local_opened htr]

/-- The completion leaves the clock where it is. -/
theorem complete_slot_clock {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.complete_slot i s) st') :
    Clock st' = Clock st := by
  simp only [Clock, Gate.complete_slot.frame_now htr]

end Gate

/-! ## The pinned trust base

Read off Veil's own transition definitions; the standard Lean trio and
nothing else. -/

/--
info: 'Gate.enabled_open_slot_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.enabled_open_slot_iff

/--
info: 'Gate.open_slot_opened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.open_slot_opened

/--
info: 'Gate.complete_slot_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.complete_slot_completed

/--
info: 'Gate.init_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.init_clock
