import QuantumCadence.Gate.Certify
import QuantumCadence.SlotInterfaces

/-! # GateCompose — `Gate ⊨ OrchestratorSafety`

The gate's transition system ([Gate.lean](../Gate.lean)) packaged as the
state-level orchestrator contract of [SlotInterfaces.lean](../SlotInterfaces.lean).
This is the only file of the `Gate` family that imports the contract.

**The instance** (`Gate.orchestratorSafety`). `init`, `step`, `trans` and
`reachable` are the model's own relations; the input `complete st i s st'`
is the action `complete_slot i s`, and every other label is an internal
`step` (`Label.isComplete`); `opened` is `local_opened`, `completed` is
`local_completed` and `clock` is `now`, each read at the canonical field
representation; `start_time` is the theory's immutable of that name; `byz`
is the Byzantine predicate of the module's `ByzNodeSet` instance.

Each `OrchestratorSafety` field and what discharges it.

* **`integrity_timing`** — `safety [opened_after_start]`, through its
  reachability projection in [Certify.lean](Certify.lean).
* **`no_skip`** — `safety [opened_prefix_closed]` verbatim.
* **`monotonicity`** — `safety [opened_prefix_closed]`: the field speaks
  about a slot below an opened one that is not opened itself, and no
  reachable state has one.
* **`opened_mono`, `completed_mono`** — the rows are only ever set (Veil's
  generated monotonicity lemmas `Gate.local_opened.mono`,
  `Gate.local_completed.mono`).
* **`complete_effect`, `complete_frame`, `completed_step_frame`** — the
  transition bodies: only `complete_slot` writes `local_completed`, and only
  its own pair.
* **`init_opened`, `init_completed`** — the initializer.
* **`step_trans`, `complete_trans`, `reachable_init`, `reachable_trans`** —
  the reachability constructors.

The instance holds for every theory: every gate relation, every starting
time and every initial clock value. -/

-- No `open Veil`: the DSL's scoped keywords may collide with field names
-- (CLAUDE.md, "Tool rules").

namespace Gate

open Classical

variable {node nodeset slot time : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited time]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]

/-- The abstract field representation of the gate's state at the canonical
`Classical` instances. -/
local macro "afr%" f:ident : term =>
  `(@Gate.instAbstractFieldRepresentation node nodeset slot time
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    $f)

/-- `i` has opened `s`: the row `local_opened`, the contract's `open(s)`
observable. -/
noncomputable abbrev Opened (st : Gate.State (Gate.FieldAbstractType node nodeset slot time))
    (i : node) (s : slot) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Gate.State.Label.local_opened) st.local_opened i s = true

/-- `i` has completed `s`: the row `local_completed`, the contract's record of
the `complete(s)` input. -/
noncomputable abbrev Completed (st : Gate.State (Gate.FieldAbstractType node nodeset slot time))
    (i : node) (s : slot) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Gate.State.Label.local_completed) st.local_completed i s = true

/-- The model's clock `now`: the contract's `clock`. -/
noncomputable abbrev Clock (st : Gate.State (Gate.FieldAbstractType node nodeset slot time)) : time :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Gate.State.Label.now) st.now

/-- The labels of the `complete(s)` input; every other label is an internal
step of the orchestrator. -/
def Label.isComplete : Gate.Label node nodeset slot time → Prop
  | .complete_slot _ _ => True
  | _ => False

/-- Expose one action's transition body in `h`. -/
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
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at *)

section StepFacts
variable {th : Gate.Theory node nodeset slot time}
  {st st' : Gate.State (Gate.FieldAbstractType node nodeset slot time)}

/-- An opening stands across every action: Veil's generated monotonicity
lemma of `local_opened`. -/
theorem opened_mono_tr {l : Gate.Label node nodeset slot time}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st l st')
    (j : node) (s0 : slot) (h : Opened st j s0) : Opened st' j s0 :=
  Gate.local_opened.mono htr j s0 h

/-- A completion stands across every action: Veil's generated monotonicity
lemma of `local_completed`. -/
theorem completed_mono_tr {l : Gate.Label node nodeset slot time}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st l st')
    (j : node) (s0 : slot) (h : Completed st j s0) : Completed st' j s0 :=
  Gate.local_completed.mono htr j s0 h

/-- Internal steps leave `local_completed` untouched: Veil's generated
per-action frame lemmas. -/
theorem completed_frame_internal {l : Gate.Label node nodeset slot time}
    (hl : ¬ Label.isComplete l)
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st l st')
    (j : node) (s0 : slot) : Completed st' j s0 ↔ Completed st j s0 := by
  cases l with
  | complete_slot => exact (hl trivial).elim
  | tick => simp only [Completed, Gate.tick.frame_local_completed htr]
  | open_slot => simp only [Completed, Gate.open_slot.frame_local_completed htr]

/-- `complete(s)` at `i` records nothing but `(i, s)`. -/
theorem complete_frame_other {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.complete_slot i s) st')
    (j : node) (s0 : slot) (hne : j ≠ i ∨ s0 ≠ s) : Completed st' j s0 ↔ Completed st j s0 := by
  gate_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); gate_field_simp
  intro hij hs
  subst hij; subst hs
  rcases hne with h | h <;> exact absurd rfl h

/-- `complete(s)` at `i` records `(i, s)`. -/
theorem complete_effect_tr {i : node} {s : slot}
    (htr : (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.complete_slot i s) st') :
    Completed st' i s := by
  gate_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); gate_field_simp

/-- Initially nothing is opened: Veil's generated initial-value lemma. -/
theorem init_not_opened
    (hinit : (Gate.relationalTransitionSystem node nodeset slot time).init th st)
    (i : node) (s : slot) : ¬ Opened st i s :=
  fun h => Bool.false_ne_true ((Gate.local_opened.init hinit i s).symm.trans h)

/-- Initially nothing is completed: Veil's generated initial-value lemma. -/
theorem init_not_completed
    (hinit : (Gate.relationalTransitionSystem node nodeset slot time).init th st)
    (i : node) (s : slot) : ¬ Completed st i s :=
  fun h => Bool.false_ne_true ((Gate.local_completed.init hinit i s).symm.trans h)

end StepFacts

/-- **`Gate ⊨ OrchestratorSafety`.** For every theory `th` of the gate (the
slots' starting times, the gate relation `behind`, the initial clock value)
and every quorum system `nset`, the model's transition system is an instance
of the state-level orchestrator contract, with the fault pattern
`nset.is_byz`. Every field is proven; the header of this file lists what
discharges each. -/
@[implicit_reducible]
noncomputable def orchestratorSafety (th : Gate.Theory node nodeset slot time) :
    OrchestratorSafety node slot (Gate.State (Gate.FieldAbstractType node nodeset slot time))
      time (fun n => nset.is_byz n) where
  init st := (Gate.relationalTransitionSystem node nodeset slot time).assumptions th ∧
    (Gate.relationalTransitionSystem node nodeset slot time).init th st
  step st st' := ∃ l, ¬ Label.isComplete l ∧
    (Gate.relationalTransitionSystem node nodeset slot time).tr th st l st'
  complete st i s st' :=
    (Gate.relationalTransitionSystem node nodeset slot time).tr th st (.complete_slot i s) st'
  trans st st' := (Gate.relationalTransitionSystem node nodeset slot time).next th st st'
  reachable st := (Gate.relationalTransitionSystem node nodeset slot time).reachable th st
  step_trans _ _ h := ⟨h.choose, h.choose_spec.2⟩
  complete_trans _ _ _ _ h := ⟨_, h⟩
  reachable_init st h := Veil.RelationalTransitionSystem.reachable.init st h.1 h.2
  reachable_trans st st' hr hn := Veil.RelationalTransitionSystem.reachable.step st st' hr hn
  opened := Opened
  completed := Completed
  clock := Clock
  start_time := th.start_time
  opened_mono _ _ i s _ hn h := opened_mono_tr hn.choose_spec i s h
  completed_mono _ _ i s _ hn h := completed_mono_tr hn.choose_spec i s h
  complete_effect _ _ _ _ h := complete_effect_tr h
  complete_frame _ _ _ _ j s' h _ hne := complete_frame_other h j s' hne
  completed_step_frame _ _ i s h _ := completed_frame_internal h.choose_spec.1 h.choose_spec.2 i s
  init_opened _ i s h := init_not_opened h.2 i s
  init_completed _ i s h := init_not_completed h.2 i s
  integrity_timing _ hr i s hi hop := reachable_opened_after_start hr i s ⟨hi, hop⟩
  -- The premise never holds at a reachable state: `s` lies below the opened
  -- `s'`, so it is opened.
  monotonicity _ _ i s s' hr _ hi hs' hle _ hns :=
    (hns (reachable_opened_prefix_closed hr i s' s ⟨hi, hs', hle⟩)).elim
  no_skip _ hr i s s' hi hop hle := reachable_opened_prefix_closed hr i s s' ⟨hi, hop, hle⟩

end Gate

/-! ## The pinned trust base

The instance rests on the standard Lean trio alone: the persisted VC
theorems it composes are kernel-checked reconstructed proofs, and the
step-level fields are proven from Veil's own transition definitions. -/

/--
info: 'Gate.orchestratorSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.orchestratorSafety
