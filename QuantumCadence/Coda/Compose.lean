import QuantumCadence.Coda.Certify
import QuantumCadence.Interfaces

/-! # CodaCompose — `Coda ⊨ FallbackConsensusSafety`

The `Coda` transition system ([Coda.lean](../Coda.lean)) packaged as the
state-level fallback-consensus contract of
[Interfaces.lean](../Interfaces.lean), the class Quantum Chorus consumes as
its `fb` constraint. This is the only file of the `Coda` family that imports
`QuantumCadence.Interfaces`.

**The instance.** `init`, `step`, `trans` and `reachable` are the model's
own relations; the state is the model's state; `ent` and `allsafe` are the
theory's immutables of those names; the input `input st p x st'` is the
model's `start p x` and `stop st p st'` its `stop p`; every other label is
an internal `step` (`Label.isInput`, `Label.partition`); `hasInput` is the
record `aux_input`, `stopped` is `local_stopped` and `decided` is
`local_decided`, each read at the canonical field representation; `byz` is
the Byzantine predicate of the module's `ByzNodeSet` instance, in the form
Quantum Chorus's `instantiate fb` gives it.

Each `FallbackConsensusSafety` field and what discharges it.

* **`agreement`** — `safety [agreement]`, through its reachability
  projection in [Certify.lean](Certify.lean).
* **`strong_unanimity`, `obligation`** — the model states them over the
  auxiliary record `aux_inp i p e` ("`i` input a meta-block whose entry
  for `p` is `e`"), which keeps the invariant clump free of the matching
  loop an `aux_input`-form would create
  ([CodaInvariants.md](../../docs/dev/CodaInvariants.md) §6). The link
  back to the contract's `hasInput` is `inp_link`, a plain induction over
  reachable states: only `start` writes either record, and it writes both
  from the same meta-block.
* **the operations, records, frames and initial conditions** — the
  transition bodies of every action, uniformly (the `_tr` lemmas below):
  each record is only ever set, `start` and `stop` set their own party's
  record and nothing else, and `after_init` clears them.
* **`step_trans`, `reachable_init`, `reachable_trans`** — the reachability
  constructors.
-/

-- No `open Veil`: the DSL's scoped keywords collide with field names
-- (the Cadence project's CLAUDE.md, "Hard rules").

namespace Coda

open Classical

section Instance

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]

/-- The abstract field representation of the Coda state at the canonical
`Classical` instances. -/
local macro "afr%" f:ident : term =>
  `(@Coda.instAbstractFieldRepresentation node nodeset proposer entry mb view
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    $f)

/-- `i` has input the meta-block `x`: the record `aux_input`. -/
noncomputable abbrev HasInput (st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)) (i : node) (x : mb) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.aux_input) st.aux_input i x = true

/-- `i` has stopped taking part: `local_stopped`. -/
noncomputable abbrev Stopped (st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)) (i : node) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.local_stopped) st.local_stopped i = true

/-- `i` has decided the meta-block `x`: `local_decided`. -/
noncomputable abbrev Decided (st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)) (i : node) (x : mb) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.local_decided) st.local_decided i x = true

/-- `i` input a meta-block whose entry for `p` is `e`: the auxiliary record
`aux_inp` the model's `strong_unanimity` and `obligation` speak of. -/
noncomputable abbrev AuxInp (st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)) (i : node) (p : proposer) (e : entry) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.aux_inp) st.aux_inp i p e = true

/-- The labels of the module's two inputs: `start p x` (`p` inputs `x`) and
`stop p`. Every other label is an internal step. -/
def Label.isInput : Coda.Label node nodeset proposer entry mb view → Prop
  | .start _ _ => True
  | .stop _ => True
  | _ => False

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] nset cnt vord in
/-- **The label partition.** Every label is exactly one of: an input of a
meta-block (`start`), a stop (`stop`), or an internal step. -/
theorem Label.partition (l : Coda.Label node nodeset proposer entry mb view) :
    ((∃ i x, l = .start i x) ∧ ¬ (∃ i, l = .stop i) ∧ Label.isInput l) ∨
    (¬ (∃ i x, l = .start i x) ∧ (∃ i, l = .stop i) ∧ Label.isInput l) ∨
    (¬ (∃ i x, l = .start i x) ∧ ¬ (∃ i, l = .stop i) ∧ ¬ Label.isInput l) := by
  cases l <;> simp [Label.isInput]

variable (th : Coda.Theory node nodeset proposer entry mb view)

/-! ### Step-level facts, uniformly over every action

Each exposes every action's transition body (Veil's `trSimp` set), and
evaluates the field-representation `get`/`set` pair at the canonical
representation. -/

/-- Expose one action's transition body in `h`. -/
local macro "coda_tr" h:ident : tactic =>
  `(tactic| (simp only [Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair, everywhere. -/
local macro "coda_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [HasInput, Stopped, Decided, AuxInp,
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at *)

section StepFacts
variable {st st' : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} {l : Coda.Label node nodeset proposer entry mb view}

set_option maxHeartbeats 4000000 in
/-- `local_decided` stands across every action. -/
theorem decided_mono_tr (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st') (i : node) (x : mb)
    (h : Decided st i x) : Decided st' i x := by
  cases l <;> coda_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;> (try (split at htr <;> subst htr)) <;>
    coda_field_simp <;> first | exact h | (right; exact h)

set_option maxHeartbeats 4000000 in
/-- `aux_input` stands across every action. -/
theorem hasInput_mono_tr (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st') (i : node) (x : mb)
    (h : HasInput st i x) : HasInput st' i x := by
  cases l <;> coda_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;> (try (split at htr <;> subst htr)) <;>
    coda_field_simp <;> first | exact h | (right; exact h)

set_option maxHeartbeats 4000000 in
/-- `local_stopped` stands across every action. -/
theorem stopped_mono_tr (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st') (i : node)
    (h : Stopped st i) : Stopped st' i := by
  cases l <;> coda_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;> (try (split at htr <;> subst htr)) <;>
    coda_field_simp <;> first | exact h | (right; exact h)

set_option maxHeartbeats 4000000 in
/-- Every label but `start` leaves `aux_input` untouched. -/
theorem hasInput_frame_of_ne (hl : ∀ i x, l ≠ .start i x) (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st')
    (i : node) (x : mb) : HasInput st' i x ↔ HasInput st i x := by
  cases l <;> simp at hl <;> coda_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;> (try (split at htr <;> subst htr)) <;>
    coda_field_simp

set_option maxHeartbeats 4000000 in
/-- Every label but `start` leaves `aux_inp` untouched. -/
theorem auxInp_frame_of_ne (hl : ∀ i x, l ≠ .start i x) (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st')
    (i : node) (p : proposer) (e : entry) : AuxInp st' i p e ↔ AuxInp st i p e := by
  cases l <;> simp at hl <;> coda_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;> (try (split at htr <;> subst htr)) <;>
    coda_field_simp

set_option maxHeartbeats 4000000 in
/-- Every label but `stop` leaves `local_stopped` untouched. -/
theorem stopped_frame_of_ne (hl : ∀ i, l ≠ .stop i) (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st')
    (i : node) : Stopped st' i ↔ Stopped st i := by
  cases l <;> simp at hl <;> coda_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;> (try (split at htr <;> subst htr)) <;>
    coda_field_simp

/-- Internal steps leave `aux_input` untouched. -/
theorem hasInput_frame_internal (hl : ¬ Label.isInput l) (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st')
    (i : node) (x : mb) : HasInput st' i x ↔ HasInput st i x :=
  hasInput_frame_of_ne th (fun _ _ h => hl (by subst h; simp [Label.isInput])) htr i x

/-- Internal steps leave `local_stopped` untouched. -/
theorem stopped_frame_internal (hl : ¬ Label.isInput l) (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st')
    (i : node) : Stopped st' i ↔ Stopped st i :=
  stopped_frame_of_ne th (fun _ h => hl (by subst h; simp [Label.isInput])) htr i

/-- `start i x` records `aux_input i x`. -/
theorem start_effect_tr {i : node} {x : mb} (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st (.start i x) st') :
    HasInput st' i x := by
  coda_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); coda_field_simp

/-- `start i x` adds no input record but `i`'s own of `x`. -/
theorem start_frame_tr {i : node} {x : mb} (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st (.start i x) st')
    (q : node) (y : mb) (h : HasInput st' q y) : HasInput st q y ∨ (q = i ∧ y = x) := by
  by_cases hq : q = i ∧ y = x
  · exact Or.inr hq
  · left
    coda_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); coda_field_simp
    rcases h with ⟨rfl, rfl⟩ | h <;> simp_all

/-- `stop i` records `local_stopped i`. -/
theorem stop_effect_tr {i : node} (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st (.stop i) st') : Stopped st' i := by
  coda_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); coda_field_simp

/-- `stop i` adds no stop record but `i`'s own. -/
theorem stop_frame_tr {i : node} (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st (.stop i) st') (q : node)
    (h : Stopped st' q) : Stopped st q ∨ q = i := by
  by_cases hq : q = i
  · exact Or.inr hq
  · left
    coda_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); coda_field_simp
    rcases h with rfl | h
    · exact absurd rfl hq
    · exact h

/-- **The input link, one step.** If every `aux_inp` record comes from a
correct validator's input record, it still does after any action: `start i
x` writes `i`'s `aux_inp` row from `x` and records `aux_input i x`, under
`¬ is_byz i`; every other action leaves both records alone (or only adds
input records). -/
theorem inp_link_tr (htr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st')
    (hlink : ∀ i p e, AuxInp st i p e →
      ¬ nset.is_byz i = true ∧ ∃ x, HasInput st i x ∧ th.ent x p = e) :
    ∀ i p e, AuxInp st' i p e →
      ¬ nset.is_byz i = true ∧ ∃ x, HasInput st' i x ∧ th.ent x p = e := by
  intro i p e h
  by_cases hs : ∃ j y, l = .start j y
  · obtain ⟨j, y, rfl⟩ := hs
    have hin := start_effect_tr th htr
    have hmono := hasInput_mono_tr th htr
    coda_tr htr
    obtain ⟨hj, -, -, htr⟩ := htr
    subst htr
    by_cases hij : i = j
    · subst hij
      refine ⟨hj, y, hin, ?_⟩
      coda_field_simp
      exact h.symm
    · have hji : ¬ j = i := fun h => hij h.symm
      have h' : AuxInp st i p e := by coda_field_simp; simpa [hji] using h
      obtain ⟨hb, x, hx, he⟩ := hlink i p e h'
      exact ⟨hb, x, hmono i x hx, he⟩
  · simp only [not_exists] at hs
    obtain ⟨hb, x, hx, he⟩ := hlink i p e ((auxInp_frame_of_ne th hs htr i p e).mp h)
    exact ⟨hb, x, hasInput_mono_tr th htr i x hx, he⟩

end StepFacts

/-- Initially nobody has decided. -/
theorem init_not_decided {st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} (hinit : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).init th st) (i : node) (x : mb) :
    ¬ Decided st i x := by
  simp only [Coda.relationalTransitionSystem, Coda.Init] at hinit
  simp only [Coda.initializer.ext.tr] at hinit
  (repeat (obtain ⟨_, hinit⟩ := hinit)); coda_field_simp

/-- Initially nobody has input. -/
theorem init_not_hasInput {st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} (hinit : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).init th st) (i : node) (x : mb) :
    ¬ HasInput st i x := by
  simp only [Coda.relationalTransitionSystem, Coda.Init] at hinit
  simp only [Coda.initializer.ext.tr] at hinit
  (repeat (obtain ⟨_, hinit⟩ := hinit)); coda_field_simp

/-- Initially nobody has stopped. -/
theorem init_not_stopped {st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} (hinit : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).init th st) (i : node) :
    ¬ Stopped st i := by
  simp only [Coda.relationalTransitionSystem, Coda.Init] at hinit
  simp only [Coda.initializer.ext.tr] at hinit
  (repeat (obtain ⟨_, hinit⟩ := hinit)); coda_field_simp

/-- Initially there is no `aux_inp` record. -/
theorem init_not_auxInp {st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} (hinit : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).init th st) (i : node) (p : proposer)
    (e : entry) : ¬ AuxInp st i p e := by
  simp only [Coda.relationalTransitionSystem, Coda.Init] at hinit
  simp only [Coda.initializer.ext.tr] at hinit
  (repeat (obtain ⟨_, hinit⟩ := hinit)); coda_field_simp

/-- **The input link.** In every reachable state, a record `aux_inp i p e`
belongs to a correct validator `i` that has input a meta-block whose entry
for `p` is `e`. A plain induction over reachable states, kept out of the
invariant clump on purpose ([CodaInvariants.md](../../docs/dev/CodaInvariants.md)
§6). -/
theorem inp_link {st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} (hr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).reachable th st) :
    ∀ i p e, AuxInp st i p e →
      ¬ nset.is_byz i = true ∧ ∃ x, HasInput st i x ∧ th.ent x p = e := by
  induction hr with
  | init st _ hinit => exact fun i p e h => absurd h (init_not_auxInp th hinit i p e)
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    exact inp_link_tr th htr ih

/-- **Strong unanimity, the contract's form**, from the model's `aux_inp`
form (`safety [strong_unanimity]`) and the input link. -/
theorem strong_unanimity_contract {st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} (hr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).reachable th st)
    (j : proposer) (v : entry) (hv : v ≠ th.allsafe)
    (hall : ∀ w x, ¬ nset.is_byz w = true → HasInput st w x → th.ent x j = v)
    (p : node) (y : mb) (hp : ¬ nset.is_byz p = true) (hd : Decided st p y) :
    th.ent y j ≠ th.allsafe := by
  intro hy
  have hadm := Coda.reachable_strong_unanimity hr p y j hp hd hy
  simp only [Coda.allsafe_admissible] at hadm
  -- Every `aux_inp` record for `j` carries `v`.
  have hval : ∀ i e, AuxInp st i j e → e = v := by
    intro i e h
    obtain ⟨hb, x, hx, he⟩ := inp_link th hr i j e h
    exact he ▸ hall i x hb hx
  rcases hadm with ⟨I, hI⟩ | ⟨I, J, E, F, hE, hF, hne⟩
  · exact hv (hval I _ hI).symm
  · exact hne ((hval I E hE).trans (hval J F hF).symm)

/-- **Obligation, the contract's form**, from the model's `aux_inp` form
(`safety [obligation]`) and the input link. -/
theorem obligation_contract {st : Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)} (hr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).reachable th st)
    (p : node) (y : mb) (j : proposer) (hp : ¬ nset.is_byz p = true) (hd : Decided st p y)
    (hy : th.ent y j ≠ th.allsafe) :
    ∃ w x, ¬ nset.is_byz w = true ∧ HasInput st w x ∧ th.ent x j = th.ent y j := by
  obtain ⟨J, hJ⟩ := Coda.reachable_obligation hr p y j hp hd hy
  obtain ⟨hb, x, hx, he⟩ := inp_link th hr J j _ hJ
  exact ⟨J, x, hb, hx, he⟩

set_option maxHeartbeats 1000000 in
/-- **`Coda ⊨ FallbackConsensusSafety`** — for every Coda theory `th` (the
entry map, `ALLSAFE` and the leader schedule), the Coda transition system is
an instance of the state-level fallback-consensus contract, with `byz` the
Byzantine predicate of the module's `ByzNodeSet` instance. `init` is the
model's initial-state relation together with its theory assumptions, `step`
its transitions other than the two inputs, `trans` any transition,
`reachable` its reachable set. -/
@[implicit_reducible]
noncomputable def fallbackConsensusSafety :
    FallbackConsensusSafety node proposer entry mb
      (Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)) (fun n => nset.is_byz n) where
  init st := (Coda.relationalTransitionSystem node nodeset proposer entry mb view).assumptions th ∧ (Coda.relationalTransitionSystem node nodeset proposer entry mb view).init th st
  step st st' := ∃ l, ¬ Label.isInput l ∧ (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st'
  trans st st' := (Coda.relationalTransitionSystem node nodeset proposer entry mb view).next th st st'
  reachable st := (Coda.relationalTransitionSystem node nodeset proposer entry mb view).reachable th st
  step_trans _ _ h := ⟨h.choose, h.choose_spec.2⟩
  reachable_init st h := Veil.RelationalTransitionSystem.reachable.init st h.1 h.2
  reachable_trans st st' hr hn := Veil.RelationalTransitionSystem.reachable.step st st' hr hn
  ent := th.ent
  allsafe := th.allsafe
  input st p x st' := (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st (.start p x) st'
  stop st p st' := (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st (.stop p) st'
  input_trans _ _ _ _ h := ⟨_, h⟩
  stop_trans _ _ _ h := ⟨_, h⟩
  hasInput := HasInput
  stopped := Stopped
  decided := Decided
  decided_mono _ _ p x hn h := decided_mono_tr th hn.choose_spec p x h
  hasInput_mono _ _ p x hn h := hasInput_mono_tr th hn.choose_spec p x h
  stopped_mono _ _ p hn h := stopped_mono_tr th hn.choose_spec p h
  input_effect _ _ _ _ h := start_effect_tr th h
  stop_effect _ _ _ h := stop_effect_tr th h
  hasInput_step_frame _ _ p x h _ := hasInput_frame_internal th h.choose_spec.1 h.choose_spec.2 p x
  stopped_step_frame _ _ p h _ := stopped_frame_internal th h.choose_spec.1 h.choose_spec.2 p
  hasInput_stop_frame _ _ _ p x h _ := hasInput_frame_of_ne th (by intros; simp) h p x
  hasInput_input_frame _ _ _ _ q y h _ hq := start_frame_tr th h q y hq
  stopped_input_frame _ _ _ _ q h _ := stopped_frame_of_ne th (by intros; simp) h q
  stopped_stop_frame _ _ _ q h _ hq := stop_frame_tr th h q hq
  init_decided _ p x h := init_not_decided th h.2 p x
  init_hasInput _ p x h := init_not_hasInput th h.2 p x
  init_stopped _ p h := init_not_stopped th h.2 p
  agreement _ hr p q x y hp hq hdp hdq := Coda.reachable_agreement hr p q x y hp hq hdp hdq
  strong_unanimity _ hr j v hv hall p y hp hd :=
    strong_unanimity_contract th hr j v hv hall p y hp hd
  obligation _ hr p y j hp hd hy := obligation_contract th hr p y j hp hd hy

end Instance
end Coda

/-! ## The pinned trust base

The instance and the three properties rest on the standard Lean trio and
nothing else: no `sorryAx`, no trusted solver step. -/

/--
info: 'Coda.fallbackConsensusSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusSafety

/--
info: 'Coda.reachable_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.reachable_agreement

/--
info: 'Coda.strong_unanimity_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.strong_unanimity_contract

/--
info: 'Coda.obligation_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.obligation_contract
