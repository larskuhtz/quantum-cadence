import QuantumCadence.Interfaces
import QuantumCadence.Timed
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # IdealFallback — a consistency witness for the fallback-consensus contract

A plain-Lean instance of `FallbackConsensusSafety`
([Interfaces.lean](Interfaces.lean)) with every field proven, which shows
that the fields of the contract's fragment can hold together; and an
instance of `FallbackConsensusTemporal` with its join.

**It is a witness, not a protocol.** It sends no messages and keeps one
global outcome:

* a party's input records its meta-block, once; stopping records itself;
* an internal step fixes the outcome, once, to a meta-block that some
  correct party has input;
* once the outcome is fixed, an internal step lets any party output it;
* an internal step may also leave the state as it is.

Agreement holds because there is one outcome; strong unanimity and
obligation hold because the outcome is a correct party's input, which stays
an input. The witness never outputs a meta-block with an `ALLSAFE` entry
unless some correct party input one, so it does not exercise the case in
which the primitive gives up on a proposer.

**The temporal level** is ideal in the same sense: its admissible runs are,
by definition,
those in which the two timed properties hold whenever their antecedents do,
and its runs admissible for the bound, at any latency constant `ℓ`, those
admissible runs in which the bounded decision holds whenever its antecedents
do, so the fields are immediate. That the definitions are not vacuous is
`IdealFallback.admissible_exists` and `IdealFallback.boundedAdmissible_exists`:
every initial state starts such a run (the idle run). It shows that the temporal fields are consistent with
the fragment, and nothing more. -/

namespace QuantumCadence.IdealFallback

open Classical

variable {P J E M : Type}

/-- The state of the ideal fallback consensus, over parties `P` and
meta-blocks `M`. -/
structure State (P M : Type) where
  /-- Each party's input, once given. -/
  inp : P → Option M
  /-- Whether the party has stopped. -/
  stp : P → Bool
  /-- The outcome, once fixed. -/
  out : Option M
  /-- Whether the party has output the outcome. -/
  dec : P → Bool

section Transitions

variable (byz : P → Prop)

/-- `p` has input `x`. -/
def HasInput (st : State P M) (p : P) (x : M) : Prop := st.inp p = some x

/-- `p` has stopped. -/
def Stopped (st : State P M) (p : P) : Prop := st.stp p = true

/-- `p` has output `x`. -/
def Decided (st : State P M) (p : P) (x : M) : Prop := st.dec p = true ∧ st.out = some x

/-- The initial state: nothing input, stopped, fixed or output. -/
def Init (st : State P M) : Prop :=
  st.inp = (fun _ => none) ∧ st.stp = (fun _ => false) ∧ st.out = none ∧
    st.dec = (fun _ => false)

/-- The internal steps: a stutter, fixing the outcome to a correct party's
input, and a party's output once the outcome is fixed. -/
def Step (st st' : State P M) : Prop :=
  st' = st ∨
  (st.out = none ∧ ∃ w x, ¬ byz w ∧ st.inp w = some x ∧ st' = { st with out := some x }) ∨
  (∃ p, st.out.isSome ∧ st' = { st with dec := Function.update st.dec p true })

/-- The input: `p` inputs `x`, once. -/
def Input (st : State P M) (p : P) (x : M) (st' : State P M) : Prop :=
  st.inp p = none ∧ st' = { st with inp := Function.update st.inp p (some x) }

/-- The input: `p` stops. -/
def Stop (st : State P M) (p : P) (st' : State P M) : Prop :=
  st' = { st with stp := Function.update st.stp p true }

/-- Any transition. -/
def Trans (st st' : State P M) : Prop :=
  Step byz st st' ∨ (∃ p x, Input st p x st') ∨ ∃ p, Stop st p st'

/-- The reachable states, over-approximated by the witness's invariant: a
fixed outcome is a correct party's input. -/
def Inv (st : State P M) : Prop :=
  ∀ x, st.out = some x → ∃ w, ¬ byz w ∧ st.inp w = some x

end Transitions

section Lemmas

variable {byz : P → Prop}

theorem inp_mono {st st' : State P M} (h : Trans byz st st') {p : P} {x : M}
    (hp : st.inp p = some x) : st'.inp p = some x := by
  rcases h with (rfl | ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩) | ⟨q, y, hq, rfl⟩ | ⟨q, rfl⟩
  · exact hp
  · exact hp
  · exact hp
  · have : p ≠ q := by rintro rfl; simp_all
    simpa [Function.update_of_ne this] using hp
  · exact hp

theorem out_mono {st st' : State P M} (h : Trans byz st st') {x : M}
    (ho : st.out = some x) : st'.out = some x := by
  rcases h with (rfl | ⟨h0, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩) | ⟨q, y, -, rfl⟩ | ⟨q, rfl⟩
  all_goals first | exact ho | simp_all

theorem dec_mono {st st' : State P M} (h : Trans byz st st') {p : P}
    (hd : st.dec p = true) : st'.dec p = true := by
  rcases h with (rfl | ⟨-, -, -, -, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, y, -, rfl⟩ | ⟨q, rfl⟩
  all_goals first | exact hd | (by_cases hpq : p = q <;> simp_all)

theorem stp_mono {st st' : State P M} (h : Trans byz st st') {p : P}
    (hs : st.stp p = true) : st'.stp p = true := by
  rcases h with (rfl | ⟨-, -, -, -, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, y, -, rfl⟩ | ⟨q, rfl⟩
  all_goals first | exact hs | (by_cases hpq : p = q <;> simp_all)

theorem inv_init {st : State P M} (h : Init st) : Inv byz st := by
  intro x hx
  simp [h.2.2.1] at hx

theorem inv_trans {st st' : State P M} (hi : Inv byz st) (h : Trans byz st st') :
    Inv byz st' := by
  intro x hx
  have hlift : ∀ w, st.inp w = some x → st'.inp w = some x := fun w hw => inp_mono h hw
  rcases h with (rfl | ⟨-, w, y, hw, hy, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, y, hq, rfl⟩ | ⟨q, rfl⟩
  · exact hi x hx
  · simp only [Option.some.injEq] at hx
    subst hx
    exact ⟨w, hw, hy⟩
  · obtain ⟨w, hw, hwx⟩ := hi x hx
    exact ⟨w, hw, hwx⟩
  · obtain ⟨w, hw, hwx⟩ := hi x hx
    exact ⟨w, hw, hlift w hwx⟩
  · obtain ⟨w, hw, hwx⟩ := hi x hx
    exact ⟨w, hw, hwx⟩

/-- Every state is related to itself: the witness can stutter. -/
theorem trans_refl (st : State P M) : Trans byz st st :=
  Or.inl (Or.inl rfl)

end Lemmas

/-! ## The contract's fragment -/

/-- **The ideal fallback consensus ⊨ `FallbackConsensusSafety`**, for every
fault pattern `byz`, entry map `ent` and entry `allsafe`. -/
@[implicit_reducible]
def idealSafety (byz : P → Prop) (ent : M → J → E) (allsafe : E) :
    FallbackConsensusSafety P J E M (State P M) byz where
  init := Init
  step := Step byz
  trans := Trans byz
  reachable := Inv byz
  step_trans _ _ h := Or.inl h
  reachable_init _ h := inv_init h
  reachable_trans _ _ hr h := inv_trans hr h
  ent := ent
  allsafe := allsafe
  input := Input
  stop := Stop
  input_trans st p x st' h := Or.inr (Or.inl ⟨p, x, h⟩)
  stop_trans st p st' h := Or.inr (Or.inr ⟨p, h⟩)
  hasInput := HasInput
  stopped := Stopped
  decided := Decided
  decided_mono _ _ _ _ h hd := ⟨dec_mono h hd.1, out_mono h hd.2⟩
  hasInput_mono _ _ _ _ h hp := inp_mono h hp
  stopped_mono _ _ _ h hs := stp_mono h hs
  input_effect _ _ _ _ h := by
    obtain ⟨-, rfl⟩ := h
    simp [HasInput]
  stop_effect _ _ _ h := by
    subst h
    simp [Stopped]
  hasInput_step_frame st st' p x h _ := by
    rcases h with rfl | ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  stopped_step_frame st st' p h _ := by
    rcases h with rfl | ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  hasInput_stop_frame st q st' p x h _ := by
    subst h
    rfl
  hasInput_input_frame st p x st' q y h _ hq := by
    obtain ⟨-, rfl⟩ := h
    by_cases hqp : q = p
    · subst hqp
      right
      simpa [HasInput] using hq.symm
    · left
      simpa [HasInput, Function.update_of_ne hqp] using hq
  stopped_input_frame st p x st' q h _ := by
    obtain ⟨-, rfl⟩ := h
    rfl
  stopped_stop_frame st p st' q h _ hq := by
    subst h
    by_cases hqp : q = p
    · exact Or.inr hqp
    · left
      simpa [Stopped, Function.update_of_ne hqp] using hq
  init_decided st p x h := by
    simp [Decided, h.2.2.1]
  init_hasInput st p x h := by
    simp [HasInput, h.1]
  init_stopped st p h := by
    simp [Stopped, h.2.1]
  agreement st _ p q x y _ _ hx hy := by
    have := hx.2.symm.trans hy.2
    exact Option.some.inj this
  strong_unanimity st hr j v hv hall p y _ hy := by
    obtain ⟨w, hw, hwy⟩ := hr y hy.2
    rw [hall w y hw hwy]
    exact hv
  obligation st hr p y j _ hy _ := by
    obtain ⟨w, hw, hwy⟩ := hr y hy.2
    exact ⟨w, y, hw, hwy, rfl⟩

/-! ## The contract's temporal level -/

section Temporal

open scoped QuantumCadence.Timed

variable (byz : P → Prop) (ent : M → J → E) (allsafe : E)
  {time : Type} [LinearOrder time] [AddCommMonoid time] (Δ : time)

/-- **The witness's admissible runs**: those in which termination and the
two-delay decision hold whenever their antecedents do. An ideal
functionality's timing is, by definition, what it promises. -/
def Admissible (r : TimedRun (State P M) time Init (Trans byz)) : Prop :=
  ((∀ p, ¬ byz p → ∃ n x, HasInput (r.at' n) p x) →
    (∀ p, ¬ byz p → ∀ n, ¬ Stopped (r.at' n) p) →
    ∀ p, ¬ byz p → ∃ n x, Decided (r.at' n) p x) ∧
  (∀ (x : M) (t : time), TotalOrder.le r.gst t →
    (∀ p, ¬ byz p → r.byTime t (fun st => HasInput st p x)) →
    (∀ p, ¬ byz p → ∀ n y, ¬ TotalOrder.le t (r.clk n) → ¬ HasInput (r.at' n) p y) →
    (∀ p, ¬ byz p → ∀ n, TotalOrder.le (r.clk n) (t + Δ) → ¬ Stopped (r.at' n) p) →
    ∀ p, ¬ byz p →
      r.byTime (t + Δ + Δ) (fun st => (∃ y, Decided st p y) ∨ Stopped st p))

/-- **The witness's runs admissible for the bound** at a latency `ℓ`: the
admissible runs in which the bounded decision holds whenever its
antecedents do. -/
def BoundedAdmissible (ℓ : time) (r : TimedRun (State P M) time Init (Trans byz)) : Prop :=
  Admissible byz Δ r ∧
  (∀ t : time, TotalOrder.le r.gst t →
    (∀ p, ¬ byz p → r.byTime t (fun st => ∃ x, HasInput st p x)) →
    (∀ p, ¬ byz p → ∀ n, TotalOrder.le (r.clk n) (t + ℓ) → ¬ Stopped (r.at' n) p) →
    ∀ p, ¬ byz p → r.byTime (t + ℓ) (fun st => ∃ y, Decided st p y))

/-- **The ideal fallback consensus ⊨ `FallbackConsensusTemporal`**, at any
delay bound `Δ` and any latency constant `ℓ`. -/
@[implicit_reducible]
def idealTemporal (ℓ : time) :
    @FallbackConsensusTemporal P J E M (State P M) time _ _ byz Δ
      (idealSafety byz ent allsafe) :=
  letI : FallbackConsensusSafety P J E M (State P M) byz := idealSafety byz ent allsafe
  { Admissible := Admissible byz Δ,
    termination := fun _ hadm hin hstop => hadm.1 hin hstop,
    unanimous_fast := fun _ hadm x t hgst hin hnot hstop => hadm.2 x t hgst hin hnot hstop,
    ℓ := ℓ,
    BoundedAdmissible := BoundedAdmissible byz Δ ℓ,
    boundedAdmissible_admissible := fun _ h => h.1,
    bounded_decision := fun _ hadm t hgst hin hstop => hadm.2 t hgst hin hstop }

/-- The full contract at the witness, by the join. -/
@[implicit_reducible]
def idealFull (ℓ : time) : FallbackConsensus P J E M (State P M) time byz Δ :=
  fallbackConsensus_of_temporal (idealSafety byz ent allsafe) (idealTemporal byz ent allsafe Δ ℓ)

/-- The full contract at the witness hands back exactly its safety
fragment. -/
theorem idealFull_toSafety (ℓ : time) :
    (idealFull byz ent allsafe Δ ℓ).toFallbackConsensusSafety = idealSafety byz ent allsafe :=
  rfl

variable [IsOrderedAddMonoid time] [Archimedean time]

/-- **The admissible runs are not vacuous**: at a positive delay bound over
an Archimedean time, every initial state starts an admissible run — the idle
run, which stutters while the clock advances in steps of `Δ`. In it nobody
inputs, so every antecedent about the correct parties' inputs fails (or
there is no correct party, and every conclusion is about none). -/
theorem admissible_exists (hΔ : 0 < Δ) (st : State P M) (hi : Init st) :
    ∃ r : TimedRun (State P M) time Init (Trans byz), Admissible byz Δ r ∧ r.at' 0 = st := by
  refine ⟨{ at' := fun _ => st
            starts := hi
            steps := fun _ => trans_refl st
            clk := fun n => n • Δ
            clock_mono := fun n => nsmul_le_nsmul_left hΔ.le (Nat.le_succ n)
            clock_unbounded := fun t => Archimedean.arch t hΔ
            gst := 0 }, ⟨?_, ?_⟩, rfl⟩
  · intro hin _ p hp
    obtain ⟨n, x, hx⟩ := hin p hp
    exact absurd hx (by simp [HasInput, hi.1])
  · intro x t _ hin _ _ p hp
    obtain ⟨n, -, hx⟩ := hin p hp
    exact absurd hx (by simp [HasInput, hi.1])

/-- **The runs admissible for the bound are not vacuous**: likewise, at every
latency `ℓ`, every initial state starts one, the idle run, in which nobody
inputs. -/
theorem boundedAdmissible_exists (hΔ : 0 < Δ) (ℓ : time) (st : State P M) (hi : Init st) :
    ∃ r : TimedRun (State P M) time Init (Trans byz),
      BoundedAdmissible byz Δ ℓ r ∧ r.at' 0 = st := by
  refine ⟨{ at' := fun _ => st
            starts := hi
            steps := fun _ => trans_refl st
            clk := fun n => n • Δ
            clock_mono := fun n => nsmul_le_nsmul_left hΔ.le (Nat.le_succ n)
            clock_unbounded := fun t => Archimedean.arch t hΔ
            gst := 0 }, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
  · intro hin _ p hp
    obtain ⟨n, x, hx⟩ := hin p hp
    exact absurd hx (by simp [HasInput, hi.1])
  · intro x t _ hin _ _ p hp
    obtain ⟨n, -, hx⟩ := hin p hp
    exact absurd hx (by simp [HasInput, hi.1])
  · intro t _ hin _ p hp
    obtain ⟨n, -, x, hx⟩ := hin p hp
    exact absurd hx (by simp [HasInput, hi.1])

end Temporal

end QuantumCadence.IdealFallback

/-! ## The pinned trust base -/

/--
info: 'QuantumCadence.IdealFallback.idealSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.IdealFallback.idealSafety

/--
info: 'QuantumCadence.IdealFallback.idealFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.IdealFallback.idealFull

/--
info: 'QuantumCadence.IdealFallback.admissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.IdealFallback.admissible_exists

/--
info: 'QuantumCadence.IdealFallback.boundedAdmissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.IdealFallback.boundedAdmissible_exists
