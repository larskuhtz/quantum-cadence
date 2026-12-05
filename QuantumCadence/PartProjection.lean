import QuantumCadence.Timed
import QuantumCadence.Interfaces

/-! # PartProjection — a part that stops stepping, read as a run of its contract

A module contract's `TimedRun` takes a `trans` step at every index, forever.
Inside a composed system a part is moved only by a few of the consumer's
actions (the fallback consensus by Quantum Chorus's `fb_step`, `fb_input`
and `halt`), and once every correct validator has stopped it, nothing has to
move it again. So [Fairness.lean](Fairness.lean)'s `Component.Projection`,
which needs the part stepped infinitely often, has nothing to project. This
file is a stutter lift at the projection, with no change to any class.
Carried over from the Cadence verification project (commit `0d69ef5`).

* **A contract as a transition system** (`contractRTS`): one label, whose
  transition is the contract's `trans`, so that `Component` and the timed
  projection of [Timed.lean](Timed.lean) apply to a part held abstractly.
* **The stutter lift** (`stutterSys`, `stutterComp`, `liftRun`): the
  composed run relabelled so that every composed step that is a transition
  of the part's own contract (a real step, or a stutter its `trans` allows)
  counts as a step of the part. Same states, same clock, same `gst`. A
  part stepped only finitely often is then scheduled exactly when its final
  state can stutter (`lift_scheduled_of_finite`), and a part already
  scheduled stays scheduled (`lift_scheduled_of_scheduled`). The stutter is
  read off `trans`, so it is legal only where the implementation makes it
  so.
* **The part's run** (`partRun`), a `TimedRun` of exactly the contract's
  `init` and `trans`, and **meaning is kept**: every shape a contract field
  uses ("at every index", "eventually", "by time `t`", "by
  `max(t, GST) + d`") reads the same on the part's run and on the composed
  run, with the part's state read off each composed state
  (`partRun_forall_iff`, `partRun_eventually_iff`, `partRun_byTime_iff`,
  `partRun_byGstBound_iff`, `partRun_byGst_at`, `composed_byGst_of_cover`).

Nothing here is assumed: these are definitions and lemmas about them. The
premise that uses them (a started part's run is admissible for its
contract) is stated by the consumer. -/

namespace QuantumCadence

open Veil
open scoped QuantumCadence.Timed

/-! ## 1. A contract as a one-label transition system -/

/-- The contract's transitions as a Veil relational transition system with a
single label. A `Component` into it is a part held abstractly by a consumer. -/
def contractRTS {σ : Type} (T : TransitionSystemSafety σ) : RelationalTransitionSystem Unit σ Unit where
  assumptions _ := True
  init _ := T.init
  tr _ s _ s' := T.trans s s'

/-! ## 2. The stutter lift -/

section Lift

variable {ρ σ lbl : Type} {sys : RelationalTransitionSystem ρ σ lbl} {th : ρ}
variable {σ' : Type} {T : TransitionSystemSafety σ'}
variable {time : Type} [LinearOrder time]

/-- The composed system with every label in two copies: `.inl l` is `l` taken
while the part stays put and is not stepped, `.inr l` is `l` taken while the
part makes one transition of its contract — a real step, or a stutter its
`trans` allows. -/
def stutterSys (C : Component sys th (contractRTS T) ()) :
    RelationalTransitionSystem ρ σ (lbl ⊕ lbl) where
  assumptions := sys.assumptions
  init := sys.init
  tr th' s l s' := match l with
    | .inl l => sys.tr th' s l s' ∧ ¬ C.isSub l
    | .inr l => sys.tr th' s l s' ∧ T.trans (C.proj s) (C.proj s')

/-- The part, as a component of the relabelled system: its steps are the
`.inr` copies. -/
def stutterComp (C : Component sys th (contractRTS T) ()) :
    Component (stutterSys C) th (contractRTS T) () where
  proj := C.proj
  isSub l := match l with
    | .inl _ => False
    | .inr _ => True
  init s ha hi := C.init s ha hi
  frame s l s' h hl := by
    cases l with
    | inl l => exact C.frame s l s' h.1 h.2
    | inr l => exact absurd trivial hl
  step s l s' h hl := by
    cases l with
    | inl l => exact absurd hl id
    | inr l => exact ⟨(), h.2⟩

open Classical in
/-- **The lifted run**: the composed run's states, clock and `gst`, with each
step labelled `.inr` exactly when it is a transition of the part's contract.
A real step of the part always is (`Component.step`), so `.inl` steps leave
the part alone. -/
noncomputable def liftRun (C : Component sys th (contractRTS T) ()) (r : TLRun sys th time) :
    TLRun (stutterSys C) th time where
  at' := r.at'
  lbl n := if T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1))) then .inr (r.lbl n) else .inl (r.lbl n)
  holds := r.holds
  starts := r.starts
  steps n := by
    by_cases h : T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1)))
    · simp only [if_pos h]
      exact ⟨r.steps n, h⟩
    · simp only [if_neg h]
      refine ⟨r.steps n, fun hs => h ?_⟩
      obtain ⟨_, h'⟩ := C.step _ _ _ (r.steps n) hs
      exact h'
  clk := r.clk
  clk_mono := r.clk_mono
  clk_unbounded := r.clk_unbounded
  gst := r.gst

theorem lift_isSub_iff (C : Component sys th (contractRTS T) ()) (r : TLRun sys th time) (n : Nat) :
    (stutterComp C).isSub ((liftRun C r).lbl n) ↔ T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1))) := by
  classical
  show (stutterComp C).isSub (if _ then _ else _) ↔ _
  split <;> simp_all [stutterComp]

/-- A part that the composed run already steps infinitely often is scheduled
in the lift: nothing is lost. -/
theorem lift_scheduled_of_scheduled (C : Component sys th (contractRTS T) ()) (r : TLRun sys th time)
    (h : C.Scheduled r.toLRun) : (stutterComp C).Scheduled (liftRun C r).toLRun := by
  intro N
  obtain ⟨n, hn, hs⟩ := h N
  obtain ⟨_, h'⟩ := C.step _ _ _ (r.steps n) hs
  exact ⟨n, hn, (lift_isSub_iff C r n).2 h'⟩

/-- **A part that stops is scheduled in the lift exactly when its final state
can stutter.** If the composed run steps the part for the last time before
`N`, the part's state is constant from `N` on, and every later composed step
is a transition of the part iff `trans` relates that state to itself. -/
theorem lift_scheduled_of_finite (C : Component sys th (contractRTS T) ()) (r : TLRun sys th time)
    (N : Nat) (hN : ∀ n, N ≤ n → ¬ C.isSub (r.lbl n))
    (hst : T.trans (C.proj (r.at' N)) (C.proj (r.at' N))) :
    (stutterComp C).Scheduled (liftRun C r).toLRun := by
  intro M
  have hc : ∀ n, N ≤ n → C.proj (r.at' n) = C.proj (r.at' N) := fun n hn =>
    C.proj_eq_of_no_sub r.toLRun hn fun i hi _ => hN i hi
  refine ⟨max M N, le_max_left _ _, (lift_isSub_iff C r _).2 ?_⟩
  rw [hc _ (le_max_right _ _), hc _ (Nat.le_succ_of_le (le_max_right _ _))]
  exact hst

end Lift

/-! ## 3. The part's run, and the transfer of every shape a field uses -/

section Transfer

variable {ρ σ lbl : Type} {sys : RelationalTransitionSystem ρ σ lbl} {th : ρ}
variable {σ' : Type} {T : TransitionSystemSafety σ'}
variable {time : Type} [LinearOrder time]
variable {C : Component sys th (contractRTS T) ()} {r : TLRun sys th time}

/-- **The part's run**, as the contract's `TimedRun`: the timed projection of
the lifted run onto the lifted part. Its states are the part's states at the
composed indices where it entered them, its clock those indices' clock, its
`gst` the composed run's. -/
noncomputable def partRun (p : (stutterComp C).Projection (liftRun C r).toLRun) :
    TimedRun σ' time T.init T.trans :=
  p.timed.toTimedRun T.init T.trans p.timed.starts (fun n => p.timed.steps n)

variable (p : (stutterComp C).Projection (liftRun C r).toLRun)

theorem partRun_at' (k : Nat) : (partRun p).at' k = C.proj (r.at' (p.entry k)) :=
  p.run_at'_entry k

theorem partRun_clk (k : Nat) : (partRun p).clk k = r.clk (p.entry k) := rfl

theorem partRun_gst : (partRun p).gst = r.gst := rfl

/-- "By time `t`" means the same on the part's run and on the composed run. -/
theorem partRun_byTime_iff (t : time) (P : σ' → Prop) :
    (partRun p).byTime t P ↔ ∃ n, r.clk n ≤ t ∧ P (C.proj (r.at' n)) := by
  constructor
  · rintro ⟨k, hk, hP⟩
    exact p.timed_back hk hP
  · rintro ⟨n, hn, hP⟩
    exact p.timed_forward (r := liftRun C r) hn hP

/-- "By `max(t, GST) + d`" means the same on both runs: one `gst`. -/
theorem partRun_byGstBound_iff [Add time] (t d : time) (P : σ' → Prop) :
    (partRun p).byGstBound t d P ↔ ∃ n, r.clk n ≤ max t r.gst + d ∧ P (C.proj (r.at' n)) := by
  rw [TimedRun.byGstBound_iff, partRun_byTime_iff]
  rfl

/-- "At every index" means the same on both runs. -/
theorem partRun_forall_iff (P : σ' → Prop) :
    (∀ k, P ((partRun p).at' k)) ↔ ∀ n, P (C.proj (r.at' n)) :=
  p.always_iff P

/-- "Eventually" means the same on both runs. -/
theorem partRun_eventually_iff (P : σ' → Prop) :
    (partRun p).eventually P ↔ ∃ n, P (C.proj (r.at' n)) :=
  p.eventually_iff P

/-- The composed reading of a "from index `k`, by `max(clk k, GST) + d`"
premise gives the part's reading at `k`. -/
theorem partRun_byGst_at [Add time] (k : Nat) (d : time) (Q : σ' → Prop)
    (h : ∃ m, r.clk m ≤ max (r.clk (p.entry k)) r.gst + d ∧ Q (C.proj (r.at' m))) :
    (partRun p).byGstBound ((partRun p).clk k) d Q :=
  (partRun_byGstBound_iff p _ d Q).2 h

/-- The part's reading at the projected index covering composed index `n`
gives the composed reading from `n`: the covering state was entered no
later. -/
theorem composed_byGst_of_cover [AddCommMonoid time] [IsOrderedAddMonoid time] (n : Nat)
    (d : time) (Q : σ' → Prop)
    (h : (partRun p).byGstBound ((partRun p).clk ((stutterComp C).cover (liftRun C r).toLRun n)) d Q) :
    ∃ m, r.clk m ≤ max (r.clk n) r.gst + d ∧ Q (C.proj (r.at' m)) := by
  obtain ⟨m, hm, hQ⟩ := (partRun_byGstBound_iff p _ d Q).1 h
  refine ⟨m, le_trans hm ?_, hQ⟩
  have := (liftRun C r).clk_le_of_le (p.entry_cover_le n)
  gcongr
  exact this

/-- The part's state at the projected index covering `n` is its state at `n`. -/
theorem partRun_at'_cover (n : Nat) :
    (partRun p).at' ((stutterComp C).cover (liftRun C r).toLRun n) = C.proj (r.at' n) :=
  (p.proj_eq_run_cover n).symm

end Transfer

end QuantumCadence

/-! ## The pinned trust base

Nothing assumed beyond the standard trio. -/

/--
info: 'QuantumCadence.liftRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.liftRun

/--
info: 'QuantumCadence.lift_isSub_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.lift_isSub_iff

/--
info: 'QuantumCadence.lift_scheduled_of_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.lift_scheduled_of_scheduled

/--
info: 'QuantumCadence.lift_scheduled_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.lift_scheduled_of_finite

/--
info: 'QuantumCadence.partRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun

/--
info: 'QuantumCadence.partRun_clk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun_clk

/--
info: 'QuantumCadence.partRun_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun_gst

/--
info: 'QuantumCadence.partRun_byTime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun_byTime_iff

/--
info: 'QuantumCadence.partRun_byGstBound_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun_byGstBound_iff

/--
info: 'QuantumCadence.partRun_forall_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun_forall_iff

/--
info: 'QuantumCadence.partRun_eventually_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun_eventually_iff

/--
info: 'QuantumCadence.partRun_byGst_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.partRun_byGst_at

/--
info: 'QuantumCadence.composed_byGst_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuantumCadence.composed_byGst_of_cover
