import QuantumCadence.PartProjection

/-! # Composed.Witness.Periodic — runs built one plateau at a time

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3. The
generic half of the composed witness: facts about labelled timed runs that
hold of any system, used by [Witness.lean](../Witness.lean) for the
composed one.

* **The periodic extension** (`plateauRun`): a run whose clock reads `t` on
  the `t`-th block of `L` consecutive indices (a *plateau*), with global
  stabilisation at time `0`. An infinite run is then a proof about one
  period, with the clock and the shift as data.
* **Aligned parts** (`idx_of_always`, `partRun_at'_of_all`): in the stutter
  lift of [PartProjection.lean](../../PartProjection.lean), a part that can
  stutter at every index is stepped at every index; its projected run is
  then the composed run, read off at the part.
* **Parts read at their own steps** (`cover_entry`, `idx_le_of_isSub`): in
  the plain projection of [Fairness.lean](../../Fairness.lean), the
  projected state `k` was entered at the composed index `entry k`, and the
  part's `k`-th step is its first step at or after that index. -/

namespace Composed.Witness

open QuantumCadence
open scoped QuantumCadence.Timed

/-! ## The periodic extension -/

section Periodic

variable {ρ σ lbl : Type} {sys : Veil.RelationalTransitionSystem ρ σ lbl} {th : ρ}

/-- **The periodic extension**: the labelled timed run over `ℕ` whose clock
reads `t` on plateau `t` (the indices `t·L, …, t·L + L − 1`), from its
states and labels, with global stabilisation at time `0`. -/
def plateauRun (L : Nat) (hL : 0 < L) (st : Nat → σ) (l : Nat → lbl)
    (holds : sys.assumptions th) (starts : sys.init th (st 0))
    (h : ∀ n, sys.tr th (st n) (l n) (st (n + 1))) :
    TLRun sys th ℕ where
  at' := st
  lbl := l
  holds := holds
  starts := starts
  steps := h
  clk n := n / L
  clk_mono n := Nat.div_le_div_right (Nat.le_succ n)
  clk_unbounded t := ⟨t * L, by rw [Nat.mul_div_cancel _ hL]⟩
  gst := 0

end Periodic

/-! ## Aligned parts -/

section Aligned

variable {ρ σ lbl : Type} {sys : Veil.RelationalTransitionSystem ρ σ lbl} {th : ρ}
variable {ρ' σ' lbl' : Type} {sub : Veil.RelationalTransitionSystem ρ' σ' lbl'} {th' : ρ'}

/-- The `k`-th index of a predicate that holds everywhere is `k`. -/
theorem nth_of_all {p : Nat → Prop} [DecidablePred p] (h : ∀ n, p n) (k : Nat) :
    Nat.nth p k = k := by
  have hc : Nat.count p k = k := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_true_of_mem (fun x _ => h x),
      Finset.card_range]
  have := Nat.nth_count (h k)
  rwa [hc] at this

open Classical in
/-- **A part stepped at every index**: its `k`-th step is the `k`-th index. -/
theorem idx_of_always (C : Component sys th sub th') (r : LRun sys th) (h : ∀ n, C.isSub (r.lbl n))
    (k : Nat) : C.idx r k = k := by
  unfold Component.idx
  convert nth_of_all (p := fun n => C.isSub (r.lbl n)) h k

end Aligned

/-! ### Aligned part runs

The stutter lift of [PartProjection.lean](../../PartProjection.lean),
read at a part whose contract relates its state at every index to its state
at the next (`hall`). The projection is then any labelling, and the part's
run is the composed run read off at the part. -/

section AlignedRuns

variable {ρ σ lbl : Type} {sys : Veil.RelationalTransitionSystem ρ σ lbl} {th : ρ}
variable {σ' : Type} {T : TransitionSystemSafety σ'}
variable {time : Type} [LinearOrder time]
variable {C : Component sys th (contractRTS T) ()} {r : TLRun sys th time}

/-- Two timed runs with the same states, clocks and GST are equal. -/
theorem timedRun_ext {state : Type} {init : state → Prop} {trans : state → state → Prop}
    {r₁ r₂ : TimedRun state time init trans} (h₁ : ∀ k, r₁.at' k = r₂.at' k)
    (h₂ : ∀ k, r₁.clk k = r₂.clk k) (h₃ : r₁.gst = r₂.gst) : r₁ = r₂ := by
  obtain ⟨⟨a₁, _, _⟩, c₁, _, _, g₁⟩ := r₁
  obtain ⟨⟨a₂, _, _⟩, c₂, _, _, g₂⟩ := r₂
  have ha : a₁ = a₂ := funext h₁
  have hc : c₁ = c₂ := funext h₂
  simp only at h₃
  subst ha hc h₃
  rfl

/-- A part related to itself across every step is stepped at every index
of the lift. -/
theorem lift_isSub_of_all (hall : ∀ n, T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1)))) (n : Nat) :
    (stutterComp C).isSub ((liftRun C r).lbl n) :=
  (lift_isSub_iff C r n).2 (hall n)

/-- Its projection: any labelling (`Projection.ofScheduled`). -/
noncomputable def projOfAll (hall : ∀ n, T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1)))) :
    (stutterComp C).Projection (liftRun C r).toLRun :=
  Component.Projection.ofScheduled _ _ fun N => ⟨N, le_rfl, lift_isSub_of_all hall N⟩

theorem entry_of_all (hall : ∀ n, T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1))))
    (p : (stutterComp C).Projection (liftRun C r).toLRun) (k : Nat) : p.entry k = k := by
  cases k with
  | zero => rfl
  | succ k =>
    show (stutterComp C).idx (liftRun C r).toLRun k + 1 = k + 1
    rw [idx_of_always _ _ (lift_isSub_of_all hall)]

/-- **The part's run is the composed run, read off at the part.** -/
theorem partRun_at'_of_all (hall : ∀ n, T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1))))
    (p : (stutterComp C).Projection (liftRun C r).toLRun) (k : Nat) :
    (partRun p).at' k = C.proj (r.at' k) := by
  rw [partRun_at', entry_of_all hall]

theorem partRun_clk_of_all (hall : ∀ n, T.trans (C.proj (r.at' n)) (C.proj (r.at' (n + 1))))
    (p : (stutterComp C).Projection (liftRun C r).toLRun) (k : Nat) :
    (partRun p).clk k = r.clk k := by
  rw [partRun_clk, entry_of_all hall]

end AlignedRuns

/-! ## Parts read at their own steps -/

section OwnSteps

variable {ρ σ lbl : Type} {sys : Veil.RelationalTransitionSystem ρ σ lbl} {th : ρ}
variable {ρ' σ' lbl' : Type} {sub : Veil.RelationalTransitionSystem ρ' σ' lbl'} {th' : ρ'}
variable {time : Type} [LinearOrder time]
variable {C : Component sys th sub th'} {r : TLRun sys th time}

open Classical in
/-- The part has taken exactly `k` steps before it enters its projected
state `k`. -/
theorem cover_entry (p : C.Projection r.toLRun) (k : Nat) : C.cover r.toLRun (p.entry k) = k := by
  cases k with
  | zero => exact Nat.count_zero _
  | succ k =>
    show Nat.count _ (C.idx r.toLRun k + 1) = k + 1
    rw [Nat.count_succ, if_pos (p.scheduled.isSub_idx k)]
    exact congrArg (· + 1) (p.scheduled.cover_idx k)

/-- **The part's `k`-th step is its first step at or after `entry k`**: a
step of the part at or after that index is at or after its `k`-th. -/
theorem idx_le_of_isSub (p : C.Projection r.toLRun) {k m : Nat} (hm : C.isSub (r.lbl m))
    (hle : p.entry k ≤ m) : C.idx r.toLRun k ≤ m := by
  have h1 : k ≤ C.cover r.toLRun m := by
    have := Component.Scheduled.cover_mono (C := C) (r := r.toLRun) hle
    rwa [cover_entry] at this
  have h2 := p.scheduled.idx_strictMono.monotone h1
  rwa [Component.Scheduled.idx_cover_of_isSub hm] at h2

/-- The part's state at its `k`-th projected index is its state at any
composed index between its entry and its `k`-th step. -/
theorem run_at'_eq_of_between (p : C.Projection r.toLRun) {k m : Nat} (h₁ : p.entry k ≤ m)
    (h₂ : m ≤ C.idx r.toLRun k) : p.run.at' k = C.proj (r.at' m) :=
  (p.proj_eq_run_of_between h₁ h₂).symm

/-- The projected index covering `m` has its entry at or before `m` and its
step at or after `m`. -/
theorem entry_le_le_idx (p : C.Projection r.toLRun) (m : Nat) :
    p.entry (C.cover r.toLRun m) ≤ m ∧ m ≤ C.idx r.toLRun (C.cover r.toLRun m) :=
  ⟨p.entry_cover_le m, p.scheduled.le_idx_cover m⟩

end OwnSteps

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.idx_le_of_isSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.idx_le_of_isSub

/--
info: 'Composed.Witness.partRun_at'_of_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.partRun_at'_of_all
