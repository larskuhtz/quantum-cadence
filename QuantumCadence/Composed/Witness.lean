import QuantumCadence.Composed.Witness.Slots
import QuantumCadence.Composed.Liveness
import QuantumCadence.Composed.Censorship
import QuantumCadence.Composed.Concurrency
import QuantumCadence.Composed.Blocks
import QuantumCadence.Composed.Relies

/-! # Composed.Witness — the composed claims' premises are jointly satisfiable

[FixedSchedule.md](../../docs/FixedSchedule.md) §9, stage X3. A conditional
theorem whose premises can never hold together proves nothing, and the
per-module witnesses do not certify the composition: each instance of Quantum
Chorus has to meet its timing model on the composed run's one clock, read at
its own steps, while the gate meets its own on the same clock. This file
exhibits **one configuration and one run of the whole composed system** —
the glue at the gate and, for every slot, Quantum Chorus over Coda — that
satisfy every premise of the composed claims
([Composed/Schedule.lean](Schedule.lean)) at once:
`Composed.Witness.premises_satisfiable`. Its configuration has `τ > 0` and
the parameter assumption `Δ + Λ ≤ B·τ`, at `n = 3f + 1 = 4` with the
concrete quorum system passed explicitly.

The proven composed claims are then applied to the run (`run_totality`,
`run_liveness`, `run_recovery`, `run_censorship`, `run_block_censorship`,
`run_boundedConcurrency`, and the gate's caller conditions
`run_callerTotality`, `run_callerFinalization`): the check that the
premise set shown here is the one the claims take. `recovery_applies` shows
that the antecedent of Recovery and censorship resistance holds of every
slot from `32` on, so neither is vacuous here.

## The model

Built in [Witness/](Witness/): [Run.lean](Witness/Run.lean) (configuration,
schedule, closed-form states and labels), [Steps.lean](Witness/Steps.lean)
(every step a transition), [Orch.lean](Witness/Orch.lean) (the gate's part,
(G-eager), (G-decline)) and [Slots.lean](Witness/Slots.lean) (every slot's
instance: (N-delivery), (L-eager), (S-clock), the fallback part,
(L-instant)), over the generic lemmas of [Periodic.lean](Witness/Periodic.lean)
and [Actions.lean](Witness/Actions.lean) and one slot's trajectory,
[Slot.lean](Witness/Slot.lean).

* **Configuration.** Four validators, nobody Byzantine (the concrete quorum
  system at `f = 1`); validator 0 proposes in every slot and leads every
  Coda view after the first; roots are `Unit`, every root passes the check;
  slots, views and time are `ℕ`. `Δ = τ = 1`, `k = 2`, so `Λ = 32`; the
  gate is `B = 33` slots wide, the least width `Δ + Λ ≤ B·τ` allows; slot `s`
  starts at `s`, its deadline is `s + 1`; the run begins at time `0`.
* **The run.** A regular run: GST is `0`, and every slot runs Quantum
  Chorus's fast path within its starting time. Each clock reading is a
  plateau of 102 steps ([Run.lean](Witness/Run.lean) lists them), in which
  every validator opens the slot at its starting time, participates in it,
  finalizes and halts in it, completes it at the gate and appends it to its
  log; the earlier slots' instances tick at their deadlines, and a
  dovetailed one ticks so that every instance is stepped infinitely often.
  No validator declines a slot, and Coda never receives an input.

What the run does not exercise is recorded in
[ComposedWitnessReport.md](../../docs/dev/ComposedWitnessReport.md). -/

namespace Composed.Witness

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

/-- The correct validators form a supermajority under `nsetW`: all four. -/
@[implicit_reducible]
def honestW : ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) QChorus.Witness.nsetW :=
  byzNodeSetFinGen_honest (3 * 1 + 1) 1 (Nat.le_refl _) (fun _ => False) (by simp)

attribute [local instance] honestW

-- The quorum system in scope is `nsetW`, the concrete one at `f = 1`, and
-- nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Concrete.allCorrect 1 := rfl

/-! ## The configuration -/

/-- Every view of `ℕ` has a successor. -/
theorem succW : Coda.ViewsHaveSuccessors ℕ :=
  Coda.viewsHaveSuccessors_of_enum (e := natViewOrderEnum)

/-- **(L-rotation) at `k = 2`**: within every two views validator 0, which
is correct, leads one. -/
theorem rotation : Coda.LeaderRotation 2 (System.codaTheory (cW.slotCfg default)) := by
  intro V
  refine ⟨1, V + 1, by omega, ⟨V, rfl, rfl⟩, 0, ?_, ?_⟩
  · simp [System.codaTheory, Config.slotCfg, cW, leaderW]
  · rw [QChorus.Witness.byz_w]; decide

/-- **The configuration of the composed claims** holds: the gate `33` slots
wide, starting times `1` apart from `0`, the run beginning at slot 1's
start, every slot on the schedule at `Δ = 1`, the glue's proposer the
instances', a root that passes the check, (L-rotation) at `k = 2`. -/
theorem configured : Configured 33 1 0 1 2 cW thG where
  width s' s := by show decide _ = true ↔ _; simp
  width_pos := by decide
  starts s := by show s = 0 + s • 1; simp
  spacing := Nat.zero_le _
  genesis := le_refl 0
  schedule :=
    { dead := fun _ => rfl
      path := fun _ => rfl
      adopt := fun s => by show s + 3 = s + 1 + 2 • 1; simp }
  proposers i s := by
    show decide (i = 0) = true ↔ ∃ _ : Unit, (0 : Fin 4) = i
    simp [eq_comm]
  root := ⟨(), rfl⟩
  rotation := rotation

/-- `Λ = 9Δ + (9k + 5)Δ = 32` at `Δ = 1`, `k = 2`. -/
theorem lam_eq : Lam 1 2 = 32 := rfl

/-- **The parameter assumption** holds with nothing to spare:
`Δ + Λ = 1 + 32 = B·τ`. -/
theorem paramAssumption : 1 + Lam 1 2 ≤ 33 • 1 := by decide

/-- **The premises on the run** hold: (G-eager), (G-decline), the gate's
timing model on its part, and every slot's instance's on its part. -/
theorem premises : Premises 1 run :=
  ⟨gEager, gDecline, orchAdmissible, slotAdmissible⟩

/-! ## Joint satisfiability -/

/-- **The premises of the composed claims are jointly satisfiable.** At the
concrete quorum system `nsetW` (`n = 4 = 3f + 1`, `f = 1`), some
configuration `c` and glue configuration `th`, and some run `r` of the
composed system, meet at once, at `Δ = 1` and `τ = 1 > 0`: `0 < Δ`, the
configuration (`Configured`, with (L-rotation) at `k = 2`), the parameter
assumption `Δ + Λ ≤ B·τ`, every premise on the run (`Premises`), and
(L-instant) on every timely slot (`LInstantTimely`) — everything
`Composed.totality`, `Composed.liveness`, `Composed.recovery`,
`Composed.censorship` and `Composed.block_censorship` take besides the configuration facts of the
types (finitely many validators and proposers, a correct supermajority,
every view with a successor: `succW`). -/
theorem premises_satisfiable :
    ∃ (c : Config (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ) (th : GTheory (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ)
      (r : TSysRun c th) (B : ℕ) (Δ start₀ τ : ℕ) (k : ℕ),
      0 < Δ ∧ 0 < τ ∧ Configured B Δ start₀ τ k c th ∧ Δ + Lam Δ k ≤ B • τ ∧
        Premises Δ r ∧ LInstantTimely Δ r :=
  ⟨cW, thG, run, 33, 1, 0, 1, 2, one_pos, one_pos, configured, paramAssumption, premises,
    lInstantTimely⟩

/-! ## The proven claims, applied -/

/-- **Recovery's antecedent holds from slot `32` on**: those slots start at
least `Λ = 32` after `GST = 0`. -/
theorem recovery_applies : ∀ s, 32 ≤ s → run.gst + Lam 1 2 ≤ cW.gate.start_time s := by
  intro s hs
  rw [lam_eq, run_gst]
  show 0 + 32 ≤ s
  omega

/-- `Composed.liveness` at this run: every slot is in every correct log,
and halted in, by `T_s + Λ`. -/
theorem run_liveness : ∀ s i, Correct i →
    ∃ n x, run.clk n ≤ max run.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (run.at' n) i s x ∧ HaltedIn (run.at' n) i s :=
  liveness 33 1 0 1 2 cW succW one_pos thG configured run premises

/-- `Composed.totality` at this run: the openings of every slot are within
`3Δ` of one another, and every correct validator opens every slot by
`T_s + Λ`. -/
theorem run_totality : ∀ s,
    (∀ n i, Correct i → Gate.Opened (run.at' n).os i s →
      ∀ j, Correct j → ∃ m, run.clk m ≤ max (run.clk n) run.gst + 3 • 1 ∧
        Gate.Opened (run.at' m).os j s) ∧
    ∀ i, Correct i → ∃ n, run.clk n ≤ max run.gst (cW.t_dead s) + Lam 1 2 ∧
      Gate.Opened (run.at' n).os i s :=
  totality 33 1 0 1 2 cW succW one_pos thG configured run premises

/-- `Composed.recovery` at this run: every slot from `32` on is opened and
participated in by every correct validator by its starting time. -/
theorem run_recovery : ∀ s, 32 ≤ s → ∀ i, Correct i → ∃ n, run.clk n ≤ cW.gate.start_time s ∧
    Gate.Opened (run.at' n).os i s ∧ (scOf cW).participating ((run.at' n).sc_state s) i :=
  fun s hs => recovery 33 1 0 1 2 cW succW one_pos thG configured paramAssumption run premises s
    (recovery_applies s hs)

/-- `Composed.censorship` at this run: in every slot from `32` on, the
correct proposer has sent its chunks under a root, and every correct log
has the slot's entry with that root by `T_s + Λ`. -/
theorem run_censorship : ∀ s, 32 ≤ s → ∀ p, Correct (cW.pnode s p) →
    ∃ v : Option Unit, v ≠ none ∧ (∃ n, ∀ R, SentChunk ((run.at' n).sc_state s).2 p R v) ∧
      ∀ i, Correct i → ∃ n x, run.clk n ≤ max run.gst (cW.t_dead s) + Lam 1 2 ∧
        Glue.AppendedIn (run.at' n) i s x ∧ x p = v :=
  fun s hs => censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption run premises
    lInstantTimely s (recovery_applies s hs)

/-- `Composed.block_censorship` at this run. -/
theorem run_block_censorship : ∀ s, 32 ≤ s → (∃ p, Correct (cW.pnode s p)) →
    ∀ i, Correct i → ∃ n x, run.clk n ≤ max run.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (run.at' n) i s x ∧ IsBlock x :=
  fun s hs => block_censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption run
    premises lInstantTimely s (recovery_applies s hs)

/-- `Composed.boundedConcurrency` at every state of this run. -/
theorem run_boundedConcurrency (n : ℕ) (i : Fin 4) (hi : Correct i) :
    (¬ ∃ g : Fin (33 + 1) → ℕ, Function.Injective g ∧
      ∀ k, (scOf cW).participating ((run.at' n).sc_state (g k)) i ∧ ¬ HaltedIn (run.at' n) i (g k)) ∧
    ∀ x, ¬ HaltedIn (run.at' n) i x →
      (∃ a, (fbOf cW).hasInput (QChorus.fbPart ((run.at' n).sc_state x).2) i a) →
        (scOf cW).participating ((run.at' n).sc_state x) i :=
  boundedConcurrency 33 cW configured.width thG _ (run.reachable n) i hi

/-- The gate's caller condition (R-tot) at `d_tot = 3Δ`, on its part of
this run: a theorem of the composed run (`Composed.caller_totality`). -/
theorem run_callerTotality :
    (orchOf cW).CallerTotality (partRun (projOfAll orch_all)) (3 • 1) :=
  caller_totality one_pos succW configured premises _

/-- The gate's caller condition (R-fin) at `d = 3Δ`, `Δ` and `Λ`, on its
part of this run (`Composed.caller_finalization`). -/
theorem run_callerFinalization :
    (orchOf cW).CallerFinalization (partRun (projOfAll orch_all)) (3 • 1) 1 (Lam 1 2) :=
  caller_finalization one_pos succW configured premises _

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.premises_satisfiable

/--
info: 'Composed.Witness.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_liveness

/--
info: 'Composed.Witness.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_totality

/--
info: 'Composed.Witness.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_recovery

/--
info: 'Composed.Witness.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_censorship

/--
info: 'Composed.Witness.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_block_censorship

/--
info: 'Composed.Witness.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_boundedConcurrency

/--
info: 'Composed.Witness.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_callerTotality

/--
info: 'Composed.Witness.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run_callerFinalization

/--
info: 'Composed.Witness.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.recovery_applies
