import QuantumCadence.Composed.WitnessStall.Slots
import QuantumCadence.Composed.Witness

/-! # Composed.Witness.Stall — a composed run with a stall before GST in which correct validators decline

[FixedSchedule.md](../../docs/FixedSchedule.md) §9, witness stage W1. The
composed witness ([Witness.lean](Witness.lean)) is a regular run: GST is
`0`, every slot is opened at its starting time, nobody declines, and the
handler `on_deadline` never fires. This file exhibits **one run of the
whole composed system** — the glue at the gate and, for every slot,
Quantum Chorus over Coda — **with GST `2 > 0`, a stall of the gate before
GST, and a slot that every correct validator declines at its deadline**,
and shows that it meets every premise of the composed claims at once
(`Composed.Witness.Stall.premises_satisfiable`), at the composed witness's
configuration (`τ = Δ = 1`, `Δ + Λ ≤ B·τ`, `n = 3f + 1 = 4` with the
concrete quorum system passed explicitly). The proven composed claims are
then applied to the run, and `run_stall` states what the run exercises.

## The run

* **Configuration**: the composed witness's (`cW`, `thG`): four validators,
  nobody Byzantine; validator 0 proposes in every slot; slot `s` starts at
  `s`, its deadline is `D_s = s + 1`; the gate is `B = 33` slots wide,
  `Λ = 32`. **GST is `2`.**
* **The stall (clock 0)**: slot 0 starts at time `0` and its opening is
  enabled at every validator; the gate opens nothing, and the clock moves
  to `1`. Before GST that is allowed by (O-eager) and (G-eager).
* **The decline (clock 1 = `D_0` < GST)**: slot 0 is not opened when its
  deadline passes, so every validator's handler `on_deadline` declines it.
  The instance ends empty on the fast path, and every validator halts in it
  while it has only declined.
* **The catch-up (clock 1)**: the gate opens slot 0 at every validator;
  the handlers `on_propose` and `on_open` then give the halted instance a
  late `propose` and `participate`; every validator completes slot 0 at the
  gate and appends its empty meta-block to its log.
* **From then on** the composed witness's run, index for index: slot `t`
  is opened at its starting time `t` and finalized on the fast path within
  it; slot 0's instance only ticks, at its deadlines `2`, `3` and at the
  dovetail.

[WitnessStall/Run.lean](WitnessStall/Run.lean) lists the steps,
[WitnessStall/Slot0.lean](WitnessStall/Slot0.lean) is slot 0's trajectory,
[WitnessStall/Steps.lean](WitnessStall/Steps.lean),
[WitnessStall/Orch.lean](WitnessStall/Orch.lean) and
[WitnessStall/Slots.lean](WitnessStall/Slots.lean) prove the run and its
premises. The messages of slots 0 and 1, sent at clock `1 < GST`, are owed
delivery from `max(τ, GST) = 2` on ((N-delivery)), and get it at clock `2`.

## Why this shape

The declined slot and the catch-up fit into one block of steps at clock 1
in front of the composed witness's plateau 1, so that from index 102 on
the run is the composed witness's, with only slot 0's state replaced:
every slot from 1 on reuses that witness's trajectory, schedule and
lemmas unchanged. A stall that declines the slots beyond the gate's width
would need `B = 33` stalled slots before the first decline and a backlog
plateau that opens them all; it exercises the same rules (`on_deadline`,
halting while declined, the late `participate`, (G-decline) by its
"declined" disjunct) at many times the proof's size. What the run still
does not exercise is listed in
[StallWitnessReport.md](../../docs/dev/StallWitnessReport.md). -/

namespace Composed.Witness.Stall

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS honestW
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, the concrete one at `f = 1`, and
-- nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Concrete.allCorrect 1 := rfl

/-- **The premises on the run** hold: (G-eager), (G-decline), the gate's
timing model on its part, and every slot's instance's on its part. -/
theorem premisesS : Premises 1 srun :=
  ⟨gEagerS, gDeclineS, orchAdmissibleS, slotAdmissibleS⟩

/-- Validator `i` declines slot 0 through the glue's `on_deadline` at index
`2 + i`. -/
theorem lbl_decline (i : Fin 4) :
    srun.lbl (2 + i.val) = .on_deadline i 0 (scS (2 + i.val + 1) 0) := by
  have := i.isLt
  show sglbl _ = _
  unfold sglbl
  rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  exact Fin.ext (show (2 + i.val - 2) % 4 = i.val by omega)

/-! ## Joint satisfiability -/

/-- **The premises of the composed claims are jointly satisfiable with a
stall before GST in which correct validators decline.** At the concrete
quorum system `nsetW` (`n = 4 = 3f + 1`, `f = 1`), some configuration `c`
and glue configuration `th`, and some run `r` of the composed system, meet
at once, at `Δ = 1` and `τ = 1 > 0`: `0 < Δ`, the configuration
(`Configured`, with (L-rotation) at `k = 2`), the parameter assumption
`Δ + Λ ≤ B·τ`, every premise on the run (`Premises`), and (L-instant) on
every timely slot (`LInstantTimely`) — everything `Composed.totality`,
`Composed.liveness`, `Composed.recovery`, `Composed.censorship` and
`Composed.block_censorship` take besides the configuration facts of the
types — and in `r` **GST is positive and a correct validator declines a
slot through the glue's `on_deadline` before GST**. -/
theorem premises_satisfiable :
    ∃ (c : Config (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ) (th : GTheory (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ)
      (r : TSysRun c th) (B : ℕ) (Δ start₀ τ : ℕ) (k : ℕ),
      0 < Δ ∧ 0 < τ ∧ Configured B Δ start₀ τ k c th ∧ Δ + Lam Δ k ≤ B • τ ∧
        Premises Δ r ∧ LInstantTimely Δ r ∧
        0 < r.gst ∧ ∃ n i s a, Correct i ∧ r.lbl n = .on_deadline i s a ∧ r.clk n < r.gst :=
  ⟨cW, thG, srun, 33, 1, 0, 1, 2, one_pos, one_pos, configured, paramAssumption, premisesS,
    lInstantTimelyS, by decide, 2, 0, 0, _, QChorus.Witness.correct 0, lbl_decline 0, by decide⟩

/-! ## The stall, exhibited -/

theorem opened_srun (n s : ℕ) (i : Fin 4) : Gate.Opened (srun.at' n).os i s ↔ openAt s i < n :=
  opened_sgate n s i

/-- At index 0 every validator's opening of slot 0 is enabled at the gate. -/
theorem stall_enabled (i : Fin 4) :
    Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) cW.gate (srun.at' 0).os
      (.open_slot i 0) :=
  ⟨{ now := 0, local_opened := fun (j : Fin 4) (s : ℕ) => decide (j = i ∧ s = 0),
     local_completed := fun _ _ => false },
    tr_open_slot (QChorus.Witness.correct i) (by simp [srun, sgs, sgate, openAt])
      (Nat.zero_le _) (fun s' hs hne => by have : s' ≤ 0 := hs; exact absurd (by omega) hne)
      (fun s' hb => by simp [cW, thO] at hb) rfl
      (fun j x => by simp [srun, sgs, sgate, openAt])
      (by funext j x; simp [srun, sgs, sgate, doneAt])⟩

/-- **What the run exercises.** In slot 0:

* **the gate stalls**: at index 0 every correct validator's opening of
  slot 0 is enabled, and the clock moves past slot 0's starting time
  without it: no correct validator has opened slot 0 while the clock reads
  its starting time;
* **every correct validator declines it through the glue's `on_deadline`**,
  at its deadline `D_0`, which is before GST;
* **every correct validator halts in it while it has only declined**;
* **it ends empty in every correct log**: the meta-block appended for it
  is `⊥` at every proposer;
* **the late `participate`**: every correct validator opens slot 0 and
  participates in it after it has halted in it, not having opened it then. -/
theorem run_stall :
    (∀ i, Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) cW.gate (srun.at' 0).os
      (.open_slot i 0)) ∧ cW.gate.start_time 0 < srun.clk 1 ∧
    (∀ n i, srun.clk n ≤ cW.gate.start_time 0 → ¬ Gate.Opened (srun.at' n).os i 0) ∧
    (∀ i, ∃ n a, srun.lbl n = .on_deadline i 0 a ∧ srun.clk n = cW.t_dead 0 ∧
      cW.t_dead 0 < srun.gst) ∧
    (∀ i, ∃ n, HaltedIn (srun.at' n) i 0 ∧ (scOf cW).declined ((srun.at' n).sc_state 0) i ∧
      ¬ (scOf cW).participating ((srun.at' n).sc_state 0) i) ∧
    (∀ i, ∃ n x, Glue.AppendedIn (srun.at' n) i 0 x ∧ ∀ p, x p = none) ∧
    (∀ i, ∃ m n, m < n ∧ HaltedIn (srun.at' m) i 0 ∧ ¬ Gate.Opened (srun.at' m).os i 0 ∧
      Gate.Opened (srun.at' n).os i 0 ∧ (scOf cW).participating ((srun.at' n).sc_state 0) i) := by
  refine ⟨stall_enabled, by decide, fun n i h => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · have hn : n = 0 := by
      by_contra hn
      have : 1 ≤ sclk n := by unfold sclk; rw [if_neg hn]; exact le_max_left _ _
      exact absurd h (by show ¬ sclk n ≤ 0; omega)
    subst hn
    rw [opened_srun]; unfold openAt; rw [if_pos rfl]; omega
  · refine ⟨2 + i.val, _, lbl_decline i, ?_, by decide⟩
    show sclk (2 + i.val) = 0 + 1
    have := i.isLt
    rw [sclk_pos (by omega) (by omega)]
  · have hl : loc0 74 = 72 := rfl
    have := i.isLt
    refine ⟨74, ?_, ?_, ?_⟩
    · show (scOf cW).halted ((sgs 74).sc_state 0) i
      rw [halted_sgs0, hl]; omega
    · show (scOf cW).declined ((sgs 74).sc_state 0) i
      rw [declined_sgs0, hl]; omega
    · show ¬ (scOf cW).participating ((sgs 74).sc_state 0) i
      rw [participating_sgs0, hl]; omega
  · have := i.isLt
    refine ⟨90, WitnessDecline.X0, ?_, fun _ => rfl⟩
    show (sgs 90).local_appended i 0 WitnessDecline.X0 = true
    rw [appended_sgs]
    exact ⟨rfl, by unfold appAt; rw [if_pos rfl]; omega⟩
  · have := i.isLt
    refine ⟨74, 82, by omega, ?_, ?_, ?_, ?_⟩
    · show (scOf cW).halted ((sgs 74).sc_state 0) i
      rw [halted_sgs0, show loc0 74 = 72 from rfl]; omega
    · rw [opened_srun]; unfold openAt; rw [if_pos rfl]; omega
    · rw [opened_srun]; unfold openAt; rw [if_pos rfl]; omega
    · show (scOf cW).participating ((sgs 82).sc_state 0) i
      rw [participating_sgs0, show loc0 82 = 76 from rfl]; omega

/-! ## The proven claims, applied -/

/-- `Λ = 32` and GST `2`: Recovery's antecedent holds from slot `34` on. -/
theorem recovery_appliesS : ∀ s, 34 ≤ s → srun.gst + Lam 1 2 ≤ cW.gate.start_time s := by
  intro s hs
  rw [lam_eq, srun_gst]
  show 2 + 32 ≤ s
  omega

/-- `Composed.liveness` at this run: every slot, the declined slot 0
included, is in every correct log, and halted in, by `T_s + Λ`. -/
theorem run_liveness : ∀ s i, Correct i →
    ∃ n x, srun.clk n ≤ max srun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (srun.at' n) i s x ∧ HaltedIn (srun.at' n) i s :=
  liveness 33 1 0 1 2 cW succW one_pos thG configured srun premisesS

/-- `Composed.totality` at this run: the openings of every slot are within
`3Δ` of one another after GST, and every correct validator opens every
slot, the stalled slot 0 included, by `T_s + Λ`. -/
theorem run_totality : ∀ s,
    (∀ n i, Correct i → Gate.Opened (srun.at' n).os i s →
      ∀ j, Correct j → ∃ m, srun.clk m ≤ max (srun.clk n) srun.gst + 3 • 1 ∧
        Gate.Opened (srun.at' m).os j s) ∧
    ∀ i, Correct i → ∃ n, srun.clk n ≤ max srun.gst (cW.t_dead s) + Lam 1 2 ∧
      Gate.Opened (srun.at' n).os i s :=
  totality 33 1 0 1 2 cW succW one_pos thG configured srun premisesS

/-- `Composed.recovery` at this run: every slot from `34` on is opened and
participated in by every correct validator by its starting time. -/
theorem run_recovery : ∀ s, 34 ≤ s → ∀ i, Correct i → ∃ n, srun.clk n ≤ cW.gate.start_time s ∧
    Gate.Opened (srun.at' n).os i s ∧ (scOf cW).participating ((srun.at' n).sc_state s) i :=
  fun s hs => recovery 33 1 0 1 2 cW succW one_pos thG configured paramAssumption srun premisesS s
    (recovery_appliesS s hs)

/-- `Composed.censorship` at this run: in every slot from `34` on, the
correct proposer has sent its chunks under a root, and every correct log
has the slot's entry with that root by `T_s + Λ`. -/
theorem run_censorship : ∀ s, 34 ≤ s → ∀ p, Correct (cW.pnode s p) →
    ∃ v : Option Unit, v ≠ none ∧ (∃ n, ∀ R, SentChunk ((srun.at' n).sc_state s).2 p R v) ∧
      ∀ i, Correct i → ∃ n x, srun.clk n ≤ max srun.gst (cW.t_dead s) + Lam 1 2 ∧
        Glue.AppendedIn (srun.at' n) i s x ∧ x p = v :=
  fun s hs => censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption srun premisesS
    lInstantTimelyS s (recovery_appliesS s hs)

/-- `Composed.block_censorship` at this run. -/
theorem run_block_censorship : ∀ s, 34 ≤ s → (∃ p, Correct (cW.pnode s p)) →
    ∀ i, Correct i → ∃ n x, srun.clk n ≤ max srun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (srun.at' n) i s x ∧ IsBlock x :=
  fun s hs => block_censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption srun
    premisesS lInstantTimelyS s (recovery_appliesS s hs)

/-- `Composed.boundedConcurrency` at every state of this run. -/
theorem run_boundedConcurrency (n : ℕ) (i : Fin 4) (hi : Correct i) :
    (¬ ∃ g : Fin (33 + 1) → ℕ, Function.Injective g ∧
      ∀ k, (scOf cW).participating ((srun.at' n).sc_state (g k)) i ∧ ¬ HaltedIn (srun.at' n) i (g k)) ∧
    ∀ x, ¬ HaltedIn (srun.at' n) i x →
      (∃ a, (fbOf cW).hasInput (QChorus.fbPart ((srun.at' n).sc_state x).2) i a) →
        (scOf cW).participating ((srun.at' n).sc_state x) i :=
  boundedConcurrency 33 cW configured.width thG _ (srun.reachable n) i hi

/-- The gate's caller condition (R-tot) at `d_tot = 3Δ`, on its part of
this run (`Composed.caller_totality`). -/
theorem run_callerTotality :
    (orchOf cW).CallerTotality (partRun (projOfAll orch_allS)) (3 • 1) :=
  caller_totality one_pos succW configured premisesS _

/-- The gate's caller condition (R-fin) at `d = 3Δ`, `Δ` and `Λ`, on its
part of this run (`Composed.caller_finalization`). -/
theorem run_callerFinalization :
    (orchOf cW).CallerFinalization (partRun (projOfAll orch_allS)) (3 • 1) 1 (Lam 1 2) :=
  caller_finalization one_pos succW configured premisesS _

end Composed.Witness.Stall

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Stall.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.premises_satisfiable

/--
info: 'Composed.Witness.Stall.run_stall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_stall

/--
info: 'Composed.Witness.Stall.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_liveness

/--
info: 'Composed.Witness.Stall.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_totality

/--
info: 'Composed.Witness.Stall.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_recovery

/--
info: 'Composed.Witness.Stall.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_censorship

/--
info: 'Composed.Witness.Stall.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_block_censorship

/--
info: 'Composed.Witness.Stall.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_boundedConcurrency

/--
info: 'Composed.Witness.Stall.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_callerTotality

/--
info: 'Composed.Witness.Stall.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.run_callerFinalization

/--
info: 'Composed.Witness.Stall.recovery_appliesS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.recovery_appliesS
