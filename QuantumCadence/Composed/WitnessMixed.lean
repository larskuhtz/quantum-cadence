import QuantumCadence.Composed.WitnessMixed.Fallback
import QuantumCadence.Composed.Witness

/-! # Composed.Witness.Mixed — a mixed slot inside the composed system

[FixedSchedule.md](../../docs/FixedSchedule.md) §4.3 ("the mixed case is
real") and §9, witness stage R2. A run of the whole composed system — the
glue at the gate and, for every slot, Quantum Chorus over Coda — that meets
every premise of the composed claims, and in which **slot 0 is a mixed
slot**: two correct validators decline it through the glue's `on_deadline`,
their gate not having opened it, while the other two have opened it and
participate; every correct validator forms a fallback entry `⊥`, so the fast
path is blocked; the decliners are brought in by the gate's late opening
(`on_open`); every correct validator inputs to Coda, Coda decides, every
correct validator finalizes the empty meta-block through the fallback and
halts, and every correct log has the empty meta-block for slot 0.

`premises_satisfiable` states the joint satisfiability with the mixed slot's
three marks (a decline through `on_deadline`, a participation through
`on_open` of a validator that has not declined, every correct validator's
input to Coda); `run_participants`, `run_declines`, `run_mixed_votes`,
`run_fallback_entries`, `run_late_openings`, `run_inputs`, `run_decided` and
`run_halts_appends` exhibit the slot in detail. The composed claims are
applied to the run (`run_liveness`, `run_totality`, `run_recovery`,
`run_censorship`, `run_block_censorship`, `run_boundedConcurrency`,
`run_callerTotality`, `run_callerFinalization`).

## The configuration

The composed witness's ([Witness.lean](Witness.lean)): four validators,
nobody Byzantine (the concrete quorum system at `f = 1`, passed explicitly
and checked by an `example`); validator 0 proposes in every slot;
`Δ = τ = 1`; slot `s` starts at `s`, `D_s = s + 1`; the gate is `B = 33`
slots wide, `k = 2`, `Λ = 32`. **GST is `4`.**

## The run

| Indices | Clock | What happens |
|---|---|---|
| 0–1 | 0 | the gate opens slot 0 at validators 0 and 3, not at 1 and 2 |
| 2–7 | 0 | validator 0 proposes (`on_propose`), validator 3 participates (`on_open`); both receive the chunk and vote for the root (`E1`) |
| 8 | 0 → 1 | the clock passes slot 0's start with the openings at 1 and 2 enabled (a stall before GST) |
| 9–11 | 1 | slot 0 ticks to `D_0 = 1`; validators 1 and 2 **decline** (`on_deadline`), voting `⊥` |
| 12–15 | 1 | the gate opens slot 0 at 1 and 2 (late); their `on_open`: they participate |
| 16–27 | 1 | each validator receives three votes: `2f = 2` votes `⊥` and one positive |
| 102–305 | 1, 2 | the composed witness's plateaus 1 and 2: slots 1, 2 on the fast path; not appended yet |
| 306 | 3 | slot 0 ticks to `D_0 + 2Δ = 3` |
| 307–346 | 3 | every validator forms the **fallback entry `⊥`**, path-votes, accepts, fixes a clean set, adopts `⊥` |
| 347–406 | 3 | every validator **inputs `A` to Coda**; Coda's view 0: every validator decides `A`; the timers expire |
| 407–426 | 3 | every validator finalizes `Xb` (empty) through the fallback, receives `Finalized` messages, halts |
| 427–442 | 3 | every validator completes slot 0 at the gate, appends `Xb` for slot 0, then `X` for slots 1, 2 |
| 510– | 3, … | the composed witness's run from its plateau 3 on |

The model is in [WitnessMixed/](WitnessMixed/): slot 0's trajectory
([Slot0.lean](WitnessMixed/Slot0.lean)) and Coda inside it
([Coda.lean](WitnessMixed/Coda.lean)), the schedule
([Run.lean](WitnessMixed/Run.lean)), the steps
([Steps.lean](WitnessMixed/Steps.lean)), the gate's part
([Orch.lean](WitnessMixed/Orch.lean)), the instances' parts
([Slots.lean](WitnessMixed/Slots.lean)) and Coda's part of slot 0
([Fallback.lean](WitnessMixed/Fallback.lean)). What the run does not
exercise is listed in
[ComposedMixedWitnessReport.md](../../docs/dev/ComposedMixedWitnessReport.md). -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A E0 E1 F0 Xb Q3)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS honestW
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, the concrete one at `f = 1`, and
-- nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Concrete.allCorrect 1 := rfl

/-- **The premises on the run** hold: (G-eager), (G-decline), the gate's
timing model on its part, and every slot's instance's on its part, Coda's
part of slot 0 included. -/
theorem premisesM : Premises 1 mrun :=
  ⟨gEagerM, gDeclineM, orchAdmissibleM, slotAdmissibleM⟩

/-! ## The mixed slot's labels -/

/-- Validators 1 and 2 decline slot 0 through the glue's `on_deadline` at
indices 10 and 11. -/
theorem lbl_decline1 : mrun.lbl 10 = .on_deadline 1 0 (scM 11 0) := rfl
theorem lbl_decline2 : mrun.lbl 11 = .on_deadline 2 0 (scM 12 0) := rfl

/-- Validator 0 proposes in slot 0 through the glue's `on_propose` at
index 2; validator 3 participates through `on_open` at index 3. -/
theorem lbl_propose0 : mrun.lbl 2 = .on_propose 0 0 (some ()) (scM 3 0) := rfl
theorem lbl_open3 : mrun.lbl 3 = .on_open 3 0 (scM 4 0) := rfl

/-- After declining, validators 1 and 2 participate through the glue's
`on_open` at indices 14 and 15, once the gate has opened slot 0 at them. -/
theorem lbl_open1 : mrun.lbl 14 = .on_open 1 0 (scM 15 0) := rfl
theorem lbl_open2 : mrun.lbl 15 = .on_open 2 0 (scM 16 0) := rfl

/-- The gate's own labels at indices 12 and 13: it opens slot 0 at
validators 1 and 2. -/
theorem glbl_open12 : mclbl 12 = .open_slot 1 0 ∧ mclbl 13 = .open_slot 2 0 := ⟨rfl, rfl⟩

/-- Slot 0's state at index `n`. -/
theorem slot0_at (n : ℕ) : ((mrun.at' n).sc_state 0).2 = xst (loc0 n) (now0 n) := by
  show (scM n 0).2 = _
  rw [scM_zero]

/-- Each correct validator has input `A` to Coda in slot 0 by index 351. -/
theorem input_at (i : Fin 4) : (fbOf cW).hasInput (fbPart ((mrun.at' 351).sc_state 0).2) i A := by
  rw [slot0_at, show loc0 351 = 66 from rfl]
  simp +instances [Coda.fallbackConsensusSafety, Coda.HasInput, fbPart, xst, xc,
    Veil.FieldRepresentation.get]
  omega

/-! ## Joint satisfiability -/

/-- **The premises of the composed claims are jointly satisfiable with a
mixed slot.** At the concrete quorum system `nsetW` (`n = 4 = 3f + 1`,
`f = 1`), some configuration `c` and glue configuration `th`, and some run
`r` of the composed system, meet at once, at `Δ = 1` and `τ = 1 > 0`:
`0 < Δ`, the configuration (`Configured`, with (L-rotation) at `k = 2`),
the parameter assumption `Δ + Λ ≤ B·τ`, every premise on the run
(`Premises`, with the fallback part of a slot admissible non-vacuously),
and (L-instant) on every timely slot (`LInstantTimely`) — and in `r` **some
slot `s` is mixed**: a correct validator declines `s` through the glue's
`on_deadline`, a correct validator that has not declined `s` participates in
it through the glue's `on_open`, and every correct validator inputs to Coda
in `s`. -/
theorem premises_satisfiable :
    ∃ (c : Config (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ) (th : GTheory (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ)
      (r : TSysRun c th) (B : ℕ) (Δ start₀ τ : ℕ) (k : ℕ),
      0 < Δ ∧ 0 < τ ∧ Configured B Δ start₀ τ k c th ∧ Δ + Lam Δ k ≤ B • τ ∧
        Premises Δ r ∧ LInstantTimely Δ r ∧
        ∃ s, (∃ n i a, Correct i ∧ r.lbl n = .on_deadline i s a) ∧
          (∃ n j a, Correct j ∧ r.lbl n = .on_open j s a ∧
            ¬ (scOf c).declined ((r.at' n).sc_state s) j) ∧
          ∀ i, Correct i → ∃ n a, (fbOf c).hasInput (fbPart ((r.at' n).sc_state s).2) i a :=
  ⟨cW, thG, mrun, 33, 1, 0, 1, 2, one_pos, one_pos, configured, paramAssumption, premisesM,
    lInstantTimelyM, 0, ⟨10, 1, _, QChorus.Witness.correct 1, lbl_decline1⟩,
    ⟨3, 3, _, QChorus.Witness.correct 3, lbl_open3, by
      show ¬ (scOf cW).declined ((mgs 3).sc_state 0) 3
      rw [declined_mgs0]; decide⟩,
    fun i _ => ⟨351, A, input_at i⟩⟩

/-! ## The mixed slot, exhibited -/

/-- **The participants**: validator 0 proposes (index 2) and validator 3
participates (index 3) in slot 0 at clock 0, before its deadline; neither
ever declines it. -/
theorem run_participants :
    mrun.lbl 2 = .on_propose 0 0 (some ()) (scM 3 0) ∧ mrun.lbl 3 = .on_open 3 0 (scM 4 0) ∧
      mrun.clk 3 < cW.t_dead 0 ∧
      ∀ n, ¬ (scOf cW).declined ((mrun.at' n).sc_state 0) 0 ∧
        ¬ (scOf cW).declined ((mrun.at' n).sc_state 0) 3 := by
  refine ⟨rfl, rfl, by decide, fun n => ⟨?_, ?_⟩⟩ <;>
    (show ¬ (scOf cW).declined ((mgs n).sc_state 0) _; rw [declined_mgs0]; simp)

/-- **The declines**: validators 1 and 2 decline slot 0 through the glue's
`on_deadline` at its deadline `D_0 = 1`, before GST, their gate not having
opened it; the clock has passed slot 0's starting time with them not opened. -/
theorem run_declines :
    mrun.lbl 10 = .on_deadline 1 0 (scM 11 0) ∧ mrun.lbl 11 = .on_deadline 2 0 (scM 12 0) ∧
      mrun.clk 10 = cW.t_dead 0 ∧ mrun.clk 11 = cW.t_dead 0 ∧ cW.t_dead 0 < mrun.gst ∧
      cW.gate.start_time 0 < mrun.clk 10 ∧
      ¬ Gate.Opened (mrun.at' 11).os 1 0 ∧ ¬ Gate.Opened (mrun.at' 12).os 2 0 :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide,
    by show ¬ (orchOf cW).opened (mgs 11).os 1 0; rw [opened_mgate]; decide,
    by show ¬ (orchOf cW).opened (mgs 12).os 2 0; rw [opened_mgate]; decide⟩

/-- **The mixed case at the fallback entry** (index 307, clock
`3 ≥ D_0 + Δ`): validator 0 participates and holds exactly three votes, two
`⊥` (`E0`) from the decliners 1 and 2 and one positive (`E1`), its own; no
vote of validator 3 has reached it; validators 1 and 2 have declined. -/
theorem run_mixed_votes :
    mrun.clk 307 = cW.t_path 0 + 1 ∧ Participating ((mrun.at' 307).sc_state 0).2 0 ∧
      HoldsVote ((mrun.at' 307).sc_state 0).2 0 0 E1 ∧
      HoldsVote ((mrun.at' 307).sc_state 0).2 0 1 E0 ∧
      HoldsVote ((mrun.at' 307).sc_state 0).2 0 2 E0 ∧
      (∀ e, ¬ HoldsVote ((mrun.at' 307).sc_state 0).2 0 3 e) ∧
      Declined ((mrun.at' 307).sc_state 0).2 1 ∧ Declined ((mrun.at' 307).sc_state 0).2 2 := by
  rw [slot0_at, show loc0 307 = 22 from rfl]
  refine ⟨rfl, ?_, ?_, ?_, ?_, fun e => ?_, ?_, ?_⟩ <;>
    simp [Participating, Declined, HoldsVote, xst]

/-- **Every correct validator forms the fallback entry `⊥`** for the one
proposer, and none a fast entry: the fast path is blocked. Each sends the
path vote `F0`, fallback for `⊥`. -/
theorem run_fallback_entries (i : Fin 4) :
    ¬ (∃ v, ((mrun.at' 307).sc_state 0).2.local_efb i () v = true) ∧
      ((mrun.at' 311).sc_state 0).2.local_efb i () none = true ∧
      (∀ n v, ((mrun.at' n).sc_state 0).2.local_efast i () v = false) ∧
      SentPathVote ((mrun.at' 315).sc_state 0).2 i F0 ∧ F0 () = (false, none) := by
  have := i.isLt
  refine ⟨?_, ?_, fun n v => ?_, ?_, rfl⟩
  · rw [slot0_at, show loc0 307 = 22 from rfl]; simp [xst]
  · rw [slot0_at, show loc0 311 = 26 from rfl]; simp [xst]; omega
  · rw [slot0_at]; rfl
  · rw [slot0_at, show loc0 315 = 30 from rfl]; simp [SentPathVote, xst]; omega

/-- **The late openings, driven by the gate**: having declined, validators
1 and 2 are opened by the gate at indices 12, 13 and participate through
`on_open` at indices 14, 15. -/
theorem run_late_openings :
    mclbl 12 = .open_slot 1 0 ∧ mclbl 13 = .open_slot 2 0 ∧
      mrun.lbl 14 = .on_open 1 0 (scM 15 0) ∧ mrun.lbl 15 = .on_open 2 0 (scM 16 0) ∧
      Gate.Opened (mrun.at' 14).os 1 0 ∧ Gate.Opened (mrun.at' 15).os 2 0 ∧
      Declined ((mrun.at' 14).sc_state 0).2 1 ∧ Declined ((mrun.at' 15).sc_state 0).2 2 ∧
      Participating ((mrun.at' 16).sc_state 0).2 1 ∧ Participating ((mrun.at' 16).sc_state 0).2 2 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (orchOf cW).opened (mgs 14).os 1 0; rw [opened_mgate]; decide
  · show (orchOf cW).opened (mgs 15).os 2 0; rw [opened_mgate]; decide
  all_goals (rw [slot0_at]; simp [Participating, Declined, xst, loc0])

/-- **Every correct validator inputs `A` to Coda** in slot 0 at clock 3:
not before index 347, by index 351. -/
theorem run_inputs (i : Fin 4) :
    ¬ (∃ a, (fbOf cW).hasInput (fbPart ((mrun.at' 347).sc_state 0).2) i a) ∧
      (fbOf cW).hasInput (fbPart ((mrun.at' 351).sc_state 0).2) i A ∧ mrun.clk 351 = 3 := by
  refine ⟨fun ⟨a, ha⟩ => ?_, input_at i, rfl⟩
  rw [slot0_at, show loc0 347 = 62 from rfl] at ha
  simp +instances [Coda.fallbackConsensusSafety, Coda.HasInput, fbPart, xst, xc,
    Veil.FieldRepresentation.get] at ha

/-- **Coda decides `A`** at every correct validator in slot 0, by index
403, clock 3. -/
theorem run_decided (i : Fin 4) :
    Coda.Decided (fbPart ((mrun.at' 403).sc_state 0).2) i A ∧ mrun.clk 403 = 3 := by
  refine ⟨?_, rfl⟩
  rw [slot0_at, show loc0 403 = 118 from rfl]
  simp +unfoldPartialApp [Coda.Decided, Veil.FieldRepresentation.get, fbPart, xst, xc]
  have := i.isLt; omega

/-- **Every correct validator halts in slot 0 and appends the empty
meta-block for it**, at clock 3, then appends slots 1 and 2. -/
theorem run_halts_appends (i : Fin 4) :
    HaltedIn (mrun.at' 427) i 0 ∧ Glue.AppendedIn (mrun.at' 443) i 0 Xb ∧ (∀ p, Xb p = none) ∧
      Glue.AppendedIn (mrun.at' 443) i 1 QChorus.Witness.X ∧
      Glue.AppendedIn (mrun.at' 443) i 2 QChorus.Witness.X ∧ mrun.clk 443 = 3 := by
  have := i.isLt
  refine ⟨?_, ?_, fun _ => rfl, ?_, ?_, rfl⟩
  · show (scOf cW).halted ((mgs 427).sc_state 0) i
    rw [halted_mgs0, show loc0 427 = 142 from rfl]; omega
  all_goals
    show (mgs 443).local_appended i _ _ = true
    rw [appended_mgs]
    refine ⟨rfl, ?_⟩
    simp only [appAt]; split_ifs <;> omega

/-! ## The proven claims, applied -/

/-- `Λ = 32` and GST `4`: Recovery's antecedent holds from slot `36` on. -/
theorem recovery_appliesM : ∀ s, 36 ≤ s → mrun.gst + Lam 1 2 ≤ cW.gate.start_time s := by
  intro s hs
  rw [lam_eq, mrun_gst]
  show 4 + 32 ≤ s
  omega

/-- `Composed.liveness` at this run: every slot, the mixed slot 0 included,
is in every correct log, and halted in, by `T_s + Λ`. -/
theorem run_liveness : ∀ s i, Correct i →
    ∃ n x, mrun.clk n ≤ max mrun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (mrun.at' n) i s x ∧ HaltedIn (mrun.at' n) i s :=
  liveness 33 1 0 1 2 cW succW one_pos thG configured mrun premisesM

/-- `Composed.totality` at this run: the openings of every slot are within
`3Δ` of one another after GST, and every correct validator opens every
slot by `T_s + Λ`. -/
theorem run_totality : ∀ s,
    (∀ n i, Correct i → Gate.Opened (mrun.at' n).os i s →
      ∀ j, Correct j → ∃ m, mrun.clk m ≤ max (mrun.clk n) mrun.gst + 3 • 1 ∧
        Gate.Opened (mrun.at' m).os j s) ∧
    ∀ i, Correct i → ∃ n, mrun.clk n ≤ max mrun.gst (cW.t_dead s) + Lam 1 2 ∧
      Gate.Opened (mrun.at' n).os i s :=
  totality 33 1 0 1 2 cW succW one_pos thG configured mrun premisesM

/-- `Composed.recovery` at this run: every slot from `36` on is opened and
participated in by every correct validator by its starting time. -/
theorem run_recovery : ∀ s, 36 ≤ s → ∀ i, Correct i → ∃ n, mrun.clk n ≤ cW.gate.start_time s ∧
    Gate.Opened (mrun.at' n).os i s ∧ (scOf cW).participating ((mrun.at' n).sc_state s) i :=
  fun s hs => recovery 33 1 0 1 2 cW succW one_pos thG configured paramAssumption mrun premisesM s
    (recovery_appliesM s hs)

/-- `Composed.censorship` at this run: in every slot from `36` on, the
correct proposer has sent its chunks under a root, and every correct log
has the slot's entry with that root by `T_s + Λ`. -/
theorem run_censorship : ∀ s, 36 ≤ s → ∀ p, Correct (cW.pnode s p) →
    ∃ v : Option Unit, v ≠ none ∧ (∃ n, ∀ R, SentChunk ((mrun.at' n).sc_state s).2 p R v) ∧
      ∀ i, Correct i → ∃ n x, mrun.clk n ≤ max mrun.gst (cW.t_dead s) + Lam 1 2 ∧
        Glue.AppendedIn (mrun.at' n) i s x ∧ x p = v :=
  fun s hs => censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption mrun premisesM
    lInstantTimelyM s (recovery_appliesM s hs)

/-- `Composed.block_censorship` at this run. -/
theorem run_block_censorship : ∀ s, 36 ≤ s → (∃ p, Correct (cW.pnode s p)) →
    ∀ i, Correct i → ∃ n x, mrun.clk n ≤ max mrun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (mrun.at' n) i s x ∧ IsBlock x :=
  fun s hs => block_censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption mrun
    premisesM lInstantTimelyM s (recovery_appliesM s hs)

/-- `Composed.boundedConcurrency` at every state of this run: in particular
a validator with an input to Coda in a slot it has not halted in
participates in it — in slot 0, the decliners participate before they
input. -/
theorem run_boundedConcurrency (n : ℕ) (i : Fin 4) (hi : Correct i) :
    (¬ ∃ g : Fin (33 + 1) → ℕ, Function.Injective g ∧
      ∀ k, (scOf cW).participating ((mrun.at' n).sc_state (g k)) i ∧ ¬ HaltedIn (mrun.at' n) i (g k)) ∧
    ∀ x, ¬ HaltedIn (mrun.at' n) i x →
      (∃ a, (fbOf cW).hasInput (QChorus.fbPart ((mrun.at' n).sc_state x).2) i a) →
        (scOf cW).participating ((mrun.at' n).sc_state x) i :=
  boundedConcurrency 33 cW configured.width thG _ (mrun.reachable n) i hi

/-- The gate's caller condition (R-tot) at `d_tot = 3Δ`, on its part of
this run (`Composed.caller_totality`). -/
theorem run_callerTotality :
    (orchOf cW).CallerTotality (partRun (projOfAll orch_allM)) (3 • 1) :=
  caller_totality one_pos succW configured premisesM _

/-- The gate's caller condition (R-fin) at `d = 3Δ`, `Δ` and `Λ`, on its
part of this run (`Composed.caller_finalization`). -/
theorem run_callerFinalization :
    (orchOf cW).CallerFinalization (partRun (projOfAll orch_allM)) (3 • 1) 1 (Lam 1 2) :=
  caller_finalization one_pos succW configured premisesM _

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.premises_satisfiable

/--
info: 'Composed.Witness.Mixed.run_participants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_participants

/--
info: 'Composed.Witness.Mixed.run_declines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_declines

/--
info: 'Composed.Witness.Mixed.run_mixed_votes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_mixed_votes

/--
info: 'Composed.Witness.Mixed.run_fallback_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_fallback_entries

/--
info: 'Composed.Witness.Mixed.run_late_openings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_late_openings

/--
info: 'Composed.Witness.Mixed.run_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_inputs

/--
info: 'Composed.Witness.Mixed.run_decided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_decided

/--
info: 'Composed.Witness.Mixed.run_halts_appends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_halts_appends

/--
info: 'Composed.Witness.Mixed.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_liveness

/--
info: 'Composed.Witness.Mixed.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_totality

/--
info: 'Composed.Witness.Mixed.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_recovery

/--
info: 'Composed.Witness.Mixed.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_censorship

/--
info: 'Composed.Witness.Mixed.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_block_censorship

/--
info: 'Composed.Witness.Mixed.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_boundedConcurrency

/--
info: 'Composed.Witness.Mixed.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_callerTotality

/--
info: 'Composed.Witness.Mixed.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.run_callerFinalization

/--
info: 'Composed.Witness.Mixed.recovery_appliesM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.recovery_appliesM
