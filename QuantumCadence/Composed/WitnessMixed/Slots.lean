import QuantumCadence.Composed.WitnessMixed.Orch
import QuantumCadence.Composed.Witness.Slots

/-! # Composed.Witness.Mixed.Slots — every slot's instance meets its timing model on the mixed witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R2.
`SlotAdmissible` and `LInstantTimely` ([Composed/Schedule.lean](../Schedule.lean))
on the run of [Steps.lean](Steps.lean), but for the fallback part of slot 0,
which is [Fallback.lean](Fallback.lean). Slot `x`'s instance is read at its
own steps (`slotRun`); its labelled run is `qrunM x`, GST `4`. It meets:

* **(S-clock)**: after each of its steps the instance's clock is the run's
  (`nowM_after_step`), and it steps at each of its deadlines
  (`exists_step_beforeM`): slot 0 at indices 9, 205, 306 (clocks 1, 2, 3),
  every other slot as in the composed witness;
* **(L-eager)**: the clock moves between two of its steps before GST, before
  its trajectory starts, or after every validator has halted;
* **(N-delivery)** and **(L-instant)** at `Δ = 1`, measured from
  `max(τ, GST)`: a message sent at a clock before GST `= 4` is owed a
  delivery step at clock `4`, which is the instance's step in the composed
  witness's plateau 4 (slot 0 is its dovetail there), after every validator
  has halted; every other message is sent at its slot's plateau, after GST,
  and every validator has halted by the end of it;
* **the fallback part** of slots `x ≠ 0`: nobody inputs to Coda. -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A E0 E1 F0 Xb Q3)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000

/-! ## The instances' steps in the composed run -/

/-- **Slot `x`'s instance moves exactly at its steps.** -/
theorem slotLabel_iffM (x n : ℕ) : Glue.SlotLabel x (mglbl n) ↔ StepM x n := by
  have hxc := xm_cases n
  by_cases hA : n < 102
  · have hS : StepM x n ↔ (x = 0 ∧ ((2 ≤ n ∧ n ≤ 7) ∨ n = 9 ∨ (10 ≤ n ∧ n ≤ 11) ∨
        (14 ≤ n ∧ n ≤ 27))) := by
      by_cases hx : x = 0
      · subst hx; rw [stepM_zero]; unfold Step0 Tick0 Traj0 Post; simp only [true_and]; omega
      · rw [stepM_ne hx]; unfold Post; constructor
        · rintro ⟨h, -⟩; omega
        · rintro ⟨h, -⟩; exact absurd h hx
    rw [hS]
    unfold mglbl lblA
    rw [if_pos hA]
    split_ifs <;> simp only [Glue.SlotLabel, false_iff, not_and] <;> omega
  by_cases hC : 306 ≤ n ∧ n < 510
  · have hS : StepM x n ↔ (x = 0 ∧ n ≤ 426) := by
      by_cases hx : x = 0
      · subst hx; rw [stepM_zero]; unfold Step0 Tick0 Traj0 Post; simp only [true_and]; omega
      · rw [stepM_ne hx]; unfold Post; constructor
        · rintro ⟨h, -⟩; omega
        · rintro ⟨h, -⟩; exact absurd h hx
    rw [hS]
    unfold mglbl lblC
    rw [if_neg hA, if_neg (by omega)]
    split_ifs <;> simp only [Glue.SlotLabel, false_iff, not_and] <;> omega
  · have hp : Post n := by unfold Post; omega
    have hst : StepM x n ↔ StepOf x (xm n) := by
      by_cases hx : x = 0
      · subst hx; rw [stepM_zero]; exact step0_post hp
      · rw [stepM_ne hx]; exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
    rw [hst]
    have hm := xm_ge hp
    unfold mglbl lblP
    rw [if_neg hA, if_pos (by omega)]
    dsimp only
    split_ifs <;> simp only [Glue.SlotLabel] <;>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      first | exact (h : False).elim | (unfold StepOf TickOf at *; omega)

theorem sh_post {m : ℕ} (hm : 102 ≤ m) : Post (sh m) := by
  unfold Post sh; split_ifs <;> omega

/-- Every instance is stepped infinitely often: at the plateaus whose
dovetail it is. -/
theorem schedM (x : ℕ) : (slotC cW thG x).Scheduled mrun.toLRun := fun N => by
  obtain ⟨t, ht, hdv⟩ := dv_infinite x (N + x + 4)
  have hm : StepOf x (t * 102 + 3) := by
    refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_, by omega⟩))))
    rw [show (t * 102 + 3) / 102 = t by omega, hdv]
  refine ⟨sh (t * 102 + 3), by unfold sh; split_ifs <;> omega, (slotLabel_iffM x _).2 ?_⟩
  have hp : Post (sh (t * 102 + 3)) := sh_post (by omega)
  by_cases hx : x = 0
  · subst hx; rw [stepM_zero, step0_post hp, xm_sh]; exact hm
  · rw [stepM_ne hx, xm_sh]; exact ⟨hp, hm⟩

/-- Slot `x`'s projection: any labelling. -/
noncomputable def projM (x : ℕ) : (slotC cW thG x).Projection mrun.toLRun :=
  Component.Projection.ofScheduled _ _ (schedM x)

/-- The composed index of slot `x`'s `k`-th step. -/
noncomputable abbrev sidxM (x k : ℕ) : ℕ := (slotC cW thG x).idx mrun.toLRun k

/-- The composed index at which slot `x`'s projected state `k` was entered. -/
noncomputable abbrev sentM (x k : ℕ) : ℕ := (projM x).entry k

theorem isStepM (x k : ℕ) : StepM x (sidxM x k) :=
  (slotLabel_iffM x _).1 ((schedM x).isSub_idx k)

theorem at_entryM (x k : ℕ) : (projM x).run.at' k = scM (sentM x k) x :=
  (projM x).run_at'_entry k

/-- Slot `x`'s instance starts in an initial state. -/
theorem init_scM (x : ℕ) : (qsys x).init (qth x) (scM 0 x).2 := by
  by_cases hx : x = 0
  · subst hx; rw [scM_zero, show loc0 0 = 0 from rfl, show now0 0 = 0 from rfl, xst_zero]
    exact qst_init
  · rw [scM_ne hx]
    show (qsys x).init (qth x) (qst (loc x (xm 0)) (nowOf x (xm 0)))
    rw [show xm 0 = 0 from rfl, show loc x 0 = 0 by unfold loc; omega, show nowOf x 0 = 0 from rfl]
    exact qst_init

/-! ## The instance's labelled run -/

/-- **Slot `x`'s labelled run**: its projected states, its labels at its
steps, the clock of the index at which each state was entered, GST `4`. -/
noncomputable def qrunM (x : ℕ) : QChorus.QRun (fb := fbOf cW) (System.qtheory (cW.slotCfg x)) where
  at' k := ((projM x).run.at' k).2
  lbl k := qlblM x (sidxM x k)
  holds := (System.assumptions_iff _).mpr (scfg_valid x)
  starts := by
    show (qsys x).init (qth x) ((projM x).run.at' 0).2
    rw [at_entryM]
    exact init_scM x
  steps k := by
    have h := slot_trM (isStepM x k)
    have he : (projM x).run.at' (k + 1) = scM (sidxM x k + 1) x := (schedM x).proj_idx_succ k
    rw [he]
    exact h
  clk k := mrun.clk (sentM x k)
  clk_mono k := (projM x).timed.clk_mono k
  clk_unbounded := (projM x).timed.clk_unbounded
  gst := 4

@[simp] theorem qrunM_clk (x k : ℕ) : (qrunM x).clk k = mclk (sentM x k) := rfl
@[simp] theorem qrunM_gst (x : ℕ) : (qrunM x).gst = 4 := rfl

/-- Slot `x`'s projected state `k` is its state at the index at which it
was entered. -/
theorem qrunM_at' (x k : ℕ) : (qrunM x).at' k = (scM (sentM x k) x).2 := by
  show ((projM x).run.at' k).2 = _
  rw [at_entryM]

theorem qrunM_at'0 (k : ℕ) : (qrunM 0).at' k = xst (loc0 (sentM 0 k)) (now0 (sentM 0 k)) := by
  rw [qrunM_at', scM_zero]

theorem qrunM_at'_ne {x : ℕ} (hx : x ≠ 0) (k : ℕ) :
    (qrunM x).at' k = qst (loc x (xm (sentM x k))) (nowOf x (xm (sentM x k))) := by
  rw [qrunM_at', scM_ne hx]; rfl

/-- **Slot `x`'s part of the run is its labelled run**, read as a run of the
slot-consensus contract. -/
theorem contract_eqM (x : ℕ) :
    QChorus.contractRun (fb := fbOf cW) (fun s => System.qtheory (cW.slotCfg s)) x (qrunM x) =
      slotRun (projM x) :=
  timedRun_ext (fun k => (scM_eta (sidxM x k) x).symm) (fun _ => rfl) rfl

/-! ## (S-clock) -/

/-- After a step of an instance, its clock is the run's. -/
theorem nowM_after_step {x n : ℕ} (h : StepM x n) : Now (scM (n + 1) x).2 = mclk (n + 1) := by
  by_cases hx : x = 0
  · subst hx
    rw [scM_zero]
    exact now0_after_step ((stepM_zero n).1 h)
  · obtain ⟨hp, hs⟩ := (stepM_ne hx).1 h
    rw [scM_ne hx, xm_succ_of_post hp, mclk_succ_of_post hp]
    exact nowOf_after_step hs

/-- **At its deadlines an instance takes a step**: from any index before
one of them, its next step is at it or before. -/
theorem exists_step_beforeM (x e d : ℕ) (hd1 : x + 1 ≤ d) (hd2 : d ≤ x + 3) (h : mclk e < d) :
    ∃ m, StepM x m ∧ e ≤ m ∧ mclk (m + 1) ≤ d := by
  by_cases hx : x = 0
  · subst hx
    by_cases he : e ≤ 9
    · exact ⟨9, (stepM_zero 9).2 (Or.inl (Or.inl rfl)), he, by unfold mclk; simp; omega⟩
    by_cases he2 : e ≤ 205
    · refine ⟨205, (stepM_zero 205).2 (Or.inl (Or.inr (Or.inr ⟨by unfold Post; omega, ?_⟩))), he2, ?_⟩
      · unfold TickOf; rw [xm_of_A (by omega)]; omega
      · have : 1 ≤ mclk e := by unfold mclk; split_ifs <;> omega
        unfold mclk; simp; omega
    · have h3 : 2 ≤ mclk e := by unfold mclk; split_ifs <;> omega
      have h4 : e < 306 := by unfold mclk at h; split_ifs at h <;> omega
      exact ⟨306, (stepM_zero 306).2 (Or.inl (Or.inr (Or.inl rfl))), by omega,
        by unfold mclk; simp; omega⟩
  · obtain ⟨m, hm, hem, hmd⟩ := exists_step_before x (xm e) d hd1 hd2
      (lt_of_le_of_lt (div_le_mclk e) h)
    have hge := stepOf_ge hx hm
    have hpos := stepOf_pos hm
    have hp := sh_post hge
    refine ⟨sh m, (stepM_ne hx).2 ⟨hp, by rw [xm_sh]; exact hm⟩, ?_, ?_⟩
    · have := xm_cases e; unfold sh; split_ifs <;> omega
    · rw [mclk_succ_of_post hp, xm_sh]; omega

/-- **(S-clock)** on slot `x`'s run. -/
theorem qrunM_clock (x : ℕ) : SClock (qrunM x) where
  clock_is_now k := by
    rw [qrunM_at', qrunM_clk]
    cases k with
    | zero =>
      show mclk 0 = Now (scM 0 x).2
      by_cases hx : x = 0
      · subst hx; rw [scM_zero]; rfl
      · rw [scM_ne hx]; rfl
    | succ k => exact (nowM_after_step (isStepM x k)).symm
  stops_at_deadlines k d hd h := by
    have e1 : (System.qtheory (cW.slotCfg x)).t_dead = x + 1 := rfl
    have e2 : (System.qtheory (cW.slotCfg x)).t_path = x + 2 := rfl
    have e3 : (System.qtheory (cW.slotCfg x)).t_adopt = x + 3 := rfl
    have hd' : x + 1 ≤ d ∧ d ≤ x + 3 := by
      rcases hd with hd | hd | hd <;> rw [hd] <;> omega
    rw [qrunM_clk] at h ⊢
    obtain ⟨m, hm, hem, hmd⟩ := exists_step_beforeM x _ d hd'.1 hd'.2 h
    have hle : sidxM x k ≤ m := idx_le_of_isSub (projM x) ((slotLabel_iffM x m).2 hm) hem
    show mclk (sidxM x k + 1) ≤ d
    exact le_trans (mclk_le_of_le (by omega)) hmd

/-! ## (L-eager) -/

/-- **(L-eager)** on slot `x`'s run: the clock moves between two of its
steps past GST only before its trajectory starts or after every validator
has halted, where no rule is enabled. -/
theorem qrunM_eager (x : ℕ) : LEager (qrunM x) := by
  intro k ⟨i, l, _, hl, ha, he⟩ hclk
  have h2 : sentM x k ≤ sidxM x k := (projM x).entry_le_idx k
  change mclk (sentM x k) < mclk (sidxM x k + 1) at hclk
  change mclk (sidxM x k + 1) ≤ 4
  by_cases hx : x = 0
  · subst hx
    rw [qrunM_at'0] at he
    by_cases h0 : loc0 (sentM 0 k) = 0
    · rw [h0] at he; exact absurd he (xrule_disabled_start hl ha _)
    by_cases h142 : 142 ≤ loc0 (sentM 0 k)
    · exact absurd he (xrule_disabled_end hl ha h142 _)
    -- Within the trajectory: the next step of slot 0 is at index 426 or
    -- before, at clock 3 at most.
    have hr : 3 ≤ sentM 0 k ∧ sentM 0 k ≤ 426 := by unfold loc0 at h0 h142; split_ifs at h0 h142 <;> omega
    have hst : StepM 0 (max (sentM 0 k) 306) := (stepM_zero _).2 (by
      by_cases h : sentM 0 k ≤ 306
      · rw [max_eq_right h]; exact Or.inl (Or.inr (Or.inl rfl))
      · rw [max_eq_left (by omega)]; exact Or.inr (by unfold Traj0; omega))
    have h1 : sidxM 0 k ≤ max (sentM 0 k) 306 :=
      idx_le_of_isSub (projM 0) ((slotLabel_iffM 0 _).2 hst) (le_max_left _ _)
    have := mclk_le_of_le (show sidxM 0 k + 1 ≤ 427 by omega)
    have h427 : mclk 427 = 3 := rfl
    omega
  · rw [qrunM_at'_ne hx] at he
    by_cases h0 : loc x (xm (sentM x k)) = 0
    · rw [h0] at he; exact absurd he (rule_disabled_start hl ha _)
    by_cases h84 : 84 ≤ loc x (xm (sentM x k))
    · exact absurd he (rule_disabled_end hl ha h84 _)
    exfalso
    have hxc := xm_cases (sentM x k)
    have hst' : StepOf x (xm (sentM x k)) := Or.inr (by unfold loc at h0 h84; omega)
    have hp : Post (sentM x k) := by unfold Post; unfold loc at h0 h84; omega
    have hst : StepM x (sentM x k) := (stepM_ne hx).2 ⟨hp, hst'⟩
    have h1 : sidxM x k ≤ sentM x k :=
      idx_le_of_isSub (projM x) ((slotLabel_iffM x _).2 hst) le_rfl
    have hpos := stepOf_pos hst'
    have he' : sidxM x k = sentM x k := by omega
    rw [he', mclk_succ_of_post hp, mclk_of_post hp] at hclk
    omega

/-! ## (N-delivery) and (L-instant) -/

/-- The composed index by which every validator has halted in slot `x`. -/
def haltIdx (x : ℕ) : ℕ := if x = 0 then 427 else sh (x * 102 + 93)

/-- The projected state of slot `x` at `haltIdx x`. -/
noncomputable abbrev endKM (x : ℕ) : ℕ := (slotC cW thG x).cover mrun.toLRun (haltIdx x)

/-- From `endKM x` on every validator has halted in slot `x`. -/
theorem halted_fromM (x : ℕ) : ∀ n, endKM x ≤ n → ∀ i, Halted ((qrunM x).at' n) i := by
  refine (qrunM x).toLRun.mono (P := fun st => ∀ i, Halted st i)
    (fun n h i => QChorus.local_halted.mono ((qrunM x).steps n) i (h i)) ?_
  intro i
  show Halted ((projM x).run.at' (endKM x)).2 i
  rw [← (projM x).proj_eq_run_cover]
  show Halted (scM (haltIdx x) x).2 i
  by_cases hx : x = 0
  · subst hx
    rw [scM_zero]
    exact xhalted_end (by show 142 ≤ loc0 (haltIdx 0); decide) _ i
  · rw [scM_ne hx]
    exact halted_end (by show 84 ≤ min 84 _; unfold haltIdx; rw [if_neg hx, xm_sh]; omega) _ i

/-- The projected state `endKM x` was entered at clock `max x 3` or before. -/
theorem clk_endKM (x : ℕ) : (qrunM x).clk (endKM x) ≤ max x 3 := by
  have h : (projM x).entry (endKM x) ≤ haltIdx x := (projM x).entry_cover_le (haltIdx x)
  rw [qrunM_clk]
  refine le_trans (mclk_le_of_le h) ?_
  unfold haltIdx
  split_ifs with hx
  · have : mclk 427 = 3 := rfl
    omega
  · unfold mclk sh; split_ifs <;> omega

/-- A message of slot `x ≠ 0` is sent at clock `x` or later. -/
theorem sent_clkM {x N : ℕ} (hx : x ≠ 0)
    (h : (∃ p R v, SentChunk ((qrunM x).at' N) p R v) ∨ (∃ s e, SentVote ((qrunM x).at' N) s e) ∨
      (∃ s f, SentPathVote ((qrunM x).at' N) s f) ∨ (∃ s y, SentFinalized ((qrunM x).at' N) s y)) :
    x ≤ (qrunM x).clk N := by
  rw [qrunM_clk]
  rw [qrunM_at'_ne hx] at h
  have h0 := sent_pos h
  unfold loc at h0
  have := div_le_mclk (sentM x N)
  omega

/-- The index of slot `x ≤ 3`'s step in the composed witness's plateau 4,
at clock 4: slot 0 is that plateau's dovetail, slots 1–3 tick there to
their last deadline. -/
def dIdx (x : ℕ) : ℕ := if x = 0 then 615 else 611 + x

theorem dIdx_step {x : ℕ} (hx : x ≤ 3) : StepM x (dIdx x) := by
  have hp : Post (dIdx x) := by unfold Post dIdx; split_ifs <;> omega
  have hxm : xm (dIdx x) = dIdx x - 204 := by have := xm_cases (dIdx x); unfold dIdx at *; split_ifs at * <;> omega
  by_cases hx0 : x = 0
  · subst hx0
    rw [stepM_zero, step0_post hp, hxm]
    refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, ?_, by decide⟩))))
    rw [show (dIdx 0 - 204) / 102 = Nat.pair 0 2 by decide]
    simp [dv, Nat.unpair_pair]
  · rw [stepM_ne hx0]
    refine ⟨hp, Or.inl ?_⟩
    rw [hxm]
    unfold TickOf dIdx
    rw [if_neg hx0]
    omega

/-- **A message sent at projected index `N` is delivered**, or its receipt
disabled, at a step whose clock is `max(τ, GST)`, which comes before every
step at clock `max(τ, GST) + 1` or later: every validator has halted by
then. For a message sent before GST `= 4` it is the instance's step in the
composed witness's plateau 4. -/
theorem deliverM (x N : ℕ) (hs : x ≠ 0 → x ≤ (qrunM x).clk N) (held : S → Prop) (recv : L)
    (hoff : ∀ st, (∀ i, Halted st i) → ¬ Enabled (System.rts (cW.slotCfg x))
      (System.qtheory (cW.slotCfg x)) st recv) :
    ∃ n, DeliveryStep 1 (qrunM x) N held recv n ∧
      ∀ m, (qrunM x).ref N + 1 ≤ (qrunM x).clk m → n ≤ m := by
  have hK := clk_endKM x
  obtain ⟨n, hNn, hKn, hcn⟩ : ∃ n, N ≤ n ∧ endKM x ≤ n ∧ (qrunM x).clk n = (qrunM x).ref N := by
    by_cases h4 : 4 ≤ (qrunM x).clk N
    · have hr : (qrunM x).ref N = (qrunM x).clk N := (qrunM x).ref_eq_of_gst_le h4
      refine ⟨max N (endKM x), le_max_left _ _, le_max_right _ _, ?_⟩
      rw [hr]
      rcases le_total N (endKM x) with h | h
      · rw [max_eq_right h]
        have : (qrunM x).clk (endKM x) ≤ (qrunM x).clk N := by
          by_cases hx : x = 0
          · subst hx; omega
          · have := hs hx; omega
        exact le_antisymm this ((qrunM x).clk_le_of_le h)
      · rw [max_eq_left h]
    · have hx : x ≤ 3 := by
        by_cases hx : x = 0
        · omega
        · have := hs hx; omega
      have hm : StepM x (dIdx x) := dIdx_step hx
      have hk : sidxM x ((slotC cW thG x).cover mrun.toLRun (dIdx x)) = dIdx x :=
        Component.Scheduled.idx_cover_of_isSub ((slotLabel_iffM x _).2 hm)
      have hc : (qrunM x).clk ((slotC cW thG x).cover mrun.toLRun (dIdx x) + 1) = 4 := by
        show mclk (sidxM x _ + 1) = 4
        rw [hk]; unfold dIdx mclk; split_ifs <;> omega
      have hr : (qrunM x).ref N = 4 := by
        show max ((qrunM x).clk N) 4 = 4; omega
      refine ⟨(slotC cW thG x).cover mrun.toLRun (dIdx x) + 1, ?_, ?_, by rw [hc, hr]⟩
      · by_contra hlt
        have := (qrunM x).clk_le_of_le (le_of_lt (not_le.mp hlt))
        omega
      · by_contra hlt
        have := (qrunM x).clk_le_of_le (le_of_lt (not_le.mp hlt))
        omega
  refine ⟨n, ⟨hNn, le_of_eq hcn.symm, by omega,
    Or.inr (hoff _ (halted_fromM x n hKn))⟩, fun m hm => ?_⟩
  by_contra hlt
  have := (qrunM x).clk_le_of_le (le_of_lt (not_le.mp hlt))
  omega

/-- The bound `deliverM` needs, for a message actually sent. -/
theorem sent_hyp {x N : ℕ}
    (h : (∃ p R v, SentChunk ((qrunM x).at' N) p R v) ∨ (∃ s e, SentVote ((qrunM x).at' N) s e) ∨
      (∃ s f, SentPathVote ((qrunM x).at' N) s f) ∨ (∃ s y, SentFinalized ((qrunM x).at' N) s y)) :
    x ≠ 0 → x ≤ (qrunM x).clk N := fun hx => sent_clkM hx h

/-- **(N-delivery)** on slot `x`'s run, at `Δ = 1`. -/
theorem qrunM_delivery (x : ℕ) : NDelivery 1 (qrunM x) where
  chunk N p i v _ _ h := (deliverM x N (sent_hyp (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  vote N s e i _ _ h := (deliverM x N (sent_hyp (Or.inr (Or.inl ⟨s, e, h⟩))) _ _ fun _ hh he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  pathvote N s f i _ _ h := (deliverM x N (sent_hyp (Or.inr (Or.inr (Or.inl ⟨s, f, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  finalized N s y i _ _ h := (deliverM x N (sent_hyp (Or.inr (Or.inr (Or.inr ⟨s, y, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1

/-- **(L-instant)** on slot `x`'s run, at `Δ = 1`: the delivery step comes
before every step at clock `max(τ, GST) + 1` or later. -/
theorem qrunM_instant (x : ℕ) : LInstant 1 (qrunM x) where
  chunk_before_vote N p i v _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliverM x N (sent_hyp (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
      (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ _ hm => hle m hm⟩
  vote_before_entry N s e i _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliverM x N (sent_hyp (Or.inr (Or.inl ⟨s, e, h⟩))) _ _
      fun _ hh he => (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ hm => hle m hm⟩

/-- **The fallback part** of slot `x ≠ 0`'s run, for every set of fallback
runs: nobody inputs to Coda there. -/
theorem qrunM_fallback_ne {x : ℕ} (hx : x ≠ 0) (Adm : TimedRun (System.FbState (Fin 4) (ByzNSet 4) Unit
    Unit ℕ) ℕ (fbOf cW).init (fbOf cW).trans → Prop) :
    FbBoundedAdmissible (fb := fbOf cW) Adm (qrunM x) := by
  rintro ⟨n, i, a, -, hin⟩
  rw [qrunM_at'_ne hx] at hin
  exact absurd hin (no_input _ _ i a)

/-- **(L-instant) on every slot's instance**, timely or not. -/
theorem lInstantTimelyM : LInstantTimely 1 mrun := fun s _ _ =>
  ⟨projM s, s, qrunM s, contract_eqM s, qrunM_instant s⟩

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.lInstantTimelyM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.lInstantTimelyM
