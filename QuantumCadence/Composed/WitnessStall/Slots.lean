import QuantumCadence.Composed.WitnessStall.Orch
import QuantumCadence.Composed.Witness.Slots

/-! # Composed.Witness.Stall.Slots — every slot's instance meets its timing model on the stall witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage W1.
`SlotAdmissible` and `LInstantTimely` ([Composed/Schedule.lean](../Schedule.lean))
on the run of [Steps.lean](Steps.lean). Slot `x`'s instance is read at its
own steps (`slotRun`); its labelled run is `qrunS x`, GST `2`. It meets:

* **(S-clock)**: after each of its steps the instance's clock is the run's
  (`nowS_after_step`), and it steps at each of its deadlines
  (`exists_step_beforeS`): slot 0 at index 1 (its deadline `1`) and at its
  ticks in plateaus 2 and 3, every other slot as in the composed witness;
* **(L-eager)**: the clock moves between two of its steps only before its
  trajectory starts or after every validator has halted, where no rule is
  enabled;
* **(N-delivery)** and **(L-instant)** at `Δ = 1`, measured from
  `max(τ, GST)`: a message of slot 0 or 1 sent at clock `1 < GST` is owed
  a delivery step in `[2, 3]`, which is the instance's tick in plateau 2,
  after every validator has halted there; every other message is sent at
  its slot's plateau, after GST, and every validator has halted by the end
  of it;
* **the fallback part**: nobody inputs to Coda, so the premise asks
  nothing. -/

namespace Composed.Witness.Stall

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

/-! ## The instances' steps in the composed run -/

/-- **Slot `x`'s instance moves exactly at its steps.** -/
theorem slotLabel_iffS (x n : ℕ) : Glue.SlotLabel x (sglbl n) ↔ StepS x n := by
  by_cases hn : n < 102
  · have hS : StepS x n ↔ (x = 0 ∧ (n = 1 ∨ (2 ≤ n ∧ n ≤ 73) ∨ (78 ≤ n ∧ n ≤ 81))) := by
      unfold StepS
      split_ifs with hx
      · subst hx; unfold Step0 Tick0; simp only [true_and]; omega
      · exact ⟨fun h => absurd (stepOf_ge hx h) (by omega), fun h => absurd h.1 hx⟩
    rw [hS]
    unfold sglbl
    rw [if_pos hn]
    split_ifs <;> simp only [Glue.SlotLabel, false_iff, not_and] <;> omega
  · rw [stepS_iff_of_ge (by omega)]
    unfold sglbl
    rw [if_neg hn]
    split_ifs <;> simp only [Glue.SlotLabel] <;>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      first | exact (h : False).elim | (unfold StepOf TickOf at *; omega)

/-- Every instance is stepped infinitely often: at the plateaus whose
dovetail it is. -/
theorem schedS (x : ℕ) : (slotC cW thG x).Scheduled srun.toLRun := fun N => by
  obtain ⟨t, ht, hdv⟩ := dv_infinite x (N + x + 4)
  refine ⟨t * 102 + 3, by omega,
    (slotLabel_iffS x _).2 ((stepS_iff_of_ge (by omega)).2 (Or.inl ?_))⟩
  have ht' : (t * 102 + 3) / 102 = t := by omega
  unfold TickOf
  rw [ht', hdv]
  omega

/-- Slot `x`'s projection: any labelling. -/
noncomputable def projS (x : ℕ) : (slotC cW thG x).Projection srun.toLRun :=
  Component.Projection.ofScheduled _ _ (schedS x)

/-- The composed index of slot `x`'s `k`-th step. -/
noncomputable abbrev sidxS (x k : ℕ) : ℕ := (slotC cW thG x).idx srun.toLRun k

/-- The composed index at which slot `x`'s projected state `k` was entered. -/
noncomputable abbrev sentS (x k : ℕ) : ℕ := (projS x).entry k

theorem isStepS (x k : ℕ) : StepS x (sidxS x k) :=
  (slotLabel_iffS x _).1 ((schedS x).isSub_idx k)

theorem at_entryS (x k : ℕ) : (projS x).run.at' k = scS (sentS x k) x :=
  (projS x).run_at'_entry k

/-- Slot `x`'s instance starts in an initial state. -/
theorem init_scS (x : ℕ) : (qsys x).init (qth x) (scS 0 x).2 := by
  by_cases hx : x = 0
  · subst hx; rw [scS_zero, show loc0 0 = 0 from rfl, show now0 0 = 0 from rfl, dst_zero]
    exact qst_init
  · rw [scS_ne hx]
    show (qsys x).init (qth x) (qst (loc x 0) (nowOf x 0))
    rw [show loc x 0 = 0 by unfold loc; omega, show nowOf x 0 = 0 from rfl]
    exact qst_init

/-! ## The instance's labelled run -/

/-- **Slot `x`'s labelled run**: its projected states, its labels at its
steps, the clock of the index at which each state was entered, GST `2`. -/
noncomputable def qrunS (x : ℕ) : QChorus.QRun (fb := fbOf cW) (System.qtheory (cW.slotCfg x)) where
  at' k := ((projS x).run.at' k).2
  lbl k := qlblS x (sidxS x k)
  holds := (System.assumptions_iff _).mpr (scfg_valid x)
  starts := by
    show (qsys x).init (qth x) ((projS x).run.at' 0).2
    rw [at_entryS]
    exact init_scS x
  steps k := by
    have h := slot_trS (isStepS x k)
    have he : (projS x).run.at' (k + 1) = scS (sidxS x k + 1) x := (schedS x).proj_idx_succ k
    rw [he]
    exact h
  clk k := srun.clk (sentS x k)
  clk_mono k := (projS x).timed.clk_mono k
  clk_unbounded := (projS x).timed.clk_unbounded
  gst := 2

@[simp] theorem qrunS_clk (x k : ℕ) : (qrunS x).clk k = sclk (sentS x k) := rfl
@[simp] theorem qrunS_gst (x : ℕ) : (qrunS x).gst = 2 := rfl

/-- Slot `x`'s projected state `k` is its state at the index at which it
was entered. -/
theorem qrunS_at' (x k : ℕ) : (qrunS x).at' k = (scS (sentS x k) x).2 := by
  show ((projS x).run.at' k).2 = _
  rw [at_entryS]

theorem qrunS_at'0 (k : ℕ) : (qrunS 0).at' k = dst (loc0 (sentS 0 k)) (now0 (sentS 0 k)) := by
  rw [qrunS_at', scS_zero]

theorem qrunS_at'_ne {x : ℕ} (hx : x ≠ 0) (k : ℕ) :
    (qrunS x).at' k = qst (loc x (sentS x k)) (nowOf x (sentS x k)) := by
  rw [qrunS_at', scS_ne hx]; rfl

/-- **Slot `x`'s part of the run is its labelled run**, read as a run of the
slot-consensus contract. -/
theorem contract_eqS (x : ℕ) :
    QChorus.contractRun (fb := fbOf cW) (fun s => System.qtheory (cW.slotCfg s)) x (qrunS x) =
      slotRun (projS x) :=
  timedRun_ext (fun k => (scS_eta (sidxS x k) x).symm) (fun _ => rfl) rfl

/-! ## (S-clock) -/

/-- After a step of an instance, its clock is the run's. -/
theorem nowS_after_step {x n : ℕ} (h : StepS x n) : Now (scS (n + 1) x).2 = sclk (n + 1) := by
  by_cases hx : x = 0
  · subst hx
    rw [scS_zero]
    exact now0_after_step (by unfold StepS at h; simpa using h)
  · have h' : StepOf x n := by unfold StepS at h; simpa [hx] using h
    rw [scS_ne hx]
    have := nowOf_after_step h'
    have hge := stepOf_ge hx h'
    show nowOf x (n + 1) = sclk (n + 1)
    rw [this, sclk_of_ge (by omega)]

/-- The run's clock is at least the plateau's, from index 1 on. -/
theorem div_le_sclk (e : ℕ) : e / 102 ≤ sclk e := by
  unfold sclk; split_ifs <;> omega

/-- **At its deadlines an instance takes a step**: from any index before
one of them, its next step is at it or before. -/
theorem exists_step_beforeS (x e d : ℕ) (hd1 : x + 1 ≤ d) (hd2 : d ≤ x + 3) (h : sclk e < d) :
    ∃ m, StepS x m ∧ e ≤ m ∧ sclk (m + 1) ≤ d := by
  by_cases hx : x = 0
  · subst hx
    by_cases he : e ≤ 1
    · refine ⟨1, ?_, he, ?_⟩
      · show Step0 1; exact Or.inl (Or.inl rfl)
      · rw [sclk_pos (by omega) (by omega)]; omega
    · have hs : sclk e = max 1 (e / 102) := by unfold sclk; rw [if_neg (by omega)]
      have h1 := le_max_left 1 (e / 102)
      have h2 := le_max_right 1 (e / 102)
      rcases (show e / 102 = 0 ∨ e / 102 = 1 ∨ e / 102 = 2 by omega) with h0 | h0 | h0
      · refine ⟨104, Or.inl (Or.inr ⟨by omega, by unfold TickOf; omega⟩), by omega, ?_⟩
        rw [sclk_of_ge (by omega)]; omega
      · refine ⟨205, Or.inl (Or.inr ⟨by omega, by unfold TickOf; omega⟩), by omega, ?_⟩
        rw [sclk_of_ge (by omega)]; omega
      · refine ⟨306, Or.inl (Or.inr ⟨by omega, by unfold TickOf; omega⟩), by omega, ?_⟩
        rw [sclk_of_ge (by omega)]; omega
  · obtain ⟨m, hm, hem, hmd⟩ := exists_step_before x e d hd1 hd2
      (lt_of_le_of_lt (div_le_sclk e) h)
    have hge := stepOf_ge hx hm
    have hp := stepOf_pos hm
    refine ⟨m, by unfold StepS; rw [if_neg hx]; exact hm, hem, ?_⟩
    rw [sclk_of_ge (by omega)]; omega

/-- **(S-clock)** on slot `x`'s run. -/
theorem qrunS_clock (x : ℕ) : SClock (qrunS x) where
  clock_is_now k := by
    rw [qrunS_at', qrunS_clk]
    cases k with
    | zero =>
      show sclk 0 = Now (scS 0 x).2
      by_cases hx : x = 0
      · subst hx; rw [scS_zero]; rfl
      · rw [scS_ne hx]; rfl
    | succ k => exact (nowS_after_step (isStepS x k)).symm
  stops_at_deadlines k d hd h := by
    have e1 : (System.qtheory (cW.slotCfg x)).t_dead = x + 1 := rfl
    have e2 : (System.qtheory (cW.slotCfg x)).t_path = x + 2 := rfl
    have e3 : (System.qtheory (cW.slotCfg x)).t_adopt = x + 3 := rfl
    have hd' : x + 1 ≤ d ∧ d ≤ x + 3 := by
      rcases hd with hd | hd | hd <;> rw [hd] <;> omega
    rw [qrunS_clk] at h ⊢
    obtain ⟨m, hm, hem, hmd⟩ := exists_step_beforeS x _ d hd'.1 hd'.2 h
    have hle : sidxS x k ≤ m := idx_le_of_isSub (projS x) ((slotLabel_iffS x m).2 hm) hem
    show sclk (sidxS x k + 1) ≤ d
    exact le_trans (sclk_le_of_le (by omega)) hmd

/-! ## (L-eager) -/

/-- **(L-eager)** on slot `x`'s run: the clock moves between two of its
steps only before its trajectory starts or after every validator has
halted, where no rule is enabled. -/
theorem qrunS_eager (x : ℕ) : LEager (qrunS x) := by
  intro k ⟨i, l, _, hl, ha, he⟩ hclk
  have h2 : sentS x k ≤ sidxS x k := (projS x).entry_le_idx k
  have hsucc : sentS x (k + 1) = sidxS x k + 1 := rfl
  simp only [qrunS_clk, hsucc] at hclk
  by_cases hx : x = 0
  · subst hx
    rw [qrunS_at'0] at he
    by_cases h0 : loc0 (sentS 0 k) = 0
    · rw [h0] at he; exact absurd he (drule_disabled_start hl ha _)
    by_cases h72 : 72 ≤ loc0 (sentS 0 k)
    · exact absurd he (drule_disabled_end hl ha h72 _)
    exfalso
    have hr : 3 ≤ sentS 0 k ∧ sentS 0 k ≤ 73 := by unfold loc0 at h0 h72; split_ifs at h0 h72 <;> omega
    have hst : StepS 0 (sentS 0 k) := by show Step0 _; unfold Step0; omega
    have h1 : sidxS 0 k ≤ sentS 0 k :=
      idx_le_of_isSub (projS 0) ((slotLabel_iffS 0 _).2 hst) le_rfl
    rw [sclk_pos (by omega) (by omega), sclk_pos (by omega) (by omega)] at hclk
    omega
  · rw [qrunS_at'_ne hx] at he
    by_cases h0 : loc x (sentS x k) = 0
    · rw [h0] at he; exact absurd he (rule_disabled_start hl ha _)
    by_cases h84 : 84 ≤ loc x (sentS x k)
    · exact absurd he (rule_disabled_end hl ha h84 _)
    exfalso
    have hst' : StepOf x (sentS x k) := Or.inr (by unfold loc at h0 h84; omega)
    have hst : StepS x (sentS x k) := by unfold StepS; rw [if_neg hx]; exact hst'
    have h1 : sidxS x k ≤ sentS x k :=
      idx_le_of_isSub (projS x) ((slotLabel_iffS x _).2 hst) le_rfl
    have hp := stepOf_pos hst'
    have hge := stepOf_ge hx hst'
    rw [sclk_of_ge (by omega), sclk_of_ge (by omega)] at hclk
    omega

/-! ## (N-delivery) and (L-instant) -/

/-- The composed index by which every validator has halted in slot `x`. -/
def haltIdx (x : ℕ) : ℕ := if x = 0 then 74 else x * 102 + 93

/-- The projected state of slot `x` at `haltIdx x`. -/
noncomputable abbrev endKS (x : ℕ) : ℕ := (slotC cW thG x).cover srun.toLRun (haltIdx x)

/-- From `endKS x` on every validator has halted in slot `x`. -/
theorem halted_fromS (x : ℕ) : ∀ n, endKS x ≤ n → ∀ i, Halted ((qrunS x).at' n) i := by
  refine (qrunS x).toLRun.mono (P := fun st => ∀ i, Halted st i)
    (fun n h i => QChorus.local_halted.mono ((qrunS x).steps n) i (h i)) ?_
  intro i
  show Halted ((projS x).run.at' (endKS x)).2 i
  rw [← (projS x).proj_eq_run_cover]
  show Halted (scS (haltIdx x) x).2 i
  by_cases hx : x = 0
  · subst hx
    rw [scS_zero]
    exact dhalted_end (by show 72 ≤ loc0 (haltIdx 0); decide) _ i
  · rw [scS_ne hx]
    exact halted_end (by show 84 ≤ min 84 _; unfold haltIdx; rw [if_neg hx]; omega) _ i

/-- The projected state `endKS x` was entered at clock `max x 1` or
before. -/
theorem clk_endKS (x : ℕ) : (qrunS x).clk (endKS x) ≤ max x 1 := by
  have h : (projS x).entry (endKS x) ≤ haltIdx x := (projS x).entry_cover_le (haltIdx x)
  rw [qrunS_clk]
  refine le_trans (sclk_le_of_le h) ?_
  unfold haltIdx
  split_ifs with hx
  · rw [sclk_pos (by omega) (by omega)]; omega
  · rw [sclk_of_ge (by omega)]; omega

/-- A message of slot `x` is sent at clock `max x 1` or later. -/
theorem sent_clkS {x N : ℕ}
    (h : (∃ p R v, SentChunk ((qrunS x).at' N) p R v) ∨ (∃ s e, SentVote ((qrunS x).at' N) s e) ∨
      (∃ s f, SentPathVote ((qrunS x).at' N) s f) ∨ (∃ s y, SentFinalized ((qrunS x).at' N) s y)) :
    max x 1 ≤ (qrunS x).clk N := by
  rw [qrunS_clk]
  by_cases hx : x = 0
  · subst hx
    rw [qrunS_at'0] at h
    have h0 := dsent_pos h
    have : 3 ≤ sentS 0 N := by unfold loc0 at h0; split_ifs at h0 <;> omega
    have := div_le_sclk (sentS 0 N)
    unfold sclk; rw [if_neg (by omega)]; omega
  · rw [qrunS_at'_ne hx] at h
    have h0 := sent_pos h
    unfold loc at h0
    rw [sclk_of_ge (by omega)]; omega

/-- **A message sent at projected index `N` is delivered**, or its receipt
disabled, at a step whose clock is `max(τ, GST)`, which comes before every
step at clock `max(τ, GST) + 1` or later: every validator has halted by
then. For a message sent at clock `1 < GST` (slots 0 and 1) it is the
instance's tick in plateau 2, at clock `2 = GST`. -/
theorem deliverS (x N : ℕ) (hs : max x 1 ≤ (qrunS x).clk N) (held : S → Prop) (recv : L)
    (hoff : ∀ st, (∀ i, Halted st i) → ¬ Enabled (System.rts (cW.slotCfg x))
      (System.qtheory (cW.slotCfg x)) st recv) :
    ∃ n, DeliveryStep 1 (qrunS x) N held recv n ∧
      ∀ m, (qrunS x).ref N + 1 ≤ (qrunS x).clk m → n ≤ m := by
  have hK := clk_endKS x
  have hx1 := le_max_left x 1
  have hx2 := le_max_right x 1
  obtain ⟨n, hNn, hKn, hcn⟩ : ∃ n, N ≤ n ∧ endKS x ≤ n ∧ (qrunS x).clk n = (qrunS x).ref N := by
    by_cases h2 : 2 ≤ (qrunS x).clk N
    · have hr : (qrunS x).ref N = (qrunS x).clk N := (qrunS x).ref_eq_of_gst_le h2
      refine ⟨max N (endKS x), le_max_left _ _, le_max_right _ _, ?_⟩
      rw [hr]
      rcases le_total N (endKS x) with h | h
      · rw [max_eq_right h]
        exact le_antisymm (by omega) ((qrunS x).clk_le_of_le h)
      · rw [max_eq_left h]
    · have hx : x ≤ 1 := by omega
      have hm : StepS x (205 + x) := by
        rw [stepS_iff_of_ge (by omega)]
        refine Or.inl ?_
        unfold TickOf
        omega
      have hk : sidxS x ((slotC cW thG x).cover srun.toLRun (205 + x)) = 205 + x :=
        Component.Scheduled.idx_cover_of_isSub ((slotLabel_iffS x _).2 hm)
      have hc : (qrunS x).clk ((slotC cW thG x).cover srun.toLRun (205 + x) + 1) = 2 := by
        show sclk (sidxS x _ + 1) = 2
        rw [hk, sclk_of_ge (by omega)]; omega
      have hr : (qrunS x).ref N = 2 := by
        show max ((qrunS x).clk N) 2 = 2; omega
      refine ⟨(slotC cW thG x).cover srun.toLRun (205 + x) + 1, ?_, ?_, by rw [hc, hr]⟩
      · by_contra hlt
        have := (qrunS x).clk_le_of_le (le_of_lt (not_le.mp hlt))
        omega
      · by_contra hlt
        have := (qrunS x).clk_le_of_le (le_of_lt (not_le.mp hlt))
        omega
  refine ⟨n, ⟨hNn, le_of_eq hcn.symm, by omega,
    Or.inr (hoff _ (halted_fromS x n hKn))⟩, fun m hm => ?_⟩
  by_contra hlt
  have := (qrunS x).clk_le_of_le (le_of_lt (not_le.mp hlt))
  omega

/-- **(N-delivery)** on slot `x`'s run, at `Δ = 1`. -/
theorem qrunS_delivery (x : ℕ) : NDelivery 1 (qrunS x) where
  chunk N p i v _ _ h := (deliverS x N (sent_clkS (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  vote N s e i _ _ h := (deliverS x N (sent_clkS (Or.inr (Or.inl ⟨s, e, h⟩))) _ _ fun _ hh he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  pathvote N s f i _ _ h := (deliverS x N (sent_clkS (Or.inr (Or.inr (Or.inl ⟨s, f, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  finalized N s y i _ _ h := (deliverS x N (sent_clkS (Or.inr (Or.inr (Or.inr ⟨s, y, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1

/-- **(L-instant)** on slot `x`'s run, at `Δ = 1`: the delivery step comes
before every step at clock `max(τ, GST) + 1` or later. -/
theorem qrunS_instant (x : ℕ) : LInstant 1 (qrunS x) where
  chunk_before_vote N p i v _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliverS x N (sent_clkS (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
      (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ _ hm => hle m hm⟩
  vote_before_entry N s e i _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliverS x N (sent_clkS (Or.inr (Or.inl ⟨s, e, h⟩))) _ _
      fun _ hh he => (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ hm => hle m hm⟩

/-! ## The fallback part, and the premises -/

/-- **The fallback part** on slot `x`'s run, for every set of fallback runs:
nobody inputs to Coda, so the premise asks nothing. -/
theorem qrunS_fallback (x : ℕ) (Adm : TimedRun (System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) ℕ
    (fbOf cW).init (fbOf cW).trans → Prop) : FbBoundedAdmissible (fb := fbOf cW) Adm (qrunS x) := by
  rintro ⟨n, i, a, -, hin⟩
  by_cases hx : x = 0
  · subst hx
    rw [qrunS_at'0] at hin
    exact absurd hin (dno_input _ _ i a)
  · rw [qrunS_at'_ne hx] at hin
    exact absurd hin (no_input _ _ i a)

/-- **Every slot's instance meets its timing model on the stall witness**,
the declined slot 0 included, with Coda's part admissible for the bound
(vacuously: Coda never receives an input). -/
theorem slotAdmissibleS : SlotAdmissible 1 srun := fun x _ =>
  ⟨projS x, x, qrunS x, contract_eqS x,
    ⟨qrunS_delivery x, qrunS_eager x, qrunS_clock x, qrunS_fallback x _⟩⟩

/-- **(L-instant) on every slot's instance**, timely or not. -/
theorem lInstantTimelyS : LInstantTimely 1 srun := fun s _ _ =>
  ⟨projS s, s, qrunS s, contract_eqS s, qrunS_instant s⟩

end Composed.Witness.Stall

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Stall.slotAdmissibleS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.slotAdmissibleS

/--
info: 'Composed.Witness.Stall.lInstantTimelyS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Stall.lInstantTimelyS
