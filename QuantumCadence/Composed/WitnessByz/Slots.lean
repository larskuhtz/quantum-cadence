import QuantumCadence.Composed.WitnessByz.Orch
import QuantumCadence.Composed.Witness.Slots

/-! # Composed.WitnessByz.Slots — every slot's instance meets its timing model on the run with a Byzantine validator

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R5.
`SlotAdmissible` and `LInstantTimely` ([Composed/Schedule.lean](../Schedule.lean))
on the run of [Steps.lean](Steps.lean), as in
[Witness/Slots.lean](../Witness/Slots.lean). Slot `x`'s instance is read at
its own steps; its labelled run `bqrun x` meets:

* **(S-clock)**: after each of its steps the instance's clock is the
  plateau, and it steps at each of its deadlines;
* **(L-eager)**: the clock moves between two of its steps only before its
  trajectory starts or after it ends, where no rule is enabled;
* **(N-delivery)** and **(L-instant)** at `Δ = 1`: every correct validator
  has halted by the end of the slot's plateau, no later than one `Δ` after
  any message is sent, so from then on no receipt by a correct validator is
  enabled. Both are owed for correct senders and recipients only: validator
  3's messages, which the correct validators receive through `is_byz`, are
  owed nothing;
* **the fallback part**: nobody inputs to Coda, so the premise asks
  nothing. -/

namespace Composed.WitnessByz

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness (S L cW thO scfg_valid nd dv TickOf StepOf nowOf loc nowOf_after_step
  stepOf_pos dv_infinite exists_step_before idx_le_of_isSub timedRun_ext)

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
  Gate.natSlotOrder fbB
attribute [local instance high] Pi.instInhabited

/-! ## The instances' steps in the composed run -/

/-- **Slot `x`'s instance moves exactly at its steps.** -/
theorem bslotLabel_iff (x n : ℕ) : Glue.SlotLabel x (bglbl n) ↔ StepOf x n := by
  unfold bglbl
  dsimp only
  split_ifs with h0 h1 h2 h3 h8 h9 h10 h12 h93 h97 <;> simp only [Glue.SlotLabel] <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first | exact (h : False).elim | (unfold StepOf TickOf at *; omega)

/-- Every instance is stepped infinitely often: at the plateaus whose
dovetail it is. -/
theorem bsched (x : ℕ) : (slotC cW bthG x).Scheduled brun.toLRun := fun N => by
  obtain ⟨t, ht, hdv⟩ := dv_infinite x (N + x + 4)
  refine ⟨t * 102 + 3, by omega, (bslotLabel_iff x _).2 (Or.inl ?_)⟩
  have ht' : (t * 102 + 3) / 102 = t := by omega
  unfold TickOf
  rw [ht', hdv]
  omega

/-- Slot `x`'s projection: any labelling. -/
noncomputable def bproj (x : ℕ) : (slotC cW bthG x).Projection brun.toLRun :=
  Component.Projection.ofScheduled _ _ (bsched x)

/-- The composed index of slot `x`'s `k`-th step. -/
noncomputable abbrev sidx (x k : ℕ) : ℕ := (slotC cW bthG x).idx brun.toLRun k

/-- The composed index at which slot `x`'s projected state `k` was entered. -/
noncomputable abbrev sent (x k : ℕ) : ℕ := (bproj x).entry k

theorem isStep (x k : ℕ) : StepOf x (sidx x k) :=
  (bslotLabel_iff x _).1 ((bsched x).isSub_idx k)

theorem at_entry (x k : ℕ) : (bproj x).run.at' k = bscAt (sent x k) x :=
  (bproj x).run_at'_entry k

/-! ## The instance's labelled run -/

/-- **Slot `x`'s labelled run**: its projected states, the trajectory's
labels at its steps, the clock of the index at which each state was
entered, GST `0`. -/
noncomputable def bqrun (x : ℕ) :
    QChorus.QRun (fb := fbOf cW) (System.qtheory (cW.slotCfg x)) where
  at' k := ((bproj x).run.at' k).2
  lbl k := bqlbl x (sidx x k)
  holds := (System.assumptions_iff _).mpr (scfg_valid x)
  starts := ((bproj x).run.starts).2
  steps k := by
    have h := bslot_tr (isStep x k)
    have he : (bproj x).run.at' (k + 1) = bscAt (sidx x k + 1) x := (bsched x).proj_idx_succ k
    rw [he]
    exact h
  clk k := brun.clk (sent x k)
  clk_mono k := (bproj x).timed.clk_mono k
  clk_unbounded := (bproj x).timed.clk_unbounded
  gst := 0

@[simp] theorem bqrun_clk (x k : ℕ) : (bqrun x).clk k = sent x k / 102 := rfl
@[simp] theorem bqrun_gst (x : ℕ) : (bqrun x).gst = 0 := rfl

/-- Slot `x`'s projected state `k` is its trajectory's state at the index at
which it was entered. -/
theorem bqrun_at' (x k : ℕ) :
    (bqrun x).at' k = bst (loc x (sent x k)) (nowOf x (sent x k)) := by
  show ((bproj x).run.at' k).2 = _
  rw [at_entry]; rfl

/-- **Slot `x`'s part of the run is its labelled run**, read as a run of the
slot-consensus contract. -/
theorem bcontract_eq (x : ℕ) :
    QChorus.contractRun (fb := fbOf cW) (fun s => System.qtheory (cW.slotCfg s)) x (bqrun x) =
      slotRun (bproj x) :=
  timedRun_ext (fun _ => rfl) (fun _ => rfl) rfl

/-- The reference time of a step is its clock: GST is `0`. -/
theorem bqrun_ref (x N : ℕ) : (bqrun x).ref N = (bqrun x).clk N :=
  (bqrun x).ref_eq_of_gst_le (Nat.zero_le _)

/-! ## (S-clock) -/

/-- **(S-clock)** on slot `x`'s run. -/
theorem bqrun_clock (x : ℕ) : SClock (bqrun x) where
  clock_is_now k := by
    rw [bqrun_at', bqrun_clk, now_bst]
    cases k with
    | zero => simp [sent, Component.Projection.entry, nowOf]
    | succ k => exact (nowOf_after_step (isStep x k)).symm
  stops_at_deadlines k d hd h := by
    have e1 : (System.qtheory (cW.slotCfg x)).t_dead = x + 1 := rfl
    have e2 : (System.qtheory (cW.slotCfg x)).t_path = x + 2 := rfl
    have e3 : (System.qtheory (cW.slotCfg x)).t_adopt = x + 3 := rfl
    have hd' : x + 1 ≤ d ∧ d ≤ x + 3 := by
      rcases hd with hd | hd | hd <;> rw [hd] <;> omega
    rw [bqrun_clk] at h ⊢
    obtain ⟨m, hm, hem, hmd⟩ := exists_step_before x _ d hd'.1 hd'.2 h
    have hle : sidx x k ≤ m := idx_le_of_isSub (bproj x) ((bslotLabel_iff x m).2 hm) hem
    have hp := stepOf_pos (isStep x k)
    show (sidx x k + 1) / 102 ≤ d
    omega

/-! ## (L-eager) -/

/-- **(L-eager)** on slot `x`'s run. -/
theorem bqrun_eager (x : ℕ) : LEager (bqrun x) := by
  intro k ⟨i, l, _, hl, ha, he⟩ hclk
  rw [bqrun_at'] at he
  by_cases h0 : loc x (sent x k) = 0
  · rw [h0] at he; exact absurd he (rule_disabled_start hl ha _)
  by_cases h84 : 84 ≤ loc x (sent x k)
  · exact absurd he (rule_disabled_end hl ha h84 _)
  exfalso
  have hst : StepOf x (sent x k) := Or.inr (by unfold loc at h0 h84; omega)
  have h1 : sidx x k ≤ sent x k := idx_le_of_isSub (bproj x) ((bslotLabel_iff x _).2 hst) le_rfl
  have h2 : sent x k ≤ sidx x k := (bproj x).entry_le_idx k
  have hp := stepOf_pos hst
  simp only [bqrun_clk] at hclk
  have : sent x (k + 1) = sidx x k + 1 := rfl
  rw [this] at hclk
  omega

/-! ## (N-delivery) and (L-instant) -/

/-- The index from which every correct validator has halted in slot `x`. -/
noncomputable abbrev endK (x : ℕ) : ℕ := (slotC cW bthG x).cover brun.toLRun (x * 102 + 93)

/-- From `endK x` on every correct validator has halted. -/
theorem halted_from (x : ℕ) : ∀ n, endK x ≤ n → ∀ i, Correct i → Halted ((bqrun x).at' n) i := by
  refine (bqrun x).toLRun.mono (P := fun st => ∀ i, Correct i → Halted st i)
    (fun n h i hi => QChorus.local_halted.mono ((bqrun x).steps n) i (h i hi)) ?_
  intro i hi
  show Halted ((bproj x).run.at' (endK x)).2 i
  rw [← (bproj x).proj_eq_run_cover]
  exact halted_end (by show 84 ≤ min 84 _; omega) _ i hi

/-- The projected state `endK x` was entered at slot `x`'s plateau or
before. -/
theorem clk_endK (x : ℕ) : (bqrun x).clk (endK x) ≤ x := by
  have h : (bproj x).entry (endK x) ≤ x * 102 + 93 := (bproj x).entry_cover_le (x * 102 + 93)
  show (bproj x).entry (endK x) / 102 ≤ x
  omega

/-- **A message sent at projected index `N` is delivered to a correct
recipient**, or its receipt disabled, within `Δ = 1`, before every index
whose clock reads `max(τ, GST) + 1` or later. -/
theorem deliver (x N : ℕ) (hs : 0 < loc x (sent x N)) (held : S → Prop) (recv : L)
    (hoff : ∀ st, (∀ i, Correct i → Halted st i) → ¬ Enabled (System.rts (cW.slotCfg x))
      (System.qtheory (cW.slotCfg x)) st recv) :
    ∃ n, DeliveryStep 1 (bqrun x) N held recv n ∧
      ∀ m, (bqrun x).ref N + 1 ≤ (bqrun x).clk m → n ≤ m := by
  have hN : x ≤ (bqrun x).clk N := by
    simp only [bqrun_clk]; unfold loc at hs; omega
  have hK := clk_endK x
  have hn : (bqrun x).clk (max N (endK x)) ≤ (bqrun x).clk N := by
    rcases le_total N (endK x) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]
  refine ⟨max N (endK x), ⟨le_max_left _ _, ?_, ?_, Or.inr ?_⟩, fun m hm => ?_⟩
  · rw [bqrun_ref]; exact (bqrun x).clk_le_of_le (le_max_left _ _)
  · rw [bqrun_ref]; omega
  · exact hoff _ (halted_from x _ (le_max_right _ _))
  · rw [bqrun_ref] at hm
    by_contra hlt
    have := (bqrun x).clk_le_of_le (le_of_lt (not_le.mp hlt))
    omega

/-- A message sent at projected index `N` was sent after the trajectory
started. -/
theorem sent_loc {x N : ℕ}
    (h : (∃ p R v, SentChunk ((bqrun x).at' N) p R v) ∨ (∃ s e, SentVote ((bqrun x).at' N) s e) ∨
      (∃ s f, SentPathVote ((bqrun x).at' N) s f) ∨ (∃ s y, SentFinalized ((bqrun x).at' N) s y)) :
    0 < loc x (sent x N) := by
  rw [bqrun_at'] at h
  exact sent_pos h

/-- **(N-delivery)** on slot `x`'s run, at `Δ = 1`. -/
theorem bqrun_delivery (x : ℕ) : NDelivery 1 (bqrun x) where
  chunk N p i v _ hi h := (deliver x N (sent_loc (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i hi)).imp fun _ h => h.1
  vote N s e i _ hi h := (deliver x N (sent_loc (Or.inr (Or.inl ⟨s, e, h⟩))) _ _ fun _ hh he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i hi)).imp fun _ h => h.1
  pathvote N s f i _ hi h := (deliver x N (sent_loc (Or.inr (Or.inr (Or.inl ⟨s, f, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (hh i hi)).imp fun _ h => h.1
  finalized N s y i _ hi h := (deliver x N (sent_loc (Or.inr (Or.inr (Or.inr ⟨s, y, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (hh i hi)).imp fun _ h => h.1

/-- **(L-instant)** on slot `x`'s run, at `Δ = 1`. -/
theorem bqrun_instant (x : ℕ) : LInstant 1 (bqrun x) where
  chunk_before_vote N p i v _ hi h := by
    obtain ⟨n, hd, hle⟩ := deliver x N (sent_loc (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
      (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i hi)
    exact ⟨n, hd, fun m _ _ hm => hle m hm⟩
  vote_before_entry N s e i _ hi h := by
    obtain ⟨n, hd, hle⟩ := deliver x N (sent_loc (Or.inr (Or.inl ⟨s, e, h⟩))) _ _ fun _ hh he =>
      (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i hi)
    exact ⟨n, hd, fun m _ hm => hle m hm⟩

/-! ## The fallback part, and the premises -/

/-- **The fallback part** on slot `x`'s run, for every set of fallback runs:
nobody inputs to Coda, so the premise asks nothing. -/
theorem bqrun_fallback (x : ℕ)
    (Adm : TimedRun (System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) ℕ
      (fbOf cW).init (fbOf cW).trans → Prop) : FbBoundedAdmissible (fb := fbOf cW) Adm (bqrun x) := by
  rintro ⟨n, i, a, -, hin⟩
  rw [bqrun_at'] at hin
  exact absurd hin (no_input _ _ i a)

/-- **Every slot's instance meets its timing model on the run**, with Coda's
part admissible for the bound (vacuously: Coda never receives an input). -/
theorem bslotAdmissible : SlotAdmissible 1 brun := fun x _ =>
  ⟨bproj x, x, bqrun x, bcontract_eq x,
    ⟨bqrun_delivery x, bqrun_eager x, bqrun_clock x, bqrun_fallback x _⟩⟩

/-- **(L-instant) on every slot's instance**, timely or not. -/
theorem blInstantTimely : LInstantTimely 1 brun := fun s _ _ =>
  ⟨bproj s, s, bqrun s, bcontract_eq s, bqrun_instant s⟩

end Composed.WitnessByz

/-! ## The pinned trust base -/

/--
info: 'Composed.WitnessByz.bslotAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.bslotAdmissible

/--
info: 'Composed.WitnessByz.blInstantTimely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.blInstantTimely
