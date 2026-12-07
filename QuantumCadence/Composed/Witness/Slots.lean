import QuantumCadence.Composed.Witness.Orch

/-! # Composed.Witness.Slots — every slot's instance meets its timing model on the composed witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3.
`SlotAdmissible` and `LInstantTimely` ([Composed/Schedule.lean](../Schedule.lean))
on the run of [Steps.lean](Steps.lean). Slot `x`'s instance is read at its
own steps (`slotRun`): its ticks at its own plateau, at its three deadlines
and at the plateaus whose dovetail is `x`, and its trajectory's steps. Its
labelled run is `qrun x`, the projected states with the trajectory's labels
and the clock of the index at which each state was entered. It meets:

* **(S-clock)**: after each of its steps the instance's clock is the
  plateau (`nowOf_after_step`), and it steps at each of its deadlines
  (`exists_step_before`);
* **(L-eager)**: the clock moves between two of its steps only before its
  trajectory starts or after it ends, where no rule is enabled;
* **(N-delivery)** and **(L-instant)** at `Δ = 1`: every validator has
  halted by the end of the slot's plateau, which is no later than one `Δ`
  after any message is sent, so from then on no receipt is enabled;
* **the fallback part**: nobody inputs to Coda, so the premise asks
  nothing. -/

namespace Composed.Witness

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS
attribute [local instance high] Pi.instInhabited

/-! ## The instances' steps in the composed run -/

/-- **Slot `x`'s instance moves exactly at its steps.** -/
theorem slotLabel_iff (x n : ℕ) : Glue.SlotLabel x (glbl n) ↔ StepOf x n := by
  unfold glbl
  dsimp only
  split_ifs with h0 h1 h2 h3 h8 h9 h10 h13 h93 h97 <;> simp only [Glue.SlotLabel] <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first | exact (h : False).elim | (unfold StepOf TickOf at *; omega)

/-- Every instance is stepped infinitely often: at the plateaus whose
dovetail it is. -/
theorem sched (x : ℕ) : (slotC cW thG x).Scheduled run.toLRun := fun N => by
  obtain ⟨t, ht, hdv⟩ := dv_infinite x (N + x + 4)
  refine ⟨t * 102 + 3, by omega, (slotLabel_iff x _).2 (Or.inl ?_)⟩
  have ht' : (t * 102 + 3) / 102 = t := by omega
  unfold TickOf
  rw [ht', hdv]
  omega

/-- Slot `x`'s projection: any labelling. -/
noncomputable def proj (x : ℕ) : (slotC cW thG x).Projection run.toLRun :=
  Component.Projection.ofScheduled _ _ (sched x)

/-- The composed index of slot `x`'s `k`-th step. -/
noncomputable abbrev sidx (x k : ℕ) : ℕ := (slotC cW thG x).idx run.toLRun k

/-- The composed index at which slot `x`'s projected state `k` was entered. -/
noncomputable abbrev sent (x k : ℕ) : ℕ := (proj x).entry k

theorem isStep (x k : ℕ) : StepOf x (sidx x k) :=
  (slotLabel_iff x _).1 ((sched x).isSub_idx k)

theorem at_entry (x k : ℕ) : (proj x).run.at' k = scAt (sent x k) x :=
  (proj x).run_at'_entry k

/-! ## The instance's labelled run -/

/-- **Slot `x`'s labelled run**: its projected states, the trajectory's
labels at its steps, the clock of the index at which each state was
entered, GST `0`. -/
noncomputable def qrun (x : ℕ) : QChorus.QRun (fb := fbOf cW) (System.qtheory (cW.slotCfg x)) where
  at' k := ((proj x).run.at' k).2
  lbl k := qlbl x (sidx x k)
  holds := (System.assumptions_iff _).mpr (scfg_valid x)
  starts := ((proj x).run.starts).2
  steps k := by
    have h := slot_tr (isStep x k)
    have he : (proj x).run.at' (k + 1) = scAt (sidx x k + 1) x := (sched x).proj_idx_succ k
    rw [he]
    exact h
  clk k := run.clk (sent x k)
  clk_mono k := (proj x).timed.clk_mono k
  clk_unbounded := (proj x).timed.clk_unbounded
  gst := 0

@[simp] theorem qrun_clk (x k : ℕ) : (qrun x).clk k = sent x k / 102 := rfl
@[simp] theorem qrun_gst (x : ℕ) : (qrun x).gst = 0 := rfl

/-- Slot `x`'s projected state `k` is its trajectory's state at the index at
which it was entered. -/
theorem qrun_at' (x k : ℕ) : (qrun x).at' k = qst (loc x (sent x k)) (nowOf x (sent x k)) := by
  show ((proj x).run.at' k).2 = _
  rw [at_entry]; rfl

/-- **Slot `x`'s part of the run is its labelled run**, read as a run of the
slot-consensus contract. -/
theorem contract_eq (x : ℕ) :
    QChorus.contractRun (fb := fbOf cW) (fun s => System.qtheory (cW.slotCfg s)) x (qrun x) =
      slotRun (proj x) :=
  timedRun_ext (fun _ => rfl) (fun _ => rfl) rfl

/-- The reference time of a step is its clock: GST is `0`. -/
theorem qrun_ref (x N : ℕ) : (qrun x).ref N = (qrun x).clk N :=
  (qrun x).ref_eq_of_gst_le (Nat.zero_le _)

/-! ## (S-clock) -/

/-- At its deadlines an instance takes a step: from any index before one of
them, its next step is at it or before. -/
theorem exists_step_before (x e d : ℕ) (hd1 : x + 1 ≤ d) (hd2 : d ≤ x + 3) (h : e / 102 < d) :
    ∃ m, StepOf x m ∧ e ≤ m ∧ m / 102 ≤ d := by
  by_cases hx : e / 102 < x
  · exact ⟨x * 102 + 8, Or.inl (Or.inl ⟨by omega, by omega⟩), by omega, by omega⟩
  · refine ⟨(e / 102 + 1) * 102 + (x + 2 - e / 102), ?_, by omega, by omega⟩
    unfold StepOf TickOf
    omega

/-- **(S-clock)** on slot `x`'s run. -/
theorem qrun_clock (x : ℕ) : SClock (qrun x) where
  clock_is_now k := by
    rw [qrun_at', qrun_clk, now_qst]
    cases k with
    | zero => simp [sent, Component.Projection.entry, nowOf]
    | succ k => exact (nowOf_after_step (isStep x k)).symm
  stops_at_deadlines k d hd h := by
    have e1 : (System.qtheory (cW.slotCfg x)).t_dead = x + 1 := rfl
    have e2 : (System.qtheory (cW.slotCfg x)).t_path = x + 2 := rfl
    have e3 : (System.qtheory (cW.slotCfg x)).t_adopt = x + 3 := rfl
    have hd' : x + 1 ≤ d ∧ d ≤ x + 3 := by
      rcases hd with hd | hd | hd <;> rw [hd] <;> omega
    rw [qrun_clk] at h ⊢
    obtain ⟨m, hm, hem, hmd⟩ := exists_step_before x _ d hd'.1 hd'.2 h
    have hle : sidx x k ≤ m := idx_le_of_isSub (proj x) ((slotLabel_iff x m).2 hm) hem
    have hp := stepOf_pos (isStep x k)
    show (sidx x k + 1) / 102 ≤ d
    omega

/-! ## (L-eager) -/

/-- **(L-eager)** on slot `x`'s run: the clock moves between two of its
steps only before its trajectory starts or after it ends, where no rule is
enabled. -/
theorem qrun_eager (x : ℕ) : LEager (qrun x) := by
  intro k ⟨i, l, _, hl, ha, he⟩ hclk
  rw [qrun_at'] at he
  by_cases h0 : loc x (sent x k) = 0
  · rw [h0] at he; exact absurd he (rule_disabled_start hl ha _)
  by_cases h84 : 84 ≤ loc x (sent x k)
  · exact absurd he (rule_disabled_end hl ha h84 _)
  exfalso
  have hst : StepOf x (sent x k) := Or.inr (by unfold loc at h0 h84; omega)
  have h1 : sidx x k ≤ sent x k := idx_le_of_isSub (proj x) ((slotLabel_iff x _).2 hst) le_rfl
  have h2 : sent x k ≤ sidx x k := (proj x).entry_le_idx k
  have hp := stepOf_pos hst
  simp only [qrun_clk] at hclk
  have : sent x (k + 1) = sidx x k + 1 := rfl
  rw [this] at hclk
  omega

/-! ## (N-delivery) and (L-instant) -/

/-- The index from which every validator has halted in slot `x`: the end of
its trajectory, `102x + 93`, read on the projected run. -/
noncomputable abbrev endK (x : ℕ) : ℕ := (slotC cW thG x).cover run.toLRun (x * 102 + 93)

/-- From `endK x` on every validator has halted. -/
theorem halted_from (x : ℕ) : ∀ n, endK x ≤ n → ∀ i, Halted ((qrun x).at' n) i := by
  refine (qrun x).toLRun.mono (P := fun st => ∀ i, Halted st i)
    (fun n h i => QChorus.local_halted.mono ((qrun x).steps n) i (h i)) ?_
  intro i
  show Halted ((proj x).run.at' (endK x)).2 i
  rw [← (proj x).proj_eq_run_cover]
  exact halted_end (by show 84 ≤ min 84 _; omega) _ i

/-- The projected state `endK x` was entered at slot `x`'s plateau or
before. -/
theorem clk_endK (x : ℕ) : (qrun x).clk (endK x) ≤ x := by
  have h : (proj x).entry (endK x) ≤ x * 102 + 93 := (proj x).entry_cover_le (x * 102 + 93)
  show (proj x).entry (endK x) / 102 ≤ x
  omega

/-- **A message sent at projected index `N` is delivered**, or its receipt
disabled, within `Δ = 1`, at an index that comes before every index whose
clock reads `max(τ, GST) + 1` or later: every validator has halted by the
end of the slot's plateau. -/
theorem deliver (x N : ℕ) (hs : 0 < loc x (sent x N)) (held : S → Prop) (recv : L)
    (hoff : ∀ st, (∀ i, Halted st i) → ¬ Enabled (System.rts (cW.slotCfg x))
      (System.qtheory (cW.slotCfg x)) st recv) :
    ∃ n, DeliveryStep 1 (qrun x) N held recv n ∧ ∀ m, (qrun x).ref N + 1 ≤ (qrun x).clk m → n ≤ m := by
  have hN : x ≤ (qrun x).clk N := by
    simp only [qrun_clk]; unfold loc at hs; omega
  have hK := clk_endK x
  have hn : (qrun x).clk (max N (endK x)) ≤ (qrun x).clk N := by
    rcases le_total N (endK x) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]
  refine ⟨max N (endK x), ⟨le_max_left _ _, ?_, ?_, Or.inr ?_⟩, fun m hm => ?_⟩
  · rw [qrun_ref]; exact (qrun x).clk_le_of_le (le_max_left _ _)
  · rw [qrun_ref]; omega
  · exact hoff _ (halted_from x _ (le_max_right _ _))
  · rw [qrun_ref] at hm
    by_contra hlt
    have := (qrun x).clk_le_of_le (le_of_lt (not_le.mp hlt))
    omega

/-- A message sent at projected index `N` was sent after the trajectory
started. -/
theorem sent_loc {x N : ℕ}
    (h : (∃ p R v, SentChunk ((qrun x).at' N) p R v) ∨ (∃ s e, SentVote ((qrun x).at' N) s e) ∨
      (∃ s f, SentPathVote ((qrun x).at' N) s f) ∨ (∃ s y, SentFinalized ((qrun x).at' N) s y)) :
    0 < loc x (sent x N) := by
  rw [qrun_at'] at h
  exact sent_pos h

/-- **(N-delivery)** on slot `x`'s run, at `Δ = 1`. -/
theorem qrun_delivery (x : ℕ) : NDelivery 1 (qrun x) where
  chunk N p i v _ _ h := (deliver x N (sent_loc (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  vote N s e i _ _ h := (deliver x N (sent_loc (Or.inr (Or.inl ⟨s, e, h⟩))) _ _ fun _ hh he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  pathvote N s f i _ _ h := (deliver x N (sent_loc (Or.inr (Or.inr (Or.inl ⟨s, f, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1
  finalized N s y i _ _ h := (deliver x N (sent_loc (Or.inr (Or.inr (Or.inr ⟨s, y, h⟩)))) _ _
    fun _ hh he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (hh i)).imp fun _ h => h.1

/-- **(L-instant)** on slot `x`'s run, at `Δ = 1`: the delivery step comes
before every step at clock `max(τ, GST) + 1` or later. -/
theorem qrun_instant (x : ℕ) : LInstant 1 (qrun x) where
  chunk_before_vote N p i v _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliver x N (sent_loc (Or.inl ⟨p, i, v, h⟩)) _ _ fun _ hh he =>
      (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ _ hm => hle m hm⟩
  vote_before_entry N s e i _ _ h := by
    obtain ⟨n, hd, hle⟩ := deliver x N (sent_loc (Or.inr (Or.inl ⟨s, e, h⟩))) _ _ fun _ hh he =>
      (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (hh i)
    exact ⟨n, hd, fun m _ hm => hle m hm⟩

/-! ## The fallback part, and the premises -/

/-- **The fallback part** on slot `x`'s run, for every set of fallback runs:
nobody inputs to Coda, so the premise asks nothing. -/
theorem qrun_fallback (x : ℕ) (Adm : TimedRun (System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) ℕ
    (fbOf cW).init (fbOf cW).trans → Prop) : FbBoundedAdmissible (fb := fbOf cW) Adm (qrun x) := by
  rintro ⟨n, i, a, -, hin⟩
  rw [qrun_at'] at hin
  exact absurd hin (no_input _ _ i a)

/-- **Every slot's instance meets its timing model on the composed
witness**, with Coda's part admissible for the bound (vacuously: Coda never
receives an input). -/
theorem slotAdmissible : SlotAdmissible 1 run := fun x _ =>
  ⟨proj x, x, qrun x, contract_eq x,
    ⟨qrun_delivery x, qrun_eager x, qrun_clock x, qrun_fallback x _⟩⟩

/-- **(L-instant) on every slot's instance**, timely or not. -/
theorem lInstantTimely : LInstantTimely 1 run := fun s _ _ =>
  ⟨proj s, s, qrun s, contract_eq s, qrun_instant s⟩

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.slotAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.slotAdmissible

/--
info: 'Composed.Witness.lInstantTimely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.lInstantTimely
