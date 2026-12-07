import QuantumCadence.Composed.Relies

/-! # Composed.Liveness — Totality, Liveness and Recovery of the composed system

[FixedSchedule.md](../../docs/FixedSchedule.md) §3, §4.3, §4.4.

* **`Composed.totality`** (`TotalityClaim`): the openings of every slot by
  correct validators are within `d_tot = 3Δ` of one another after GST, and
  every correct validator opens every slot by `T_s + Λ`. The gate's
  Totality and Completion (`Gate.totality`, `Gate.completion`) with their
  relies discharged ([Relies.lean](Relies.lean)), read back on the
  composed run.
* **`Composed.liveness`** (`LivenessClaim`): every slot `s` has its
  meta-block in every correct log, and every correct validator has halted
  in it, by `T_s + Λ`. The gate's Completion (`Gate.completion`), with its
  relies discharged ([Relies.lean](Relies.lean)), opens and completes every
  slot by `T_s + Λ`; a completed slot is halted in (the glue), a halted
  validator has finalized (the contract's `halted_finalized`), and by
  induction on the slot number the glue's `append` has appended every slot
  up to `s` by then. The parameter assumption is not used.
* **`Composed.recovery`** (`RecoveryClaim`): under `Δ + Λ ≤ B·τ`, every
  slot whose starting time is at least `GST + Λ` is opened by every correct
  validator by its starting time (`Gate.recovery`), and participated in by
  then (`on_open`, `on_propose` under (G-eager)).

`Λ = 9Δ + ℓ_fb` (`Lam`) with Coda's `ℓ_fb = (9k + 5)Δ`. -/

open QuantumCadence
open scoped QuantumCadence.Timed

set_option linter.unusedSectionVars false

namespace Composed

open Classical

attribute [local instance] Gate.natSlotOrder

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [vord : TotalOrderWithMinimum view]
  [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
  {c : Config node nodeset ℕ proposer root time view}
  {th : GTheory node nodeset ℕ proposer root time view} {r : TSysRun c th}
  {Δ : time} {B : ℕ} {start₀ τ : time} {k : ℕ}

omit [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset] in
/-- `Λ` is not negative. -/
theorem lam_nonneg (hΔ : 0 < Δ) : 0 ≤ Lam Δ k :=
  add_nonneg (nsmul_nonneg hΔ.le _) (nsmul_nonneg hΔ.le _)

omit [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset] in
/-- `T_s` does not decrease with the slot number. -/
theorem tsync_mono (cf : Configured B Δ start₀ τ k c th) {s' s : ℕ} (h : s' ≤ s) :
    max r.gst (c.t_dead s') ≤ max r.gst (c.t_dead s) := by
  refine max_le_max le_rfl ?_
  rw [cf.schedule.dead, cf.schedule.dead]
  exact add_le_add (cf.starts.monotone cf.spacing s' s h) le_rfl

/-- **The gate on the composed run**: under the gate's admissibility the
gate's part is the contract's reading of a labelled run of the gate that
meets (O-eager) and the gate's (S-clock), and on it the relies hold. -/
theorem gate_run (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view)
    (cf : Configured B Δ start₀ τ k c th) (hp : Premises Δ r) :
    ∃ (p : (stutterComp (orchC c th)).Projection (liftRun (orchC c th) r).toLRun)
      (rg : Gate.TGateRun c.gate), Gate.contractRun rg = partRun p ∧ Gate.Sync rg ∧
      (Gate.gateSafety c.gate).CallerTotality (Gate.contractRun rg) (3 • Δ) ∧
      (Gate.gateSafety c.gate).CallerFinalization (Gate.contractRun rg) (3 • Δ) Δ (Lam Δ k) := by
  obtain ⟨p, rg, he, hs⟩ := hp.orch
  refine ⟨p, rg, he, hs, ?_, ?_⟩
  · rw [he]; exact caller_totality hΔ hsucc cf hp p
  · rw [he]; exact caller_finalization hΔ hsucc cf hp p

/-- **Every slot is opened and completed by `T_s + Λ`**: the gate's
Completion, with its relies discharged. -/
theorem completed_by (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view)
    (cf : Configured B Δ start₀ τ k c th) (hp : Premises Δ r) (s : ℕ) {i : node}
    (hi : QChorus.Correct i) :
    ∃ n, r.clk n ≤ max r.gst (c.t_dead s) + Lam Δ k ∧ Gate.Opened (r.at' n).os i s ∧
      Gate.Completed (r.at' n).os i s := by
  haveI := noMaxOrder_of_pos hΔ
  obtain ⟨p, rg, he, hs, htot, hfin⟩ := gate_run hΔ hsucc cf hp
  have h := Gate.completion B (3 • Δ) Δ (Lam Δ k) c.gate cf.width cf.width_pos
    (nsmul_nonneg hΔ.le _) hΔ.le (lam_nonneg hΔ) (cf.starts.monotone cf.spacing) cf.genesis
    rg hs htot hfin s i hi
  have hg : rg.gst = r.gst := by
    have := congrArg (fun R => R.gst) he; exact this
  rw [he, partRun_byTime_iff] at h
  obtain ⟨n, hn, hoc⟩ := h
  refine ⟨n, ?_, hoc⟩
  rw [← hg, cf.schedule.dead]
  exact hn

/-- **Totality of the composed system** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3): the openings of every slot by correct validators are within
`d_tot = 3Δ` of one another after GST, and every correct validator opens
every slot `s` by `T_s + Λ`. The gate's Totality and Completion, with their
relies discharged. -/
theorem totality (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) (hsucc : Coda.ViewsHaveSuccessors view) :
    TotalityClaim B Δ start₀ τ k c := by
  intro hΔ th cf r hp s
  haveI := noMaxOrder_of_pos hΔ
  obtain ⟨p, rg, he, hs, htot, -⟩ := gate_run hΔ hsucc cf hp
  have h := Gate.totality B (3 • Δ) c.gate cf.width cf.width_pos (nsmul_nonneg hΔ.le _)
    rg hs htot s
  rw [he] at h
  refine ⟨openSync_of_part p h, fun i hi => ?_⟩
  obtain ⟨n, hn, hop, -⟩ := completed_by hΔ hsucc cf hp s hi
  exact ⟨n, hn, hop⟩

/-- The meta-blocks of every slot up to `s` are in a correct validator's
log by `T_s + Λ`. -/
theorem appended_upto (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view)
    (cf : Configured B Δ start₀ τ k c th) (hp : Premises Δ r) {i : node}
    (hi : QChorus.Correct i) (s : ℕ) :
    ∃ n, r.clk n ≤ max r.gst (c.t_dead s) + Lam Δ k ∧
      ∀ s' ≤ s, ∃ x, Glue.AppendedIn (r.at' n) i s' x := by
  haveI := noMaxOrder_of_pos hΔ
  -- One slot more, given every smaller one by `T_s + Λ`.
  have step : ∀ s, (∃ n0, r.clk n0 ≤ max r.gst (c.t_dead s) + Lam Δ k ∧
      ∀ s' < s, ∃ x, Glue.AppendedIn (r.at' n0) i s' x) →
      ∃ n, r.clk n ≤ max r.gst (c.t_dead s) + Lam Δ k ∧
        ∀ s' ≤ s, ∃ x, Glue.AppendedIn (r.at' n) i s' x := by
    intro s ⟨n0, hn0, hpre⟩
    obtain ⟨n1, hn1, -, hc⟩ := completed_by hΔ hsucc cf hp s hi
    obtain ⟨x, hx⟩ := finalized_of_halted hi (halted_of_completed hi hc)
    obtain ⟨n2, hmn, hn2, X, hX⟩ := appends_by hp.eager hi (finalized_mono (le_max_right n0 n1) hx)
      (fun s' hs' => let ⟨y, hy⟩ := hpre s' hs'; ⟨y, appended_mono (le_max_left n0 n1) hy⟩)
    refine ⟨n2, le_trans hn2 (max_le (clk_max_le hn0 hn1) ?_), fun s' hs' => ?_⟩
    · exact le_trans (le_max_left _ _) (le_add_of_nonneg_right (lam_nonneg hΔ))
    · rcases Nat.lt_or_eq_of_le hs' with h | rfl
      · obtain ⟨y, hy⟩ := hpre s' h
        exact ⟨y, appended_mono (le_trans (le_max_left n0 n1) hmn) hy⟩
      · exact ⟨X, hX⟩
  induction s with
  | zero => exact step 0 ⟨0, le_trans (le_of_eq rfl) (by
      obtain ⟨n, hn, -⟩ := completed_by hΔ hsucc cf hp 0 hi
      exact le_trans (r.clk_le_of_le (Nat.zero_le n)) hn), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ s ih =>
    obtain ⟨n0, hn0, hpre⟩ := ih
    exact step (s + 1) ⟨n0, le_trans hn0 (add_le_add (tsync_mono cf (Nat.le_succ s)) le_rfl),
      fun s' hs' => hpre s' (Nat.lt_succ_iff.mp hs')⟩

/-- **Liveness of the composed system** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3): every slot `s` has its meta-block in every correct log, and every
correct validator has halted in it, by `T_s + Λ`. -/
theorem liveness (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) (hsucc : Coda.ViewsHaveSuccessors view) :
    LivenessClaim B Δ start₀ τ k c := by
  intro hΔ th cf r hp s i hi
  obtain ⟨n1, hn1, -, hc⟩ := completed_by hΔ hsucc cf hp s hi
  obtain ⟨n2, hn2, hpre⟩ := appended_upto hΔ hsucc cf hp hi s
  obtain ⟨x, hx⟩ := hpre s le_rfl
  exact ⟨max n1 n2, x, clk_max_le hn1 hn2, appended_mono (le_max_right _ _) hx,
    halted_mono (le_max_left _ _) (halted_of_completed hi hc)⟩

/-- **Recovery of the composed system** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3, §4.4): under `Δ + Λ ≤ B·τ`, every slot whose starting time is at least
`GST + Λ` is opened, and participated in, by every correct validator by its
starting time. -/
theorem recovery (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) (hsucc : Coda.ViewsHaveSuccessors view) :
    RecoveryClaim B Δ start₀ τ k c := by
  intro hΔ th cf hparam r hp s hs i hi
  haveI := noMaxOrder_of_pos hΔ
  obtain ⟨p, rg, he, hsy, htot, hfin⟩ := gate_run hΔ hsucc cf hp
  have hg : rg.gst = r.gst := by
    have := congrArg (fun R => R.gst) he; exact this
  have h := Gate.recovery B (3 • Δ) Δ (Lam Δ k) start₀ τ c.gate cf.width cf.width_pos
    (nsmul_nonneg hΔ.le _) (lam_nonneg hΔ) cf.spacing cf.starts cf.genesis hparam
    rg hsy htot hfin s (by rw [hg]; exact hs) i hi
  rw [he, partRun_byTime_iff] at h
  obtain ⟨n, hn, hop⟩ := h
  obtain ⟨n', hnn, hn', hpart⟩ := participates_by cf.proposers cf.root hp.eager hi hop
  refine ⟨n', le_trans hn' (max_le hn ?_), opened_mono hnn hop, hpart⟩
  exact le_trans (le_add_of_nonneg_right (lam_nonneg hΔ)) hs

end Composed

/-! ## The pinned trust base -/

/--
info: 'Composed.totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.totality

/--
info: 'Composed.liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.liveness

/--
info: 'Composed.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.recovery
