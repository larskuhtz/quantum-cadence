import QuantumCadence.Composed.Basic

/-! # Composed.Relies — the gate's two relies, discharged

[FixedSchedule.md](../../docs/FixedSchedule.md) §4.2, §4.3. The gate's
Totality, Completion and Recovery ([Gate/Induction.lean](../Gate/Induction.lean))
hold in rely form: they assume of the gate's caller (R-tot), that the
completions of a slot whose openings are synchronized within `d` are
synchronized within `d` (`OrchestratorSafety.CallerTotality`), and (R-fin),
that such a slot opened at `u` is completed by `max(u, T_s + Λ)`
(`OrchestratorSafety.CallerFinalization`). Within the composed system the
caller is the glue with one Quantum Chorus per slot, and both are theorems
here, at `d = d_tot = 3Δ` and `Λ = 9Δ + ℓ_fb`:

* **`Composed.caller_totality`** — from the slot consensus's
  `slot_totality` (a field of `SlotConsensusTemporal`): a correct validator
  that completed `s` has halted in it; every correct validator halts within
  `3Δ` after GST; each has opened `s` within the same bound (the openings
  are synchronized), so the glue's `on_halt` completes it.
* **`Composed.caller_finalization`** — from the slot consensus's
  `slot_halting`: every correct validator is active in `s` by
  `T_s = max(GST, D_s)` ((G-decline), and an opening brings participation
  under (G-eager)), participation is synchronized within `3Δ` (the openings
  are), so every correct validator halts by `T_s + 2Δ + 3Δ + ℓ_Q = T_s + Λ`;
  `on_halt` completes the slot at the later of that and its opening.

The slot consensus's caller conditions are discharged on the way: *no start
before `D − Δ`* from the gate's integrity on the run's clock
(`Composed.noEarlyStart`), *punctual activity* from (G-decline)
(`Composed.punctualActivity`). Nothing is assumed beyond `Premises` and
`Configured` ([Schedule.lean](Schedule.lean)). -/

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
  {c : Config node nodeset ℕ proposer root time view}
  {th : GTheory node nodeset ℕ proposer root time view} {r : TSysRun c th}
  {Δ : time} {B : ℕ} {start₀ τ : time}

/-! ## The relies on the composed run -/

/-- The openings of slot `s` are synchronized within `d`, read on the
composed run: once a correct validator has opened `s` at index `m`, every
correct validator opens `s` by `max(clk m, GST) + d`. -/
def OpenSync (r : TSysRun c th) (s : ℕ) (d : time) : Prop :=
  ∀ m i, QChorus.Correct i → Gate.Opened (r.at' m).os i s →
    ∀ j, QChorus.Correct j → ∃ m', r.clk m' ≤ max (r.clk m) r.gst + d ∧ Gate.Opened (r.at' m').os j s

/-- The completions of slot `s` are synchronized within `d`, read on the
composed run. -/
def CompSync (r : TSysRun c th) (s : ℕ) (d : time) : Prop :=
  ∀ m i, QChorus.Correct i → Gate.Completed (r.at' m).os i s →
    ∀ j, QChorus.Correct j → ∃ m', r.clk m' ≤ max (r.clk m) r.gst + d ∧ Gate.Completed (r.at' m').os j s

theorem clk_max_le {m n : ℕ} {X : time} (hm : r.clk m ≤ X) (hn : r.clk n ≤ X) :
    r.clk (max m n) ≤ X := by
  rcases le_total m n with h | h
  · rw [max_eq_right h]; exact hn
  · rw [max_eq_left h]; exact hm

/-- **Every correct validator is active in every slot by `max(GST, D_s)`**:
(G-decline), with participation upon an opening by (G-eager). -/
theorem active_by [NoMaxOrder time] (hp : Premises Δ r) (hpa : ProposersAgree c th)
    (hroot : RootAvailable c) (s : ℕ) {i : node} (hi : QChorus.Correct i) :
    ∃ n, r.clk n ≤ max r.gst (c.t_dead s) ∧
      ((scOf c).participating ((r.at' n).sc_state s) i ∨ (scOf c).declined ((r.at' n).sc_state s) i) := by
  obtain ⟨n, hn, hod⟩ := hp.decline s i hi
  rcases hod with hop | hd
  · obtain ⟨n', -, hn', hpart⟩ := participates_by hpa hroot hp.eager hi hop
    exact ⟨n', le_trans hn' (max_le hn (le_max_left _ _)), Or.inl hpart⟩
  · exact ⟨n, hn, Or.inr hd⟩

/-- A slot a correct validator has opened is started. -/
theorem touched_of_opened [NoMaxOrder time] (hp : Premises Δ r) (hpa : ProposersAgree c th)
    (hroot : RootAvailable c) {m : ℕ} {i : node} {s : ℕ} (hi : QChorus.Correct i)
    (hop : Gate.Opened (r.at' m).os i s) : Touched r s :=
  let ⟨n, _, _, hpart⟩ := participates_by hpa hroot hp.eager hi hop
  ⟨n, i, hi, Or.inl hpart⟩

section Instance

variable [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
  {hΔ : 0 < Δ} {hsucc : Coda.ViewsHaveSuccessors view} {k : ℕ} {hsch : OnSchedule Δ c}

/-- **No start before `D − Δ`, discharged**: a correct validator that
participates in slot `s`'s instance has opened `s`, so `s` has started on
the run's clock (the gate's integrity and its (S-clock)), and
`D_s = start(s) + Δ`. -/
theorem noEarlyStart (hp : Premises Δ r) {s : ℕ} (p : (slotC c th s).Projection r.toLRun) :
    (scOf c).NoEarlyStart (scT c hΔ hsucc k hsch).deadline Δ (slotRun p) := by
  intro n j hj hpart
  rw [slotRun_at'] at hpart ⊢
  show (System.qtheory (c.slotCfg ((r.at' (p.entry n)).sc_state s).1)).t_dead ≤ r.clk (p.entry n) + Δ
  rw [tagged]
  show c.t_dead s ≤ _
  rw [hsch.dead s]
  exact add_le_add (start_le_of_opened hp.orch hj (opened_of_participating hj hpart)) le_rfl

/-- **Punctual activity, discharged**: `active_by`, on the instance's run. -/
theorem punctualActivity [NoMaxOrder time] (hp : Premises Δ r) (hpa : ProposersAgree c th)
    (hroot : RootAvailable c) {s : ℕ} (p : (slotC c th s).Projection r.toLRun) :
    (scOf c).PunctualActivity (scT c hΔ hsucc k hsch).deadline (slotRun p) := by
  intro j hj
  refine ⟨max r.gst (c.t_dead s), ?_, ?_⟩
  · show OrchestratorSafety.IsLater r.gst
      (System.qtheory (c.slotCfg ((slotRun p).at' 0).1)).t_dead (max r.gst (c.t_dead s))
    rw [slotRun_at', tagged]
    exact gstLub_iff.mpr rfl
  · rw [slotRun_byTime_iff]
    exact active_by hp hpa hroot s hj

/-- **(R-tot) on the composed run**, at `d_tot = 3Δ`: if the openings of
slot `s` are synchronized within `3Δ`, so are its completions. -/
theorem caller_totality_run (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view)
    (cf : Configured B Δ start₀ τ k c th) (hp : Premises Δ r)
    {s : ℕ} (hos : OpenSync r s (3 • Δ)) : CompSync r s (3 • Δ) := by
  haveI := noMaxOrder_of_pos hΔ
  intro m i hi hcomp j hj
  have hop : Gate.Opened (r.at' m).os i s :=
    Gate.reachable_completed_opened
      (Glue.reachable_orch_reachable (orch := orchOf c) (sc := scOf c) (r.reachable m)) i s ⟨hi, hcomp⟩
  have hh := halted_of_completed hi hcomp
  obtain ⟨p, hadm⟩ := slot_admissible hΔ hsucc k cf.schedule cf.rotation hp.slots
    (touched_of_opened hp cf.proposers cf.root hi hop)
  have hb := (scT c hΔ hsucc k cf.schedule).slot_totality (slotRun p) hadm
    (noEarlyStart (hΔ := hΔ) (hsucc := hsucc) (hsch := cf.schedule) hp p)
    (punctualActivity (hΔ := hΔ) (hsucc := hsucc) (hsch := cf.schedule) hp cf.proposers cf.root p)
    ((slotC c th s).cover r.toLRun m) i hi (by rw [(slotRun_cover p m).1]; exact hh) j hj
  rw [slotRun_byGstBound_iff] at hb
  obtain ⟨m1, hm1, hh1⟩ := hb
  have hm1' : r.clk m1 ≤ max (r.clk m) r.gst + 3 • Δ :=
    le_trans hm1 (add_le_add (max_le_max (slotRun_cover p m).2 le_rfl) le_rfl)
  obtain ⟨m2, hm2, hop2⟩ := hos m i hi hop j hj
  obtain ⟨n, -, hn, hc⟩ := completes_by hp.eager hj (opened_mono (le_max_right m1 m2) hop2)
    (halted_mono (le_max_left m1 m2) hh1)
  refine ⟨n, le_trans hn (max_le (clk_max_le hm1' hm2) ?_), hc⟩
  exact le_trans (le_max_right _ _) (le_add_of_nonneg_right (nsmul_nonneg hΔ.le _))

/-- **(R-fin) on the composed run**, at `d = 3Δ` and `Λ`: if the openings
of slot `s` are synchronized within `3Δ`, a correct validator that has
opened `s` at index `m` has completed it by `max(clk m, T_s + Λ)`. -/
theorem caller_finalization_run (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view)
    (cf : Configured B Δ start₀ τ k c th) (hp : Premises Δ r)
    {s : ℕ} (hos : OpenSync r s (3 • Δ)) {m : ℕ} {i : node} (hi : QChorus.Correct i)
    (hop : Gate.Opened (r.at' m).os i s) :
    ∃ n, r.clk n ≤ max (r.clk m) (max r.gst (c.t_dead s) + Lam Δ k) ∧
      Gate.Completed (r.at' n).os i s := by
  haveI := noMaxOrder_of_pos hΔ
  obtain ⟨p, hadm⟩ := slot_admissible hΔ hsucc k cf.schedule cf.rotation hp.slots
    (touched_of_opened hp cf.proposers cf.root hi hop)
  have hsync : (scOf c).SyncParticipationWithin (slotRun p) (scT c hΔ hsucc k cf.schedule).d_sync := by
    intro n j hj hpart l hl
    rw [slotRun_at'] at hpart
    obtain ⟨m2, hm2, hop2⟩ := hos _ j hj (opened_of_participating hj hpart) l hl
    obtain ⟨m3, -, hm3, hpart3⟩ := participates_by cf.proposers cf.root hp.eager hl hop2
    rw [slotRun_byGstBound_iff]
    refine ⟨m3, le_trans hm3 (max_le hm2 ?_), hpart3⟩
    exact le_trans (le_max_right _ _) (le_add_of_nonneg_right (nsmul_nonneg hΔ.le _))
  obtain ⟨u, T, hu, hT, hb⟩ := (scT c hΔ hsucc k cf.schedule).slot_halting (slotRun p) hadm hsync
    (max r.gst (c.t_dead s))
    (fun j hj => (slotRun_byTime_iff p _ _).mpr (active_by hp cf.proposers cf.root s hj)) i hi
  have hu' : u = max r.gst (c.t_dead s) := by
    rw [gstLub_iff.mp hu]; exact max_eq_left (le_max_left _ _)
  have hT' : T = max r.gst (c.t_dead s) := by
    have h := gstLub_iff.mp hT
    have hd : (System.qtheory (c.slotCfg ((slotRun p).at' 0).1)).t_dead = c.t_dead s := by
      rw [slotRun_at', tagged]; rfl
    change T = max u (System.qtheory (c.slotCfg ((slotRun p).at' 0).1)).t_dead at h
    rw [h, hd, hu']
    exact max_eq_left (le_max_right _ _)
  rw [hT', scT_ℓ_slot, slotRun_byTime_iff] at hb
  obtain ⟨m1, hm1, hh1⟩ := hb
  obtain ⟨n, -, hn, hc⟩ := completes_by hp.eager hi (opened_mono (le_max_left m m1) hop)
    (halted_mono (le_max_right m m1) hh1)
  refine ⟨n, le_trans hn (max_le (clk_max_le (le_trans le_rfl (le_max_left _ _))
    (le_trans hm1 (le_max_right _ _))) ?_), hc⟩
  refine le_trans ?_ (le_max_right _ _)
  exact le_trans (le_max_left _ _) (le_add_of_nonneg_right (by
    show (0 : time) ≤ 9 • Δ + (9 * k + 5) • Δ
    exact add_nonneg (nsmul_nonneg hΔ.le _) (nsmul_nonneg hΔ.le _)))

/-! ## The relies, in the gate's vocabulary -/

/-- Openings synchronized on the gate's part are synchronized on the
composed run. -/
theorem openSync_of_part
    (p : (stutterComp (orchC c th)).Projection (liftRun (orchC c th) r).toLRun) {s : ℕ} {d : time}
    (h : (orchOf c).OpeningsSyncWithin (partRun p) s d) : OpenSync r s d := by
  intro m i hi hop j hj
  have hk := partRun_at'_cover p m
  exact composed_byGst_of_cover p m d _
    (h _ i hi (by rw [hk]; exact hop) j hj)

/-- **(R-tot), discharged** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3.1, §4.2): in every composed run of a configured system that meets the
premises, the gate's part satisfies the caller's totality at
`d_tot = 3Δ`, from the slot consensus's `slot_totality` and the glue. -/
theorem caller_totality (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view)
    (cf : Configured B Δ start₀ τ k c th) (hp : Premises Δ r)
    (p : (stutterComp (orchC c th)).Projection (liftRun (orchC c th) r).toLRun) :
    (orchOf c).CallerTotality (partRun p) (3 • Δ) := by
  intro s hos n i hi hc j hj
  rw [partRun_at'] at hc
  obtain ⟨m', hm', hc'⟩ := caller_totality_run hΔ hsucc
    cf hp (openSync_of_part p hos) _ i hi hc j hj
  exact (partRun_byGstBound_iff p _ _ _).mpr ⟨m', by rw [partRun_clk]; exact hm', hc'⟩

/-- **(R-fin), discharged** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3.1, §4.3): in every composed run of a configured system that meets the
premises, the gate's part satisfies the caller's completion on the
schedule at `d = 3Δ`, `Δ` and `Λ = 9Δ + ℓ_fb`, from the slot consensus's
`slot_halting` and the glue. -/
theorem caller_finalization (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view)
    (cf : Configured B Δ start₀ τ k c th) (hp : Premises Δ r)
    (p : (stutterComp (orchC c th)).Projection (liftRun (orchC c th) r).toLRun) :
    (orchOf c).CallerFinalization (partRun p) (3 • Δ) Δ (Lam Δ k) := by
  intro s hos n i hi hop
  rw [partRun_at'] at hop
  obtain ⟨m', hm', hc'⟩ := caller_finalization_run hΔ hsucc
    cf hp (openSync_of_part p hos) hi hop
  have hD : (orchOf c).start_time s + Δ = c.t_dead s := (cf.schedule.dead s).symm
  refine ⟨max (partRun p).gst ((orchOf c).start_time s + Δ),
    max ((partRun p).clk n) (max (partRun p).gst ((orchOf c).start_time s + Δ) + Lam Δ k),
    gstLub_iff.mpr rfl, gstLub_iff.mpr rfl, ?_⟩
  rw [partRun_byTime_iff]
  refine ⟨m', ?_, hc'⟩
  rw [hD, partRun_clk, partRun_gst]
  exact hm'

end Instance

end Composed

/-! ## The pinned trust base -/

/--
info: 'Composed.caller_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.caller_totality

/--
info: 'Composed.caller_finalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.caller_finalization
