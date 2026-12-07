import QuantumCadence.Composed.Liveness
import QuantumCadence.QChorus.Inclusion

/-! # Composed.Censorship — censorship resistance of the composed system

[FixedSchedule.md](../../docs/FixedSchedule.md) §3, §4.4.
`Composed.censorship` (`CensorshipClaim`): under `Δ + Λ ≤ B·τ` and
(L-instant) on timely slots, for every slot `s` whose starting time is at
least `GST + Λ` and every correct proposer `p` of it, `p` has sent its
chunks under a root `v`, and every correct log has, by `T_s + Λ`, the entry
of `s` with `v` at `p`.

The proof: Recovery makes `s` timely — every correct validator opens it and
participates in it by `start(s) ≥ GST` (`Composed.recovery`). The instance's
run then meets (S-timely); (S-clock) is the instance's timing model, read
on the labelling that meets (L-instant) (the two labellings have the same
states and clock). Lemma 3 (`lem:qv:censorship`, `QChorus.proposal_inclusion`)
gives the root in every meta-block a correct validator finalizes, and
Liveness (`Composed.liveness`) puts the slot's meta-block in every correct
log by `T_s + Λ`; an appended meta-block is a finalized one. -/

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

/-- **Censorship resistance of the composed system**
([FixedSchedule.md](../../docs/FixedSchedule.md) §3): under `Δ + Λ ≤ B·τ`
and (L-instant) on timely slots, every slot starting at or after `GST + Λ`
has every correct proposer's root at that proposer in every correct log by
`T_s + Λ`. -/
theorem censorship (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) (hsucc : Coda.ViewsHaveSuccessors view) :
    CensorshipClaim B Δ start₀ τ k c := by
  intro hΔ th cf hparam r hp hli s hs p hpc
  letI := fbOf c
  have hrec := recovery B Δ start₀ τ k c hsucc hΔ th cf hparam r hp s hs
  have hgst : r.gst ≤ c.gate.start_time s := le_trans (le_add_of_nonneg_right (lam_nonneg hΔ)) hs
  obtain ⟨p', x', r'', heq2, hli''⟩ := hli s hgst
    (fun i hi => let ⟨n, hn, _, hpart⟩ := hrec i hi; ⟨n, hn, hpart⟩)
  have ht : Touched r s :=
    let ⟨n, _, _, hpart⟩ := hrec _ hpc
    ⟨n, _, hpc, Or.inl hpart⟩
  obtain ⟨p0, x, r', heq1, hprem⟩ := hp.slots s ht
  have h1 : ∀ k, (x, r'.at' k) = (slotRun p0).at' k := fun k => congrArg (fun R => R.at' k) heq1
  have h2 : ∀ k, (x', r''.at' k) = (slotRun p').at' k := fun k => congrArg (fun R => R.at' k) heq2
  have hx : x = s := by
    have := congrArg Prod.fst (h1 0)
    simp only at this
    rw [this, slotRun_at', tagged]
  have hx' : x' = s := by
    have := congrArg Prod.fst (h2 0)
    simp only at this
    rw [this, slotRun_at', tagged]
  subst x x'
  have hat : ∀ k, r''.at' k = r'.at' k := fun k =>
    congrArg Prod.snd ((h2 k).trans ((slotRun_at'_eq p' p0 k).trans (h1 k).symm))
  have hclk : ∀ k, r''.clk k = r'.clk k := fun k =>
    (congrArg (fun R => R.clk k) heq2).trans ((slotRun_clk_eq p' p0 k).trans
      (congrArg (fun R => R.clk k) heq1).symm)
  have hsc' : QChorus.SClock (fb := fbOf c) r' := hprem.clock
  have hsc : QChorus.SClock (fb := fbOf c) r'' :=
    QChorus.SClock.mk (fb := fbOf c)
      (fun n => by rw [hclk, hat]; exact hsc'.clock_is_now n)
      (fun n d hd h => by
        rw [hclk] at h ⊢
        exact hsc'.stops_at_deadlines n d hd h)
  have hg'' : r''.gst = r.gst := congrArg (fun R => R.gst) heq2
  have hst : QChorus.STimely (fb := fbOf c) Δ r'' := by
    refine ⟨c.gate.start_time s, (cf.schedule.dead s).symm, by rw [hg'']; exact hgst,
      fun i hi => ?_⟩
    obtain ⟨n, hn, -, hpart⟩ := hrec i hi
    obtain ⟨k, hk, hpk⟩ := (slotRun_byTime_iff p' _
      (fun st => (scOf c).participating st i)).mpr ⟨n, hn, hpart⟩
    rw [← h2 k] at hpk
    exact ⟨k, by rw [← congrArg (fun R => R.clk k) heq2] at hk; exact hk, hpk⟩
  obtain ⟨v, hv, ⟨n0, hchunk⟩, hfent⟩ :=
    QChorus.proposal_inclusion (fb := fbOf c) (System.qtheory (c.slotCfg s)) Δ hΔ r'' hst hsc
      hli'' p hpc
  refine ⟨v, hv, ⟨p'.entry n0, fun R => ?_⟩, fun i hi => ?_⟩
  · have := congrArg Prod.snd (h2 n0)
    rw [slotRun_at'] at this
    simp only at this
    rw [← this]
    exact hchunk R
  · obtain ⟨n, xb, hn, happ, -⟩ := liveness B Δ start₀ τ k c hsucc hΔ th cf r hp s i hi
    have hfin := finalized_of_appended hi happ
    rw [← (slotRun_cover p' n).1, ← h2] at hfin
    exact ⟨n, xb, hn, happ, hfent _ i xb hi hfin⟩

end Composed

/-! ## The pinned trust base -/

/--
info: 'Composed.censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.censorship
