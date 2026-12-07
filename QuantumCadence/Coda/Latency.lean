import QuantumCadence.Coda.Liveness.Timed

/-! # Coda.Latency — Coda decides within a constant

Coda's latency constant, `ℓ_fb = (9k + 5)Δ` for the rotation window `k`
([FixedSchedule.md](../../docs/FixedSchedule.md) §6):

* `Coda.bounded_decision : BoundedDecisionClaim Δ k ((9 * k + 5) • Δ) th`
  ([Schedule.lean](Schedule.lean)): in a run admissible for the bound
  (`BoundedAdmissible Δ k`: Coda's premises, (L-rotation) at the window
  `k`, and (T-bounded)), if every correct validator has started by a time
  `t ≥ GST` and none stops by `t + (9k + 5)Δ`, every correct validator has
  decided by `t + (9k + 5)Δ`;
* `Coda.bounded_decision_timed`: the same over the contract's runs, in the
  shape of the statement `BoundedDecision` of §6, so that a field
  `bounded_decision` of `FallbackConsensusTemporal` is this theorem;
  `timedBoundedAdmissible_admissible` is the law relating the two
  admissibilities.

## The proof

`vstar_by` ([Timed.lean](Liveness/Timed.lean)): the paper's `V*` at `t`, the
first view above view 1 that no correct validator enters before `t` and whose
leader is correct, is first entered at a time `τ(V*)` in `[t, t + 9kΔ]`.
Then the three rounds of Lemma 12 (`lem:coda:termination`) in `V*`
(`good_view_decides_by` ([GoodView.lean](Liveness/GoodView.lean))): every
correct validator decides by `τ(V*) + 5Δ ≤ t + (9k + 5)Δ`. Neither step
looks at a state after `t + (9k + 5)Δ`, so stops after that time are
allowed.

## What it rests on

The hypotheses of `Coda.termination` ([Termination.lean](Termination.lean)),
nothing else: finitely many validators and proposers, the honest-quorum
class, an ordered cancellative time with `0 < Δ`,
`EntryVectorsAreMetaBlocks th` and `ViewsHaveSuccessors view`; and, in the
run, `BoundedAdmissible Δ k`, whose (T-bounded) is the one premise beyond
`Admissible` and is a finding about the paper (§6). -/

namespace Coda

open Classical
open QuantumCadence
-- Veil's `TotalOrder` on the clock is the scoped bridge from its linear
-- order ([Timed.lean](../Timed.lean)), as in [Schedule.lean](Schedule.lean).
open scoped QuantumCadence.Timed

section Latency

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}
  {time : Type} [LinearOrder time] [AddCommMonoid time]

/-- **Coda decides within `(9k + 5)Δ`** — `BoundedDecisionClaim` of
[Schedule.lean](Schedule.lean) at the constant `ℓ = (9k + 5)Δ`: in a run
admissible for the bound at the rotation window `k`, if every correct
validator has started by `t ≥ GST` and none has stopped by `t + ℓ`, every
correct validator has decided by `t + ℓ`. Hypotheses on the configuration:
those of `Coda.termination`. -/
theorem bounded_decision [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] [IsOrderedCancelAddMonoid time] {Δ : time}
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    (k : Nat) : BoundedDecisionClaim Δ k ((9 * k + 5) • Δ) th := by
  intro r badm t hgt hstart hnostop
  have h9 : t + (9 * k) • Δ ≤ t + (9 * k + 5) • Δ := t_le hΔ.le _ (by omega)
  obtain ⟨V, m, hvs, hm, htm, hcm⟩ := vstar_by hΔ hmb hsucc badm.admissible badm.bounded
    badm.rotation hgt
    (fun i hi => by
      obtain ⟨n, x, hc, hs⟩ := hstart i hi
      exact ⟨n, hc, _, startedWith_entered (r.reachable n) hs⟩)
    (fun i hi n hc => hnostop i hi n (le_trans hc h9))
  have h5 : r.clk m + 5 • Δ ≤ t + (9 * k + 5) • Δ :=
    le_of_le_of_eq (add_le_add hcm le_rfl) (by rw [add_assoc, ← add_nsmul])
  have hV0 : V ≠ vord.zero := fun h => vlt_irrefl vord.zero (by
    have := hvs.1.1
    rwa [h] at this)
  intro i hi
  obtain ⟨n, y, hc, hy⟩ := good_view_decides_by hΔ hsucc badm.admissible
    (fun i hi n hc => hnostop i hi n (le_trans hc h5)) hm hV0 (le_trans hgt htm) hvs.1.2.2
    (fun i hi => by
      obtain ⟨n, x, hc, hs⟩ := hstart i hi
      exact ⟨n, le_trans hc htm, _, startedWith_entered (r.reachable n) hs⟩) i hi
  exact ⟨n, y, le_trans hc h5, hy⟩

/-- **A run admissible for the bound is admissible**: `TimedBoundedAdmissible`
implies `TimedAdmissible`, through the same labelling. The law
`boundedAdmissible_admissible` of the contract's temporal level
([FixedSchedule.md](../../docs/FixedSchedule.md) §6). -/
theorem timedBoundedAdmissible_admissible {Δ : time} {k : Nat} (tr : TimedCodaRun th time)
    (h : TimedBoundedAdmissible Δ k tr) : TimedAdmissible Δ tr := by
  obtain ⟨r, hat, hclk, hg, hadm⟩ := h
  exact ⟨r, hat, hclk, hg, hadm.admissible⟩

/-- **Coda decides within `(9k + 5)Δ`, on the contract's runs**:
`bounded_decision` for a run as `FallbackConsensusTemporal` sees it (states,
clock and GST, no labels), admissible for the bound in the sense of
`TimedBoundedAdmissible`, in the shape of the statement `BoundedDecision` of
[FixedSchedule.md](../../docs/FixedSchedule.md) §6: if every correct
validator has input by `t ≥ GST` and none has stopped by `t + ℓ`, every
correct validator has decided by `t + ℓ`, at `ℓ = (9k + 5)Δ`. -/
theorem bounded_decision_timed [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] [IsOrderedCancelAddMonoid time] {Δ : time}
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    (k : Nat) (tr : TimedCodaRun th time) (adm : TimedBoundedAdmissible Δ k tr) (t : time)
    (hgst : TotalOrder.le tr.gst t)
    (hin : ∀ p, ¬ nset.is_byz p = true → tr.byTime t (fun st => ∃ x, StartedWith st p x))
    (hnostop : ∀ p, ¬ nset.is_byz p = true → ∀ n,
      TotalOrder.le (tr.clk n) (t + (9 * k + 5) • Δ) → ¬ HasStopped (tr.at' n) p) :
    ∀ p, ¬ nset.is_byz p = true →
      tr.byTime (t + (9 * k + 5) • Δ) (fun st => ∃ y, HasDecided st p y) := by
  obtain ⟨r, hat, hclk, hg, hadm⟩ := adm
  intro p hp
  obtain ⟨n, y, hn, h⟩ := bounded_decision hΔ hmb hsucc k r hadm t (hg ▸ hgst)
    (fun q hq => by
      obtain ⟨n, hn, x, h⟩ := hin q hq
      exact ⟨n, x, hclk n ▸ hn, hat n ▸ h⟩)
    (fun q hq n hle => by
      rw [← hat n]
      exact hnostop q hq n (hclk n ▸ hle))
    p hp
  exact ⟨n, (hclk n).symm ▸ hn, y, (hat n).symm ▸ h⟩

end Latency

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.bounded_decision

/--
info: 'Coda.timedBoundedAdmissible_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.timedBoundedAdmissible_admissible

/--
info: 'Coda.bounded_decision_timed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.bounded_decision_timed
