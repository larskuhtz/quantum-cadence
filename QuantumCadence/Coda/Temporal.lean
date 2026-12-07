import QuantumCadence.Coda.Compose
import QuantumCadence.Coda.Termination
import QuantumCadence.Coda.UnanimousFast
import QuantumCadence.Coda.Latency

/-! # Coda.Temporal — Coda meets the whole fallback-consensus contract

The fallback-consensus contract ([Interfaces.lean](../Interfaces.lean)) has
two levels: the state-level fragment `FallbackConsensusSafety`, which Coda
meets by `Coda.fallbackConsensusSafety` ([Compose.lean](Compose.lean)), and
the timed level `FallbackConsensusTemporal`, which this file instantiates
for Coda. Together they give `Coda.fallbackConsensusFull`, Coda as an
instance of the full contract `FallbackConsensus`: the "Byzantine agreement
with per-proposer strong unanimity" of Step 6 of Section 4.1
(`sec:qv:description`), as Section 5.2 (`sec:coda:model`) restates it for
Coda.

## The timed level

* **`Admissible`** is `TimedAdmissible Δ` ([Schedule.lean](Schedule.lean)):
  the run, which carries states, a clock and a GST but no labels, has a
  labelling under which it meets Coda's timing premises (message delivery
  after GST, eager rules, no crashes after GST, punctual timers, leader
  rotation). `fallbackConsensusTemporal_admissible_iff` states it.
* **`termination`** is `Coda.eventual_termination_timed`
  ([Termination.lean](Termination.lean)), Lemma 12
  (`lem:coda:termination`) in its untimed form.
* **`unanimous_fast`** is `Coda.unanimous_fast`
  ([UnanimousFast.lean](UnanimousFast.lean)), the two-delay decision of the
  leaderless view (Section 5 (`sec:fallback-implementation`)) with the
  condition on stopping that the proof of Lemma 8 (`lem:qv:acc-f`)
  supplies. That theorem is stated over labelled runs; here it is read on
  the contract's runs through the labelling `TimedAdmissible` provides,
  which has the same states, clock and GST.
* **`ℓ`** is `(9k + 5)Δ`, **`BoundedAdmissible`** is
  `TimedBoundedAdmissible Δ k` ([Schedule.lean](Schedule.lean)):
  admissible, with the rotation window `k` named and (T-bounded); the law
  `boundedAdmissible_admissible` is `Coda.timedBoundedAdmissible_admissible`,
  and **`bounded_decision`** is `Coda.bounded_decision_timed`
  ([Latency.lean](Latency.lean)). The window `k` is a parameter of the
  instance: the constant contains it.

## What the instance rests on

Exactly the hypotheses of those theorems, and nothing else:

* finitely many validators (`Fintype node`) and proposers
  (`Fintype proposer`);
* the honest-quorum class `ByzNodeSetHonestQuorum`;
* a time that is a linearly ordered, ordered cancellative additive monoid
  (`LinearOrder`, `AddCommMonoid`, `IsOrderedCancelAddMonoid`), and a
  positive delay bound, `0 < Δ`;
* `EntryVectorsAreMetaBlocks th`: every choice of an entry per proposer is
  the entry vector of some meta-block
  ([Views.lean](Liveness/Views.lean));
* `ViewsHaveSuccessors view`: every view has an immediate successor
  ([Views.lean](Liveness/Views.lean)).

## The full instance is only the join

`Coda.fallbackConsensusFull` is `fallbackConsensus_of_temporal` applied to
the proven safety fragment and the timed level above, that is
`{ safetyInstance, temporalInstance with }`; nothing is restated.
`Coda.fallbackConsensusFull_toSafety` checks, by `rfl`, that it hands back
exactly the proven fragment `Coda.fallbackConsensusSafety th`. -/

-- No `open Veil`: the DSL's scoped keywords collide with field names
-- ([CLAUDE.md](../../CLAUDE.md), "Hard rules").

namespace Coda

open Classical
open QuantumCadence
-- Veil's `TotalOrder` on the clock is the scoped bridge from its linear
-- order ([Timed.lean](../Timed.lean)), as in [Schedule.lean](Schedule.lean).
open scoped QuantumCadence.Timed

section Temporal

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {time : Type} [LinearOrder time] [AddCommMonoid time]

/-- **The two-delay decision on the contract's runs.** `Coda.unanimous_fast`
read on a run as the contract sees it (states, clock and GST, no labels),
admissible in the sense of `TimedAdmissible`, and in the contract's
spelling: if every correct validator inputs the same meta-block `x` at one
time `t ≥ GST` (it has input `x` by `t`, and nothing at any earlier time),
and no correct validator has stopped by `t + Δ`, then every correct
validator has decided or stopped by `t + 2Δ`. -/
theorem unanimous_fast_timed [Fintype node] [ByzNodeSetHonestQuorum node nodeset nset]
    [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (th : Coda.Theory node nodeset proposer entry mb view)
    (tr : TimedCodaRun th time) (adm : TimedAdmissible Δ tr) (x : mb) (t : time)
    (hgst : TotalOrder.le tr.gst t)
    (hin : ∀ p, ¬ nset.is_byz p = true → tr.byTime t (fun st => StartedWith st p x))
    (hnoearly : ∀ p, ¬ nset.is_byz p = true → ∀ n y,
      ¬ TotalOrder.le t (tr.clk n) → ¬ StartedWith (tr.at' n) p y)
    (hnostop : ∀ p, ¬ nset.is_byz p = true → ∀ n,
      TotalOrder.le (tr.clk n) (t + Δ) → ¬ HasStopped (tr.at' n) p) :
    ∀ p, ¬ nset.is_byz p = true →
      tr.byTime (t + Δ + Δ) (fun st => (∃ y, HasDecided st p y) ∨ HasStopped st p) := by
  obtain ⟨r, hat, hclk, hg, hadm⟩ := adm
  intro p hp
  obtain ⟨n, hn, h⟩ := unanimous_fast hΔ th r hadm x t (hg ▸ hgst)
    (fun q hq => by
      obtain ⟨n, hn, h⟩ := hin q hq
      exact ⟨n, hclk n ▸ hn, hat n ▸ h⟩)
    (fun q hq n y hlt => by
      rw [← hat n]
      exact hnoearly q hq n y (hclk n ▸ hlt))
    (fun q hq n hle => by
      rw [← hat n]
      exact hnostop q hq n (hclk n ▸ hle))
    p hp
  exact ⟨n, (hclk n).symm ▸ hn, (hat n).symm ▸ h⟩

/-- **`Coda ⊨ FallbackConsensusTemporal`** — Coda's timed level of the
fallback-consensus contract, at the delay bound `Δ`, over the proven safety
fragment `Coda.fallbackConsensusSafety th`.

* Its admissible runs are those with a labelling that meets Coda's timing
  premises (`TimedAdmissible Δ`).
* **Termination** — if every correct validator inputs and none stops, every
  correct validator eventually decides — is `eventual_termination_timed`.
* **The two-delay decision** — unanimous inputs at one time `t ≥ GST`, no
  stop by `t + Δ`: every correct validator decided or stopped by `t + 2Δ` —
  is `unanimous_fast_timed`.
* **The latency constant** is `ℓ = (9k + 5)Δ` at the rotation window `k`;
  the runs admissible for the bound are `TimedBoundedAdmissible Δ k`, which
  are admissible (`timedBoundedAdmissible_admissible`); **bounded
  decision** — inputs by `t ≥ GST`, no stop by `t + ℓ`: every correct
  validator decided by `t + ℓ` — is `bounded_decision_timed`.

The hypotheses are those theorems' and no others: finitely many
validators and proposers, the honest-quorum class, an ordered cancellative
time with `0 < Δ`, every entry vector a meta-block (`hmb`), and every view
with an immediate successor (`hsucc`). -/
@[implicit_reducible]
noncomputable def fallbackConsensusTemporal [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] [IsOrderedCancelAddMonoid time]
    (th : Coda.Theory node nodeset proposer entry mb view) {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view) (k : Nat) :
    @FallbackConsensusTemporal node proposer entry mb
      (ModelState node nodeset proposer entry mb view) time _ _ (fun n => nset.is_byz n) Δ
      (fallbackConsensusSafety th) :=
  letI : FallbackConsensusSafety node proposer entry mb
      (ModelState node nodeset proposer entry mb view) (fun n => nset.is_byz n) :=
    fallbackConsensusSafety th
  { Admissible := TimedAdmissible Δ
    termination := fun tr adm hin hnostop =>
      eventual_termination_timed hΔ hmb hsucc tr adm hin hnostop
    unanimous_fast := fun tr adm x t hgst hin hnoearly hnostop =>
      unanimous_fast_timed hΔ th tr adm x t hgst hin hnoearly hnostop
    ℓ := (9 * k + 5) • Δ
    BoundedAdmissible := TimedBoundedAdmissible Δ k
    boundedAdmissible_admissible := timedBoundedAdmissible_admissible
    bounded_decision := fun tr adm t hgst hin hnostop =>
      bounded_decision_timed hΔ hmb hsucc k tr adm t hgst hin hnostop }

/-- **What the admissible runs of Coda's timed level are**: exactly the
runs with a labelling that meets Coda's timing premises,
`TimedAdmissible Δ` ([Schedule.lean](Schedule.lean)). -/
theorem fallbackConsensusTemporal_admissible_iff [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] [IsOrderedCancelAddMonoid time]
    (th : Coda.Theory node nodeset proposer entry mb view) {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view) (k : Nat)
    (tr : TimedCodaRun th time) :
    (fallbackConsensusTemporal th hΔ hmb hsucc k).Admissible tr ↔ TimedAdmissible Δ tr :=
  Iff.rfl

/-- **Coda's latency constant, and the runs it is promised in**: at the
rotation window `k`, `ℓ = (9k + 5)Δ`, and the runs admissible for the bound
are exactly the runs with a labelling that meets Coda's timing premises,
(L-rotation) at `k` and (T-bounded), `TimedBoundedAdmissible Δ k`
([Schedule.lean](Schedule.lean)). -/
theorem fallbackConsensusTemporal_bound [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] [IsOrderedCancelAddMonoid time]
    (th : Coda.Theory node nodeset proposer entry mb view) {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view) (k : Nat) :
    (fallbackConsensusTemporal th hΔ hmb hsucc k).ℓ = (9 * k + 5) • Δ ∧
      ∀ tr : TimedCodaRun th time,
        (fallbackConsensusTemporal th hΔ hmb hsucc k).BoundedAdmissible tr ↔
          TimedBoundedAdmissible Δ k tr :=
  ⟨rfl, fun _ => Iff.rfl⟩

/-- **`Coda ⊨ FallbackConsensus`** — Coda meets the full fallback-consensus
contract, at the delay bound `Δ`, under the hypotheses of
`fallbackConsensusTemporal`. Built only as the join
`fallbackConsensus_of_temporal` of the proven safety fragment and the timed
level, `{ safetyInstance, temporalInstance with }`. -/
@[implicit_reducible]
noncomputable def fallbackConsensusFull [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] [IsOrderedCancelAddMonoid time]
    (th : Coda.Theory node nodeset proposer entry mb view) {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view) (k : Nat) :
    FallbackConsensus node proposer entry mb
      (ModelState node nodeset proposer entry mb view) time (fun n => nset.is_byz n) Δ :=
  fallbackConsensus_of_temporal (fallbackConsensusSafety th)
    (fallbackConsensusTemporal th hΔ hmb hsucc k)

/-- **The full instance hands back exactly the proven safety fragment**:
its state-level part is `Coda.fallbackConsensusSafety th`, by definition. -/
theorem fallbackConsensusFull_toSafety [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] [IsOrderedCancelAddMonoid time]
    (th : Coda.Theory node nodeset proposer entry mb view) {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view) (k : Nat) :
    (fallbackConsensusFull th hΔ hmb hsucc k).toFallbackConsensusSafety =
      fallbackConsensusSafety th :=
  rfl

end Temporal

end Coda

/-! ## The pinned trust base

The timed level and the full instance rest on the standard Lean trio and
nothing else: no `sorryAx`, no trusted solver step. -/

/--
info: 'Coda.fallbackConsensusTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusTemporal

/--
info: 'Coda.fallbackConsensusFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusFull

/--
info: 'Coda.fallbackConsensusTemporal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.fallbackConsensusTemporal_bound
