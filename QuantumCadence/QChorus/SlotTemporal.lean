import QuantumCadence.QChorus.Compose
import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.Liveness.Bounded

/-! # QChorus.SlotTemporal — `QChorus ⊨ SlotConsensusTemporal`

The temporal level of the slot-consensus contract
([SlotInterfaces.lean](../SlotInterfaces.lean)) for the slot-indexed copies
of Quantum Chorus of [Compose.lean](Compose.lean), over any fallback
consensus with a latency constant (`FallbackConsensusTemporal`,
[Interfaces.lean](../Interfaces.lean)).

* **The admissible runs** (`SlotAdmissible`) are the contract's reading
  (`contractRun`) of a labelled timed run of Quantum Chorus at the slot's
  configuration that meets the premises of the bounded claims
  (`SlotRunPremises`: (N-delivery), (L-eager), (S-clock), and the fallback
  part admissible for the bound). The labels are the witness of how the run
  was scheduled, which a `TimedRun` does not carry.
* **`slot_totality`** is `QChorus.slot_totality` ([Halting.lean](Halting.lean)),
  with `d_tot = 3Δ`.
* **`slot_halting`** is `QChorus.slot_halting`
  ([Liveness/Bounded.lean](Liveness/Bounded.lean)), at the tolerance `d`,
  with `ℓ_slot = 2Δ + d + (4Δ + ℓ_fb)`.
* **The caller conditions** of the contract read the same as those of the
  claims ([Schedule.lean](Schedule.lean)): each is the other at the
  contract's run, by unfolding.

The configuration conditions of the claims (`0 < Δ`, `0 ≤ ℓ_fb`, `0 ≤ d`,
finitely many validators, a correct supermajority, `VectorsExist` and
(S-config) at every slot's configuration, `FbAcceptsInputs`) are arguments
of the instance. -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical

section SlotTemporal

variable {slot node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- **A timed run of Quantum Chorus, read as a run of the slot-consensus
contract** at the configuration assignment `th`: the run's states, tagged
with the slot `x` whose configuration it runs at, its clock and its GST;
the labels forgotten. -/
noncomputable def contractRun (th : slot → QTheory) (x : slot) (r : QRun (th x)) :
    TimedRun (slot × QState) time (slotConsensusSafety th).init (slotConsensusSafety th).trans where
  at' k := (x, r.at' k)
  starts := ⟨r.holds, r.starts⟩
  steps k := ⟨rfl, r.lbl k, r.steps k⟩
  clk := r.clk
  clock_mono := r.clk_mono
  clock_unbounded := r.clk_unbounded
  gst := r.gst

/-- **The premises of a run of one slot's instance**: (N-delivery),
(L-eager), (S-clock), and the fallback consensus's part of the run in `Adm`,
the runs under which it decides within its latency constant
(`FbBoundedAdmissible`). The premises of the bounded claims
([Claims.lean](Claims.lean)). -/
structure SlotRunPremises {th : QTheory} (Δ : time)
    (Adm : TimedRun fbstate time fb.init fb.trans → Prop) (r : QRun th) : Prop where
  /-- (N-delivery). -/
  delivery : NDelivery Δ r
  /-- (L-eager). -/
  eager : LEager r
  /-- (S-clock). -/
  clock : SClock r
  /-- The fallback part is in `Adm`. -/
  fallback : FbBoundedAdmissible Adm r

/-- **`SlotConsensusTemporal.Admissible`**, as Quantum Chorus defines it:
the run is the contract's reading (`contractRun`) of a labelled timed run of
Quantum Chorus at the configuration of its slot that meets
`SlotRunPremises`. -/
def SlotAdmissible (th : slot → QTheory) (Δ : time)
    (Adm : TimedRun fbstate time fb.init fb.trans → Prop)
    (r : TimedRun (slot × QState) time (slotConsensusSafety th).init
      (slotConsensusSafety th).trans) : Prop :=
  ∃ (x : slot) (r' : QRun (th x)), contractRun th x r' = r ∧ SlotRunPremises Δ Adm r'

omit [IsOrderedCancelAddMonoid time] in
/-- A larger set of fallback runs admits more instance runs. -/
theorem SlotAdmissible.mono {th : slot → QTheory} {Δ : time}
    {A A' : TimedRun fbstate time fb.init fb.trans → Prop} (hA : ∀ tr, A tr → A' tr)
    {r : TimedRun (slot × QState) time (slotConsensusSafety th).init
      (slotConsensusSafety th).trans}
    (h : SlotAdmissible th Δ A r) : SlotAdmissible th Δ A' r := by
  obtain ⟨x, r', he, hp⟩ := h
  refine ⟨x, r', he, hp.1, hp.2, hp.3, fun hin => ?_⟩
  obtain ⟨p, hpA⟩ := hp.4 hin
  exact ⟨p, hA _ hpA⟩

/-- **`QChorus ⊨ SlotConsensusTemporal`.** For every assignment `th` of a
configuration to each slot and every fallback consensus with a timed level
`T`, at the tolerance `d` of synchronized participation: the admissible
runs are `SlotAdmissible` over `T.BoundedAdmissible`, the deadline of slot
`x` is its configuration's `D`, `d_tot = 3Δ` and
`ℓ_slot = 2Δ + d + (4Δ + ℓ_fb)`. The fields are `QChorus.slot_totality` and
`QChorus.slot_halting`, read at the contract's run. -/
@[implicit_reducible]
noncomputable def slotConsensusTemporal (th : slot → QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ)
    (d : time) (hΔ : 0 < Δ) (hℓ : 0 ≤ T.ℓ) (hd : 0 ≤ d) (hfin : Finite node)
    (hcq : CorrectQuorumExists (node := node)) (hv : ∀ x, VectorsExist (th x))
    (hacc : FbAcceptsInputs (fb := fb)) (hcfg : ∀ x, SConfig (th x) Δ) :
    @SlotConsensusTemporal slot node val fmb (slot × QState) time _ _
      (fun n => nset.is_byz n) Δ (slotConsensusSafety th) :=
  letI : SlotConsensusSafety slot node val fmb (slot × QState) (fun n => nset.is_byz n) :=
    slotConsensusSafety th
  { Admissible := SlotAdmissible th Δ T.BoundedAdmissible
    deadline := fun x => (th x).t_dead
    d_tot := 3 • Δ
    slot_totality := fun r hadm hnes hpa n h hh hhalt i hi => by
      obtain ⟨x, r', rfl, hp⟩ := hadm
      have hb := slot_totality (th x) Δ hΔ hfin hcq hacc r' hp.delivery hp.eager hp.clock
        (fun m j hj hpart => hnes m j hj hpart)
        (fun j hj => by
          obtain ⟨T', hT', hby⟩ := hpa j hj
          rw [gstLub_iff.mp hT'] at hby
          exact hby)
        h (r'.clk n) hh ⟨n, le_rfl, hhalt⟩ i hi
      exact (TimedRun.byGstBound_iff _ _ _ _).mpr hb
    d_sync := d
    ℓ_slot := 2 • Δ + d + (4 • Δ + T.ℓ)
    slot_halting := fun r hadm hsync t hact i hi => by
      obtain ⟨x, r', rfl, hp⟩ := hadm
      have hb := slot_halting (th x) Δ T.BoundedAdmissible T.ℓ d hΔ hℓ hd hfin hcq (hv x) hacc
        (hcfg x) T.bounded_decision r' hp.delivery hp.eager hp.clock hp.fallback
        (fun m j hj hpart k hk => (TimedRun.byGstBound_iff _ _ _ _).mp (hsync m j hj hpart k hk))
        t hact i hi
      refine ⟨max t r'.gst, max (max t r'.gst) (th x).t_dead, gstLub_iff.mpr rfl,
        gstLub_iff.mpr rfl, ?_⟩
      obtain ⟨m, hm, hhalt⟩ := hb
      exact ⟨m, le_of_le_of_eq hm (by simp only [add_assoc]), hhalt⟩ }

/-- **Quantum Chorus as a full slot-consensus contract**: the join of
`slotConsensusSafety` and `slotConsensusTemporal`, built only by
`slotConsensus_of_temporal`. -/
@[implicit_reducible]
noncomputable def slotConsensusFull (th : slot → QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ)
    (d : time) (hΔ : 0 < Δ) (hℓ : 0 ≤ T.ℓ) (hd : 0 ≤ d) (hfin : Finite node)
    (hcq : CorrectQuorumExists (node := node)) (hv : ∀ x, VectorsExist (th x))
    (hacc : FbAcceptsInputs (fb := fb)) (hcfg : ∀ x, SConfig (th x) Δ) :
    SlotConsensus slot node val fmb (slot × QState) time (fun n => nset.is_byz n) Δ :=
  slotConsensus_of_temporal (slotConsensusSafety th)
    (slotConsensusTemporal th Δ T d hΔ hℓ hd hfin hcq hv hacc hcfg)

/-- The full contract hands back the safety instance. -/
theorem slotConsensusFull_toSafety (th : slot → QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ)
    (d : time) (hΔ : 0 < Δ) (hℓ : 0 ≤ T.ℓ) (hd : 0 ≤ d) (hfin : Finite node)
    (hcq : CorrectQuorumExists (node := node)) (hv : ∀ x, VectorsExist (th x))
    (hacc : FbAcceptsInputs (fb := fb)) (hcfg : ∀ x, SConfig (th x) Δ) :
    (slotConsensusFull th Δ T d hΔ hℓ hd hfin hcq hv hacc hcfg).toSlotConsensusSafety =
      slotConsensusSafety th := rfl

end SlotTemporal

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.slotConsensusTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slotConsensusTemporal

/--
info: 'QChorus.slotConsensusFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slotConsensusFull_toSafety
