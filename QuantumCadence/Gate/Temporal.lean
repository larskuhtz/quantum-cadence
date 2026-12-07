import QuantumCadence.Gate.EagerRun
import QuantumCadence.Gate.Boundedness

/-! # Gate.Temporal — the `OrchestratorTemporal` instance, and the full `Orchestrator`

The temporal level of the orchestrator contract
([SlotInterfaces.lean](../SlotInterfaces.lean)), instantiated over the
fragment the gate proves, `gateSafety th` ([Schedule.lean](Schedule.lean),
which is `orchestratorSafety th` of [Compose.lean](Compose.lean) at numbered
slots), and joined with the fragment into the full contract.

Each class field and what proves it:

* **`Admissible`** is `Gate.Admissible`: the run is the contract's reading
  (`contractRun`) of a labelled timed run of the gate that satisfies
  `Sync`, the claims' run premises by their own names: (L-eager) and
  (S-clock) ([Schedule.lean](Schedule.lean));
* **`admissible_exists`** is the eager run (`Gate.admissible_exists`,
  [EagerRun.lean](EagerRun.lean)): every correct validator opens each slot at
  its starting time and completes it at once;
* **`clock_agrees`** is (S-clock)'s first field (`Gate.clock_agrees`);
* **`caller_d_tot`**, **`caller_Δ`** and **`caller_Λ`** are the constants
  `d`, `Δ` and `Λ` the claims assume (R-tot) and (R-fin) at;
* **`totality`** follows from `Gate.totality_eventual`
  ([Induction.lean](Induction.lean)): an opening reaches every correct
  validator by `max(t, GST) + d`, so in particular eventually;
* **`bound`** is the gate's width `B` and **`boundedness`** is
  `Gate.boundedness` ([Boundedness.lean](Boundedness.lean));
* **`recovery_time`** is `Λ` and **`recovery`** is `Gate.recovery`
  ([Induction.lean](Induction.lean));
* **`OrchestratorWithTotality`**: `d_tot` is `d`, and `totality` is
  `Gate.totality`.

`gateFull` joins the fragment and the temporal level through
`orchestrator_of_temporal`, and `gateFull_toSafety` checks by `rfl` that the
join hands back exactly `gateSafety th`.

What does not fit a field stays a theorem of its own: completion of every
slot by `T_s + Λ` (`Gate.completion`) and the opening bound for every slot
(`Gate.opened_by`) are stronger than `recovery`, and the contract has no
field for either.

## What the instance is proven from

Nothing is assumed of the protocol. The hypotheses are the claims'
configuration premises, each by its name in [Schedule.lean](Schedule.lean),
the constants' signs, the parameter assumption, and the time theory:

* **numbered slots** (`natSlotOrder`);
* **the configuration**: the gate is `B ≥ 1` slots wide (`GateWidth`),
  starting times `τ ≥ 0` apart (`StartTimes`), the run not beginning after
  slot 1 starts (`GenesisBeforeStart`), and unbounded starting times
  (`StartsUnbounded`), which only `admissible_exists` uses;
* **the constants**: `0 ≤ d`, `0 ≤ Λ`, and the one parameter assumption
  `Δ + Λ ≤ B • τ`;
* finitely many validators, and a linearly ordered time with an ordered
  addition and no last instant.

`StartsUnbounded` holds outright over an Archimedean time once `τ > 0` and
slot 1 starts at or after `0` (`Gate.startsUnbounded_of_startTimes`);
`gateFullArch` is the full contract with it discharged. -/

namespace Gate

open QuantumCadence
open Classical
open scoped QuantumCadence.Timed

attribute [local instance] natSlotOrder

section Instance

variable {node nodeset : Type} [Inhabited node] [Inhabited nodeset] [nset : ByzNodeSet node nodeset]
  [Fintype node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time] [IsOrderedAddMonoid time]
  [NoMaxOrder time]

/-- **`Gate ⊨ OrchestratorTemporal`**, at numbered slots. Every
field is proven, none is weakened:

* `Admissible` is `Gate.Admissible`, the claims' run premises by
  name;
* `admissible_exists` from the eager run;
* `clock_agrees` from (S-clock);
* `caller_d_tot`, `caller_Δ` and `caller_Λ` are `d`, `Δ` and `Λ`;
* `totality` from `Gate.totality_eventual`;
* `bound` is `B` and `boundedness` is `Gate.boundedness`;
* `recovery_time` is `Λ` and `recovery` is `Gate.recovery`.

Proven from the configuration premises, each by its name: the gate's width
(`hB`, `hB1`), τ-spaced starting times (`hτ`, `hstart`), the run not
beginning after slot 1 starts (`hgen`), unbounded starting times (`hunb`),
`0 ≤ d` (`hd`), `0 ≤ Λ` (`hΛ`), and the parameter assumption (`hparam`). -/
@[implicit_reducible]
noncomputable def gateTemporal (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    OrchestratorTemporal node ℕ (GState node nodeset time) time (fun n => nset.is_byz n) (S := gateSafety th) :=
  OrchestratorTemporal.mk (S := gateSafety th)
    (Admissible := Admissible th)
    (admissible_exists := admissible_exists hB hB1 (hstart.monotone hτ) hgen hunb)
    (clock_agrees := clock_agrees)
    (caller_d_tot := d)
    (caller_Δ := Δ)
    (caller_Λ := Λ)
    (totality := fun r hadm hcall i j s hi hj => by
      obtain ⟨r', rfl, hsync⟩ := hadm
      exact totality_eventual B d th hB hB1 hd r' hsync hcall i j s hi hj)
    (bound := B)
    (boundedness := boundedness B th hB)
    (recovery_time := Λ)
    (recovery := fun r hadm hcall hfin s hs i hi => by
      obtain ⟨r', rfl, hsync⟩ := hadm
      exact recovery B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hparam
        r' hsync hcall hfin s hs i hi)

/-- **`Gate ⊨ OrchestratorWithTotality`**: the `d_tot` form of
Totality, over the same `Admissible`. `d_tot` is `d`, and `totality` is
`Gate.totality`: once a correct validator has opened a slot at
`t`, every correct validator opens it by `max(t, GST) + d`. -/
@[implicit_reducible]
noncomputable def gateWithTotality (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    OrchestratorWithTotality node ℕ (GState node nodeset time) time (fun n => nset.is_byz n)
      (S := gateSafety th)
      (T := gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam) :=
  OrchestratorWithTotality.mk (S := gateSafety th)
    (T := gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam)
    (d_tot := d)
    (totality := fun r hadm hcall s => by
      obtain ⟨r', rfl, hsync⟩ := hadm
      exact totality B d th hB hB1 hd r' hsync hcall s)

/-- **`Gate ⊨ Orchestrator`**: the full contract, the proven
fragment and the proven temporal level joined by
`orchestrator_of_temporal`. -/
@[implicit_reducible]
noncomputable def gateFull (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    Orchestrator node ℕ (GState node nodeset time) time (fun n => nset.is_byz n) :=
  orchestrator_of_temporal (gateSafety th)
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam)

/-- The join hands back exactly the proven fragment. -/
theorem gateFull_toSafety (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateFull B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam).toOrchestratorSafety =
      gateSafety th := rfl

/-- **`𝓑`, pinned**: the boundedness bound is the gate's width `B` -/
theorem gateTemporal_bound (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam).bound = B :=
  rfl

/-- **`𝓡`, pinned**: the recovery time is `Λ` -/
theorem gateTemporal_recovery_time (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam).recovery_time = Λ :=
  rfl

/-- **The caller's constants, pinned**: (R-tot) is assumed at `d`, and
(R-fin) at `d`, `Δ` and `Λ`. -/
theorem gateTemporal_caller (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam).caller_d_tot = d ∧
      (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam).caller_Δ = Δ ∧
      (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam).caller_Λ = Λ :=
  ⟨rfl, rfl, rfl⟩

/-- **`d_tot`, pinned**: the orchestrator's totality latency is `d`, the
tolerance (R-tot) grants. -/
theorem gateWithTotality_d_tot (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateWithTotality B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ hstart hgen hunb hparam).d_tot = d :=
  rfl

end Instance

section Arch

variable {node nodeset : Type} [Inhabited node] [Inhabited nodeset] [nset : ByzNodeSet node nodeset]
  [Fintype node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time] [IsOrderedAddMonoid time]
  [NoMaxOrder time]
  [Archimedean time]

/-- **`Gate ⊨ Orchestrator` over an Archimedean time**: the full
contract with `StartsUnbounded` discharged
(`Gate.startsUnbounded_of_startTimes`), for starting times `τ > 0`
apart with slot 1 starting at or after `0`. What stays with the caller: the
gate's width, the τ-spaced starting times, the run not beginning after slot
1 starts, `0 ≤ d`, `0 ≤ Λ`, and the parameter assumption. -/
@[implicit_reducible]
noncomputable def gateFullArch (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (h0 : 0 ≤ start₀)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hparam : Δ + Λ ≤ B • τ) :
    Orchestrator node ℕ (GState node nodeset time) time (fun n => nset.is_byz n) :=
  gateFull B d Δ Λ start₀ τ th hB hB1 hd hΛ hτ.le hstart hgen
    (startsUnbounded_of_startTimes hstart hτ h0) hparam

end Arch

end Gate

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. Every hypothesis of
the instances enters as an argument, never as an axiom. -/

/--
info: 'Gate.gateTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateTemporal

/--
info: 'Gate.gateWithTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateWithTotality

/--
info: 'Gate.gateFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateFull

/--
info: 'Gate.gateFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateFull_toSafety

/--
info: 'Gate.gateTemporal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateTemporal_bound

/--
info: 'Gate.gateTemporal_recovery_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateTemporal_recovery_time

/--
info: 'Gate.gateTemporal_caller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateTemporal_caller

/--
info: 'Gate.gateWithTotality_d_tot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateWithTotality_d_tot

/--
info: 'Gate.gateFullArch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.gateFullArch
