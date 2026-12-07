import QuantumCadence.Glue.Log
import QuantumCadence.Gate.Compose
import QuantumCadence.Gate.Schedule
import QuantumCadence.Gate.Actions
import QuantumCadence.QChorus.Compose
import QuantumCadence.System

/-! # Composed.System — the glue at the gate, Quantum Chorus and Coda

The glue ([Glue.lean](../Glue.lean)) is verified against the contracts
`OrchestratorSafety` and `SlotConsensusSafety`
([SlotInterfaces.lean](../SlotInterfaces.lean)) as class constraints: its
properties hold for every orchestrator and every slot consensus that meet
them. The gate meets the first (`Gate.orchestratorSafety`,
[Gate/Compose.lean](../Gate/Compose.lean)); Quantum Chorus, one copy per
slot, meets the second over any fallback consensus
(`QChorus.slotConsensusSafety`, [QChorus/Compose.lean](../QChorus/Compose.lean));
and Coda meets the fallback consensus's contract
(`Coda.fallbackConsensusSafety`, used through `System.fbOf`,
[System.lean](../System.lean)). This file plugs them in. Its theorems speak
about the composed system — the glue running the gate's transition system
and one Quantum Chorus per slot, each running Coda's — and carry **no
contract hypothesis**.

## How to read it

* **The configuration** (`Config`) is what an execution fixes: the gate's
  configuration (the slots' starting times, the gate relation, the clock's
  initial value), and for every slot its proposers and its three times `D`,
  `D + Δ`, `D + 2Δ`; the verdict of the decode/re-encode check on roots and
  Coda's leader schedule, which are the same for every slot. Slot `s`'s
  instance of Quantum Chorus runs at `c.slotCfg s`, a configuration of
  [System.lean](../System.lean).
* **Who is Byzantine.** The gate, Quantum Chorus and Coda are all stated
  against `fun n => nset.is_byz n` of one quorum system `nset`, so the
  instances are literally the ones the glue's constraints ask for; no
  transport between fault models is needed.
* **A reachable state** (`Reachable c th st`) is a state of an execution of
  the composed system from an initial state, at the configuration `c` and a
  configuration `th` of the glue (who proposes in which slot, the initial
  states). Reachability includes the models' assumptions on their
  configurations, so every theorem below has `Reachable c th st` as its only
  hypothesis besides the antecedent of its statement. `exists_reachable`
  shows that a reachable state exists at every configuration whose slots
  meet `System.Config.Valid`, so none of them is vacuous for lack of one.

## What is proven

* `system_positional_log_safety` — the logs of two correct validators agree
  at every position both have;
* `system_log_gapless` — a correct validator's log has an entry for slot
  `s` only if it has one for every smaller slot;
* `bounded_concurrency_state` — a correct validator has opened a slot only
  if it has halted in every slot behind it, the slots up to `s − B` for a
  gate `B` slots wide (`bounded_concurrency_state_nat`). With the glue's
  `bounded_concurrency_interval` (an instance a correct validator
  participates in and has not halted in is opened and not completed), the
  instances it runs are among the `B` largest opened slots.

The one composition claim this file does not make is that running the gate
and the instances *implements* the glue's internal steps (a refinement of
traces): here the glue's `orch_step` and `sc_step` are the modules' own
internal transitions, and the handlers give their inputs through the
modules' own input transitions. Each instance and the gate keep their own
clock (`now`); the timed layer of the composed system (stage X2 of
[FixedSchedule.md](../../docs/FixedSchedule.md) §9) relates them. -/

-- No `open Veil`: the DSL's scoped keywords may collide with contract field
-- names (CLAUDE.md, "Tool rules").

namespace Composed

open QuantumCadence
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

/-! ## The configuration -/

section Config

variable {node nodeset slot proposer root time view : Type}

/-- **The configuration of the composed system**: what is fixed per
execution. The proposers and the three times of Quantum Chorus are per
slot; the decode/re-encode verdict and Coda's leader schedule are shared by
every slot. -/
structure Config (node nodeset slot proposer root time view : Type) where
  /-- The gate's configuration: the slots' starting times, the gate relation
      `behind`, the clock's initial value. -/
  gate : Gate.Theory node nodeset slot time
  /-- The validator that is proposer `p` of slot `s`. -/
  pnode : slot → proposer → node
  /-- The verdict of the decode/re-encode check on a Merkle root. -/
  goodRoot : root → Bool
  /-- The deadline `D` of slot `s`. -/
  t_dead : slot → time
  /-- `D + Δ` of slot `s`. -/
  t_path : slot → time
  /-- `D + 2Δ` of slot `s`. -/
  t_adopt : slot → time
  /-- `leader V l`: `l` is the leader of Coda's view `V`. -/
  leader : view → node → Bool

/-- Slot `s`'s configuration of Quantum Chorus over Coda. -/
def Config.slotCfg (c : Config node nodeset slot proposer root time view) (s : slot) :
    System.Config node nodeset proposer root time view :=
  ⟨c.pnode s, c.goodRoot, c.t_dead s, c.t_path s, c.t_adopt s, c.leader⟩

end Config

section System

variable {node nodeset slot proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposer] [Inhabited time]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [slot_ord : TotalOrder slot] [LinearOrder time] [vord : TotalOrderWithMinimum view]

/-- The states of the orchestrator: the gate's. -/
abbrev OState (node nodeset slot time : Type) :=
  Gate.State (Gate.FieldAbstractType node nodeset slot time)

/-- The states of a slot's instance: a slot and a state of Quantum Chorus
over Coda. -/
abbrev SCState (node nodeset slot proposer root time view : Type) :=
  slot × System.State node nodeset proposer root time view

/-- Coda as the fallback consensus of every slot's instance. It depends on
the leader schedule only, which every slot shares. -/
noncomputable abbrev fbOf (c : Config node nodeset slot proposer root time view) :=
  System.fbOf (c.slotCfg default)

/-- The gate as the orchestrator. -/
noncomputable abbrev orchOf (c : Config node nodeset slot proposer root time view) :
    OrchestratorSafety node slot (OState node nodeset slot time) time (fun n => nset.is_byz n) :=
  Gate.orchestratorSafety c.gate

/-- Quantum Chorus over Coda, one copy per slot, as the slot consensus. -/
noncomputable abbrev scOf (c : Config node nodeset slot proposer root time view) :
    SlotConsensusSafety slot node (Val root) (Block proposer root)
      (SCState node nodeset slot proposer root time view) (fun n => nset.is_byz n) :=
  QChorus.slotConsensusSafety (fb := fbOf c) (fun s => System.qtheory (c.slotCfg s))

/-- A configuration of the glue at these sorts: who proposes in which slot,
and the initial states. -/
abbrev GTheory (node nodeset slot proposer root time view : Type) :=
  Glue.Theory node nodeset slot (Val root) (Block proposer root) time
    (OState node nodeset slot time) (SCState node nodeset slot proposer root time view)

/-- A state of the composed system: a state of the glue whose orchestrator
is the gate and whose slot instances are Quantum Chorus over Coda. -/
abbrev State (node nodeset slot proposer root time view : Type) :=
  Glue.State (Glue.FieldAbstractType node nodeset slot (Val root) (Block proposer root) time
    (OState node nodeset slot time) (SCState node nodeset slot proposer root time view))

/-- **The composed system**: the glue with its two constraints filled by the
gate and by Quantum Chorus over Coda. -/
noncomputable abbrev rts (c : Config node nodeset slot proposer root time view) :=
  Glue.relationalTransitionSystem node nodeset slot (Val root) (Block proposer root) time
    (OState node nodeset slot time) (SCState node nodeset slot proposer root time view)
    (orch := orchOf c) (sc := scOf c)

/-- **A reachable state of the composed system** at configuration `c` and
glue configuration `th`. -/
abbrev Reachable (c : Config node nodeset slot proposer root time view)
    (th : GTheory node nodeset slot proposer root time view)
    (st : State node nodeset slot proposer root time view) : Prop :=
  (rts c).reachable th st

variable {c : Config node nodeset slot proposer root time view}
  {th : GTheory node nodeset slot proposer root time view}
  {st : State node nodeset slot proposer root time view}

/-! ## Safety of logs -/

/-- **Logs agree position by position**: in every reachable state of the
composed system, two correct validators' logs have the same entry — the same
slot and the same meta-block — at every position both have. A log is the
list of a validator's appended meta-blocks in slot order (`Glue.IsLog`). -/
theorem system_positional_log_safety (hr : Reachable c th st) {i j : node}
    (hi : QChorus.Correct i) (hj : QChorus.Correct j)
    {Li Lj : List (slot × Block proposer root)}
    (hLi : Glue.IsLog st i Li) (hLj : Glue.IsLog st j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ :=
  Glue.positional_log_safety (orch := orchOf c) (sc := scOf c) hr hi hj hLi hLj

/--
info: 'Composed.system_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_positional_log_safety

/-- **A log has no gap**: in every reachable state of the composed system, a
correct validator whose log has an entry for slot `s` has one for every
smaller slot. -/
theorem system_log_gapless (hr : Reachable c th st) {i : node} (hi : QChorus.Correct i)
    {s s' : slot} {x : Block proposer root} (hx : Glue.AppendedIn st i s x)
    (hlt : TotalOrder.le s' s ∧ s' ≠ s) : ∃ y, Glue.AppendedIn st i s' y :=
  Glue.reachable_log_gapless (orch := orchOf c) (sc := scOf c) hr i s s' x ⟨hi, hx, hlt.1, hlt.2⟩

/--
info: 'Composed.system_log_gapless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_log_gapless

/-- **A log exists**: in every reachable state of the composed system, a
correct validator's appended meta-blocks form a log (`Glue.IsLog`), so the
two theorems above are about a list that exists. -/
theorem system_exists_log (hr : Reachable c th st) {i : node} (hi : QChorus.Correct i) :
    ∃ L, Glue.IsLog st i L :=
  Glue.exists_log (orch := orchOf c) (sc := scOf c) hr i hi

/--
info: 'Composed.system_exists_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.system_exists_log

/-! ## Bounded concurrency -/

/-- `i` has halted in slot `s`'s instance of Quantum Chorus. -/
abbrev HaltedIn (st : State node nodeset slot proposer root time view) (i : node) (s : slot) :
    Prop :=
  QChorus.Halted (st.sc_state s).2 i

/-- **The gate's invariant, read through the glue**: in every reachable
state of the composed system, a correct validator that has opened slot `s`
has halted in every slot behind `s`. -/
theorem bounded_concurrency_state (hr : Reachable c th st) {i : node} (hi : QChorus.Correct i)
    {s s0 : slot} (hop : Gate.Opened st.os i s) (hb : c.gate.behind s0 s = true) :
    HaltedIn st i s0 := by
  have hgr : (Gate.relationalTransitionSystem node nodeset slot time).reachable c.gate st.os :=
    Glue.reachable_orch_reachable (orch := orchOf c) (sc := scOf c) hr
  have hcomp := Gate.reachable_gate_completed hgr i s s0 ⟨hi, hop, hb⟩
  exact Glue.reachable_completed_halted (orch := orchOf c) (sc := scOf c) hr i s0 ⟨hi, hcomp⟩

/--
info: 'Composed.bounded_concurrency_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.bounded_concurrency_state

/-! ## Non-vacuity -/

/-- **An initial state, and so a reachable state, exists** at every
configuration whose slots meet `System.Config.Valid`, for any assignment of
proposers to slots: the gate in its initial state, and each slot's instance
in an initial state of Quantum Chorus at the slot's configuration, tagged
with the slot. -/
theorem exists_reachable (c : Config node nodeset slot proposer root time view)
    (hc : ∀ s, (c.slotCfg s).Valid) (is_proposer : node → slot → Bool) :
    ∃ (th : GTheory node nodeset slot proposer root time view)
      (st : State node nodeset slot proposer root time view), Reachable c th st := by
  obtain ⟨g0, hg0⟩ := Gate.init_exists c.gate
  choose q0 hq0 using fun s => System.exists_initial (c.slotCfg s)
  refine ⟨⟨is_proposer, g0, fun s => (s, q0 s)⟩, ?_⟩
  obtain ⟨st, hst⟩ : ∃ st, (rts c).init ⟨is_proposer, g0, fun s => (s, q0 s)⟩ st := by
    simp only [Glue.relationalTransitionSystem, Glue.Init, trSimp]
    exact ⟨_, rfl⟩
  refine ⟨st, Veil.RelationalTransitionSystem.reachable.init st ?_ hst⟩
  simp only [Glue.relationalTransitionSystem, Glue.Assumptions, Glue.orch_init, Glue.sc_init,
    Glue.sc_tag_init, instIsSubReaderOfRefl.readFrom_id]
  exact ⟨⟨Gate.assumptions_trivial, hg0⟩,
    fun s => ⟨(System.assumptions_iff _).mpr (hc s), hq0 s⟩, fun _ => rfl⟩

/--
info: 'Composed.exists_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.exists_reachable

end System

section Witness

attribute [local instance] System.witnessQuorums System.witnessCounting QuantumCadence.natViewOrder

/-- The witness configuration: every slot is `System.witnessConfig` (four
validators, one of them Byzantine; the proposers are the validators; `D`,
`D + Δ`, `D + 2Δ` are `0`, `1`, `2`; Coda's leader schedule), and the gate
starts every slot at time `0` with no slot behind another. -/
def witnessConfig : Config (Fin 4) (ByzNSet 4) ℕ (Fin 4) Unit ℕ ℕ where
  gate := ⟨fun _ => 0, fun _ _ => false, 0⟩
  pnode _ := System.witnessConfig.pnode
  goodRoot := System.witnessConfig.goodRoot
  t_dead _ := System.witnessConfig.t_dead
  t_path _ := System.witnessConfig.t_path
  t_adopt _ := System.witnessConfig.t_adopt
  leader := System.witnessConfig.leader

/-- **The witness**: the composed system has a reachable state at
`witnessConfig`, so no theorem above is vacuous for lack of one. -/
theorem witness_reachable :
    ∃ (th : GTheory (Fin 4) (ByzNSet 4) ℕ (Fin 4) Unit ℕ ℕ)
      (st : State (Fin 4) (ByzNSet 4) ℕ (Fin 4) Unit ℕ ℕ), Reachable witnessConfig th st :=
  exists_reachable witnessConfig (fun _ => System.witnessConfig_valid) (fun _ _ => false)

/--
info: 'Composed.witness_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.witness_reachable

end Witness

section Nat

attribute [local instance] Gate.natSlotOrder

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [vord : TotalOrderWithMinimum view]

/-- **Bounded concurrency, with slots as numbers**: for a gate `B` slots
wide (`Gate.GateWidth`), in every reachable state of the composed system, a
correct validator that has opened slot `s` has halted in every slot up to
`s − B`. -/
theorem bounded_concurrency_state_nat {B : ℕ} {c : Config node nodeset ℕ proposer root time view}
    (hw : Gate.GateWidth B c.gate) {th : GTheory node nodeset ℕ proposer root time view}
    {st : State node nodeset ℕ proposer root time view} (hr : Reachable c th st) {i : node}
    (hi : QChorus.Correct i) {s s0 : ℕ} (hop : Gate.Opened st.os i s) (hle : s0 + B ≤ s) :
    HaltedIn st i s0 :=
  bounded_concurrency_state hr hi hop ((hw s0 s).mpr hle)

/--
info: 'Composed.bounded_concurrency_state_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.bounded_concurrency_state_nat

end Nat

end Composed
