import QuantumCadence.System
import QuantumCadence.QChorus.Liveness.Enabled

/-! # System.Inputs — the composed system gives Coda its inputs where the paper does

Quantum Chorus gives its fallback consensus two inputs: the adopted
meta-block (Algorithm 1, line 70 (`ln:qv:input`)) and, on halting, the stop
(Algorithm 1, line 76 (`ln:qv:halt`)). In the model each is a step of the
fallback consensus's own input transition, so the handler is enabled only
where the fallback consensus accepts the input. Running Coda, it always
does (`System.fbAcceptsInputs`), and the two handlers are enabled exactly
where their own guards hold: the model is not narrower than the paper here
([Design.md](../../docs/Design.md) §4.2, §8). -/

namespace System

open QuantumCadence
open scoped QuantumCadence.Timed
open QChorus (HoldsFinalized)
open QChorus.Liveness (Running Listening InputGiven Adopted)
open Classical

section Inputs

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset proposer root time view} {st : State node nodeset proposer root time view}

/-- **The input to Coda is enabled exactly where Step 5 inputs**
(Algorithm 1, line 70 (`ln:qv:input`)): in a reachable state of the composed
system, validator `i` can input the meta-block `a` to Coda if and only if it
is running (correct, participating, not halted), has not input yet, and `a`
holds, for every proposer, the value `i` adopted. -/
theorem fb_input_enabled (hr : Reachable c st) {i : node} {a : FbBlock proposer root} :
    Enabled (rts c) (qtheory c) st (.fb_input i a) ↔
      Running st i ∧ ¬ InputGiven st i ∧ ∀ p, ∃ v, Adopted st i p v ∧ a p = Entry.val v :=
  QChorus.Liveness.fb_input_enabled_iff_of (fb := fbOf c) (fbAcceptsInputs c) hr

/-- **Halting is enabled exactly where the halting rule holds** (Algorithm 1,
line 76 (`ln:qv:halt`)): in a reachable state of the composed system,
validator `i` can halt on `x` if and only if it is listening (correct,
participating or declined, not halted) and holds `⟨Finalized, x⟩` from every
member of some supermajority. -/
theorem halt_enabled (hr : Reachable c st) {i : node} {x : Block proposer root} :
    Enabled (rts c) (qtheory c) st (.halt i x) ↔
      Listening st i ∧
        ∃ q, nset.supermajority q ∧ ∀ s, nset.member s q = true → HoldsFinalized st i s x :=
  QChorus.Liveness.halt_enabled_iff_of (fb := fbOf c) (fbAcceptsInputs c) hr

end Inputs

end System

/--
info: 'System.fb_input_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.fb_input_enabled

/--
info: 'System.halt_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.halt_enabled
