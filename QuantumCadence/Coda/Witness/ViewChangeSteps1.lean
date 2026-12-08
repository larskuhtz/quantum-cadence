import QuantumCadence.Coda.Witness.ViewChangeRun

/-! # Coda.ViewChangeWitness — the steps of view 1 and of the first view change

Each step of the run of [ViewChangeRun.lean](ViewChangeRun.lean) is a
transition of the model, checked by unfolding it at the closed-form states. -/

namespace Coda.ViewChangeWitness

open QuantumCadence
open Coda.TerminationWitness (nsetW cntW Q S sys L periodLabel)

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- Steps 0–11. -/
theorem steps_first_0 (n : Nat) (h₁ : 0 ≤ n) (h₂ : n < 12) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 12–23. -/
theorem steps_first_12 (n : Nat) (h₁ : 12 ≤ n) (h₂ : n < 24) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 24–35. -/
theorem steps_first_24 (n : Nat) (h₁ : 24 ≤ n) (h₂ : n < 36) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 36–47. -/
theorem steps_first_36 (n : Nat) (h₁ : 36 ≤ n) (h₂ : n < 48) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

end Coda.ViewChangeWitness
