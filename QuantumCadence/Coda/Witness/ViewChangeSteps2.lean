import QuantumCadence.Coda.Witness.ViewChangeRun

/-! # Coda.ViewChangeWitness — the steps of the second view change and of view 3

Each step of the run of [ViewChangeRun.lean](ViewChangeRun.lean) is a
transition of the model, checked by unfolding it at the closed-form states. -/

namespace Coda.ViewChangeWitness

open QuantumCadence
open Coda.TerminationWitness (nsetW cntW Q S sys L periodLabel)

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- Steps 48–59. -/
theorem steps_first_48 (n : Nat) (h₁ : 48 ≤ n) (h₂ : n < 60) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 60–71. -/
theorem steps_first_60 (n : Nat) (h₁ : 60 ≤ n) (h₂ : n < 72) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 72–83. -/
theorem steps_first_72 (n : Nat) (h₁ : 72 ≤ n) (h₂ : n < 84) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 84–95. -/
theorem steps_first_84 (n : Nat) (h₁ : 84 ≤ n) (h₂ : n < 96) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 96–107. -/
theorem steps_first_96 (n : Nat) (h₁ : 96 ≤ n) (h₂ : n < 108) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 108–119. -/
theorem steps_first_108 (n : Nat) (h₁ : 108 ≤ n) (h₂ : n < 120) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

set_option maxHeartbeats 4000000 in
/-- Steps 120–128. -/
theorem steps_first_120 (n : Nat) (h₁ : 120 ≤ n) (h₂ : n < 129) :
    sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> vc_label <;> vc_expose <;> vc_norm <;> vc_close 2

end Coda.ViewChangeWitness
