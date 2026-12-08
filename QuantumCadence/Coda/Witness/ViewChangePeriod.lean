import QuantumCadence.Coda.Witness.ViewChangeRun

/-! # Coda.ViewChangeWitness — the steps of the period of a view from view 3 on

Each step of the run of [ViewChangeRun.lean](ViewChangeRun.lean) is a
transition of the model, checked by unfolding it at the closed-form states. -/

namespace Coda.ViewChangeWitness

open QuantumCadence
open Coda.TerminationWitness (nsetW cntW Q S sys L periodLabel)

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- Offsets 0–8 of the period of the view `W + 2`. -/
theorem steps_period_0 (W o : Nat) (h₁ : 0 ≤ o) (h₂ : o < 9) :
    sys.tr theory (st (54 * (W + 2) + 21 + o)) (periodLabel (W + 2) o)
      (st (54 * (W + 2) + 21 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> vc_expose <;> vc_norm <;> vc_close (W + 2)

set_option maxHeartbeats 4000000 in
/-- Offsets 9–17 of the period of the view `W + 2`. -/
theorem steps_period_9 (W o : Nat) (h₁ : 9 ≤ o) (h₂ : o < 18) :
    sys.tr theory (st (54 * (W + 2) + 21 + o)) (periodLabel (W + 2) o)
      (st (54 * (W + 2) + 21 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> vc_expose <;> vc_norm <;> vc_close (W + 2)

set_option maxHeartbeats 4000000 in
/-- Offsets 18–26 of the period of the view `W + 2`. -/
theorem steps_period_18 (W o : Nat) (h₁ : 18 ≤ o) (h₂ : o < 27) :
    sys.tr theory (st (54 * (W + 2) + 21 + o)) (periodLabel (W + 2) o)
      (st (54 * (W + 2) + 21 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> vc_expose <;> vc_norm <;> vc_close (W + 2)

set_option maxHeartbeats 4000000 in
/-- Offsets 27–35 of the period of the view `W + 2`. -/
theorem steps_period_27 (W o : Nat) (h₁ : 27 ≤ o) (h₂ : o < 36) :
    sys.tr theory (st (54 * (W + 2) + 21 + o)) (periodLabel (W + 2) o)
      (st (54 * (W + 2) + 21 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> vc_expose <;> vc_norm <;> vc_close (W + 2)

set_option maxHeartbeats 4000000 in
/-- Offsets 36–44 of the period of the view `W + 2`. -/
theorem steps_period_36 (W o : Nat) (h₁ : 36 ≤ o) (h₂ : o < 45) :
    sys.tr theory (st (54 * (W + 2) + 21 + o)) (periodLabel (W + 2) o)
      (st (54 * (W + 2) + 21 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> vc_expose <;> vc_norm <;> vc_close (W + 2)

set_option maxHeartbeats 4000000 in
/-- Offsets 45–53 of the period of the view `W + 2`. -/
theorem steps_period_45 (W o : Nat) (h₁ : 45 ≤ o) (h₂ : o < 54) :
    sys.tr theory (st (54 * (W + 2) + 21 + o)) (periodLabel (W + 2) o)
      (st (54 * (W + 2) + 21 + o + 1)) := by
  interval_cases o <;> simp only [periodLabel] <;> vc_expose <;> vc_norm <;> vc_close (W + 2)

end Coda.ViewChangeWitness
