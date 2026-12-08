import QuantumCadence.System.Witness

/-! # The mixed witness, Coda's part

The mixed witness ([WitnessMixed.lean](../WitnessMixed.lean)) runs Coda
exactly as the fallback witness does
([System/Witness/Coda.lean](../../System/Witness/Coda.lean)): the same
configuration `System.FallbackWitness.cfg`, the same Coda state at each
composed index (`System.FallbackWitness.cst`), the same labels
(`System.FallbackWitness.codaLbl`). The three correct validators input `A` at
indices 49–51 in both runs. Only the indices before 49, where Coda stutters,
are laid out differently, and so the clock moves at other indices there: at
4, 15 and 22 instead of 5, 17 and 45. This file gives the clock of the mixed
run (`mclk`) and Coda's timed run under it (`mcrun`), and proves the latter
admissible (`mcrun_admissible`), as
`System.FallbackWitness.crun_admissible` does for the fallback witness's
clock. -/

namespace QChorus.WitnessMixed

open QuantumCadence
open scoped QuantumCadence.Timed
open Coda (TCodaRun ModelState)
open System.FallbackWitness

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- **The clock at composed index `n`**: 0 up to index 4, 1 up to 15, 2 up
to 22, 3 up to 100, 8 up to 104, then one unit per step. From index 23 on it
is the fallback witness's clock. -/
def mclk (n : Nat) : ℕ :=
  if n ≤ 4 then 0 else if n ≤ 15 then 1 else if n ≤ 22 then 2 else if n ≤ 100 then 3
  else if n ≤ 104 then 8 else n - 96

/-- The clock never runs backwards. -/
theorem mclk_mono (n : Nat) : mclk n ≤ mclk (n + 1) := by
  simp only [mclk]; split_ifs <;> omega

/-- The clock is monotone. -/
theorem mclk_le {a b : Nat} (h : a ≤ b) : mclk a ≤ mclk b := by
  simp only [mclk]; split_ifs <;> omega

/-- **Coda's timed run** in the mixed witness: the fallback witness's states
`cst` and labels `codaLbl`, the clock `mclk`, GST 0. -/
noncomputable def mcrun : TCodaRun cth ℕ where
  at' := cst
  lbl := codaLbl
  holds := ((System.fb_init_iff cfg).mpr cfg_valid.leaders).1
  starts := by rw [cst_zero]; exact System.codaStart_init cfg
  steps := coda_steps
  clk := mclk
  clk_mono := mclk_mono
  clk_unbounded t := ⟨t + 105, by simp only [mclk]; split_ifs <;> omega⟩
  gst := 0

/-! ## Coda's premises on the run -/

/-- Evaluate an observation of Coda's state at `cst`. -/
local macro "cobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, cst, mcrun])

/-- Evaluate an observation of Coda's state at `cst`, in a hypothesis. -/
local macro "cobs_at" h:ident : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, cst,
      mcrun] at $h:ident)

/-- With GST 0, the reference time of an index is its clock. -/
theorem ref_mc (m : Nat) : mcrun.ref m = mclk m := by
  simp [TLRun.ref, mcrun]

/-- **Delivery** at `Δ = 1`: every message a correct validator sends is held
by every correct recipient from index 73 on (clock 3), and messages are
sent from index 50 on (clock 3). -/
theorem mc_delivery : Coda.Delivery 1 mcrun := by
  intro s i msg m hs hi halive
  have hsent := (halive m le_rfl (by rw [ref_mc]; exact Nat.le_succ _)).1
  have hs3 := correct_lt hs
  have hi3 := correct_lt hi
  have hm : 49 < m := by cases msg <;> cobs_at hsent <;> omega
  refine ⟨max m 73, le_max_left _ _, ?_, ?_, Or.inl ?_⟩
  · rw [ref_mc]
    show mclk m ≤ mclk (max m 73)
    simp only [mclk]; split_ifs <;> omega
  · rw [ref_mc]
    show mclk (max m 73) ≤ mclk m + 1
    simp only [mclk]; split_ifs <;> omega
  · have hmax : 73 ≤ max m 73 := le_max_right _ _
    cases msg <;> cobs_at hsent <;> cobs <;> grind

/-- **Eagerness**: the clock moves only at indices 4, 15, 22, 100 and from
104 on, all of them before the inputs or after the stops. -/
theorem mc_eager : Coda.Eager mcrun := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [ref_mc]
  show mclk (n + 1) ≤ mclk n
  by_cases hq : n ≤ 48 ∨ 100 ≤ n
  · by_cases hq' : n ≤ 3 ∨ (5 ≤ n ∧ n ≤ 14) ∨ (16 ≤ n ∧ n ≤ 21) ∨ (23 ≤ n ∧ n < 100) ∨
        (101 ≤ n ∧ n ≤ 103)
    · simp only [mclk]; split_ifs <;> omega
    · exact absurd hen (cquiet hq hl ha)
  · simp only [mclk]; split_ifs <;> omega

/-- **No correct validator crashes.** -/
theorem mc_noCrash : Coda.NoCrashAfterGst mcrun := by
  intro n i hi h
  have := codaLbl_crash_eq h
  subst this
  exact absurd rfl hi

/-- Correct `i` enters view `0` at index `50 + i` and no other view. -/
theorem mentersAt_eq {i : Fin 4} {V : ℕ} {m : Nat} (h : Coda.EntersAt mcrun i V m) :
    V = 0 ∧ i.val < 3 ∧ m = 50 + i.val := by
  obtain ⟨he, hbef⟩ := h
  cobs_at he
  refine ⟨he.1, he.2.1, ?_⟩
  by_contra hne
  apply hbef (50 + i.val) (by omega)
  cobs
  omega

/-- **Punctual timers** at `Δ = 1`: each timer, set at clock 3, expires at
clock 8, exactly five `Δ` later. -/
theorem mc_punctual : Coda.TimerPunctual 1 mcrun where
  notEarly m i V _ hent _ n hl := by
    obtain ⟨-, -, rfl⟩ := mentersAt_eq hent
    obtain ⟨-, -, rfl⟩ := codaLbl_expire_eq hl
    show mclk (50 + i.val) + 5 • 1 ≤ mclk (101 + i.val + 1)
    rw [show (5 • 1 : ℕ) = 5 from rfl]
    simp only [mclk]; split_ifs <;> omega
  onTime m i V _ hent _ := by
    obtain ⟨rfl, hi3, rfl⟩ := mentersAt_eq hent
    refine ⟨101 + i.val, ?_, ?_⟩
    · show codaLbl (101 + i.val) = _
      rw [codaLbl_expire (by omega) (by omega)]
      simp only [Coda.Label.expire_timer.injEq, Fin.ext_iff, and_true]; omega
    · show mclk (101 + i.val + 1) = mclk (50 + i.val) + 5 • 1
      rw [show (5 • 1 : ℕ) = 5 from rfl]
      simp only [mclk]; split_ifs <;> omega
  beforeGst _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- **Coda's run meets every premise of Coda's timed results** at `Δ = 1`. -/
theorem mcrun_admissible : Coda.Admissible 1 mcrun :=
  ⟨mc_delivery, mc_eager, mc_noCrash, mc_punctual, ⟨2, c_rotation⟩⟩

end QChorus.WitnessMixed
