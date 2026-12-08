import QuantumCadence.Gate.Witness

/-! # Gate.WitnessStall — a run in which the gate blocks, and a laggard

[Witness.lean](Witness.lean) meets every premise of the gate's timed claims
with the eager run, in which every correct validator completes each slot as
soon as it opens it. There the gate's third condition (every slot behind
`s` is completed) never blocks, and the caller's two conditions hold with
nothing to wait for. This file meets the same premises, at the same
configuration and the same constants, with a run that exercises them:

> **`Gate.WitnessStall.premises_satisfiable`** — the configuration premises,
> the parameter assumption, (L-eager), (S-clock), (R-tot) and (R-fin), in a
> run in which completions are withheld before GST, the gate's width blocks
> an opening at its starting time, and one correct validator completes
> later than the others.

## The model

That of [Witness.lean](Witness.lean): validators `Fin 4`, the last one
Byzantine (`nsetW`); time `ℕ`; the gate `B = 2` slots wide; slot `s` (the
model's numbering) starts at `5 · s`; genesis at `0`; `Δ = 1`, `d = 1`,
`Λ = 9`. Validator `2` is the laggard.

## The run (`run`), `GST = 12`

A prefix of 23 steps (`steps`), then the eager run of
[EagerRun.lean](EagerRun.lean) from model slot `3` on:

* clock `0`: the correct validators open slot `0`. Clock `5`: validators
  `0` and `1` open slot `1`; the laggard `2` does not, and the clock moves
  to `10` while its opening is enabled (`slow_before_gst`), which
  (L-eager) allows before GST. At `10` the laggard opens slot `1`. Nobody
  completes slot `0` or `1`: the caller withholds the completions.
* clock `10`, slot `2`'s starting time: every correct validator has `B = 2`
  opened, uncompleted slots, and the gate blocks the opening of slot `2`
  (`stall_blocks`). The clock moves on to `12 = GST`: before GST (L-eager)
  promises nothing.
* clock `12`: validators `0` and `1` complete slot `0`, open slot `2` (the
  gate is open now, and from GST on (L-eager) forbids the clock to move),
  and complete slots `1` and `2`. The laggard `2` completes nothing.
* clock `13 = 12 + d`: the laggard completes slot `0`, opens slot `2`, and
  completes slots `1` and `2` (`laggard`).
* clock `15`, slot `3`'s starting time: every correct validator has opened
  and completed slots `0` to `2`, the state the eager run reaches at its
  block `3`; from here the run is the eager run's blocks `3, 4, …`.

No correct validator opens slot `2` by its starting time (`stall_delays`):
validators `0` and `1` open it at `12`, the laggard at `13`. Recovery's antecedent holds from model slot `5` on
(`recovery_applies`), whose starting time `25` is at least `GST + Λ = 21`.

The claims apply to it with nothing re-bundled: `run_boundedness`,
`run_totality`, `run_completion` and `run_recovery` instantiate the proven
theorems at this run. -/

namespace Gate.WitnessStall

open QuantumCadence
open scoped QuantumCadence.Timed
open Gate.Witness (nsetW thW gateWidth startTimes startsMonotone genesisBeforeStart st₀ starts)

attribute [local instance] natSlotOrder
attribute [local instance] nsetW
-- As in Witness.lean: the model's state and label types are elaborated
-- against `Pi.instInhabited`.
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetW := rfl

/-- The Byzantine validator is `3`. -/
theorem is_byz_iff {j : Fin 4} : nsetW.is_byz j = true ↔ j = 3 := by
  revert j
  decide

/-! ## The prefix, as data -/

/-- One step of the prefix: an opening, a completion, or a `tick`. -/
inductive Step where
  | op (j : Fin 4) (s : ℕ)
  | co (j : Fin 4) (s : ℕ)
  | tk (t : ℕ)
  deriving DecidableEq

/-- The gate's label of a prefix step. -/
def Step.label : Step → GLabel (Fin 4) (ByzNSet 4) ℕ
  | .op j s => .open_slot j s
  | .co j s => .complete_slot j s
  | .tk t => .tick t

open Step in
/-- **The prefix**: the laggard's late opening of slot `1` and the stall,
both before GST; the completions at GST; the laggard's at `GST + 1`; and the
`tick` to slot `3`'s starting time. -/
def steps : List Step :=
  [op 0 0, op 1 0, op 2 0, tk 5,
   op 0 1, op 1 1, tk 10, op 2 1,
   tk 12,
   co 0 0, co 1 0, op 0 2, op 1 2, co 0 1, co 1 1, co 0 2, co 1 2,
   tk 13,
   co 2 0, op 2 2, co 2 1, co 2 2,
   tk 15]

/-- The prefix has 23 steps. -/
theorem steps_length : steps.length = 23 := rfl

/-- The clock after the first `n` steps of the prefix: the last `tick`'s
time, or the genesis time `0`. -/
def pClock (n : ℕ) : ℕ :=
  (steps.take n).foldl (fun c x => match x with | .tk t => t | _ => c) 0

/-- The opening `op j s` is enabled after the first `n` steps: the rule's
guards, read off the prefix. -/
abbrev OkOp (n : ℕ) (j : Fin 4) (s : ℕ) : Prop :=
  j ≠ 3 ∧ Step.op j s ∉ steps.take n ∧ 5 * s ≤ pClock n ∧
    (∀ s' < s, Step.op j s' ∈ steps.take n) ∧
    (∀ s' < s, s' + 2 ≤ s → Step.co j s' ∈ steps.take n)

/-- Step `n` of the prefix is enabled after the first `n` steps. -/
def okStep (n : ℕ) : Step → Bool
  | .op j s => decide (OkOp n j s)
  | .co j s => decide (j ≠ 3 ∧ Step.op j s ∈ steps.take n ∧ Step.co j s ∉ steps.take n)
  | .tk t => decide (pClock n ≤ t)

/-- Every step of the prefix is enabled when it comes. -/
theorem steps_ok : ∀ n (h : n < steps.length), okStep n steps[n] = true := by
  decide +kernel

/-- A step opens or completes a slot below `3` at a correct validator, or
ticks to at most `15`. -/
def Step.shape : Step → Bool
  | .op j s => decide (j ≠ 3) && decide (s < 3)
  | .co j s => decide (j ≠ 3) && decide (s < 3)
  | .tk t => decide (t ≤ 15)

/-- Every opening and completion of the prefix is of a correct validator
and a slot below `3`. -/
theorem steps_shape : ∀ x ∈ steps, x.shape = true := by
  decide +kernel

/-! ## The prefix's states -/

/-- **What the state is after the first `n` steps of the prefix**: the
clock reads `pClock n`, and a validator has opened, or completed, exactly
what those steps opened, or completed. -/
structure PDesc (n : ℕ) (st : GState (Fin 4) (ByzNSet 4) ℕ) : Prop where
  clock : Clock st = pClock n
  opened : ∀ j s, Opened st j s ↔ Step.op j s ∈ steps.take n
  completed : ∀ j s, Completed st j s ↔ Step.co j s ∈ steps.take n

theorem take_succ_eq {n : ℕ} (h : n < steps.length) :
    steps.take (n + 1) = steps.take n ++ [steps[n]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

theorem pClock_succ {n : ℕ} (h : n < steps.length) :
    pClock (n + 1) = match steps[n] with | .tk t => t | _ => pClock n := by
  simp only [pClock, take_succ_eq h, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **A step of the prefix**: it is a transition, and the description
moves one step on. -/
theorem pstep {n : ℕ} (h : n < steps.length) {st : GState (Fin 4) (ByzNSet 4) ℕ}
    (hd : PDesc n st) :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thW st steps[n].label
        (eagerNext thW st steps[n].label) ∧
      PDesc (n + 1) (eagerNext thW st steps[n].label) := by
  have hok := steps_ok n h
  have hcl := pClock_succ h
  have htk := take_succ_eq h
  generalize steps[n] = x at hok hcl htk ⊢
  cases x with
  | op v k =>
    simp only [Step.label]
    obtain ⟨hv, hno, hnow, hbelow, hgate⟩ := of_decide_eq_true (p := OkOp n v k) hok
    have htr := eagerNext_tr (enabled_open_slot (th := thW) (st := st) (i := v) (s := k)
      (is_byz_iff.not.2 hv) (fun h' => hno ((hd.opened v k).1 h'))
      (by
        show 0 + k • 5 ≤ Clock st
        rw [hd.clock, Nat.nsmul_eq_mul]; omega)
      (fun s' hle hne => (hd.opened v s').2 (hbelow s' (lt_of_le_of_ne hle hne)))
      (fun s' hbe => (hd.completed v s').2 (by
        have := (gateWidth s' k).1 hbe
        exact hgate s' (by omega) this)))
    refine ⟨htr, ⟨?_, fun j s => ?_, fun j s => ?_⟩⟩
    · rw [open_slot_clock htr, hd.clock, hcl]
    · rw [open_slot_opened htr, hd.opened, htk]
      simp
    · rw [open_slot_completed htr, hd.completed, htk]
      simp
  | co v k =>
    simp only [Step.label]
    obtain ⟨hv, hop, hno⟩ := of_decide_eq_true
      (p := v ≠ 3 ∧ Step.op v k ∈ steps.take n ∧ Step.co v k ∉ steps.take n) hok
    have htr := eagerNext_tr (enabled_complete_slot (th := thW) (st := st) (i := v) (s := k)
      (is_byz_iff.not.2 hv) ((hd.opened v k).2 hop) (fun h' => hno ((hd.completed v k).1 h')))
    refine ⟨htr, ⟨?_, fun j s => ?_, fun j s => ?_⟩⟩
    · rw [complete_slot_clock htr, hd.clock, hcl]
    · rw [complete_slot_opened htr, hd.opened, htk]
      simp
    · rw [complete_slot_completed htr, hd.completed, htk]
      simp
  | tk t =>
    simp only [Step.label]
    have hle := of_decide_eq_true (p := pClock n ≤ t) hok
    have htr := eagerNext_tr (enabled_tick (th := thW) (st := st) (t := t)
      (by show Clock st ≤ t; rw [hd.clock]; exact hle))
    refine ⟨htr, ⟨?_, fun j s => ?_, fun j s => ?_⟩⟩
    · rw [tick_clock htr, hcl]
    · rw [tick_opened htr, hd.opened, htk]
      simp
    · rw [tick_completed htr, hd.completed, htk]
      simp

/-! ## The run -/

/-- The eager run's index at which its block `3` begins. -/
abbrev M : ℕ := blk (Fin 4) * 3

/-- **The run's label at each index**: the prefix's steps, then the eager
run's labels from its block `3` on. -/
noncomputable def runLabel (n : ℕ) : GLabel (Fin 4) (ByzNSet 4) ℕ :=
  if h : n < steps.length then steps[n].label else eagerLabel thW (M + (n - 23) + 1)

/-- The run's states. -/
noncomputable def stS : ℕ → GState (Fin 4) (ByzNSet 4) ℕ
  | 0 => st₀
  | n + 1 => eagerNext thW (stS n) (runLabel n)

/-- Through the prefix, the state is the prefix's description. -/
theorem stS_pdesc : ∀ n, n ≤ 23 → PDesc n (stS n)
  | 0, _ => {
      clock := init_clock starts
      opened := fun j s => ⟨fun h => (init_not_opened starts j s h).elim, fun h => by simp at h⟩
      completed := fun j s =>
        ⟨fun h => (init_not_completed starts j s h).elim, fun h => by simp at h⟩ }
  | n + 1, hn => by
    have h : n < steps.length := by rw [steps_length]; omega
    have := (pstep h (stS_pdesc n (by omega))).2
    simp only [stS, runLabel, dif_pos h]
    exact this

/-- After the prefix, every correct validator has opened and completed the
slots `0`, `1`, `2`, and the clock reads slot `3`'s starting time: the eager
run's description at the start of its block `3`. -/
theorem desc_three : Desc thW 3 0 (stS 23) := by
  have hd := stS_pdesc 23 le_rfl
  have hall : steps.take 23 = steps := rfl
  have hin : ∀ j : Fin 4, j ≠ 3 → ∀ s < 3, Step.op j s ∈ steps ∧ Step.co j s ∈ steps := by
    decide +kernel
  refine ⟨?_, fun j s => ?_, fun j s => ?_⟩
  · rw [hd.clock]; rfl
  · rw [hd.opened, hall]
    constructor
    · intro hm
      have := steps_shape _ hm
      simp only [Step.shape, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨is_byz_iff.not.2 this.1, Or.inl this.2⟩
    · rintro ⟨hj, hs | ⟨-, hq⟩⟩
      · exact (hin j (is_byz_iff.not.1 hj) s hs).1
      · omega
  · rw [hd.completed, hall]
    constructor
    · intro hm
      have := steps_shape _ hm
      simp only [Step.shape, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨is_byz_iff.not.2 this.1, Or.inl this.2⟩
    · rintro ⟨hj, hs | ⟨-, hq⟩⟩
      · exact (hin j (is_byz_iff.not.1 hj) s hs).2
      · omega

/-- After the prefix, the state is the eager run's description, `M + m`
steps into the eager run. -/
theorem stS_desc (m : ℕ) :
    Desc thW ((M + m) / blk (Fin 4)) ((M + m) % blk (Fin 4)) (stS (23 + m)) := by
  induction m with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, Nat.mul_div_cancel_left _ (Nat.succ_pos _), Nat.mul_mod_right]
    exact desc_three
  | succ m ih =>
    have h := (eager_step gateWidth (by decide) startsMonotone ih).2
    have hl : runLabel (23 + m) = eagerLabel thW (M + m + 1) := by
      simp only [runLabel, steps_length, dif_neg (show ¬ 23 + m < 23 by omega)]
      congr 2
      omega
    show Desc thW _ _ (eagerNext thW (stS (23 + m)) (runLabel (23 + m)))
    rw [hl]
    exact h

/-- Every step of the run is a transition of the gate. -/
theorem stS_tr (n : ℕ) :
    (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thW (stS n) (runLabel n)
      (stS (n + 1)) := by
  by_cases h : n < steps.length
  · have := (pstep h (stS_pdesc n (by rw [steps_length] at h; omega))).1
    show (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thW (stS n) (runLabel n)
      (eagerNext thW (stS n) (runLabel n))
    simp only [runLabel, dif_pos h]
    exact this
  · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + m := ⟨n - 23, by rw [steps_length] at h; omega⟩
    have hs := (eager_step gateWidth (by decide) startsMonotone (stS_desc m)).1
    have hl : runLabel (23 + m) = eagerLabel thW (M + m + 1) := by
      simp only [runLabel, steps_length, dif_neg (show ¬ 23 + m < 23 by omega)]
      congr 2
      omega
    show (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thW (stS (23 + m))
      (runLabel (23 + m)) (eagerNext thW (stS (23 + m)) (runLabel (23 + m)))
    rw [hl]
    exact hs

/-- A step of the gate does not move the clock back. -/
theorem clock_le_of_tr {st st' : GState (Fin 4) (ByzNSet 4) ℕ} {l : GLabel (Fin 4) (ByzNSet 4) ℕ}
    (htr : (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ).tr thW st l st') :
    Clock st ≤ Clock st' := by
  cases l with
  | tick t =>
    rw [tick_clock htr]
    exact enabled_tick_iff.1 ⟨st', htr⟩
  | open_slot i s => rw [open_slot_clock htr]
  | complete_slot i s => rw [complete_slot_clock htr]

/-- Past the prefix, the clock reads the eager block's starting time. -/
theorem stS_clock (m : ℕ) : Clock (stS (23 + m)) = 5 * ((M + m) / blk (Fin 4)) := by
  rw [(stS_desc m).clock]
  show 0 + _ • 5 = _
  rw [Nat.nsmul_eq_mul]; omega

/-- **The run**, with `GST = 12`. -/
noncomputable def run : TGateRun thW where
  at' := stS
  lbl := runLabel
  holds := assumptions_trivial
  starts := starts
  steps := stS_tr
  clk n := Clock (stS n)
  clk_mono n := clock_le_of_tr (stS_tr n)
  clk_unbounded t := by
    refine ⟨23 + blk (Fin 4) * t, ?_⟩
    rw [stS_clock, show M + blk (Fin 4) * t = blk (Fin 4) * (3 + t) from
      (Nat.mul_add _ _ _).symm, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    omega
  gst := 12

theorem run_clk (n : ℕ) : run.clk n = Clock (stS n) := rfl

theorem run_gst : run.gst = 12 := rfl

/-- Through the prefix, the run's clock is `pClock`. -/
theorem run_clk_pre {n : ℕ} (h : n ≤ 23) : run.clk n = pClock n := (stS_pdesc n h).clock

/-! ## (L-eager) and (S-clock) -/

/-- In a state of the prefix, an enabled opening meets the prefix's reading
of the rule's guards. -/
theorem okOp_of_enabled {n : ℕ} (hn : n ≤ 23) {i : Fin 4} {s : ℕ}
    (hen : Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) thW (stS n)
      (.open_slot i s)) : OkOp n i s := by
  have hd := stS_pdesc n hn
  obtain ⟨hcor, hno, hstart, hbelow, hgate⟩ := enabled_open_slot_iff.1 hen
  refine ⟨is_byz_iff.not.1 hcor, fun h => hno ((hd.opened i s).2 h), ?_,
    fun s' hs' => (hd.opened i s').1 (hbelow s' (le_of_lt hs') (ne_of_lt hs')),
    fun s' _ hle => (hd.completed i s').1 (hgate s' ((gateWidth s' s).2 hle))⟩
  have : 0 + s • 5 ≤ Clock (stS n) := hstart
  rw [hd.clock, Nat.nsmul_eq_mul] at this
  omega

/-- No opening of a correct validator, of a slot below `4`, is enabled after
the first `n` steps of the prefix. -/
def noOpenB (n : ℕ) : Bool :=
  (List.finRange 4).all fun i => (List.range 4).all fun s => !decide (OkOp n i s)

theorem not_okOp {n : ℕ} (h : noOpenB n = true) (i : Fin 4) {s : ℕ} (hs : s < 4) :
    ¬ OkOp n i s := by
  intro hok
  have h1 := List.all_eq_true.1 h i (List.mem_finRange i)
  have h2 : (!decide (OkOp n i s)) = true := List.all_eq_true.1 h1 s (List.mem_range.2 hs)
  rw [decide_eq_true hok] at h2
  exact absurd h2 (by decide)

/-- Where the prefix's clock moves past GST, no opening of a correct
validator is enabled. -/
theorem pre_no_open : ∀ n < 23, pClock n < pClock (n + 1) → 12 < pClock (n + 1) →
    noOpenB n = true := by
  decide +kernel

/-- The prefix's clock is at most `15`. -/
theorem pClock_le : ∀ n ≤ 23, pClock n ≤ 15 := by decide +kernel

/-- The prefix's clock jumps over no starting time. -/
theorem pre_stops : ∀ n < 23, ∀ s < 4, pClock n < 5 * s → pClock (n + 1) ≤ 5 * s := by
  decide +kernel

/-- Past the prefix, the clock moves only when no opening of a correct
validator is enabled: as in the eager run, it moves at a block's last step,
when every correct validator has opened every slot that has started. -/
theorem suffix_no_open {m : ℕ} {i : Fin 4} {s : ℕ}
    (hlt : Clock (stS (23 + m)) < Clock (stS (23 + m + 1)))
    (hen : Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) thW (stS (23 + m))
      (.open_slot i s)) : False := by
  obtain ⟨hcor, hno, hstart, -, -⟩ := enabled_open_slot_iff.1 hen
  have hL : 0 < blk (Fin 4) := Nat.succ_pos _
  have hc1 := stS_clock m
  have hc2 := stS_clock (m + 1)
  rw [← Nat.add_assoc] at hc2
  rw [hc1, hc2] at hlt
  have hk : (M + m + 1) / blk (Fin 4) = (M + m) / blk (Fin 4) + 1 ∧
      (M + m) % blk (Fin 4) + 1 = blk (Fin 4) := by
    rcases succ_div_mod hL (M + m) with ⟨a, -, -⟩ | ⟨a, -, c⟩
    · rw [← Nat.add_assoc, a] at hlt; exact absurd hlt (lt_irrefl _)
    · exact ⟨a, c⟩
  have hdesc := stS_desc m
  have hsk : (M + m) / blk (Fin 4) + 1 ≤ s := by
    by_contra h
    have := idx_lt i
    have hb : blk (Fin 4) = 2 * Fintype.card (Fin 4) + 1 := rfl
    exact hno ((hdesc.opened i s).2 ⟨hcor, by omega⟩)
  have : 0 + s • 5 ≤ Clock (stS (23 + m)) := hstart
  rw [hc1, Nat.nsmul_eq_mul] at this
  omega

/-- **The run meets (L-eager) and (S-clock).** Before GST the clock moves
while the gate blocks, which (L-eager) allows; from GST on it moves only
when no opening of a correct validator is enabled. It stops at every
starting time. -/
theorem sync : Sync run := by
  refine ⟨fun n ⟨i, l, _, hl, hact, hen⟩ hlt => ?_, ⟨fun _ => rfl, fun n s hlt => ?_⟩⟩
  · cases l with
    | tick => exact hl.elim
    | complete_slot => exact hl.elim
    | open_slot j s =>
      have hj : j = i := by simpa [Label.actor] using hact
      subst hj
      rw [run_gst]
      by_cases hn : n < 23
      · rw [run_clk_pre hn.le, run_clk_pre (n := n + 1) hn] at hlt
        rw [run_clk_pre (n := n + 1) hn]
        by_contra hgt
        have hok := okOp_of_enabled hn.le hen
        have hs : s < 4 := by
          have := pClock_le n hn.le
          have := hok.2.2.1
          omega
        exact not_okOp (pre_no_open n hn hlt (by omega)) j hs hok
      · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + m := ⟨n - 23, by omega⟩
        exact (suffix_no_open hlt hen).elim
  · change Clock (stS n) < 0 + s • 5 at hlt
    change Clock (stS (n + 1)) ≤ 0 + s • 5
    rw [Nat.nsmul_eq_mul] at hlt ⊢
    by_cases hn : n < 23
    · rw [(stS_pdesc n hn.le).clock] at hlt
      rw [(stS_pdesc (n + 1) (by omega)).clock]
      by_cases hs : s < 4
      · have := pre_stops n hn s hs (by omega)
        omega
      · have := pClock_le (n + 1) hn
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + m := ⟨n - 23, by omega⟩
      have hL : 0 < blk (Fin 4) := Nat.succ_pos _
      have hc2 := stS_clock (m + 1)
      rw [← Nat.add_assoc] at hc2
      rw [stS_clock] at hlt
      rw [hc2]
      have hk : (M + m + 1) / blk (Fin 4) ≤ (M + m) / blk (Fin 4) + 1 := by
        rcases succ_div_mod hL (M + m) with ⟨a, -, -⟩ | ⟨a, -, -⟩ <;> omega
      rw [← Nat.add_assoc]
      omega

/-! ## The caller's two conditions -/

/-- Past the prefix, a correct validator has completed slot `s ≥ 3` at an
index whose clock reads `s`'s starting time: the eager run's block `s`. -/
theorem completed_at {j : Fin 4} (hj : ¬ nsetW.is_byz j) {s : ℕ} (hs : 3 ≤ s) :
    ∃ m, run.clk m = thW.start_time s ∧ Completed (run.at' m) j s := by
  have := idx_lt j
  have hb : blk (Fin 4) = 2 * Fintype.card (Fin 4) + 1 := rfl
  obtain ⟨hd, hmod⟩ := blk_div_mod (L := blk (Fin 4)) (s := s)
    (a := Fintype.card (Fin 4) + idx j + 1) (by omega)
  have he : M + (blk (Fin 4) * (s - 3) + (Fintype.card (Fin 4) + idx j + 1)) =
      blk (Fin 4) * s + (Fintype.card (Fin 4) + idx j + 1) := by
    simp only [M]
    rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hs]
  have hdesc := stS_desc (blk (Fin 4) * (s - 3) + (Fintype.card (Fin 4) + idx j + 1))
  rw [he, hd, hmod] at hdesc
  exact ⟨_, hdesc.clock, (hdesc.completed j s).2 ⟨hj, Or.inr ⟨rfl, by omega⟩⟩⟩

/-- After the laggard's steps, at clock `13`, every correct validator has
completed the slots `0`, `1`, `2`. -/
theorem completed_pre {j : Fin 4} (hj : ¬ nsetW.is_byz j) {s : ℕ} (hs : s < 3) :
    run.clk 22 = 13 ∧ Completed (run.at' 22) j s := by
  have hin : ∀ j : Fin 4, j ≠ 3 → ∀ s < 3, Step.co j s ∈ steps.take 22 := by decide +kernel
  exact ⟨run_clk_pre (by omega), ((stS_pdesc 22 (by omega)).completed j s).2
    (hin j (is_byz_iff.not.1 hj) s hs)⟩

/-- A slot a correct validator has opened by index `n` has started by `n`'s
clock (`safety [opened_after_start]`). -/
theorem started {n : ℕ} {i : Fin 4} (hcor : ¬ nsetW.is_byz i) {s : ℕ}
    (hop : Opened (run.at' n) i s) : thW.start_time s ≤ run.clk n :=
  Gate.reachable_opened_after_start (run.reachable n) i s ⟨hcor, hop⟩

/-- **The run meets (R-tot) at `d = 1`.** The slots `0` to `2` are first
completed at GST, and the laggard completes them by `GST + 1`; every later
slot is completed by everyone at its starting time. -/
theorem callerTotality : (gateSafety thW).CallerTotality (contractRun run) 1 := by
  intro s _
  rw [compSync_iff]
  intro n i hcor hc j hj
  by_cases hs : s < 3
  · obtain ⟨hclk, hcj⟩ := completed_pre hj hs
    refine ⟨22, ?_, hcj⟩
    rw [hclk]
    change 13 ≤ max (run.clk n) run.gst + 1
    rw [run_gst]
    omega
  · have hop := Gate.reachable_completed_opened (run.reachable n) i s ⟨hcor, hc⟩
    have hst := started hcor hop
    obtain ⟨m, hclk, hcj⟩ := completed_at hj (by omega : 3 ≤ s)
    exact ⟨m, by rw [hclk]; exact le_trans hst (le_trans (le_max_left _ _) (Nat.le_succ _)), hcj⟩

/-- **The run meets (R-fin) at `d = 1`, `Δ = 1`, `Λ = 9`.** The slots `0` to
`2` are completed by every correct validator by `13`, before
`GST + Λ = 21`; every later slot is completed at its starting time. -/
theorem callerFinalization : (gateSafety thW).CallerFinalization (contractRun run) 1 1 9 := by
  rw [OrchestratorSafety.callerFinalization_iff]
  intro s _ n i hcor hop
  by_cases hs : s < 3
  · obtain ⟨hclk, hci⟩ := completed_pre hcor hs
    refine ⟨22, ?_, hci⟩
    change run.clk 22 ≤ max (run.clk n) (max run.gst (thW.start_time s + 1) + 9)
    rw [hclk, run_gst]
    omega
  · have hst := started hcor hop
    obtain ⟨m, hclk, hci⟩ := completed_at hcor (by omega : 3 ≤ s)
    refine ⟨m, ?_, hci⟩
    change run.clk m ≤ max (run.clk n) (max run.gst (thW.start_time s + 1) + 9)
    rw [hclk]
    exact le_trans hst (le_max_left _ _)

/-! ## What the run exercises -/

/-- **The gate blocks.** At index `8` the clock reads slot `2`'s starting
time, `10`. Every correct validator has opened the slots `0` and `1` and
completed neither: `B = 2` opened, uncompleted slots. The rule's first two
conditions for slot `2` hold (it has started, every smaller slot is
opened), it is not opened yet, and its third fails: slot `0` is behind
slot `2` and is not completed. So the opening of slot `2` is not enabled,
and the clock moves on, to `12`. -/
theorem stall_blocks : run.clk 8 = thW.start_time 2 ∧ run.clk 9 = 12 ∧
    ∀ i, ¬ nsetW.is_byz i →
      Opened (run.at' 8) i 0 ∧ Opened (run.at' 8) i 1 ∧
      ¬ Completed (run.at' 8) i 0 ∧ ¬ Completed (run.at' 8) i 1 ∧
      ¬ Opened (run.at' 8) i 2 ∧ thW.behind 0 2 = true ∧
      ¬ Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) thW (run.at' 8)
        (.open_slot i 2) := by
  have hd := stS_pdesc 8 (by omega)
  have hfacts : ∀ i : Fin 4, i ≠ 3 →
      Step.op i 0 ∈ steps.take 8 ∧ Step.op i 1 ∈ steps.take 8 ∧
      Step.co i 0 ∉ steps.take 8 ∧ Step.co i 1 ∉ steps.take 8 ∧ Step.op i 2 ∉ steps.take 8 := by
    decide +kernel
  refine ⟨run_clk_pre (by omega), run_clk_pre (by omega), fun i hi => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hfacts i (is_byz_iff.not.1 hi)
  have hnc : ¬ Completed (run.at' 8) i 0 := fun h => h2 ((hd.completed i 0).1 h)
  have hbe : thW.behind 0 2 = true := (gateWidth 0 2).2 (by omega)
  refine ⟨(hd.opened i 0).2 h0, (hd.opened i 1).2 h1, hnc,
    fun h => h3 ((hd.completed i 1).1 h), fun h => h4 ((hd.opened i 2).1 h), hbe, fun hen => ?_⟩
  exact hnc ((enabled_open_slot_iff.1 hen).2.2.2.2 0 hbe)

/-- **A slow validator before GST.** At index `6` the clock reads slot `1`'s
starting time, `5`, and the laggard's opening of slot `1` is enabled; the
next step moves the clock to `10` without it. (L-eager) allows this because
`10` is not after GST: before GST a correct validator may be slow. -/
theorem slow_before_gst :
    run.clk 6 = thW.start_time 1 ∧
      Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) thW (run.at' 6)
        (.open_slot 2 1) ∧
      run.clk 6 < run.clk 7 ∧ run.clk 7 ≤ run.gst := by
  have hd := stS_pdesc 6 (by omega)
  have hfacts : Step.op 2 1 ∉ steps.take 6 ∧ Step.op 2 0 ∈ steps.take 6 ∧ pClock 6 = 5 ∧
      pClock 7 = 10 := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := hfacts
  refine ⟨by rw [run_clk_pre (by omega), h3]; rfl, ?_, ?_, ?_⟩
  · refine enabled_open_slot (is_byz_iff.not.2 (by decide)) (fun h => h1 ((hd.opened 2 1).1 h))
      ?_ (fun s' hle hne => ?_) (fun s' hbe => ?_)
    · show 0 + 1 • 5 ≤ Clock (stS 6)
      rw [hd.clock, h3]; decide
    · have : s' = 0 := by
        have : s' ≤ 1 := hle
        omega
      subst this
      exact (hd.opened 2 0).2 h2
    · have := (gateWidth s' 1).1 hbe
      omega
  · rw [run_clk_pre (by omega), run_clk_pre (by omega), h3, h4]; decide
  · rw [run_clk_pre (by omega), h4, run_gst]; decide

/-- **The stall delays the opening.** No correct validator has opened
slot `2` by its starting time `10`: the validators `0` and `1` open it at
GST, `12`, the laggard at `13`. Recovery does not cover slot `2`, which
starts before `GST + Λ`. -/
theorem stall_delays : ∀ i, ¬ nsetW.is_byz i →
    ¬ (contractRun run).byTime (thW.start_time 2) (fun st => Opened st i 2) := by
  intro i hi ⟨m, hm, hop⟩
  have hm' : run.clk m ≤ 10 := hm
  have h9 : 10 < run.clk 9 := by rw [run_clk_pre (by omega)]; decide
  have hlt := run.lt_of_clk_le_of_lt hm' h9
  have hno : ∀ m < 9, ∀ i : Fin 4, Step.op i 2 ∉ steps.take m := by decide +kernel
  exact hno m hlt i (((stS_pdesc m (by omega)).opened i 2).1 hop)

/-- **The laggard.** At GST, `12`, validators `0` and `1` have completed
slot `0` and opened slot `2`; validator `2` has done neither, and does not
complete slot `0` by `12`. It completes slot `0` and opens slot `2` at
`13 = GST + d`, within (R-tot)'s tolerance and Totality's. -/
theorem laggard :
    run.clk 17 = 12 ∧
      Completed (run.at' 17) 0 0 ∧ Completed (run.at' 17) 1 0 ∧
      Opened (run.at' 17) 0 2 ∧ Opened (run.at' 17) 1 2 ∧
      ¬ Completed (run.at' 17) 2 0 ∧ ¬ Opened (run.at' 17) 2 2 ∧
      ¬ (contractRun run).byTime 12 (fun st => Completed st 2 0) ∧
      run.clk 20 = 13 ∧ Completed (run.at' 20) 2 0 ∧ Opened (run.at' 20) 2 2 := by
  have h17 := stS_pdesc 17 (by omega)
  have h20 := stS_pdesc 20 (by omega)
  have hfacts : Step.co 0 0 ∈ steps.take 17 ∧ Step.co 1 0 ∈ steps.take 17 ∧
      Step.op 0 2 ∈ steps.take 17 ∧ Step.op 1 2 ∈ steps.take 17 ∧
      Step.co 2 0 ∉ steps.take 17 ∧ Step.op 2 2 ∉ steps.take 17 ∧
      Step.co 2 0 ∈ steps.take 20 ∧ Step.op 2 2 ∈ steps.take 20 := by
    decide +kernel
  obtain ⟨a, b, c, e, f, g, k, l⟩ := hfacts
  refine ⟨run_clk_pre (by omega), (h17.completed 0 0).2 a, (h17.completed 1 0).2 b,
    (h17.opened 0 2).2 c, (h17.opened 1 2).2 e, fun h => f ((h17.completed 2 0).1 h),
    fun h => g ((h17.opened 2 2).1 h), ?_, run_clk_pre (by omega), (h20.completed 2 0).2 k,
    (h20.opened 2 2).2 l⟩
  rintro ⟨m, hm, hc⟩
  have hm' : run.clk m ≤ 12 := hm
  have h18 : 12 < run.clk 18 := by rw [run_clk_pre (by omega)]; decide
  have hlt := run.lt_of_clk_le_of_lt hm' h18
  have hno : ∀ m < 18, Step.co 2 0 ∉ steps.take m := by decide +kernel
  exact hno m hlt (((stS_pdesc m (by omega)).completed 2 0).1 hc)

/-! ## The premises, and the claims applied -/

/-- **The premises of the gate's timed claims hold in a run with a stall
and a laggard** (`BoundednessClaim`, `TotalityClaim`, `CompletionClaim`,
`RecoveryClaim`), at the constants of [Witness.lean](Witness.lean):
`B = 2`, `d = 1`, `Δ = 1`, `Λ = 9`, `start₀ = 0`, `τ = 5`. The run is
`run`, in which the gate blocks (`stall_blocks`) and validator `2` lags
(`laggard`). -/
theorem premises_satisfiable :
    GateWidth 2 thW ∧ 1 ≤ 2 ∧ (0 : ℕ) ≤ 1 ∧ (0 : ℕ) ≤ 1 ∧ (0 : ℕ) ≤ 9 ∧ (0 : ℕ) ≤ 5 ∧
      StartTimes 0 5 thW ∧ StartsMonotone thW ∧ GenesisBeforeStart thW ∧
      (1 : ℕ) + 9 ≤ 2 • 5 ∧
      Sync run ∧
      (gateSafety thW).CallerTotality (contractRun run) 1 ∧
      (gateSafety thW).CallerFinalization (contractRun run) 1 1 9 :=
  ⟨gateWidth, by decide, by decide, by decide, by decide, by decide, startTimes,
    startsMonotone, genesisBeforeStart, by decide, sync, callerTotality, callerFinalization⟩

/-- **Boundedness, at the run**: at every index, an opened, uncompleted
slot of a correct validator has fewer than `B = 2` opened slots above it.
At index `8` slot `0` has one (`stall_blocks`). -/
theorem run_boundedness : ∀ n i s, ¬ nsetW.is_byz i →
    Opened (run.at' n) i s → ¬ Completed (run.at' n) i s →
    ¬ ∃ g : Fin 2 → ℕ, Function.Injective g ∧
      ∀ k, Opened (run.at' n) i (g k) ∧ s ≤ g k ∧ s ≠ g k :=
  fun n => boundedness (nset := nsetW) 2 thW gateWidth _ (run.reachable n)

/-- **Totality, at the run**: every slot's openings are synchronized within
`d = 1`. At slot `2`, validator `0` opens at `12` and the laggard at `13`. -/
theorem run_totality : ∀ s, (gateSafety thW).OpeningsSyncWithin (contractRun run) s 1 :=
  totality (nset := nsetW) 2 1 thW gateWidth (by decide) (Nat.zero_le 1) run sync callerTotality

/-- **Completion on the schedule, at the run**: every correct validator has
opened and completed every slot `s` by `max(GST, start(s) + Δ) + Λ`. -/
theorem run_completion : ∀ s i, ¬ nsetW.is_byz i →
    (contractRun run).byTime (max run.gst (thW.start_time s + 1) + 9)
      (fun st => Opened st i s ∧ Completed st i s) :=
  completion (nset := nsetW) 2 1 1 9 thW gateWidth (by decide) (Nat.zero_le 1)
    (Nat.zero_le 1) (Nat.zero_le 9) startsMonotone genesisBeforeStart run sync callerTotality
    callerFinalization

/-- **Recovery, at the run**: every slot that starts at least `Λ = 9` after
GST is opened by every correct validator by its starting time. -/
theorem run_recovery : ∀ s, run.gst + 9 ≤ thW.start_time s → ∀ i, ¬ nsetW.is_byz i →
    (contractRun run).byTime (thW.start_time s) (fun st => Opened st i s) :=
  recovery (nset := nsetW) 2 1 1 9 0 5 thW gateWidth (by decide) (Nat.zero_le 1)
    (Nat.zero_le 9) (Nat.zero_le 5) startTimes genesisBeforeStart (by decide) run sync
    callerTotality callerFinalization

/-- **Recovery's antecedent** holds from the model's slot `5` on (starting
at `25`), the first that starts at least `Λ = 9` after `GST = 12`; slot `2`,
which the stall delays, starts before. -/
theorem recovery_applies :
    (∀ s, 5 ≤ s → run.gst + 9 ≤ thW.start_time s) ∧ thW.start_time 2 < run.gst + 9 := by
  refine ⟨fun s hs => ?_, ?_⟩
  · show 12 + 9 ≤ 0 + s • 5
    rw [Nat.nsmul_eq_mul]
    omega
  show 0 + 2 • 5 < 12 + 9
  decide

end Gate.WitnessStall

/-! ## The pinned trust base -/

/--
info: 'Gate.WitnessStall.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.premises_satisfiable

/--
info: 'Gate.WitnessStall.stall_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.stall_blocks

/--
info: 'Gate.WitnessStall.stall_delays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.stall_delays

/--
info: 'Gate.WitnessStall.slow_before_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.slow_before_gst

/--
info: 'Gate.WitnessStall.laggard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.laggard

/--
info: 'Gate.WitnessStall.run_boundedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_boundedness

/--
info: 'Gate.WitnessStall.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_totality

/--
info: 'Gate.WitnessStall.run_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_completion

/--
info: 'Gate.WitnessStall.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.run_recovery

/--
info: 'Gate.WitnessStall.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.WitnessStall.recovery_applies
