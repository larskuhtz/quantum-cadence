import QuantumCadence.Composed.WitnessBacklog.Slots
import QuantumCadence.Composed.WitnessBacklog.Orch
import QuantumCadence.Composed.Witness

/-! # Composed.Witness.Backlog — a composed run with a stall longer than the gate's width

[FixedSchedule.md](../../docs/FixedSchedule.md) §9, witness stage R1. The
stall witness ([WitnessStall.lean](WitnessStall.lean)) declines one slot
behind a stall of one slot; the gate's width never blocks there. This file
exhibits **one run of the whole composed system** — the glue at the gate
and, for every slot, Quantum Chorus over Coda — **in which the gate stalls
before GST over its full width**: a correct validator has `B = 33` opened
and uncompleted slots, the gate blocks the next opening at its starting
time, the slots beyond pass their deadlines unopened and are declined
through `on_deadline`, and at GST the stall ends, the stalled slots
complete, and the gate opens the backlog of declined slots — which have
finalized empty meanwhile — in a catch-up, then continues regularly. The
run meets every premise of the composed claims at once
(`Composed.Witness.Backlog.premises_satisfiable`), at the composed
witness's configuration (`τ = Δ = 1`, `B = 33`, `Δ + Λ = B·τ`,
`n = 3f + 1 = 4` with the concrete quorum system passed explicitly). The
proven composed claims are then applied to the run.

## The run (GST = 36)

* **Clocks 0–32, the stalled slots.** Slot `y` is opened at its starting
  time `y` and runs the fast path up to fast finalization: every validator
  has finalized `X`, sent its `Finalized` message and appended `X` to its
  log. The `Finalized` messages are not received before GST, so nobody
  halts and the gate is never told the slot is complete.
* **Clock 33, the gate blocks** (`width_blocks`). Every validator has 33
  opened slots in which it participates and has not halted — exactly `B`,
  the bound of `run_boundedConcurrency` — and slot 0 is 33 slots behind
  slot 33: slot 33's opening is disabled at its starting time.
* **Clocks 34–36, the declines** (`run_declined`, `declined_empty`). Slots
  33, 34 and 35 pass their deadlines `34`, `35`, `36` unopened: every
  validator declines each through `on_deadline`, the instance finalizes the
  empty meta-block on the fast path, every validator halts in it while it
  has only declined and appends the empty meta-block. Slots 33 and 34 are
  declined before GST, slot 35 at GST.
* **Clock 36, the catch-up** (`run_stalled`, `run_catch_up`). The stalled
  slots' `Finalized` messages are received, every validator halts in each
  and completes it at the gate; the gate opens slots 33–35, the halted
  declined instances get their late `propose` and `participate`, and every
  validator completes them.
* **From then on the composed witness's run**, shifted by 34 blocks: slot
  `t ≥ 36` is opened at its starting time and finalized on the fast path
  within it.

[WitnessBacklog/Run.lean](WitnessBacklog/Run.lean) lists the steps,
[WitnessBacklog/Trajectories.lean](WitnessBacklog/Trajectories.lean) has
the two instance trajectories this run adds, and
[WitnessBacklog/Steps.lean](WitnessBacklog/Steps.lean),
[WitnessBacklog/Orch.lean](WitnessBacklog/Orch.lean) and
[WitnessBacklog/Slots.lean](WitnessBacklog/Slots.lean) prove the run and
its premises. What the run still does not exercise is listed in
[BacklogWitnessReport.md](../../docs/dev/BacklogWitnessReport.md). -/

namespace Composed.Witness.Backlog

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
  Gate.natSlotOrder fbS honestW
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, the concrete one at `f = 1`, and
-- nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = QChorus.Concrete.allCorrect 1 := rfl

/-- **The premises on the run** hold: (G-eager), (G-decline), the gate's
timing model on its part, and every slot's instance's on its part. -/
theorem premisesB : Premises 1 brun :=
  ⟨gEagerB, gDeclineB, orchAdmissibleB, slotAdmissibleB⟩

/-- Validator `i` declines slot `s ∈ {33, 34, 35}` through the glue's
`on_deadline` at index `102 s + 106 + i`. -/
theorem lbl_decline {s : ℕ} (h1 : 33 ≤ s) (h2 : s < 36) (i : Fin 4) :
    brun.lbl (102 * s + 106 + i.val) = .on_deadline i s (scB (102 * s + 106 + i.val + 1) s) := by
  have := i.isLt
  show bglbl _ = _
  unfold bglbl
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (102 * s + 106 + i.val) / 102 - 1 = s by omega,
    show nd ((102 * s + 106 + i.val) % 102 - 4) = i from Fin.ext (by simp only [nd_val]; omega)]

/-- The clock at the declines: slot `s`'s deadline `s + 1`. -/
theorem clk_decline {s : ℕ} (h1 : 33 ≤ s) (h2 : s < 36) (i : Fin 4) :
    brun.clk (102 * s + 106 + i.val) = cW.t_dead s := by
  have := i.isLt
  show bclk _ = s + 1
  unfold bclk; split_ifs <;> omega

theorem clk_3366' : bclk 3366 = 33 := (bclk_pre (by decide)).trans (by decide)

/-- At index 3366 the clock reads slot 33's starting time. -/
theorem clk_3366 : brun.clk 3366 = cW.gate.start_time 33 := clk_3366'

/-! ## Joint satisfiability -/

/-- **The premises of the composed claims are jointly satisfiable with a
stall longer than the gate's width.** At the concrete quorum system
`nsetW` (`n = 4 = 3f + 1`, `f = 1`), some configuration `c` and glue
configuration `th`, and some run `r` of the composed system, meet at once,
at `Δ = 1` and `τ = 1 > 0`: `0 < Δ`, the configuration (`Configured`, with
(L-rotation) at `k = 2`), the parameter assumption `Δ + Λ ≤ B·τ`, every
premise on the run (`Premises`), and (L-instant) on every timely slot
(`LInstantTimely`) — everything `Composed.totality`, `Composed.liveness`,
`Composed.recovery`, `Composed.censorship` and `Composed.block_censorship`
take besides the configuration facts of the types — and in `r`, before GST,
**the gate's width blocks an opening at a starting time** (every correct
validator has opened every smaller slot, and still cannot open it), and
**two different slots are declined by every correct validator through the
glue's `on_deadline`**. -/
theorem premises_satisfiable :
    ∃ (c : Config (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ) (th : GTheory (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ)
      (r : TSysRun c th) (B : ℕ) (Δ start₀ τ : ℕ) (k : ℕ),
      0 < Δ ∧ 0 < τ ∧ Configured B Δ start₀ τ k c th ∧ Δ + Lam Δ k ≤ B • τ ∧
        Premises Δ r ∧ LInstantTimely Δ r ∧
        (∃ n s, r.clk n = c.gate.start_time s ∧ r.clk n < r.gst ∧ ∀ i, Correct i →
          (∀ s' < s, Gate.Opened (r.at' n).os i s') ∧ ¬ Gate.Opened (r.at' n).os i s ∧
          ¬ Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) c.gate (r.at' n).os
            (.open_slot i s)) ∧
        ∃ s₁ s₂, s₁ ≠ s₂ ∧ ∀ s, (s = s₁ ∨ s = s₂) → ∀ i, Correct i →
          ∃ n a, r.lbl n = .on_deadline i s a ∧ r.clk n < r.gst := by
  refine ⟨cW, thG, brun, 33, 1, 0, 1, 2, one_pos, one_pos, configured, paramAssumption, premisesB,
    lInstantTimelyB, ⟨3366, 33, clk_3366, by rw [brun_clk, clk_3366']; decide,
      fun i _ => ⟨fun s' hs' => ?_, ?_, ?_⟩⟩,
    33, 34, by decide, fun s hs i _ => ?_⟩
  · show (orchOf cW).opened (bgs 3366).os i s'
    rw [opened_bgate]; unfold openAt; rw [if_pos hs']; have := i.isLt; omega
  · show ¬ (orchOf cW).opened (bgs 3366).os i 33
    rw [opened_bgate]; unfold openAt; rw [if_neg (by omega), if_pos (by omega)]; omega
  · intro he
    obtain ⟨-, -, -, -, hgate⟩ := Gate.enabled_open_slot_iff.mp he
    have h0 := hgate 0 (by simp [cW, thO])
    have h1 : doneAt 0 i < 3366 := (completed_bgate 3366 0 i).1 h0
    unfold doneAt at h1; rw [if_pos (by omega)] at h1; omega
  · have h1 : 33 ≤ s := by rcases hs with rfl | rfl <;> decide
    have h2 : s < 36 := by rcases hs with rfl | rfl <;> decide
    refine ⟨_, _, lbl_decline h1 h2 i, ?_⟩
    rw [clk_decline h1 h2 i, brun_gst]
    show s + 1 < 36
    rcases hs with rfl | rfl <;> decide

/-! ## The stall, exhibited -/

/-- **The gate's width blocks an opening at its starting time.** At index
3366 the clock reads `33`, slot 33's starting time, before GST; every
correct validator has opened slots 0–32, completed none of them,
participates in each and has halted in none — `B = 33` open instances, the
bound of `run_boundedConcurrency` — and slot 0 is behind slot 33: the
opening of slot 33 is disabled, and slot 33 is still not opened when its
deadline `D_33 = 34` passes. -/
theorem width_blocks :
    brun.clk 3366 = cW.gate.start_time 33 ∧ brun.clk 3366 < brun.gst ∧ ∀ i,
      (∀ y < 33, Gate.Opened (brun.at' 3366).os i y ∧ ¬ Gate.Completed (brun.at' 3366).os i y ∧
        (scOf cW).participating ((brun.at' 3366).sc_state y) i ∧ ¬ HaltedIn (brun.at' 3366) i y) ∧
      cW.gate.behind 0 33 = true ∧
      ¬ Enabled (Gate.relationalTransitionSystem (Fin 4) (ByzNSet 4) ℕ ℕ) cW.gate (brun.at' 3366).os
        (.open_slot i 33) ∧
      ∀ n, brun.clk n ≤ cW.t_dead 33 → ¬ Gate.Opened (brun.at' n).os i 33 := by
  refine ⟨clk_3366, by rw [brun_clk, clk_3366']; decide,
    fun i => ⟨fun y hy => ⟨?_, ?_, ?_, ?_⟩, by decide, ?_, fun n hn => ?_⟩⟩
  · show (orchOf cW).opened (bgs 3366).os i y
    rw [opened_bgate]; unfold openAt; rw [if_pos hy]; have := i.isLt; omega
  · show ¬ (orchOf cW).completed (bgs 3366).os i y
    rw [completed_bgate]; unfold doneAt; rw [if_pos hy]; have := i.isLt; omega
  · show (scOf cW).participating ((bgs 3366).sc_state y) i
    rw [participating_bgs]; left; unfold locSt; have := i.isLt; omega
  · show ¬ (scOf cW).halted ((bgs 3366).sc_state y) i
    rw [halted_bgs]; unfold locSt; have := i.isLt; omega
  · intro he
    obtain ⟨-, -, -, -, hgate⟩ := Gate.enabled_open_slot_iff.mp he
    have h0 := hgate 0 (by simp [cW, thO])
    have h1 : doneAt 0 i < 3366 := (completed_bgate 3366 0 i).1 h0
    unfold doneAt at h1; rw [if_pos (by omega)] at h1; omega
  · show ¬ (orchOf cW).opened (bgs n).os i 33
    have hn' : bclk n ≤ 34 := hn
    have : n < 3570 := by
      by_contra hge
      have := bclk_le_of_le (show 3570 ≤ n by omega)
      have e : bclk 3570 = 35 := (bclk_pre (by decide)).trans (by decide)
      omega
    rw [opened_bgate]; unfold openAt; rw [if_neg (by omega), if_pos (by omega)]; omega

/-- **The stalled slots.** Every correct validator opens a stalled slot
`y < 33` at its starting time, finalizes `X` in it and appends `X` to its
log within that clock reading; it neither halts in it nor completes it
before GST; at GST it halts in it and completes it. -/
theorem run_stalled : ∀ y < 33, ∀ i,
    (∃ n, brun.clk n = cW.gate.start_time y ∧ Gate.Opened (brun.at' n).os i y ∧
      (scOf cW).finalized ((brun.at' n).sc_state y) i QChorus.Witness.X ∧
      Glue.AppendedIn (brun.at' n) i y QChorus.Witness.X) ∧
    (∀ n, brun.clk n < brun.gst → ¬ HaltedIn (brun.at' n) i y ∧ ¬ Gate.Completed (brun.at' n).os i y) ∧
    ∃ n, brun.clk n = brun.gst ∧ HaltedIn (brun.at' n) i y ∧ Gate.Completed (brun.at' n).os i y := by
  intro y hy i
  have := i.isLt
  refine ⟨⟨102 * y + 101, ?_, ?_, ?_, ?_⟩, fun n hn => ⟨?_, ?_⟩, ⟨102 * y + 3799, ?_, ?_, ?_⟩⟩
  · have e := bclk_pre (n := 102 * y + 101) (by omega)
    exact e.trans (by show _ = y; omega)
  · show (orchOf cW).opened (bgs _).os i y
    rw [opened_bgate]; unfold openAt; rw [if_pos hy]; omega
  · show (scOf cW).finalized ((bgs _).sc_state y) i _
    rw [finalized_bgs]; left; exact ⟨hy, rfl, by unfold locSt; omega⟩
  · show (bgs _).local_appended i y _ = true
    rw [appended_bgs]
    refine ⟨?_, ?_⟩
    · unfold blkB; rw [if_neg (by omega)]
    · unfold appAt; rw [if_pos hy]; omega
  · have hn' : bclk n < 36 := hn
    have : n < 3672 := by
      by_contra hge
      have := bclk_le_of_le (show 3672 ≤ n by omega)
      have e : bclk 3672 = 36 := bclk_mid (by decide) (by decide)
      omega
    show ¬ (scOf cW).halted ((bgs n).sc_state y) i
    rw [halted_bgs]; unfold locSt; omega
  · have hn' : bclk n < 36 := hn
    have : n < 3672 := by
      by_contra hge
      have := bclk_le_of_le (show 3672 ≤ n by omega)
      have e : bclk 3672 = 36 := bclk_mid (by decide) (by decide)
      omega
    show ¬ (orchOf cW).completed (bgs n).os i y
    rw [completed_bgate]; unfold doneAt; rw [if_pos hy]; omega
  · exact bclk_mid (by omega) (by omega)
  · show (scOf cW).halted ((bgs _).sc_state y) i
    rw [halted_bgs]; left; exact ⟨hy, by unfold locSt; omega⟩
  · show (orchOf cW).completed (bgs _).os i y
    rw [completed_bgate]; unfold doneAt; rw [if_pos hy]; omega

/-- **The declined slots.** Every correct validator declines slot
`s ∈ {33, 34, 35}` through the glue's `on_deadline` at its deadline
`D_s ≤ GST`, not having opened it; it then halts in it while it has only
declined, having finalized the empty meta-block, still not having opened
it. Slots 33 and 34 have their deadlines before GST. -/
theorem run_declined : ∀ s, 33 ≤ s → s < 36 → ∀ i,
    (∃ n a, brun.lbl n = .on_deadline i s a ∧ brun.clk n = cW.t_dead s ∧ cW.t_dead s ≤ brun.gst ∧
      ∀ m ≤ n, ¬ Gate.Opened (brun.at' m).os i s) ∧
    (∃ n, HaltedIn (brun.at' n) i s ∧ (scOf cW).declined ((brun.at' n).sc_state s) i ∧
      ¬ (scOf cW).participating ((brun.at' n).sc_state s) i ∧
      (scOf cW).finalized ((brun.at' n).sc_state s) i WitnessDecline.X0 ∧
      ¬ Gate.Opened (brun.at' n).os i s) := by
  intro s h1 h2 i
  have := i.isLt
  refine ⟨⟨_, _, lbl_decline h1 h2 i, clk_decline h1 h2 i, by show s + 1 ≤ 36; omega,
    fun m hm => ?_⟩, ⟨102 * s + 182, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show ¬ (orchOf cW).opened (bgs m).os i s
    rw [opened_bgate]; unfold openAt; rw [if_neg (by omega), if_pos h2]; omega
  · show (scOf cW).halted ((bgs _).sc_state s) i
    rw [halted_bgs]; right; left; exact ⟨h1, h2, by unfold locDc; omega⟩
  · show (scOf cW).declined ((bgs _).sc_state s) i
    rw [declined_bgs]; exact ⟨h1, h2, by unfold locDc; omega⟩
  · show ¬ (scOf cW).participating ((bgs _).sc_state s) i
    rw [participating_bgs]; unfold locDc; omega
  · show (scOf cW).finalized ((bgs _).sc_state s) i _
    rw [finalized_bgs]; right; left; exact ⟨h1, h2, rfl, by unfold locDc; omega⟩
  · show ¬ (orchOf cW).opened (bgs _).os i s
    rw [opened_bgate]; unfold openAt; rw [if_neg (by omega), if_pos h2]; omega

/-- Two of the declined slots have their deadlines before GST. -/
theorem declined_before_gst : cW.t_dead 33 < brun.gst ∧ cW.t_dead 34 < brun.gst := by decide

/-- **The declined slots are empty in every correct log.** Whatever a
correct validator appends for slot `s ∈ {33, 34, 35}` is the empty
meta-block, `⊥` at every proposer; and every correct validator appends it
at the slot's deadline, before it opens the slot. -/
theorem declined_empty : ∀ s, 33 ≤ s → s < 36 →
    (∀ n i x, Glue.AppendedIn (brun.at' n) i s x → ∀ p, x p = none) ∧
    ∀ i, ∃ n, brun.clk n = cW.t_dead s ∧ Glue.AppendedIn (brun.at' n) i s WitnessDecline.X0 ∧
      ¬ Gate.Opened (brun.at' n).os i s := by
  intro s h1 h2
  refine ⟨fun n i x hx p => ?_, fun i => ⟨102 * s + 203, ?_, ?_, ?_⟩⟩
  · have h := (appended_bgs n s i x).1 hx
    rw [h.1]; unfold blkB; rw [if_pos ⟨h1, h2⟩]; rfl
  · show bclk _ = s + 1
    unfold bclk; split_ifs <;> omega
  · show (bgs _).local_appended i s _ = true
    rw [appended_bgs]
    refine ⟨?_, ?_⟩
    · unfold blkB; rw [if_pos ⟨h1, h2⟩]
    · unfold appAt; rw [if_neg (by omega), if_pos h2]; have := i.isLt; omega
  · show ¬ (orchOf cW).opened (bgs _).os i s
    rw [opened_bgate]; unfold openAt; rw [if_neg (by omega), if_pos h2]; have := i.isLt; omega

/-- **The catch-up opens the declined slots at GST.** Every correct
validator opens slot `s ∈ {33, 34, 35}` by a step at clock `GST`, at which
it has halted in it; later, still at GST, it participates in it and has
completed it. -/
theorem run_catch_up : ∀ s, 33 ≤ s → s < 36 → ∀ i,
    ∃ n, brun.clk n = brun.gst ∧ HaltedIn (brun.at' n) i s ∧ ¬ Gate.Opened (brun.at' n).os i s ∧
      Gate.Opened (brun.at' (n + 1)).os i s ∧
      ∃ m, n < m ∧ brun.clk m = brun.gst ∧ (scOf cW).participating ((brun.at' m).sc_state s) i ∧
        Gate.Completed (brun.at' m).os i s := by
  intro s h1 h2 i
  have := i.isLt
  refine ⟨102 * s + 433 + i.val, bclk_mid (by omega) (by omega), ?_, ?_, ?_,
    102 * s + 445, by omega, bclk_mid (by omega) (by omega), ?_, ?_⟩
  · show (scOf cW).halted ((bgs _).sc_state s) i
    rw [halted_bgs]; right; left; exact ⟨h1, h2, by unfold locDc; omega⟩
  · show ¬ (orchOf cW).opened (bgs _).os i s
    rw [opened_bgate]; unfold openAt; rw [if_neg (by omega), if_pos h2]; omega
  · show (orchOf cW).opened (bgs _).os i s
    rw [opened_bgate]; unfold openAt; rw [if_neg (by omega), if_pos h2]; omega
  · show (scOf cW).participating ((bgs _).sc_state s) i
    rw [participating_bgs]; right; left; exact ⟨h1, h2, by unfold locDc; omega⟩
  · show (orchOf cW).completed (bgs _).os i s
    rw [completed_bgate]; unfold doneAt; rw [if_neg (by omega), if_pos h2]; omega

/-! ## The proven claims, applied -/

/-- `Λ = 32` and GST `36`: Recovery's antecedent holds from slot `68` on. -/
theorem recovery_appliesB : ∀ s, 68 ≤ s → brun.gst + Lam 1 2 ≤ cW.gate.start_time s := by
  intro s hs
  rw [lam_eq, brun_gst]
  show 36 + 32 ≤ s
  omega

/-- `Composed.liveness` at this run: every slot — the stalled and the
declined slots included — is in every correct log, and halted in, by
`T_s + Λ`. -/
theorem run_liveness : ∀ s i, Correct i →
    ∃ n x, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (brun.at' n) i s x ∧ HaltedIn (brun.at' n) i s :=
  liveness 33 1 0 1 2 cW succW one_pos thG configured brun premisesB

/-- `Composed.totality` at this run: the openings of every slot are within
`3Δ` of one another after GST, and every correct validator opens every
slot, the declined ones included, by `T_s + Λ`. -/
theorem run_totality : ∀ s,
    (∀ n i, Correct i → Gate.Opened (brun.at' n).os i s →
      ∀ j, Correct j → ∃ m, brun.clk m ≤ max (brun.clk n) brun.gst + 3 • 1 ∧
        Gate.Opened (brun.at' m).os j s) ∧
    ∀ i, Correct i → ∃ n, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
      Gate.Opened (brun.at' n).os i s :=
  totality 33 1 0 1 2 cW succW one_pos thG configured brun premisesB

/-- `Composed.recovery` at this run: every slot from `68` on is opened and
participated in by every correct validator by its starting time. -/
theorem run_recovery : ∀ s, 68 ≤ s → ∀ i, Correct i → ∃ n, brun.clk n ≤ cW.gate.start_time s ∧
    Gate.Opened (brun.at' n).os i s ∧ (scOf cW).participating ((brun.at' n).sc_state s) i :=
  fun s hs => recovery 33 1 0 1 2 cW succW one_pos thG configured paramAssumption brun premisesB s
    (recovery_appliesB s hs)

/-- `Composed.censorship` at this run: in every slot from `68` on, the
correct proposer has sent its chunks under a root, and every correct log
has the slot's entry with that root by `T_s + Λ`. -/
theorem run_censorship : ∀ s, 68 ≤ s → ∀ p, Correct (cW.pnode s p) →
    ∃ v : Option Unit, v ≠ none ∧ (∃ n, ∀ R, SentChunk ((brun.at' n).sc_state s).2 p R v) ∧
      ∀ i, Correct i → ∃ n x, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
        Glue.AppendedIn (brun.at' n) i s x ∧ x p = v :=
  fun s hs => censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption brun premisesB
    lInstantTimelyB s (recovery_appliesB s hs)

/-- `Composed.block_censorship` at this run. -/
theorem run_block_censorship : ∀ s, 68 ≤ s → (∃ p, Correct (cW.pnode s p)) →
    ∀ i, Correct i → ∃ n x, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (brun.at' n) i s x ∧ IsBlock x :=
  fun s hs => block_censorship 33 1 0 1 2 cW succW one_pos thG configured paramAssumption brun
    premisesB lInstantTimelyB s (recovery_appliesB s hs)

/-- `Composed.boundedConcurrency` at every state of this run. At index
3366 the bound is reached (`width_blocks`). -/
theorem run_boundedConcurrency (n : ℕ) (i : Fin 4) (hi : Correct i) :
    (¬ ∃ g : Fin (33 + 1) → ℕ, Function.Injective g ∧
      ∀ k, (scOf cW).participating ((brun.at' n).sc_state (g k)) i ∧ ¬ HaltedIn (brun.at' n) i (g k)) ∧
    ∀ x, ¬ HaltedIn (brun.at' n) i x →
      (∃ a, (fbOf cW).hasInput (QChorus.fbPart ((brun.at' n).sc_state x).2) i a) →
        (scOf cW).participating ((brun.at' n).sc_state x) i :=
  boundedConcurrency 33 cW configured.width thG _ (brun.reachable n) i hi

/-- The gate's caller condition (R-tot) at `d_tot = 3Δ`, on its part of
this run (`Composed.caller_totality`). -/
theorem run_callerTotality :
    (orchOf cW).CallerTotality (partRun (projOfAll orch_allB)) (3 • 1) :=
  caller_totality one_pos succW configured premisesB _

/-- The gate's caller condition (R-fin) at `d = 3Δ`, `Δ` and `Λ`, on its
part of this run (`Composed.caller_finalization`). -/
theorem run_callerFinalization :
    (orchOf cW).CallerFinalization (partRun (projOfAll orch_allB)) (3 • 1) 1 (Lam 1 2) :=
  caller_finalization one_pos succW configured premisesB _

end Composed.Witness.Backlog

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Backlog.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.premises_satisfiable

/--
info: 'Composed.Witness.Backlog.width_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.width_blocks

/--
info: 'Composed.Witness.Backlog.run_stalled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_stalled

/--
info: 'Composed.Witness.Backlog.run_declined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_declined

/--
info: 'Composed.Witness.Backlog.declined_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.declined_empty

/--
info: 'Composed.Witness.Backlog.run_catch_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_catch_up

/--
info: 'Composed.Witness.Backlog.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_liveness

/--
info: 'Composed.Witness.Backlog.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_totality

/--
info: 'Composed.Witness.Backlog.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_recovery

/--
info: 'Composed.Witness.Backlog.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_censorship

/--
info: 'Composed.Witness.Backlog.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_block_censorship

/--
info: 'Composed.Witness.Backlog.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_boundedConcurrency

/--
info: 'Composed.Witness.Backlog.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_callerTotality

/--
info: 'Composed.Witness.Backlog.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.run_callerFinalization

/--
info: 'Composed.Witness.Backlog.recovery_appliesB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Backlog.recovery_appliesB
