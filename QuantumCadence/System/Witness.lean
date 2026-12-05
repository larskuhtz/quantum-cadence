import QuantumCadence.System.Witness.Premises

/-! # System.FallbackWitness — the composed system's timed results, with Coda running

A conditional theorem whose premises can never hold together proves nothing,
and a premise about a part that never runs is met vacuously. The composed
system's termination results ([Timed.lean](Timed.lean)) take, besides the
premises on Quantum Chorus's runs, the seam premise `System.CodaAdmissible`:
if a correct validator inputs to Coda, Coda's projected run meets Coda's
timing premises. This file exhibits **one model** in which that antecedent is
true — the fallback path of Algorithm 1 (`alg:qv1`) is taken and Coda runs to
a decision — and every premise and configuration hypothesis of
`System.termination` and `System.accountability_f` holds at once
(`System.FallbackWitness.premises_satisfiable`). Because they are
hypotheses, one model suffices.

`System.termination`, `System.eventual_halting` and `System.halting_by` are
then applied to the run. `System.accountability_f` (Lemma 8
(`lem:qv:acc-f`)) is not: its last premise, that some correct validator has
not finalized by `D + 4Δ`, is false here, since every correct validator
finalizes at clock 3 and `D + 4Δ = 5` (`accountability_f_vacuous`). The
remaining statements say directly what the run does: which meta-block each
correct validator inputs to Coda and when, what Coda decides, which block
each finalizes and when, and that each halts.

## The configuration

* Four validators, `Fin 4`, validator 3 Byzantine: the quorum system
  `System.witnessQuorums` (the concrete family at `n = 4`, `f = 1` of
  [ByzQuorum.lean](../ByzQuorum.lean)), passed as a local instance, never
  chosen by instance search. The correct validators form a supermajority
  (`honestW`).
* One proposer (`proposer := Unit`), at validator 3, so the proposer is
  Byzantine. One root, `()`, which passes the check.
* Time and views `ℕ`, `Δ = 1`, GST 0, deadlines `D = 1`, `D + Δ = 2`,
  `D + 2Δ = 3`. Coda's view `0` (its view 1) has no leader; validator 0 leads
  every later view.

## The run

The Byzantine proposer's chunk reaches validator 0 only. So validator 0 votes
`E1` (root `()`) at clock 0, as soon as it holds every chunk, and validators 1
and 2 vote `E0` (`⊥`) at `D`. No supermajority of votes agrees and no root
has `f + 1 = 2` votes, so at `D + Δ` every correct validator computes the
fallback entry `⊥`, path-votes it, accepts the others' entries and fixes the
clean set `{0, 1, 2}`, all at clock 2; at `D + 2Δ` it adopts `⊥` and inputs
`A` (the entry `val ⊥`) to Coda. Coda runs its view `0` to a decision on `A`
at clock 3; each correct validator finalizes `Xb` (`⊥`) by `fallback_finalize`,
receives the others' `Finalized` messages and halts, which stops Coda. The
clock then moves to 8, where Coda's view timers expire, five `Δ` after they
were set, and the run idles.

| Phase | Clock | Indices | Steps | Count |
|---|---|---|---|---|
| participation | 0 | 0–2 | `participate i` | 3 |
| the one chunk delivered | 0 | 3 | `recv_chunk 0 () (some ())` | 1 |
| validator 0 votes | 0 | 4 | `vote 0 E1` | 1 |
| clock | 0 → 1 | 5 | `tick 1` | 1 |
| votes at `D` | 1 | 6–7 | `vote i E0`, `i = 1, 2` | 2 |
| vote receipts | 1 | 8–16 | `recv_vote i s` | 9 |
| clock | 1 → 2 | 17 | `tick 2` | 1 |
| fallback entries at `D + Δ` | 2 | 18–20 | `entry_fb_bot i ()` | 3 |
| path votes | 2 | 21–23 | `pathvote i F0` | 3 |
| path-vote receipts | 2 | 24–32 | `recv_pathvote i s F0` | 9 |
| acceptances | 2 | 33–41 | `accept_fb i s () none` | 9 |
| clean sets | 2 | 42–44 | `fix_clean i () Q3` | 3 |
| clock | 2 → 3 | 45 | `tick 3` | 1 |
| adoptions at `D + 2Δ` | 3 | 46–48 | `adopt_fb_bot i ()` | 3 |
| inputs to Coda | 3 | 49–51 | `fb_input i A` | 3 |
| Coda's view `0` | 3 | 52–84 | `fb_step`: `VOTE1` receipts (9), locks (3), `VOTE2` receipts (9), acceptances (9), decisions on `A` (3) | 33 |
| fallback finalizations | 3 | 85–87 | `fallback_finalize i A Xb` | 3 |
| `Finalized` receipts | 3 | 88–96 | `recv_finalized i s Xb` | 9 |
| halts (stopping Coda) | 3 | 97–99 | `halt i Xb` | 3 |
| clock | 3 → 8 | 100 | `tick 8` | 1 |
| Coda's timer expiries | 8 | 101–103 | `fb_step`: `expire_timer i 0` | 3 |
| idle | 8, 9, … | 104, … | `tick (n − 95)` | unbounded |

`i` and `s` range over the correct validators `0, 1, 2`. The clock moves only
between phases; at each move no rule of a correct validator is enabled, in
Quantum Chorus ([Quiet.lean](Witness/Quiet.lean) for the moves at 5, 17, 45;
every correct validator has halted by 100) and in Coda (`c_eager`: the moves
are before its inputs or after its stops).

Every composed step is a transition of Coda: its own steps, the inputs, the
stops, and elsewhere the stutter `crash 3`, which leaves the state alone
because validator 3 never takes part. So the projection onto Coda enters its
`k`-th state at index `k`, and Coda's projected run is `crun`, whose
admissibility is proven directly.

## How the proofs are arranged

* [Witness/Coda.lean](Witness/Coda.lean): the configuration; Coda's state at
  each composed index (`cst`, a closed formula in the index), one lemma per
  kind of Coda step, Coda's run `crun` and `crun_admissible`.
* [Witness/Run.lean](Witness/Run.lean): the composed state (`st`, Coda's
  column `cst`), one lemma per kind of step, the labels, the run.
* [Witness/Quiet.lean](Witness/Quiet.lean): the three clock moves at which
  correct validators are active, rule by rule.
* [Witness/Premises.lean](Witness/Premises.lean): each premise on runs as
  its own theorem, and the seam premise.
* This file: the configuration hypotheses, the conjunction, the library
  theorems applied, the direct statements, and the axiom pins. -/

namespace System.FallbackWitness

open QuantumCadence QChorus QChorus.Liveness
open scoped QuantumCadence.Timed

attribute [local instance] witnessQuorums witnessCounting natViewOrder fbW
attribute [local instance high] Pi.instInhabited

/-! ## The configuration hypotheses -/

/-- The correct validators form a supermajority. -/
@[implicit_reducible]
def honestW : ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) witnessQuorums :=
  byzNodeSetFinGen_honest 4 1 (by decide) (fun i => i.val = 3) (by decide)

attribute [local instance] honestW

/-- (S-config) at `Δ = 1`: the path and adoption deadlines are `D + Δ` and
`D + 2Δ`. -/
theorem sconfig : cfg.t_path = cfg.t_dead + 1 ∧ cfg.t_adopt = cfg.t_dead + 2 • 1 := ⟨rfl, rfl⟩

/-- Every view of `ℕ` has a successor. -/
theorem succW : Coda.ViewsHaveSuccessors ℕ :=
  Coda.viewsHaveSuccessors_of_enum (e := natViewOrderEnum)

/-! ## Joint satisfiability -/

/-- **The premises are jointly satisfiable, with Coda running.** At `cfg`
and `run`, with the quorum system `System.witnessQuorums`: the configuration
is valid, `0 < Δ`, the validators and the proposers are finite, the correct
validators form a supermajority, (S-config), every view has a successor;
(N-delivery), (L-eager), (L-instant), (S-clock), (S-timely), every correct
validator participating, the seam premise `CodaAdmissible`, and its
antecedent: a correct validator has started Coda. -/
theorem premises_satisfiable :
    cfg.Valid ∧ (0 : ℕ) < 1 ∧ Nonempty (Fintype (Fin 4)) ∧ Nonempty (Fintype Unit) ∧
    Nonempty (ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) witnessQuorums) ∧
    (cfg.t_path = cfg.t_dead + 1 ∧ cfg.t_adopt = cfg.t_dead + 2 • 1) ∧
    Coda.ViewsHaveSuccessors ℕ ∧
    NDelivery 1 run ∧ LEager run ∧ LInstant 1 run ∧ SClock run ∧ STimely 1 run ∧
    AllParticipate run ∧ System.CodaAdmissible cfg 1 run ∧
    (∃ n i a, Correct i ∧ Coda.StartedWith (fbPart (run.at' n)) i a) :=
  ⟨cfg_valid, one_pos, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨honestW⟩, sconfig, succW, run_delivery,
    run_eager, run_instant, run_clock, run_timely, run_participate, run_codaAdmissible, run_inputs⟩

/-! ## The library theorems, applied -/

/-- `System.termination` (Lemma 4 (`lem:qv:termination`)) at this run:
every correct validator finalizes. -/
theorem run_terminates : ∀ i, Correct i → ∃ n, HasFinalized (run.at' n) i :=
  System.termination (Δ := 1) one_pos succW run run_delivery run_eager run_clock
    run_codaAdmissible run_participate

/-- `System.eventual_halting` (Lemma 5 (`lem:qv:eventualhalting`)) at this
run: every correct validator halts. -/
theorem run_eventually_halts : ∀ i, Correct i → ∃ n, Halted (run.at' n) i :=
  System.eventual_halting (Δ := 1) one_pos succW run run_delivery run_eager run_clock
    run_codaAdmissible run_participate

/-! ## What the run does -/

/-- **Each correct validator inputs `A` to Coda at clock 3**: the step out
of index `49 + i` is its `fb_input` of `A`, and afterwards it has input and
Coda records `A` as its input. -/
theorem run_inputs_at (i : Fin 4) (hi : Correct i) :
    run.lbl (49 + i.val) = .fb_input i A ∧ run.clk (49 + i.val) = 3 ∧
      InputGiven (run.at' (49 + i.val + 1)) i ∧
      Coda.StartedWith (fbPart (run.at' (49 + i.val + 1))) i A := by
  rw [correct_iff] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lbl_run, lblAt_input (by omega) (by omega)]
    simp only [QChorus.Label.fb_input.injEq, Fin.ext_iff, and_true]; omega
  · rw [clk_run]; simp only [clkAt]; split_ifs <;> omega
  · simp only [InputGiven, at_run, st, decide_eq_true_eq]; omega
  · simp +unfoldPartialApp [Coda.StartedWith, fbPart, at_run, st, cst,
      Veil.FieldRepresentation.get]
    omega

/-- **Coda decides `A`, and nothing else**: correct `i` has decided `y` at
index `n` exactly when `y = A` and `n` is past its decision step `82 + i`
(clock 3). -/
theorem run_decides (n : Nat) (i : Fin 4) (y : FbBlock Unit Unit) :
    Coda.HasDecided (fbPart (run.at' n)) i y ↔ i.val < 3 ∧ y = A ∧ 82 + i.val < n := by
  simp +unfoldPartialApp [Coda.HasDecided, fbPart, at_run, st, cst, Veil.FieldRepresentation.get]
  grind

/-- **Each correct validator finalizes `Xb` by `fallback_finalize`, at
clock 3**, within the bound `D + 4Δ = 5` of Lemma 8 (`lem:qv:acc-f`). -/
theorem run_finalizes (i : Fin 4) (hi : Correct i) :
    run.lbl (85 + i.val) = .fallback_finalize i A Xb ∧ run.clk (85 + i.val) = 3 ∧
      run.clk (85 + i.val) ≤ cfg.t_dead + 4 • 1 ∧
      FinalizedAs (run.at' (85 + i.val + 1)) i Xb := by
  rw [correct_iff] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lbl_run, lblAt_finalize (by omega) (by omega)]
    simp only [QChorus.Label.fallback_finalize.injEq, Fin.ext_iff, and_true]; omega
  · rw [clk_run]; simp only [clkAt]; split_ifs <;> omega
  · rw [clk_run, show (4 • 1 : ℕ) = 4 from rfl]; simp only [clkAt, cfg]; split_ifs <;> omega
  · simp only [FinalizedAs, at_run, st, decide_eq_true_eq, true_and]; omega

/-- **Each correct validator halts at clock 3**, and Coda records it as
stopped. -/
theorem run_halts (i : Fin 4) (hi : Correct i) :
    run.lbl (97 + i.val) = .halt i Xb ∧ run.clk (97 + i.val) = 3 ∧
      Halted (run.at' (97 + i.val + 1)) i ∧
      Coda.HasStopped (fbPart (run.at' (97 + i.val + 1))) i := by
  rw [correct_iff] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lbl_run, lblAt_halt (by omega) (by omega)]
    simp only [QChorus.Label.halt.injEq, Fin.ext_iff, and_true]; omega
  · rw [clk_run]; simp only [clkAt]; split_ifs <;> omega
  · simp only [Halted, at_run, st, decide_eq_true_eq]; omega
  · simp +unfoldPartialApp [Coda.HasStopped, fbPart, at_run, st, cst,
      Veil.FieldRepresentation.get]
    omega

/-- Every correct validator has finalized by clock 3. -/
theorem finalized_by (i : Fin 4) (hi : Correct i) : FinalizedBy run i 3 := by
  rw [correct_iff] at hi
  refine ⟨86 + i.val, ?_, Xb, ?_⟩
  · rw [clk_run]; simp only [clkAt]; split_ifs <;> omega
  · simp only [FinalizedAs, at_run, st, decide_eq_true_eq, true_and]; omega

/-- `System.halting_by` (Lemma 5 (`lem:qv:eventualhalting`)) at this run:
every correct validator has finalized by clock 3, so every correct validator
has halted by `max(3, GST) + Δ = 4`. -/
theorem run_halting_by : ∀ i, Correct i → HaltedBy run i 4 :=
  System.halting_by (Δ := 1) one_pos run run_delivery run_eager 3 finalized_by

/-- **`System.accountability_f` does not apply here**: its premise that some
correct validator has not finalized by `D + 4Δ` is false at this run. -/
theorem accountability_f_vacuous :
    ¬ ∃ i, Correct i ∧ ¬ FinalizedBy run i (cfg.t_dead + 4 • 1) := by
  rintro ⟨i, hi, hn⟩
  obtain ⟨n, hn3, x, hx⟩ := finalized_by i hi
  exact hn ⟨n, le_trans hn3 (by decide), x, hx⟩

/-! ## The pinned trust base -/

/--
info: 'System.FallbackWitness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms premises_satisfiable

/--
info: 'System.FallbackWitness.run_terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_terminates

/--
info: 'System.FallbackWitness.run_eventually_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_eventually_halts

/--
info: 'System.FallbackWitness.run_inputs_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_inputs_at

/--
info: 'System.FallbackWitness.run_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_decides

/--
info: 'System.FallbackWitness.run_finalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_finalizes

/--
info: 'System.FallbackWitness.run_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_halts

/--
info: 'System.FallbackWitness.run_halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_halting_by

/--
info: 'System.FallbackWitness.accountability_f_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms accountability_f_vacuous

/--
info: 'System.FallbackWitness.run_delivery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_delivery

/--
info: 'System.FallbackWitness.run_eager' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_eager

/--
info: 'System.FallbackWitness.run_instant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_instant

/--
info: 'System.FallbackWitness.run_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_clock

/--
info: 'System.FallbackWitness.run_timely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_timely

/--
info: 'System.FallbackWitness.run_participate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_participate

/--
info: 'System.FallbackWitness.run_codaAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_codaAdmissible

/--
info: 'System.FallbackWitness.run_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_inputs

/--
info: 'System.FallbackWitness.crun_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms crun_admissible

/--
info: 'System.FallbackWitness.cfg_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cfg_valid

/--
info: 'System.FallbackWitness.succW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms succW

end System.FallbackWitness
