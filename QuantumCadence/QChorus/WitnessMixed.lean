import QuantumCadence.QChorus.WitnessMixed.Premises
import QuantumCadence.Composed.Witness.Fallback

/-! # QChorus.WitnessMixed — the mixed case, with Coda running

[FixedSchedule.md](../../docs/FixedSchedule.md) §4.3, "the mixed case is
real": some correct validators have only declined, at least one correct
validator participates, holds `2f` correct `⊥` votes and one positive vote,
forms a fallback entry and so blocks the fast path; the validators that have
only declined can do nothing more until they are brought in, and the slot
ends through Coda once they are. Case A of slot halting
(`QChorus.slot_halting`) covers this case through bounded halting
(`QChorus.bounded_halting`), and the term `ℓ_fb` of its bound is spent here.

This file exhibits such a run of one Quantum Chorus slot over Coda, shows
that every premise of `QChorus.bounded_halting` and of `QChorus.slot_halting`
holds on it, with the fallback part admissible for the bound
(`FbBoundedAdmissible (Coda.TimedBoundedAdmissible 1 2)`) and its guard met
(a correct validator inputs to Coda), and applies both theorems to it
(`run_bounded_halting`, `run_slot_halting`).

## The configuration

That of the fallback witness ([System/Witness.lean](../System/Witness.lean)):
`Fin 4`, validator 3 Byzantine (the quorum system `System.witnessQuorums`,
`n = 4`, `f = 1`, passed as a local instance and checked by an `example` to
be the one in scope); one proposer, at validator 3; one root `()`, which
passes the check; `Δ = 1`, GST 0, `D = 1`, `D + Δ = 2`, `D + 2Δ = 3`;
Coda's view `0` leaderless, validator 0 the leader of every later view.

## The run

Validator 0 participates at clock 0; validators 1 and 2 are not opened in
time. The Byzantine proposer's chunk reaches validator 0 only, which votes
`E1` (root `()`) at once. At `D` validators 1 and 2 **decline**: each casts
`E0` (`⊥`) and records that it has declined. Every correct validator
receives the three correct votes. At `D + Δ` validator 0 holds `2f = 2`
correct `⊥` votes and one positive vote: no value is named by `2f + 1` of
them and no root by `f + 1`, so it forms the **fallback entry `⊥`**, sends
the path vote `F0` and accepts its own entry. Validators 1 and 2, which have
only declined, receive `F0` but can do nothing more: they hold no fast entry,
not even for `⊥`, so they send no path vote, and validator 0 obtains no
clean set. The clock moves to `D + 2Δ` with no rule enabled (`mquiet22`). At
clock 3 validators 1 and 2 **participate** (as the gate's catch-up would make
them), form the fallback entry `⊥` from the same votes, path-vote `F0`;
every correct validator accepts every entry, fixes the clean set
`{0, 1, 2}`, adopts `⊥` and **inputs `A` to Coda**. From there on the run is
the fallback witness's: Coda decides `A` at clock 3, each correct validator
finalizes the empty meta-block through the fallback, receives the others'
`Finalized` messages and halts; Coda's timers expire at clock 8.

| Phase | Clock | Indices | Steps | Count |
|---|---|---|---|---|
| validator 0 participates | 0 | 0 | `participate 0` | 1 |
| the one chunk delivered | 0 | 1 | `recv_chunk 0 () (some ())` | 1 |
| validator 0 votes | 0 | 2 | `vote 0 E1` | 1 |
| it receives its vote | 0 | 3 | `recv_vote 0 0 E1` | 1 |
| clock | 0 → 1 | 4 | `tick 1` | 1 |
| declines at `D` | 1 | 5–6 | `decline i E0`, `i = 1, 2` | 2 |
| vote receipts | 1 | 7–14 | `recv_vote i s` | 8 |
| clock | 1 → 2 | 15 | `tick 2` | 1 |
| validator 0's fallback entry | 2 | 16 | `entry_fb_bot 0 ()` | 1 |
| its path vote | 2 | 17 | `pathvote 0 F0` | 1 |
| received by itself, accepted | 2 | 18–19 | `recv_pathvote 0 0 F0`, `accept_fb 0 0 () none` | 2 |
| received by the declined | 2 | 20–21 | `recv_pathvote i 0 F0`, `i = 1, 2` | 2 |
| clock | 2 → 3 | 22 | `tick 3` | 1 |
| the declined participate | 3 | 23–24 | `participate i`, `i = 1, 2` | 2 |
| their fallback entries | 3 | 25–26 | `entry_fb_bot i ()` | 2 |
| their path votes | 3 | 27–28 | `pathvote i F0` | 2 |
| their receipts | 3 | 29–34 | `recv_pathvote i s F0`, `s = 1, 2` | 6 |
| acceptances | 3 | 35–42 | `accept_fb i s () none` | 8 |
| clean sets | 3 | 43–45 | `fix_clean i () Q3` | 3 |
| adoptions | 3 | 46–48 | `adopt_fb_bot i ()` | 3 |
| inputs to Coda, … | 3 | 49 on | as the fallback witness from its index 49 | |

The proofs: Coda's part and the clock in
[WitnessMixed/Coda.lean](WitnessMixed/Coda.lean), the run in
[WitnessMixed/Run.lean](WitnessMixed/Run.lean), the three clock moves at
which correct validators are active in
[WitnessMixed/Quiet.lean](WitnessMixed/Quiet.lean), the premises in
[WitnessMixed/Premises.lean](WitnessMixed/Premises.lean). -/

namespace QChorus.WitnessMixed

open QuantumCadence QChorus QChorus.Liveness
open scoped QuantumCadence.Timed

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
  System.FallbackWitness.fbW System.FallbackWitness.honestW
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `System.witnessQuorums`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = System.witnessQuorums := rfl

/-- The correct validators are `0, 1, 2`. -/
theorem correct_iff' (i : Fin 4) : Correct i ↔ i.val < 3 := System.FallbackWitness.correct_iff i

/-! ## What the run does -/

/-- **The mixed case at `D + Δ`** (index 16, clock 2): validator 0
participates and holds `2f = 2` correct votes that are `⊥`, from
validators 1 and 2, and one that is positive, its own; validators 1 and 2
have declined and do not participate. -/
theorem run_mixed :
    mrun.clk 16 = 2 ∧ Participating (mrun.at' 16) 0 ∧
      HoldsVote (mrun.at' 16) 0 1 System.FallbackWitness.E0 ∧
      HoldsVote (mrun.at' 16) 0 2 System.FallbackWitness.E0 ∧
      HoldsVote (mrun.at' 16) 0 0 System.FallbackWitness.E1 ∧
      (∀ j : Fin 4, j.val = 1 ∨ j.val = 2 →
        Declined (mrun.at' 16) j ∧ ¬ Participating (mrun.at' 16) j) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, fun j hj => ⟨?_, ?_⟩⟩ <;>
    simp [Participating, Declined, HoldsVote, at_mrun, mst] <;> omega

/-- **Validator 0 forms the fallback entry `⊥` at clock 2**, the step out
of index 16, and sends its path vote with it. -/
theorem run_fallback_entry :
    mrun.lbl 16 = .entry_fb_bot 0 () ∧ mrun.clk 16 = 2 ∧
      EntryFb (mrun.at' 17) 0 () none ∧ SentPathVote (mrun.at' 18) 0 System.FallbackWitness.F0 := by
  refine ⟨mlbl_entry0 le_rfl (by omega), rfl, ?_, ?_⟩ <;>
    simp [EntryFb, SentPathVote, at_mrun, mst]

/-- **The declined validators do not participate before clock 3**: at every
index whose clock is below 3, validators 1 and 2 do not participate. -/
theorem run_declined_wait (n : Nat) (hn : mrun.clk n < 3) (j : Fin 4) (hj : j.val = 1 ∨ j.val = 2) :
    ¬ Participating (mrun.at' n) j := by
  rw [clk_mrun] at hn
  simp only [mclk] at hn
  simp only [Participating, at_mrun, mst, decide_eq_true_eq]
  split_ifs at hn <;> omega

/-- **Each correct validator inputs `A` to Coda at clock 3**: the step out
of index `49 + i` is its `fb_input` of `A`. -/
theorem run_inputs_at (i : Fin 4) (hi : Correct i) :
    mrun.lbl (49 + i.val) = .fb_input i System.FallbackWitness.A ∧ mrun.clk (49 + i.val) = 3 ∧
      InputGiven (mrun.at' (49 + i.val + 1)) i ∧
      Coda.StartedWith (fbPart (mrun.at' (49 + i.val + 1))) i System.FallbackWitness.A := by
  rw [correct_iff'] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lbl_mrun, mlbl_input (by omega) (by omega)]
    simp only [QChorus.Label.fb_input.injEq, Fin.ext_iff, and_true]; omega
  · rw [clk_mrun]; simp only [mclk]; split_ifs <;> omega
  · simp only [InputGiven, at_mrun, mst, decide_eq_true_eq]; omega
  · simp +unfoldPartialApp [Coda.StartedWith, fbPart, at_mrun, mst, System.FallbackWitness.cst,
      Veil.FieldRepresentation.get]
    omega

/-- **Each correct validator halts at clock 3**, and Coda records it as
stopped. -/
theorem run_halts (i : Fin 4) (hi : Correct i) :
    mrun.lbl (97 + i.val) = .halt i System.FallbackWitness.Xb ∧ mrun.clk (97 + i.val) = 3 ∧
      Halted (mrun.at' (97 + i.val + 1)) i ∧
      Coda.HasStopped (fbPart (mrun.at' (97 + i.val + 1))) i := by
  rw [correct_iff'] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lbl_mrun, mlbl_halt (by omega) (by omega)]
    simp only [QChorus.Label.halt.injEq, Fin.ext_iff, and_true]; omega
  · rw [clk_mrun]; simp only [mclk]; split_ifs <;> omega
  · simp only [Halted, at_mrun, mst, decide_eq_true_eq]; omega
  · simp +unfoldPartialApp [Coda.HasStopped, fbPart, at_mrun, mst, System.FallbackWitness.cst,
      Veil.FieldRepresentation.get]
    omega

/-! ## The fallback part, admissible for the bound -/

/-- **The fallback part is admissible for the bound** at `k = 2`: Coda's
part of the run is admissible (`mrun_codaAdmissible`), (L-rotation) holds
at `k = 2`, and (T-bounded) holds since no view is entered before GST `= 0`. -/
theorem fbBounded :
    FbBoundedAdmissible
      (Coda.TimedBoundedAdmissible (th := System.codaTheory System.FallbackWitness.cfg) (1 : ℕ) 2)
      mrun := by
  rintro ⟨n, i, a, hi, hin⟩
  obtain ⟨p, r', h1, h2, h3, hadm⟩ := mrun_codaAdmissible ⟨n, i, a, hi, hin⟩
  refine ⟨p, r', h1, h2, h3, hadm, System.FallbackWitness.c_rotation, ?_⟩
  intro m j V _ _ hm
  have hg : r'.gst = 0 := h3.symm.trans (partRun_gst p)
  rw [hg] at hm
  exact absurd hm (Nat.not_lt_zero _)

/-- **The guard is met**: a correct validator (validator 0) has input to
Coda, so `fbBounded` is not vacuous. -/
theorem fbBounded_nonvacuous :
    ∃ n i a, Correct i ∧ System.FallbackWitness.fbW.hasInput (fbPart (mrun.at' n)) i a :=
  mrun_inputs

/-! ## Joint satisfiability and the claims applied -/

/-- **The premises of `QChorus.bounded_halting` and `QChorus.slot_halting`
are jointly satisfiable in the mixed case**, at the rotation window `k = 2`:
`0 < Δ`, `0 ≤ ℓ_fb`, `0 ≤ d` at `d = 3`, finitely many validators, a correct
supermajority, the vectors, the fallback accepting inputs, (S-config), Coda's
bounded decision at `ℓ_fb = 23`; (N-delivery), (L-eager), (S-clock), the
fallback part admissible for the bound, synchronized participation at
tolerance `3`, every correct validator participating by clock 3 and active
by clock 1 — and the fallback part's guard is met: a correct validator
inputs to Coda. -/
theorem premises_satisfiable :
    (0 : ℕ) < 1 ∧ (0 : ℕ) ≤ (9 * 2 + 5) • 1 ∧ (0 : ℕ) ≤ 3 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) System.witnessQuorums ∧
    QChorus.VectorsExist (fb := System.FallbackWitness.fbW) System.FallbackWitness.thW ∧
    QChorus.FbAcceptsInputs (nset := System.witnessQuorums) (fb := System.FallbackWitness.fbW) ∧
    SConfig System.FallbackWitness.thW 1 ∧
    System.FallbackWitness.fbW.BoundedDecision
      (Coda.TimedBoundedAdmissible (th := System.codaTheory System.FallbackWitness.cfg) (1 : ℕ) 2)
      ((9 * 2 + 5) • 1) ∧
    NDelivery 1 mrun ∧ LEager mrun ∧ SClock mrun ∧
    FbBoundedAdmissible
      (Coda.TimedBoundedAdmissible (th := System.codaTheory System.FallbackWitness.cfg) (1 : ℕ) 2)
      mrun ∧
    SyncParticipationWithin 3 mrun ∧
    (∀ i, Correct i → ParticipatesBy mrun i 3) ∧ (∀ i, Correct i → ActiveBy mrun i 1) ∧
    (∃ n i a, Correct i ∧ System.FallbackWitness.fbW.hasInput (fbPart (mrun.at' n)) i a) :=
  ⟨one_pos, Nat.zero_le _, Nat.zero_le _, inferInstance, Composed.Witness.Fallback.cqe,
    System.vectorsExist _, System.fbAcceptsInputs _, System.FallbackWitness.sconfig,
    Composed.Witness.Fallback.codaBoundedDecision 2, mrun_delivery, mrun_eager, mrun_clock,
    fbBounded, mrun_sync, mparticipates_by, mactive_by, fbBounded_nonvacuous⟩

/-- **Bounded halting, applied in the mixed case**, at `k = 2`
(`ℓ_fb = 23`): every correct validator participates by clock 3, so every
correct validator has halted by `max(3, GST, D) + 4Δ + ℓ_fb = 30`. The run
halts at clock 3. -/
theorem run_bounded_halting (i : Fin 4) (hi : Correct i) : HaltedBy mrun i 30 :=
  QChorus.bounded_halting System.FallbackWitness.thW 1 _ _ one_pos (Nat.zero_le _) inferInstance
    Composed.Witness.Fallback.cqe (System.vectorsExist _) (System.fbAcceptsInputs _)
    System.FallbackWitness.sconfig (Composed.Witness.Fallback.codaBoundedDecision 2) mrun
    mrun_delivery mrun_eager mrun_clock fbBounded 3 mparticipates_by i hi

/-- **Slot halting, applied in the mixed case**, at `k = 2` (`ℓ_fb = 23`)
and tolerance `d = 3`: every correct validator is active by clock 1
(validator 0 participates, validators 1 and 2 have declined), so every
correct validator has halted by `max(1, GST, D) + 2Δ + d + 4Δ + ℓ_fb = 33`.
Its case A applies: a correct validator participates before
`max(1, GST) + 2Δ = 3`. -/
theorem run_slot_halting (i : Fin 4) (hi : Correct i) : HaltedBy mrun i 33 :=
  QChorus.slot_halting System.FallbackWitness.thW 1 _ _ 3 one_pos (Nat.zero_le _) (Nat.zero_le _)
    inferInstance Composed.Witness.Fallback.cqe (System.vectorsExist _)
    (System.fbAcceptsInputs _) System.FallbackWitness.sconfig
    (Composed.Witness.Fallback.codaBoundedDecision 2) mrun mrun_delivery mrun_eager mrun_clock
    fbBounded mrun_sync 1 mactive_by i hi

end QChorus.WitnessMixed

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessMixed.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.premises_satisfiable

/--
info: 'QChorus.WitnessMixed.run_bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_bounded_halting

/--
info: 'QChorus.WitnessMixed.run_slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_slot_halting

/--
info: 'QChorus.WitnessMixed.run_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_mixed

/--
info: 'QChorus.WitnessMixed.run_fallback_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_fallback_entry

/--
info: 'QChorus.WitnessMixed.run_declined_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_declined_wait

/--
info: 'QChorus.WitnessMixed.run_inputs_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_inputs_at

/--
info: 'QChorus.WitnessMixed.run_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.run_halts

/--
info: 'QChorus.WitnessMixed.fbBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.fbBounded

/--
info: 'QChorus.WitnessMixed.mcrun_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.mcrun_admissible
