import QuantumCadence.System.Witness
import QuantumCadence.QChorus.Liveness.Bounded

/-! # Composed.Witness.Fallback — bounded halting with Coda running

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3, the
reading after C4's gap G1. The premise of the bounded claims about the
fallback part, `FbBoundedAdmissible`, is guarded: it asks something only
once a correct validator has input to the fallback consensus. Every other
witness of `QChorus.bounded_halting` and `QChorus.slot_halting`, the
composed witness included ([Witness.lean](../Witness.lean)), has no input,
so the premise holds there vacuously and the term `ℓ_fb` of the bound is
never exercised.

This file takes the run of the fallback witness
([System/Witness.lean](../../System/Witness.lean)), in which no root gathers
`f + 1` votes, every correct validator inputs the meta-block `A` to Coda at
`D + 2Δ`, Coda decides `A`, and every correct validator finalizes the empty
meta-block through the fallback and halts. On it:

* the fallback part is admissible for the bound at the rotation window
  `k = 2` (`Coda.TimedBoundedAdmissible 1 2`: Coda's run is admissible, its
  leader schedule has a correct leader in every two views, and (T-bounded)
  holds since GST is `0`), and the guard's antecedent holds: a correct
  validator has input to Coda (`fbBounded_nonvacuous`);
* every other premise of `QChorus.bounded_halting` holds
  (`premises_satisfiable`), and the theorem is applied
  (`run_bounded_halting`): every correct validator halts by
  `max(t, GST, D) + 4Δ + ℓ_fb = 28` with `ℓ_fb = (9k + 5)Δ = 23`. The run
  itself halts at clock 3. -/

namespace Composed.Witness.Fallback

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
  System.FallbackWitness.fbW System.FallbackWitness.honestW
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `System.witnessQuorums`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = System.witnessQuorums := rfl

/-- **Coda decides within `(9k + 5)Δ`** at this configuration, read as the
hypothesis `BoundedDecision` of the bounded claims (`Δ = 1`):
`Coda.bounded_decision_timed`. -/
theorem codaBoundedDecision (k : Nat) :
    System.FallbackWitness.fbW.BoundedDecision
      (Coda.TimedBoundedAdmissible (th := System.codaTheory System.FallbackWitness.cfg) (1 : ℕ) k)
      ((9 * k + 5) • (1 : ℕ)) := by
  intro tr adm t hgst hin hnostop p hp
  exact Coda.bounded_decision_timed one_pos (System.entryVectorsAreMetaBlocks _)
    System.FallbackWitness.succW k tr adm t hgst hin hnostop p hp

/-- **The fallback part is admissible for the bound** at `k = 2`: Coda's
part of the run is admissible (`System.FallbackWitness.run_codaAdmissible`),
(L-rotation) holds at `k = 2`, and (T-bounded) holds since no view is
entered before GST `= 0`. -/
theorem fbBounded :
    FbBoundedAdmissible
      (Coda.TimedBoundedAdmissible (th := System.codaTheory System.FallbackWitness.cfg) (1 : ℕ) 2)
      System.FallbackWitness.run := by
  rintro ⟨n, i, a, hi, hin⟩
  obtain ⟨p, r', h1, h2, h3, hadm⟩ := System.FallbackWitness.run_codaAdmissible ⟨n, i, a, hi, hin⟩
  refine ⟨p, r', h1, h2, h3, hadm, System.FallbackWitness.c_rotation, ?_⟩
  intro m j V _ _ hm
  have hg : r'.gst = 0 := h3.symm.trans (partRun_gst p)
  rw [hg] at hm
  exact absurd hm (Nat.not_lt_zero _)

/-- **The guard is met**: a correct validator (validator 0) has input to
Coda, so `fbBounded` is not vacuous. -/
theorem fbBounded_nonvacuous :
    ∃ n i a, Correct i ∧
      System.FallbackWitness.fbW.hasInput (fbPart (System.FallbackWitness.run.at' n)) i a :=
  System.FallbackWitness.run_inputs

/-- Every correct validator participates by clock 0. -/
theorem participates_by (i : Fin 4) (hi : Correct i) :
    ParticipatesBy System.FallbackWitness.run i 0 :=
  ⟨3, by show System.FallbackWitness.clkAt 3 ≤ 0; decide, System.FallbackWitness.participating_3 i hi⟩

/-- A supermajority of correct validators exists. -/
theorem cqe : @CorrectQuorumExists (Fin 4) (ByzNSet 4) System.witnessQuorums :=
  (correctQuorumExists_iff_honestQuorum _).mpr ⟨System.FallbackWitness.honestW⟩

/-- **The premises of `QChorus.bounded_halting` are jointly satisfiable
with the fallback path taken**, at the rotation window `k = 2`: `0 < Δ`,
`0 ≤ ℓ_fb`, finitely many validators, a correct supermajority, the vectors,
the fallback accepting inputs, (S-config), Coda's bounded decision at
`ℓ_fb = 23`; (N-delivery), (L-eager), (S-clock), the fallback part
admissible for the bound, and every correct validator participating by
clock 0 — and the fallback part's guard is met: a correct validator inputs
to Coda. -/
theorem premises_satisfiable :
    (0 : ℕ) < 1 ∧ (0 : ℕ) ≤ (9 * 2 + 5) • 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) System.witnessQuorums ∧
    QChorus.VectorsExist (fb := System.FallbackWitness.fbW) System.FallbackWitness.thW ∧
    QChorus.FbAcceptsInputs (nset := System.witnessQuorums) (fb := System.FallbackWitness.fbW) ∧
    SConfig System.FallbackWitness.thW 1 ∧
    System.FallbackWitness.fbW.BoundedDecision
      (Coda.TimedBoundedAdmissible (th := System.codaTheory System.FallbackWitness.cfg) (1 : ℕ) 2)
      ((9 * 2 + 5) • 1) ∧
    NDelivery 1 System.FallbackWitness.run ∧ LEager System.FallbackWitness.run ∧
    SClock System.FallbackWitness.run ∧
    FbBoundedAdmissible
      (Coda.TimedBoundedAdmissible (th := System.codaTheory System.FallbackWitness.cfg) (1 : ℕ) 2)
      System.FallbackWitness.run ∧
    (∀ i, Correct i → ParticipatesBy System.FallbackWitness.run i 0) ∧
    (∃ n i a, Correct i ∧
      System.FallbackWitness.fbW.hasInput (fbPart (System.FallbackWitness.run.at' n)) i a) :=
  ⟨one_pos, Nat.zero_le _, inferInstance, cqe, System.vectorsExist _, System.fbAcceptsInputs _,
    System.FallbackWitness.sconfig, codaBoundedDecision 2, System.FallbackWitness.run_delivery,
    System.FallbackWitness.run_eager, System.FallbackWitness.run_clock, fbBounded, participates_by,
    fbBounded_nonvacuous⟩

/-- **Bounded halting, applied with Coda running**, at `k = 2`
(`ℓ_fb = 23`): every correct validator participates by clock 0, so every
correct validator has halted by `max(0, GST, D) + 4Δ + ℓ_fb = 28`. -/
theorem run_bounded_halting (i : Fin 4) (hi : Correct i) :
    HaltedBy System.FallbackWitness.run i 28 :=
  QChorus.bounded_halting System.FallbackWitness.thW 1 _ _ one_pos (Nat.zero_le _) inferInstance cqe
    (System.vectorsExist _) (System.fbAcceptsInputs _) System.FallbackWitness.sconfig
    (codaBoundedDecision 2) System.FallbackWitness.run System.FallbackWitness.run_delivery
    System.FallbackWitness.run_eager System.FallbackWitness.run_clock fbBounded 0 participates_by i hi

end Composed.Witness.Fallback

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Fallback.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Fallback.premises_satisfiable

/--
info: 'Composed.Witness.Fallback.run_bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Fallback.run_bounded_halting
