import QuantumCadence.Composed.Schedule

/-! # Composed.Concurrency — bounded concurrency of the composed system

[FixedSchedule.md](../../docs/FixedSchedule.md) §3, §4.6.
`Composed.boundedConcurrency` (`BoundedConcurrencyClaim`): at every reachable
state, a correct validator participates in no `B + 1` distinct instances it
has not halted in, and has given the fallback consensus an input only in
instances it participates in. So it runs Coda in at most `B` slots at a
time. A state property: no run premise.

The proof: an instance a correct validator participates in is opened
(the glue's `participating_opened`); among `B + 1` distinct slots the
largest is at least `B` above the smallest, and an opened slot has every
slot `B` below it halted in (`Composed.bounded_concurrency_state_nat`, the
gate's invariant through the glue). A validator that does not participate
has given the fallback consensus no input (Quantum Chorus's
`nonpart_no_fallback`). -/

open QuantumCadence
open scoped QuantumCadence.Timed

namespace Composed

open Classical

attribute [local instance] Gate.natSlotOrder

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [vord : TotalOrderWithMinimum view]

omit [Inhabited proposer] in
/-- Among `B + 1` distinct numbers the largest is at least `B` above the
smallest. -/
theorem spread {B : ℕ} (g : Fin (B + 1) → ℕ) (hg : Function.Injective g) :
    ∃ a b, g b + B ≤ g a := by
  set S := Finset.univ.image g
  have hne : S.Nonempty := ⟨g 0, Finset.mem_image_of_mem g (Finset.mem_univ 0)⟩
  have hcard : S.card = B + 1 := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun x hx =>
    Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Icc] at hle
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (S.max'_mem hne)
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (S.min'_mem hne)
  exact ⟨a, b, by rw [ha, hb]; omega⟩

/-- **Bounded concurrency** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3, §4.6): with a gate `B` slots wide, at every reachable state of the
composed system, a correct validator participates in no `B + 1` distinct
instances it has not halted in, and has given the fallback consensus an
input in an instance it has not halted in only if it participates in it. -/
theorem boundedConcurrency (B : ℕ) (c : Config node nodeset ℕ proposer root time view) :
    BoundedConcurrencyClaim B c := by
  intro hw th st hr i hi
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hinj, hg⟩
    obtain ⟨a, b, hab⟩ := spread g hinj
    have hop : Gate.Opened st.os i (g a) :=
      Glue.reachable_participating_opened (orch := orchOf c) (sc := scOf c) hr i (g a) ⟨hi, (hg a).1⟩
    exact (hg b).2 (bounded_concurrency_state_nat hw hr hi hop hab)
  · intro x _ ⟨a, ha⟩
    by_contra hnp
    have h : (scOf c).reachable (st.sc_state x) :=
      Glue.reachable_sc_reachable (orch := orchOf c) (sc := scOf c) hr x
    have ht : (st.sc_state x).1 = x :=
      Glue.reachable_sc_tagged (orch := orchOf c) (sc := scOf c) hr x
    generalize st.sc_state x = q at h ht hnp ha
    obtain ⟨y, q⟩ := q
    cases ht
    exact (QChorus.reachable_nonpart_no_fallback (fb := fbOf c) h i ⟨hi, hnp⟩).2.2.2.2.2.2.2 a ha

end Composed

/-! ## The pinned trust base -/

/--
info: 'Composed.boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.boundedConcurrency
