import QuantumCadence.QChorus.Certify
import QuantumCadence.QChorus.Liveness.Halting

/-! # QChorus.Halting — the halting gadget's timed results

The timed claims about the halting gadget
([Claims.lean](Claims.lean)), proven for every fallback consensus that meets
the safety level of the contract:

| Result | Paper |
|---|---|
| `QChorus.finalize_after_halt` | Claim 2 (`clm:qv:halting`), with "active" for "participating" |
| `QChorus.halting_by` | Lemma 5 (`lem:qv:eventualhalting`), second part |
| `QChorus.halting_bound` | Section 4.1 (`sec:qv:description`), "On halting" |
| `QChorus.halting_totality` | the same, with "active" for "participating" |
| `QChorus.slot_totality` | none: [FixedSchedule.md](../../docs/FixedSchedule.md) §3.1, §4.2 |

The proofs are in [Liveness/Halting.lean](Liveness/Halting.lean), from three
safety facts of the model; this file takes those facts from the model's
certificate ([Certify.lean](Certify.lean)). The premises of each result are
the ones its claim lists, and nothing else. -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical

section Halting

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- The three safety facts the halting proofs use hold in every reachable
state: they are declared properties of the model, proven in its
certificate. -/
theorem safetyFacts
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) :
    Liveness.SafetyFacts th where
  rcv_finalized_backed _ hr i s x hi hs h := QChorus.reachable_rcv_finalized_backed hr i s x ⟨hi, hs, h⟩
  one_finalized_msg _ hr s x x' hs h h' := QChorus.reachable_one_finalized_msg hr s x x' ⟨hs, h, h'⟩
  agreement _ hr i i' x x' hi hi' h h' := QChorus.reachable_agreement hr i i' x x' ⟨hi, hi', h, h'⟩

/-- **Finalization after a halt** (Claim 2 (`clm:qv:halting`)): if a correct
validator has halted by `H`, every correct validator that is active
(participates or has declined) by `S` has finalized by `max(S, H, GST) + Δ`.
Premises: (N-delivery), (L-eager); finitely many validators; `0 < Δ`. -/
theorem finalize_after_halt
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time) :
    FinalizeAfterHaltClaim th Δ :=
  Liveness.finalize_after_halt_of (safetyFacts th)

/-- **Halting, second part** (Lemma 5 (`lem:qv:eventualhalting`)): if every
correct validator has finalized by `T`, every correct validator has halted
by `max(T, GST) + Δ`. Premises: (N-delivery), (L-eager); finitely many
validators, a supermajority of correct ones, a fallback consensus that
accepts a stop; `0 < Δ`. -/
theorem halting_by
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time) :
    HaltingByClaim th Δ :=
  Liveness.halting_by_of (safetyFacts th)

/-- **The halting bound** (Section 4.1 (`sec:qv:description`), "On
halting"): if a correct validator has halted by `H` and every correct
validator participates by `T`, every correct validator has halted by
`max(T, H, GST) + 2Δ`. Premises: those of the two results above. -/
theorem halting_bound
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time) :
    HaltingBoundClaim th Δ :=
  Liveness.halting_bound_of (safetyFacts th)

/-- **Halting totality** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3.1): if a correct validator has halted by `H` and every correct validator
is active (participates or has declined) by `T`, every correct validator has
halted by `max(T, H, GST) + 2Δ`. Premises: those of the halting bound. -/
theorem halting_totality
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time) :
    HaltingTotalityClaim th Δ :=
  Liveness.halting_totality_of (safetyFacts th)

/-- **Slot totality** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3.1): under the caller conditions `NoEarlyStart` and `PunctualActivity`, if a
correct validator has halted by `t`, every correct validator has halted by
`max(t, GST) + 3Δ`. Premises: those of the halting bound, and (S-clock). -/
theorem slot_totality
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time) :
    SlotTotalityClaim th Δ :=
  Liveness.slot_totality_of (safetyFacts th)

end Halting

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.finalize_after_halt

/--
info: 'QChorus.halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting_by

/--
info: 'QChorus.halting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting_bound

/--
info: 'QChorus.halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting_totality

/--
info: 'QChorus.slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slot_totality
