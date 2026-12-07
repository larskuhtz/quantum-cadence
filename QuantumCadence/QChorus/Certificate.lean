import QuantumCadence.QChorus.Certify
import QuantumCadence.QChorus.Schedule

/-! # QChorus.Certificate — what a collection of `Finalized` messages proves

[FixedSchedule.md](../../docs/FixedSchedule.md) §7. The paper's
`FinalizedUpTo` message and a chain certificate checkable by a third party
are not modelled. What a certificate is for is carried by three statements
about the per-slot `Finalized` messages:

* `halted_holds_quorum`, a safety property of the model
  ([QChorus.lean](../QChorus.lean)): a correct validator that has halted
  holds `⟨Finalized, x⟩` for the meta-block it finalized from `2f+1`
  validators. That local collection is the light-weight certificate;
* `QChorus.finalized_quorum_sound` (here): if every correct member of a set
  of `f+1` validators has sent `⟨Finalized, x⟩`, every meta-block a correct
  validator finalizes is `x`. So such a collection determines the slot's
  outcome, whoever holds it. `f+1` are enough; `2f+1` are what a halted
  validator holds;
* range and cumulative forms are counted per slot: a message that stands
  for its sender's `Finalized` messages of several slots is, in the model,
  those per-slot messages ([Batching.lean](../Batching.lean)).

`QChorus.held_quorum_sound` reads the second statement from the side of a
correct holder of the collection, and `QChorus.halted_certificate` puts the
two together: a correct validator that has halted holds a collection from
`2f+1` validators that determines the outcome.

**Left to an implementation, and not claimed**: that a cumulative message
binds one meta-block per covered slot (a hash over the chain, collision
resistance); fetching the chain and the proposals behind its roots; that a
collection of signatures convinces a party outside the validator set
(signature verification, the validator set of the slot); a certificate's
size. -/

namespace QChorus

open QuantumCadence

section Certificate

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [time_ord : TotalOrder time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-! ## The statements -/

/-- **A collection of `Finalized` messages determines the outcome**
([FixedSchedule.md](../../docs/FixedSchedule.md) §7): in every reachable
state, if every correct member of a set `Q` of `f+1` validators has sent
`⟨Finalized, x⟩`, then every meta-block a correct validator has finalized
is `x`. -/
def FinalizedQuorumSoundClaim (th : QTheory) : Prop :=
  ∀ st : QState, (QSys).reachable th st → ∀ (Q : nodeset) (x : fmb),
    nset.greater_than_third Q →
    (∀ S, nset.member S Q = true → Correct S → SentFinalized st S x) →
    ∀ i y, Correct i → FinalizedAs st i y → y = x

/-- **A held collection determines the outcome**: in every reachable state,
if a correct validator holds `⟨Finalized, x⟩` from every member of a set of
`f+1` validators, then every meta-block a correct validator has finalized
is `x`. -/
def HeldQuorumSoundClaim (th : QTheory) : Prop :=
  ∀ st : QState, (QSys).reachable th st → ∀ (h : node) (Q : nodeset) (x : fmb), Correct h →
    nset.greater_than_third Q →
    (∀ S, nset.member S Q = true → HoldsFinalized st h S x) →
    ∀ i y, Correct i → FinalizedAs st i y → y = x

/-- **A halted validator holds a certificate**: in every reachable state, a
correct validator that has halted holds `⟨Finalized, x⟩` from every member
of a set of `2f+1` validators, for a meta-block `x` that it has finalized
and that every correct validator that has finalized has finalized. -/
def HaltedCertificateClaim (th : QTheory) : Prop :=
  ∀ st : QState, (QSys).reachable th st → ∀ h, Correct h → Halted st h →
    ∃ (x : fmb) (Q : nodeset), FinalizedAs st h x ∧ nset.supermajority Q ∧
      (∀ S, nset.member S Q = true → HoldsFinalized st h S x) ∧
      ∀ i y, Correct i → FinalizedAs st i y → y = x

/-! ## The proofs -/

/-- **A collection of `Finalized` messages from `f+1` validators determines
the outcome** (`FinalizedQuorumSoundClaim`): the set has a correct member,
which has finalized what it sent (`finalized_msg_backed`), and correct
validators agree (`agreement`). -/
theorem finalized_quorum_sound (th : QTheory) : FinalizedQuorumSoundClaim th := by
  intro st hr Q x hQ hsent i y hi hy
  obtain ⟨S, hS, hSc⟩ := nset.greater_than_third_one_honest Q hQ
  have hSx := reachable_finalized_msg_backed hr S x ⟨hSc, hsent S hS hSc⟩
  exact reachable_agreement hr i S y x ⟨hi, hSc, hy, hSx⟩

/-- **A held collection determines the outcome** (`HeldQuorumSoundClaim`):
a correct holder holds from a correct sender only what that sender sent
(`rcv_finalized_backed`). -/
theorem held_quorum_sound (th : QTheory) : HeldQuorumSoundClaim th := by
  intro st hr h Q x hh hQ hheld
  exact finalized_quorum_sound th st hr Q x hQ
    (fun S hS hSc => reachable_rcv_finalized_backed hr h S x ⟨hh, hSc, hheld S hS⟩)

/-- **A halted validator holds a certificate** (`HaltedCertificateClaim`):
`halted_holds_quorum` gives the collection, and `held_quorum_sound` says it
determines the outcome. -/
theorem halted_certificate (th : QTheory) : HaltedCertificateClaim th := by
  intro st hr h hh hhalt
  obtain ⟨x, Q, hx, hQ, hheld⟩ := reachable_halted_holds_quorum hr h ⟨hh, hhalt⟩
  exact ⟨x, Q, hx, hQ, hheld,
    held_quorum_sound th st hr h Q x hh (nset.supermajority_greater_than_third Q hQ) hheld⟩

end Certificate

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.finalized_quorum_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.finalized_quorum_sound

/--
info: 'QChorus.held_quorum_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.held_quorum_sound

/--
info: 'QChorus.halted_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halted_certificate
