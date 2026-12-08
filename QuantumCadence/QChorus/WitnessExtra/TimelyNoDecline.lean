import QuantumCadence.QChorus.Inclusion

/-! # QChorus.WitnessExtra.TimelyNoDecline — in a timely slot nobody declines

In a timely slot ((S-timely): every correct validator participates by the
starting time `D − Δ`, which is at or after GST) with `0 < Δ`, no correct
validator ever declines: declining needs a validator that does not
participate, at a time at or after `D` (`decline_guard`), and a correct
validator participates from `D − Δ < D` on. The argument is the one inside
the proof of `QChorus.correct_votes_name_root`
([Inclusion.lean](../Inclusion.lean)), which applies it to the vote a
validator casts; here it is stated for the declined state itself
(`QChorus.timely_none_declines`).

So a run that meets (S-timely) with `0 < Δ` has no declined validator, and
a witness of (S-timely) or of a claim that takes it (with (L-instant)) on a
run with declining cannot exist; at `Δ = 0` it can (finding F-C2-1,
[Status.md](../../../docs/Status.md)). -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical
open Liveness

section TimelyNoDecline

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

set_option hygiene false in
/-- A label of Quantum Chorus. -/
local notation "QLabel" => QChorus.Label node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

-- Expose one action's transition body.
local macro "qchorus_tr" h:ident : tactic =>
  `(tactic| (simp only [QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

-- Evaluate the field-representation `get`/`set` pair at the canonical
-- representation.
local macro "qchorus_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

-- One step, every label: evaluate the transition body `h` of the label `l`
-- and close the goal by `grind`.
local macro "qchorus_step" l:ident h:ident : tactic =>
  `(tactic| (revert $h:ident
             cases $l:ident <;> intro $h:ident <;> qchorus_tr $h <;>
               (repeat (obtain ⟨_, $h:ident⟩ := $h:ident)) <;> (try split at $h:ident) <;>
               (try (obtain ⟨_, _, hpost⟩ := $h:ident; subst hpost)) <;> (try subst $h:ident) <;>
               qchorus_field_simp <;> first | grind | aesop))

/-- The label `l` is a decline of validator `i`. -/
def IsDeclineOf (i : node) : QLabel → Prop
  | .decline j _ => j = i
  | _ => False

variable {th : QTheory}

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
set_option maxHeartbeats 4000000 in
/-- **Only `decline i e` makes `i` declined**: a step after which `i` has
declined, and before which it had not, is a decline of `i`. -/
theorem declined_new {st st' : QState} {l : QLabel} (htr : (QSys).tr th st l st') {i : node}
    (h0 : ¬ Declined st i) (h1 : Declined st' i) : IsDeclineOf i l := by
  simp only [IsDeclineOf]
  qchorus_step l htr

/-- **In a timely slot no correct validator declines** (with `0 < Δ`): at no
index of a run that meets (S-timely) and (S-clock) (of it, only that the
clock is the model's `now`) has a correct validator declined. -/
theorem timely_none_declines {Δ : time} (hΔ : 0 < Δ) {r : QRun th} (hT : STimely Δ r)
    (hS : SClock r) : ∀ n i, Correct i → ¬ Declined (r.at' n) i := by
  intro n i hi hd
  obtain ⟨s0, hsD, -, hpart⟩ := hT
  obtain ⟨nj, hcj, hpj⟩ := hpart i hi
  obtain ⟨m, -, h0, h1⟩ := exists_first_step r (P := fun st => Declined st i)
    (fun h => bool_contra h (QChorus.local_declined.init r.starts i)) hd
  have hdec := declined_new (r.steps m) h0 h1
  have htr := r.steps m
  generalize r.lbl m = l at htr hdec
  cases l <;> simp only [IsDeclineOf] at hdec
  case decline j e =>
    subst hdec
    obtain ⟨hnp, hD⟩ := decline_guard htr
    rcases le_or_gt nj m with h | h
    · exact hnp (participating_mono r h hpj)
    · have hDm : th.t_dead ≤ r.clk m := by rw [hS.clock_is_now m]; exact hD
      have hlt : s0 < th.t_dead := by rw [← hsD]; exact lt_add_of_pos_right _ hΔ
      exact absurd (le_trans hDm (le_trans (r.clk_le_of_le h.le) hcj)) (not_le.mpr hlt)

end TimelyNoDecline

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.timely_none_declines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.timely_none_declines
