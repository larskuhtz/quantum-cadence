import QuantumCadence.Coda.Witness.ViewChangeRun

/-! # Coda.ViewChangeWitness — where the run's clock advances, nothing is enabled

The run of [ViewChangeRun.lean](ViewChangeRun.lean) advances its clock only
out of three kinds of state: index 12 (view 1, no meta-block with `2f+1`
`VOTE1`s), index 51 (view 2, whose Byzantine leader sends nothing) and the
period starts `54 W + 21`, `W ≥ 2` (everything of view `W` done, the timer
not yet expired). At each of them no rule action of a correct validator is
enabled: that is what (L-eager) asks. -/

namespace Coda.ViewChangeWitness

open QuantumCadence
open Coda.TerminationWitness (nsetW cntW hqeW Q S sys L periodLabel)

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder

set_option linter.unusedSimpArgs false

/-- Normalise `decide`d facts in a hypothesis. -/
local macro "wnorm_at" h:ident : tactic =>
  `(tactic| (
    try dsimp +instances only [nsetW, byzNodeSetFinGen, QuantumCadence.natViewOrder] at $h:ident
    try simp only [← Bool.decide_and, ← Bool.decide_or, ← decide_not, decide_eq_decide,
      decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, Fin.ext_iff, List.mem_cons,
      List.mem_nil_iff, List.length_cons, List.length_nil, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Fin.val_zero, forall_eq, Bool.false_eq_true, true_iff, false_iff, iff_true,
      iff_false] at $h:ident))

/-- The unfolding of a transition, in a hypothesis, with the view-change
sets of the model unfolded too. -/
local macro "wunfold" h:ident : tactic =>
  `(tactic| (
    simp only [sys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp] at $h:ident
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.justified, Coda.sent_vote2,
      Coda.lock_set, Coda.none_set, Coda.guards_share,
      Veil.FieldRepresentation.get, st, theory, Q] at $h:ident
    try wnorm_at $h:ident))

/-- A sorted list of validators with at least three members has three
distinct members, in increasing order. -/
theorem three_members {a : List (Fin 4)} (hs : a.Pairwise (· < ·)) (hl : 3 ≤ a.length) :
    ∃ x y z, x ∈ a ∧ y ∈ a ∧ z ∈ a ∧ x.val < y.val ∧ y.val < z.val := by
  rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · simp only [List.pairwise_cons, List.mem_cons] at hs
    exact ⟨x, y, z, by simp, by simp, by simp, hs.1 y (Or.inl rfl),
      hs.2.1 z (Or.inl rfl)⟩

/-- Close a case of `quiet`: the current view of the validator is `t`, and
the guard fails by arithmetic, or for a member (or three) of a quorum of
received messages. -/
local macro "vc_kill" t:term : tactic =>
  `(tactic| (
    try (have := ‹∀ (W : ℕ), _› $t)
    try (obtain ⟨C, ⟨-, hmax⟩, hrel⟩ := ‹∃ C : ℕ, _›; have := hmax $t)
    first
    | omega
    | (obtain ⟨a, hs, hlen, hall⟩ := ‹∃ a : List (Fin 4), ∃ _ : List.Pairwise (fun x1 x2 => x1 < x2) a, _›
       first
       | (obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := a) (by omega)
          have := hall x hx; omega)
       | (obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := three_members hs (by omega)
          have := hall x hx; have := hall y hy; have := hall z hz; omega))))

set_option maxHeartbeats 4000000 in
/-- **Nothing is enabled at index 12**, in view 1 after every `VOTE1` is received: no meta-block has `2f+1` `VOTE1`s, so nobody locks, and no timer has expired. -/
theorem quiet12 {l : L} (hl : l.IsRule)
    (ha : ¬ nsetW.is_byz l.actor = true) : ¬ Enabled sys theory (st 12) l := by
  rintro ⟨s', htr⟩
  cases l
  all_goals first | (simp [Label.IsRule] at hl; done) | skip
  all_goals try (rename_i b; first | cases (b : Bool) | cases (b : Unit))
  all_goals try (rename_i b; first | cases (b : Bool) | cases (b : Unit))
  all_goals simp only [Label.actor] at ha
  all_goals wnorm_at ha
  all_goals wunfold htr
  all_goals (repeat (obtain ⟨_, htr⟩ := htr))
  all_goals vc_kill 0

set_option maxHeartbeats 4000000 in
/-- **Nothing is enabled at index 51**, in view 2: its leader, validator 3, is Byzantine and has sent no `PREPARE`, everything of view 1 is done, and no timer of view 2 has expired. -/
theorem quiet51 {l : L} (hl : l.IsRule)
    (ha : ¬ nsetW.is_byz l.actor = true) : ¬ Enabled sys theory (st 51) l := by
  rintro ⟨s', htr⟩
  cases l
  all_goals first | (simp [Label.IsRule] at hl; done) | skip
  all_goals try (rename_i b; first | cases (b : Bool) | cases (b : Unit))
  all_goals try (rename_i b; first | cases (b : Bool) | cases (b : Unit))
  all_goals simp only [Label.actor] at ha
  all_goals wnorm_at ha
  all_goals wunfold htr
  all_goals (repeat (obtain ⟨_, htr⟩ := htr))
  all_goals vc_kill 1

set_option maxHeartbeats 4000000 in
/-- **Nothing is enabled at the start of the period of view `W + 2`**: everything of the view is done, and its timers have not expired. -/
theorem quiet (W : Nat) {l : L} (hl : l.IsRule)
    (ha : ¬ nsetW.is_byz l.actor = true) : ¬ Enabled sys theory (st (54 * (W + 2) + 21)) l := by
  rintro ⟨s', htr⟩
  cases l
  all_goals first | (simp [Label.IsRule] at hl; done) | skip
  all_goals try (rename_i b; first | cases (b : Bool) | cases (b : Unit))
  all_goals try (rename_i b; first | cases (b : Bool) | cases (b : Unit))
  all_goals simp only [Label.actor] at ha
  all_goals wnorm_at ha
  all_goals wunfold htr
  all_goals (repeat (obtain ⟨_, htr⟩ := htr))
  all_goals vc_kill (W + 2)

end Coda.ViewChangeWitness
