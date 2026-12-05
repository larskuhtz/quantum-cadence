import QuantumCadence.Coda.Liveness.Steps

/-! # Coda.EagerOnce — every rule action disables itself

`Coda.eager_fires_once : EagerFiresOnceClaim th`: after a rule action of
Coda fires (one of the twelve of `Label.IsRule`,
[Schedule.lean](Schedule.lean)), the same action with the same parameters is
not enabled in the state it produced. This is what makes the eagerness
premise (L-eager) satisfiable (Design §7.1): a rule that stayed enabled
would stop the clock for good.

The proof is per action, and each case is one effect against one guard
([Liveness/Steps.lean](Liveness/Steps.lean)): the action's own effect makes
its "not yet" guard false — "if `vote1_i[view_i] = NONE`", "if
`vote2_i[view_i] = NONE`", "if `p_i` has not decided yet", the echo
function's test, Algorithm 2, line 22 (`ln:vc:fn_echo_if`), and one accepted
`VOTE2` per sender and view, Algorithm 2, line 19
(`ln:vc:rule_one_vote2_per_sender`) — or, for the two view entries, the
entry moves the current view past the bound the guard puts on it. Nothing
depends on reachability or on a theory assumption: the claim holds at every
state. -/

namespace Coda

open Classical
open QuantumCadence

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]

/-- **Every rule action disables itself** (`EagerFiresOnceClaim`, Design
§7.1): at every state, after a rule action fires, the same action with the
same parameters is not enabled. -/
theorem eager_fires_once (th : Coda.Theory node nodeset proposer entry mb view) :
    EagerFiresOnceClaim th := by
  intro st st' l hrule htr hen
  cases l <;> simp only [Label.IsRule] at hrule
  case vote1 i v x =>
    exact ((vote1_enabled_iff st' i v x).mp hen).2.2.2.2.2 x (vote1_effect htr)
  case lock i v x g =>
    exact ((lock_enabled_iff st' i v x g).mp hen).2.2.2.2.1 (Or.inl ⟨x, g, lock_effect htr⟩)
  case timeout i v g =>
    exact ((timeout_enabled_iff st' i v g).mp hen).2.2.2.2.1 (Or.inr ⟨g, timeout_effect htr⟩)
  case decide i v x =>
    exact ((decide_enabled_iff st' i v x).mp hen).2.2.2.2 x (decide_effect htr)
  case accept_lock i s v x g =>
    exact ((accept_lock_enabled_iff st' i s v x g).mp hen).2.2.2.2.1.1 x g (accept_lock_effect htr)
  case accept_none i s v g =>
    exact ((accept_none_enabled_iff st' i s v g).mp hen).2.2.2.2.2 g (accept_none_effect htr)
  case vc_lock i v q x p =>
    exact ((vc_lock_enabled_iff st' i v q x p).mp hen).2.2.2.2.2 (vc_lock_effect htr)
  case vc_guard i v q p e =>
    exact ((vc_guard_enabled_iff st' i v q p e).mp hen).2.2.2.2.2.2 (vc_guard_effect htr)
  case vc_allsafe i v q p =>
    exact ((vc_allsafe_enabled_iff st' i v q p).mp hen).2.2.2.2.2.2 (vc_allsafe_effect htr)
  case amplify i v p e =>
    exact ((amplify_enabled_iff st' i v p e).mp hen).2.2.2.2 (amplify_effect htr)
  case enter_next i v w x =>
    -- Afterwards `i` has entered `w = v + 1`, so its current view is above `v`.
    obtain ⟨-, -, ⟨C, ⟨-, hmax⟩, hCv⟩, hnext, -⟩ := (enter_next_enabled_iff st' i v w x).mp hen
    have hwC := hmax w (enter_next_effect htr).1
    exact vnot_le_of_lt (vlt_of_next hnext) (vord.le_trans _ _ _ hwC hCv)
  case catch_up i v x =>
    -- Afterwards `i` has entered `v`, so its current view is not below `v`.
    obtain ⟨-, -, ⟨C, ⟨-, hmax⟩, hCv⟩, -⟩ := (catch_up_enabled_iff st' i v x).mp hen
    exact vnot_le_of_lt hCv (hmax v (catch_up_effect htr).1)

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.eager_fires_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.eager_fires_once
