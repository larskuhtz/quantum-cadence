import QuantumCadence.Composed.Basic
import QuantumCadence.Batching

/-! # Composed.Batching — the step that records a decline

[FixedSchedule.md](../../docs/FixedSchedule.md) §2.4. A validator sends its
decline votes in ranges ([Batching.lean](../Batching.lean)); the batching
lemma brings a range to a receiver as the per-slot votes it stands for, in
the window of (N-delivery) from the time each is sent. What it needs of a
composed execution is *when* a correct validator's decline of slot `s` is
sent. This file proves the part of that which holds of every execution:

* **the step that records a decline** (`Glue.declined_step`): a correct
  validator's decline of `s` is recorded by its own `on_deadline` for `s`,
  whose guards say that it has not opened `s` and that the instance's
  deadline has passed. Every other step of the glue leaves the record
  alone, by the contract's frames. For the glue over any orchestrator and
  any slot consensus that meet their contracts;
* **the same in an execution of the composed system**
  (`Composed.run_declined_step`).

**In a timed composed run** (stage X2's setting, [Schedule.lean](Schedule.lean)):

* **the decline window** (`Composed.decline_window`): the decline of `s` is
  sent at a time in `[D_s, max(GST, D_s)]`. The lower end is the guard of
  `decline` on the instance's clock, which the instance's (S-clock) ties to
  the run's; the upper end is (G-decline);
* **the decline votes are delivered** (`Composed.decline_votes_delivered`):
  for every encoding of a validator's decline votes into wire messages and
  every network that meets the batching lemma's conditions
  ([Batching.lean](../Batching.lean)), the decline vote of `s` arrives by
  `max(GST, D_s) + Δ`.
-/

open QuantumCadence

namespace Glue

open Classical

variable {node nodeset slot proposal mb time ostate scstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [orch : OrchestratorSafety node slot ostate time (fun n => nset.is_byz n)]
  [sc : SlotConsensusSafety slot node proposal mb scstate (fun n => nset.is_byz n)]
  {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
  {st st' : Glue.State (Glue.FieldAbstractType node nodeset slot proposal mb time ostate scstate)}

set_option hygiene false in
/-- The transition system of the glue. -/
local notation "GSys" => Glue.relationalTransitionSystem node nodeset slot proposal mb time ostate scstate

/-- Expose one glue action's transition body. -/
local macro "glue_tr" h:ident : tactic =>
  `(tactic| (simp only [Glue.relationalTransitionSystem, Glue.Next, Glue.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "glue_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

set_option maxHeartbeats 2000000 in
/-- `sc_step` is an internal step of slot `y`'s instance. -/
private theorem sc_step_eff {y : slot} {a : scstate} (htr : (GSys).tr th st (.sc_step y a) st') :
    sc.step (st.sc_state y) a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_open` gives slot `y`'s instance the input `participate()`. -/
private theorem on_open_eff {j : node} {y : slot} {a : scstate}
    (htr : (GSys).tr th st (.on_open j y a) st') :
    sc.participate (st.sc_state y) j a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_propose` gives slot `y`'s instance the input `propose(p)`. -/
private theorem on_propose_eff {j : node} {y : slot} {p : proposal} {a : scstate}
    (htr : (GSys).tr th st (.on_propose j y p a) st') :
    sc.propose (st.sc_state y) j p a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_deadline` fires only for a slot its validator has not opened and
whose deadline has passed, and gives the instance the input `decline()`. -/
private theorem on_deadline_eff {j : node} {y : slot} {a : scstate}
    (htr : (GSys).tr th st (.on_deadline j y a) st') :
    ¬ orch.opened st.os j y ∧ sc.deadline_passed (st.sc_state y) ∧
      sc.decline (st.sc_state y) j a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, ‹_›, ‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

/-- **The step that records a correct validator's decline is its own
`on_deadline`**: if a step of the glue makes correct `i`'s decline of `s`
recorded, the step is `on_deadline i s _`, taken while `i` had not opened
`s` and the deadline of `s`'s instance had passed. Every other step leaves
the record alone: the orchestrator's steps, `on_halt` and `append` do not
touch the instances; an internal step of an instance, `participate()` and
`propose(P)` leave it by the contract's frames, and another validator's
`decline()` by `decline_frame`. -/
theorem declined_step {l : Glue.Label node nodeset slot proposal mb time ostate scstate}
    (htr : (GSys).tr th st l st') {i : node} {s : slot} (hi : ¬ nset.is_byz i = true)
    (h0 : ¬ sc.declined (st.sc_state s) i) (h1 : sc.declined (st'.sc_state s) i) :
    (∃ a, l = .on_deadline i s a) ∧ ¬ orch.opened st.os i s ∧ sc.deadline_passed (st.sc_state s) := by
  -- A step that leaves slot `s`'s instance alone leaves the record alone.
  have keep : st'.sc_state s = st.sc_state s → False := fun he => h0 (he ▸ h1)
  -- A step that gives one slot's instance a new state, preserving the record there.
  have slot_case : ∀ {y : slot} {a : scstate},
      (∀ z, st'.sc_state z = if z = y then a else st.sc_state z) →
      (s = y → (sc.declined a i ↔ sc.declined (st.sc_state s) i)) → False := by
    intro y a he hiff
    rw [he s] at h1
    by_cases hy : s = y
    · rw [if_pos hy] at h1
      exact h0 ((hiff hy).mp h1)
    · rw [if_neg hy] at h1
      exact h0 h1
  cases l with
  | orch_step => exact (keep (congrFun (Glue.orch_step.frame_sc_state htr) s)).elim
  | on_halt => exact (keep (congrFun (Glue.on_halt.frame_sc_state htr) s)).elim
  | append => exact (keep (congrFun (Glue.append.frame_sc_state htr) s)).elim
  | sc_step y a =>
    obtain ⟨hs, he⟩ := sc_step_eff htr
    exact (slot_case he (fun hy => by subst hy; exact sc.declined_step_frame _ _ i hs hi)).elim
  | on_open j y a =>
    obtain ⟨hs, he⟩ := on_open_eff htr
    exact (slot_case he (fun hy => by
      subst hy; exact sc.participate_declined_frame _ _ _ i hs hi)).elim
  | on_propose j y p a =>
    obtain ⟨hs, he⟩ := on_propose_eff htr
    exact (slot_case he (fun hy => by
      subst hy; exact sc.propose_declined_frame _ _ _ _ i hs hi)).elim
  | on_deadline j y a =>
    obtain ⟨hop, hpass, hs, he⟩ := on_deadline_eff htr
    by_cases hj : j = i
    · subst hj
      by_cases hy : s = y
      · subst hy
        exact ⟨⟨a, rfl⟩, hop, hpass⟩
      · exact (slot_case he (fun h => absurd h hy)).elim
    · exact (slot_case he (fun hy => by
        subst hy; exact sc.decline_frame _ _ _ i hs hi (Ne.symm hj))).elim

end Glue

namespace Composed

open scoped QuantumCadence.Timed

variable {node nodeset slot proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposer] [Inhabited time]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [slot_ord : TotalOrder slot] [LinearOrder time] [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset slot proposer root time view}
  {th : GTheory node nodeset slot proposer root time view}

/-- **The step that records a decline, in an execution of the composed
system**: if correct `i`'s decline of slot `s` is recorded between index `N`
and `N + 1`, the step is `i`'s `on_deadline` for `s`, taken while `i` had
not opened `s` at the gate and the deadline of `s`'s instance of Quantum
Chorus had passed. -/
theorem run_declined_step (r : LRun (rts c) th) {N : Nat} {i : node} {s : slot}
    (hi : QChorus.Correct i)
    (h0 : ¬ (scOf c).declined ((r.at' N).sc_state s) i)
    (h1 : (scOf c).declined ((r.at' (N + 1)).sc_state s) i) :
    (∃ a, r.lbl N = .on_deadline i s a) ∧ ¬ Gate.Opened (r.at' N).os i s ∧
      (scOf c).deadline_passed ((r.at' N).sc_state s) :=
  Glue.declined_step (orch := orchOf c) (sc := scOf c) (r.steps N) hi h0 h1


section Timed

open Classical

attribute [local instance] Gate.natSlotOrder

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset ℕ proposer root time view}
  {th : GTheory node nodeset ℕ proposer root time view} {Δ : time}

/-- **`i` sends its decline vote of slot `s` at time `t`**: the step that
records `i`'s decline of `s` (its `on_deadline`, `run_declined_step`) ends
at clock `t`. -/
def DeclineSent (r : TSysRun c th) (i : node) (s : ℕ) (t : time) : Prop :=
  ∃ N, ¬ (scOf c).declined ((r.at' N).sc_state s) i ∧
    (scOf c).declined ((r.at' (N + 1)).sc_state s) i ∧ r.clk (N + 1) = t

/-- **The decline window** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§2.4, §5.2): in a composed run that meets the premises, a correct
validator's decline of slot `s` is sent at a time in `[D_s, max(GST, D_s)]`.
The step that records it starts at a time at least `D_s` (the guard of
`decline`, on the instance's clock, which is never ahead of the run's), and
by `max(GST, D_s)` the validator has opened `s` or declined it
((G-decline)); having opened it, it never declines. -/
theorem decline_window {r : TSysRun c th} (hp : Premises Δ r) {i : node} {s : ℕ} {t : time}
    (hi : QChorus.Correct i) (h : DeclineSent r i s t) :
    c.t_dead s ≤ t ∧ t ≤ max r.gst (c.t_dead s) := by
  letI := fbOf c
  obtain ⟨N, h0, h1, rfl⟩ := h
  obtain ⟨-, hno, hpass⟩ := run_declined_step r.toLRun hi h0 h1
  refine ⟨?_, ?_⟩
  · obtain ⟨p, x, r', heq, hprem⟩ := hp.slots s ⟨N + 1, i, hi, Or.inr h1⟩
    obtain ⟨hcov, hle⟩ := slotRun_cover p N
    have hst : ((slotRun p).at' ((slotC c th s).cover r.toLRun N)) =
        (x, r'.at' ((slotC c th s).cover r.toLRun N)) :=
      (congrArg (fun R => R.at' ((slotC c th s).cover r.toLRun N)) heq).symm
    have hck : (slotRun p).clk ((slotC c th s).cover r.toLRun N) =
        r'.clk ((slotC c th s).cover r.toLRun N) :=
      (congrArg (fun R => R.clk ((slotC c th s).cover r.toLRun N)) heq).symm
    have hnow := hprem.clock.clock_is_now ((slotC c th s).cover r.toLRun N)
    rw [hcov] at hst
    have hx : x = s := by
      have := congrArg Prod.fst hst
      simp only at this
      rw [← this, tagged]
    subst hx
    have hpass' : (System.qtheory (c.slotCfg x)).t_dead ≤ ((r.at' N).sc_state x).2.now := by
      have ht := tagged (r := r) N x
      change (System.qtheory (c.slotCfg ((r.at' N).sc_state x).1)).t_dead ≤ _ at hpass
      rw [ht] at hpass
      exact hpass
    rw [hst] at hpass'
    refine le_trans hpass' (le_trans ?_ (r.clk_mono N))
    exact (hnow.symm.trans hck.symm).trans_le hle
  · obtain ⟨m, hm, hod⟩ := hp.decline s i hi
    by_cases hmN : N + 1 ≤ m
    · exact le_trans (r.clk_le_of_le hmN) hm
    · exfalso
      have hmN' : m ≤ N := by omega
      rcases hod with hop | hd
      · exact hno (opened_mono hmN' hop)
      · exact h0 (declined_mono hmN' hd)

/-- **The decline votes are delivered** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§2.4): for every encoding of correct `i`'s decline votes into wire messages
(`Batching.Encodes`, due at the times they are sent) and every network that
delivers a wire message alive throughout a window within `Δ` of it
(`Batching.Network`), the decline vote of slot `s` that `i` sends arrives
at a time at most `max(GST, D_s) + Δ`. The batching lemma at the decline
window. -/
theorem decline_votes_delivered {r : TSysRun c th} (hp : Premises Δ r) {i : node}
    (hi : QChorus.Correct i) {alive delivered : Batching.Wire → time → Prop}
    (henc : Batching.Encodes r.gst Δ (DeclineSent r i) alive)
    (hnet : Batching.Network r.gst Δ alive delivered) {s : ℕ} {t : time}
    (hsent : DeclineSent r i s t) :
    ∃ t', t' ≤ max r.gst (c.t_dead s) + Δ ∧ Batching.Received delivered s t' := by
  obtain ⟨-, hup⟩ := decline_window hp hi hsent
  obtain ⟨t', -, ht', hrec⟩ := (Batching.batching henc hnet).2 s t t hsent le_rfl
  refine ⟨t', le_trans ht' (add_le_add (max_le hup (le_max_left _ _)) le_rfl), hrec⟩

end Timed

end Composed

/-! ## The pinned trust base -/

/--
info: 'Glue.declined_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.declined_step

/--
info: 'Composed.run_declined_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.run_declined_step

/--
info: 'Composed.decline_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.decline_window

/--
info: 'Composed.decline_votes_delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.decline_votes_delivered
