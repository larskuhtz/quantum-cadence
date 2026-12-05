import QuantumCadence.Coda.Liveness.Steps
import QuantumCadence.QuorumCounts
import Mathlib.Algebra.BigOperators.Finprod

/-! # Coda.ViewChangeCounts — the view-change rule evaluated by counts (Appendix B.3)

The view-change rule, Algorithm 2, line 47
(`ln:vc:on_vote2_quorum_compute_approved`), fires "once for every set `S` of
`2f+1` accepted `VOTE2` messages" whose locks other than `NONE` are all
identical. Appendix B.3 (`app:coda:count`) observes that a validator need not
enumerate these sets: whether some set makes the rule echo the entry `v` for
the proposer `p_j` is decided by counts over the accepted messages. Fix a
validator `i` and a view `V`; `U` is the accepted `VOTE2` messages of `V`
without a lock, `L_ℓ` those with lock `ℓ`, and `c_j(v)` the number of
messages of `U` whose guard has entry `v` for `p_j`. Some set makes the rule
echo `v` for `p_j` if and only if

1. `v = ℓ[j]` for a meta-block `ℓ` with `|L_ℓ| ≥ 1` and `|L_ℓ| + |U| ≥ 2f+1`,
   or
2. `|U| ≥ 2f+1` and `c_j(v) ≥ f+1`, or
3. `v = ALLSAFE` and `Σ_w min(c_j(w), f) ≥ 2f+1`, the sum over all entries
   `w`.

## What is proven

`Coda.vc_rule_by_counts : VcRuleByCountsClaim th f`: at `n = 3f+1`
validators with the quorum predicates read as counts (`QuorumCounts nset f`,
[QuorumCounts.lean](../QuorumCounts.lean)), in every reachable state, for
every validator `i`, view `V`, proposer `p` and entry `v`: `RuleEchoes` (some
quorum set `q`, and for the lock case some meta-block `x`, satisfies the set
conditions of one of the three view-change actions `vc_lock`, `vc_guard`,
`vc_allsafe` of [Coda.lean](../Coda.lean), and the entry that action echoes
for `p` is `v`) holds exactly when `CountConditions f` (the three conditions
above) holds.

`RuleEchoes` keeps of the three actions' guards the part that is about the
set: `lock_set`, `none_set` with `guards_share`, and `none_set` with no
shared entry, spelled `LockSet`, `NoneSet` and `GuardsShare` over the
observables in [Liveness/Steps.lean](Liveness/Steps.lean)
(`vc_lock_enabled_iff`, `vc_guard_enabled_iff` and `vc_allsafe_enabled_iff`
there state each action's guards with them). It leaves out what does not
depend on the set: that `V` is the current view, that `5Δ` have elapsed
(the paper's "once `5Δ` have elapsed", which is a precondition of the
equivalence, not part of it), that `i` has not stopped, and that the echo
has not been sent yet (the paper's equivalence is about invoking `echo`, and
the echo function's test of Algorithm 2, line 22 (`ln:vc:fn_echo_if`) comes
after).

## From what

* The quorum predicates as counts, `QuorumCounts nset f`: the one
  hypothesis, explicit in the claim.
* **At most one accepted `VOTE2` per sender** (Algorithm 2, line 19
  (`ln:vc:rule_one_vote2_per_sender`)), `Coda.one_accepted_vote2`: proven
  here by induction over reachable states, from the guards of
  `accept_lock` and `accept_none` (no `VOTE2` of the sender accepted yet in
  that view); no other action sets an acceptance row, and `crash` clears
  them. It is what lets the counts be counts of senders: the model's quorum
  set `q` is a set of validators, and a set of accepted messages is a set
  of senders.

No invariant of the certificate is needed, and nothing about timing.

## What it does not say

The equivalence is about the sets on which the rule fires, not about when
it fires or what is broadcast. The paper's sets have exactly `2f+1`
messages; the model's quorum sets are supermajorities, sets of at least
`2f+1` validators, and the theorem is about the model's sets. The two
readings give the same echoes: every set on which the rule echoes `v` for
`p` contains one of exactly `2f+1` messages on which it echoes `v` for `p`
(keep a lock, or the `f+1` guards sharing `v`, and fill up; a subset of a
set without a shared entry has none). That remark is not formalized. -/

namespace Coda

open Classical
open QuantumCadence

section Accepted

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}

/-- The Coda transition system, at the six sorts in scope. -/
local notation "CodaSys" => Coda.relationalTransitionSystem node nodeset proposer entry mb view

/-! ## At most one accepted `VOTE2` per sender -/

/-- Expose an action's transition body in `h`. -/
local macro "coda_tr" h:ident : tactic =>
  `(tactic| (simp only [Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair, everywhere. -/
local macro "coda_effect" : tactic =>
  `(tactic| simp +unfoldPartialApp [Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, AccLock, AccNone] at *)

/-- Case-split a step on its label, expose the body, and evaluate the
post-state. -/
local macro "coda_cases" l:ident h:ident : tactic =>
  `(tactic| (cases $l:ident <;> coda_tr $h:ident <;>
             (repeat (obtain ⟨_, $h:ident⟩ := $h:ident)) <;>
             (try (split at $h:ident <;> subst $h:ident)) <;> (try subst $h:ident) <;> coda_effect))

variable {st st' : ModelState node nodeset proposer entry mb view}

set_option maxHeartbeats 4000000 in
/-- **Only `accept_lock` sets an acceptance with a lock**: a step after which
`i` has accepted `s`'s `VOTE2(V, x, g)` either kept that acceptance or is
`accept_lock i s V x g`. -/
theorem accLock_new {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i s : node} {V : view} {x g : mb}
    (h : AccLock st' i s V x g) : AccLock st i s V x g ∨ l = .accept_lock i s V x g := by
  coda_cases l htr <;> (try simp_all); tauto

set_option maxHeartbeats 4000000 in
/-- **Only `accept_none` sets an acceptance without a lock**: a step after
which `i` has accepted `s`'s `VOTE2(V, NONE, g)` either kept that acceptance
or is `accept_none i s V g`. -/
theorem accNone_new {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i s : node} {V : view} {g : mb}
    (h : AccNone st' i s V g) : AccNone st i s V g ∨ l = .accept_none i s V g := by
  coda_cases l htr <;> (try simp_all); tauto

/-- Initially nothing is accepted with a lock. -/
theorem accLock_init (h : (CodaSys).init th st) (i s : node) (V : view) (x g : mb) :
    ¬ AccLock st i s V x g := by
  have := Coda.rcv_acc_lock.init h i s V x g
  simp_all [AccLock, Veil.FieldRepresentation.get]

/-- Initially nothing is accepted without a lock. -/
theorem accNone_init (h : (CodaSys).init th st) (i s : node) (V : view) (g : mb) :
    ¬ AccNone st i s V g := by
  have := Coda.rcv_acc_none.init h i s V g
  simp_all [AccNone, Veil.FieldRepresentation.get]

/-- At most one accepted `VOTE2` of `s` in view `V` at `i`: two acceptances
with a lock are of the same lock and guard, two without a lock are of the
same guard, and there is not one of each. -/
def OneAccepted (st : ModelState node nodeset proposer entry mb view) (i s : node) (V : view) :
    Prop :=
  (∀ x g x' g', AccLock st i s V x g → AccLock st i s V x' g' → x = x' ∧ g = g') ∧
  (∀ g g', AccNone st i s V g → AccNone st i s V g' → g = g') ∧
  (∀ x g g', AccLock st i s V x g → ¬ AccNone st i s V g')

/-- `OneAccepted` survives a step: a new acceptance is made only by
`accept_lock` or `accept_none`, which require that no `VOTE2` of the sender
in that view is accepted yet (Algorithm 2, line 19
(`ln:vc:rule_one_vote2_per_sender`)). -/
theorem oneAccepted_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i s : node} {V : view} (h : OneAccepted st i s V) :
    OneAccepted st' i s V := by
  obtain ⟨hll, hnn, hln⟩ := h
  -- A step that makes a new acceptance of `s`'s `VOTE2` of `V` at `i` finds none.
  have hfreshL : ∀ x g, l = .accept_lock i s V x g →
      (∀ X G, ¬ AccLock st i s V X G) ∧ (∀ G, ¬ AccNone st i s V G) := by
    intro x g hl
    subst hl
    exact ((accept_lock_enabled_iff st i s V x g).mp ⟨st', htr⟩).2.2.2.2.1
  have hfreshN : ∀ g, l = .accept_none i s V g →
      (∀ X G, ¬ AccLock st i s V X G) ∧ (∀ G, ¬ AccNone st i s V G) := by
    intro g hl
    subst hl
    exact ((accept_none_enabled_iff st i s V g).mp ⟨st', htr⟩).2.2.2.2
  refine ⟨fun x g x' g' h₁ h₂ => ?_, fun g g' h₁ h₂ => ?_, fun x g g' h₁ h₂ => ?_⟩
  · rcases accLock_new htr h₁ with h₁ | h₁ <;> rcases accLock_new htr h₂ with h₂ | h₂
    · exact hll x g x' g' h₁ h₂
    · exact absurd h₁ ((hfreshL x' g' h₂).1 x g)
    · exact absurd h₂ ((hfreshL x g h₁).1 x' g')
    · rw [h₁] at h₂
      simp only [Coda.Label.accept_lock.injEq] at h₂
      exact ⟨h₂.2.2.2.1, h₂.2.2.2.2⟩
  · rcases accNone_new htr h₁ with h₁ | h₁ <;> rcases accNone_new htr h₂ with h₂ | h₂
    · exact hnn g g' h₁ h₂
    · exact absurd h₁ ((hfreshN g' h₂).2 g)
    · exact absurd h₂ ((hfreshN g h₁).2 g')
    · rw [h₁] at h₂
      simp only [Coda.Label.accept_none.injEq] at h₂
      exact h₂.2.2.2
  · rcases accLock_new htr h₁ with h₁ | h₁ <;> rcases accNone_new htr h₂ with h₂ | h₂
    · exact hln x g g' h₁ h₂
    · exact absurd h₁ ((hfreshN g' h₂).1 x g)
    · exact absurd h₂ ((hfreshL x g h₁).2 g')
    · rw [h₁] at h₂
      cases h₂

/-- **At most one accepted `VOTE2` per sender and view** (Algorithm 2,
line 19 (`ln:vc:rule_one_vote2_per_sender`)): in every reachable state, a
validator `i` has accepted, of each sender `s` and view `V`, at most one
`VOTE2` message, with a lock or without. -/
theorem one_accepted_vote2 (hr : (CodaSys).reachable th st) (i s : node) (V : view) :
    OneAccepted st i s V := by
  induction hr with
  | init st _ hinit =>
    exact ⟨fun x g _ _ h => absurd h (accLock_init hinit i s V x g),
      fun g _ h => absurd h (accNone_init hinit i s V g),
      fun x g _ h => absurd h (accLock_init hinit i s V x g)⟩
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    exact oneAccepted_step htr ih

end Accepted

/-! ## The claim -/

section Counts

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  [Fintype node]

/-- The Coda transition system, at the six sorts in scope. -/
local notation "CodaSys" => Coda.relationalTransitionSystem node nodeset proposer entry mb view

/-- `U`: the senders of the `VOTE2` messages of view `V` without a lock that
`i` has accepted. With at most one accepted `VOTE2` per sender
(`Coda.one_accepted_vote2`), one sender is one message. -/
noncomputable def unlockedVotes (st : ModelState node nodeset proposer entry mb view) (i : node)
    (V : view) : Finset node :=
  Finset.univ.filter (fun s => ∃ g, AccNone st i s V g)

/-- `L_ℓ`: the senders of the `VOTE2` messages of view `V` with lock `ℓ`
that `i` has accepted. -/
noncomputable def lockVotes (st : ModelState node nodeset proposer entry mb view) (i : node)
    (V : view) (ℓ : mb) : Finset node :=
  Finset.univ.filter (fun s => ∃ g, AccLock st i s V ℓ g)

/-- The senders of the messages of `U` whose guard has entry `v` for `p`. -/
noncomputable def guardVotes (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (p : proposer)
    (v : entry) : Finset node :=
  Finset.univ.filter (fun s => ∃ g, AccNone st i s V g ∧ th.ent g p = v)

/-- `c_j(v)`: the number of messages of `U` whose guard has entry `v` for
`p`. -/
noncomputable def guardCount (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (p : proposer)
    (v : entry) : Nat :=
  (guardVotes th st i V p v).card

/-- **The rule echoes `v` for `p` on some set**: some quorum set `q` of
accepted `VOTE2` messages of view `V` satisfies the set conditions of one of
the three view-change actions, and the entry that action echoes for `p` is
`v`.

1. `vc_lock` (Algorithm 2, line 48
   (`ln:vc:on_vote2_quorum_set_approved_lock`)): `q` is a supermajority of
   accepted messages whose locks are `x` or none, at least one `x`
   (`LockSet`), and `v` is `x`'s entry for `p`.
2. `vc_guard` (Algorithm 2, line 51 (`ln:vc:on_vote2_quorum_guard_echo`)):
   `q` is a supermajority of accepted messages without a lock (`NoneSet`),
   and `v` is the entry for `p` of `f+1` of their guards (`GuardsShare`).
3. `vc_allsafe` (Algorithm 2, line 52
   (`ln:vc:on_vote2_quorum_allsafe_echo`)): `q` is as in 2, no entry for `p`
   is shared by `f+1` of its guards, and `v` is `ALLSAFE`. -/
def RuleEchoes (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (p : proposer)
    (v : entry) : Prop :=
  (∃ q x, LockSet st i V q x ∧ th.ent x p = v) ∨
  (∃ q, NoneSet st i V q ∧ GuardsShare th st i V q p v) ∨
  (v = th.allsafe ∧ ∃ q, NoneSet st i V q ∧ ∀ e, ¬ GuardsShare th st i V q p e)

/-- **The three count conditions** of Appendix B.3 (`app:coda:count`), for
the entry `v` and the proposer `p`:

1. `v = ℓ[j]` for a meta-block `ℓ` with `|L_ℓ| ≥ 1` and
   `|L_ℓ| + |U| ≥ 2f+1`;
2. `|U| ≥ 2f+1` and `c_j(v) ≥ f+1`;
3. `v = ALLSAFE` and `Σ_w min(c_j(w), f) ≥ 2f+1`, the sum over all entries
   `w` (only finitely many have `c_j(w) > 0`). -/
def CountConditions (f : Nat) (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (p : proposer)
    (v : entry) : Prop :=
  (∃ ℓ, v = th.ent ℓ p ∧ 1 ≤ (lockVotes st i V ℓ).card ∧
      2 * f + 1 ≤ (lockVotes st i V ℓ).card + (unlockedVotes st i V).card) ∨
  (2 * f + 1 ≤ (unlockedVotes st i V).card ∧ f + 1 ≤ guardCount th st i V p v) ∨
  (v = th.allsafe ∧ 2 * f + 1 ≤ ∑ᶠ w, min (guardCount th st i V p w) f)

/-- **Appendix B.3 (`app:coda:count`), the claim.** At `n = 3f+1` validators
with the quorum predicates read as counts, in every reachable state, for
every validator `i`, view `V`, proposer `p` and entry `v`: the view-change
rule echoes `v` for `p` on some set of accepted `VOTE2` messages of `V`
exactly when one of the three count conditions holds. -/
def VcRuleByCountsClaim (th : Coda.Theory node nodeset proposer entry mb view) (f : Nat) : Prop :=
  QuorumCounts nset f →
    ∀ (st : ModelState node nodeset proposer entry mb view), (CodaSys).reachable th st →
      ∀ (i : node) (V : view) (p : proposer) (v : entry),
        RuleEchoes th st i V p v ↔ CountConditions f th st i V p v

/-! ## The proof -/

variable {th : Coda.Theory node nodeset proposer entry mb view}
  {st : ModelState node nodeset proposer entry mb view} {f : Nat}

omit [Inhabited node] [Inhabited nodeset] cnt in
/-- A member of a quorum set, in `members`. -/
theorem mem_members_iff {q : nodeset} {s : node} : s ∈ members nset q ↔ nset.member s q = true :=
  mem_members nset q s

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] nset cnt vord in
/-- A sender is in `U` when `i` has accepted a `VOTE2` of it without a lock. -/
theorem mem_unlockedVotes {i s : node} {V : view} :
    s ∈ unlockedVotes st i V ↔ ∃ g, AccNone st i s V g := by
  simp [unlockedVotes]

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] nset cnt vord in
/-- A sender is in `L_ℓ` when `i` has accepted a `VOTE2` of it with lock `ℓ`. -/
theorem mem_lockVotes {i s : node} {V : view} {ℓ : mb} :
    s ∈ lockVotes st i V ℓ ↔ ∃ g, AccLock st i s V ℓ g := by
  simp [lockVotes]

/-- The entry for `p` of the guard of `s`'s accepted `VOTE2` of `V` without
a lock (`ALLSAFE` if there is none, never used). -/
noncomputable def guardEntry (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (p : proposer)
    (s : node) : entry :=
  if h : ∃ g, AccNone st i s V g then th.ent (Classical.choose h) p else th.allsafe

omit [Fintype node] in
/-- With one accepted `VOTE2` per sender, `guardEntry` is the entry of the
accepted guard. -/
theorem guardEntry_eq (hr : (CodaSys).reachable th st) {i s : node} {V : view} {p : proposer}
    {g : mb} (h : AccNone st i s V g) : guardEntry th st i V p s = th.ent g p := by
  have he : ∃ g, AccNone st i s V g := ⟨g, h⟩
  simp only [guardEntry, he, dite_true]
  rw [(one_accepted_vote2 hr i s V).2.1 _ _ (Classical.choose_spec he) h]

/-- A sender is in `U_j(v)` exactly when it is in `U` with guard entry `v`. -/
theorem mem_guardVotes (hr : (CodaSys).reachable th st) {i s : node} {V : view} {p : proposer}
    {v : entry} :
    s ∈ guardVotes th st i V p v ↔ s ∈ unlockedVotes st i V ∧ guardEntry th st i V p s = v := by
  simp only [guardVotes, unlockedVotes, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, guardEntry_eq hr hg⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g, hg, (guardEntry_eq hr hg).symm⟩

/-- The sum of condition 3 is a sum over the entries that guards in `U`
carry. -/
theorem guardCount_finsum_eq (hr : (CodaSys).reachable th st) (i : node) (V : view) (p : proposer) :
    ∑ᶠ w, min (guardCount th st i V p w) f =
      ∑ w ∈ (unlockedVotes st i V).image (guardEntry th st i V p),
        min (guardCount th st i V p w) f := by
  apply finsum_eq_sum_of_support_subset
  intro w hw
  simp only [Function.mem_support, ne_eq] at hw
  have hc : guardCount th st i V p w ≠ 0 := fun h => hw (by rw [h]; exact Nat.zero_min f)
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  obtain ⟨hsU, hsw⟩ := (mem_guardVotes hr).mp hs
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hsU, hsw⟩)

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] cnt vord in
/-- Condition 1, from the set: a lock set for `x` lies in `L_x ∪ U` and
meets `L_x`. -/
theorem cond1_of_lockSet (hQC : QuorumCounts nset f) {i : node} {V : view} {q : nodeset} {x : mb}
    (h : LockSet st i V q x) :
    1 ≤ (lockVotes st i V x).card ∧
      2 * f + 1 ≤ (lockVotes st i V x).card + (unlockedVotes st i V).card := by
  obtain ⟨hsup, hall, s₀, g₀, hs₀, hg₀⟩ := h
  refine ⟨Finset.card_pos.mpr ⟨s₀, by simp [lockVotes]; exact ⟨g₀, hg₀⟩⟩, ?_⟩
  have hsub : members nset q ⊆ lockVotes st i V x ∪ unlockedVotes st i V := by
    intro s hs
    rcases hall s (mem_members_iff.mp hs) with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact Finset.mem_union_left _ (by simp [lockVotes]; exact ⟨g, hg⟩)
    · exact Finset.mem_union_right _ (by simp [unlockedVotes]; exact ⟨g, hg⟩)
  calc 2 * f + 1 ≤ (members nset q).card := (hQC.supermajority_iff q).mp hsup
    _ ≤ (lockVotes st i V x ∪ unlockedVotes st i V).card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] cnt vord in
/-- A set without locks has at least `2f+1` senders in `U`. -/
theorem card_unlocked_of_noneSet (hQC : QuorumCounts nset f) {i : node} {V : view} {q : nodeset}
    (h : NoneSet st i V q) : members nset q ⊆ unlockedVotes st i V ∧
      2 * f + 1 ≤ (unlockedVotes st i V).card := by
  obtain ⟨hsup, hall⟩ := h
  have hsub : members nset q ⊆ unlockedVotes st i V := by
    intro s hs
    obtain ⟨g, hg⟩ := hall s (mem_members_iff.mp hs)
    simp [unlockedVotes]; exact ⟨g, hg⟩
  exact ⟨hsub, ((hQC.supermajority_iff q).mp hsup).trans (Finset.card_le_card hsub)⟩

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] cnt vord in
/-- Condition 2, from the set: a shared guard entry has `f+1` senders in
`U_j(v)`. -/
theorem cond2_of_guardsShare (hQC : QuorumCounts nset f) {i : node} {V : view} {q : nodeset}
    {p : proposer} {v : entry} (h : GuardsShare th st i V q p v) :
    f + 1 ≤ guardCount th st i V p v := by
  obtain ⟨R, hR, hall⟩ := h
  have hsub : members nset R ⊆ guardVotes th st i V p v := by
    intro s hs
    obtain ⟨-, g, hg, he⟩ := hall s (mem_members_iff.mp hs)
    simp [guardVotes]; exact ⟨g, hg, he⟩
  exact ((hQC.greater_than_third_iff R).mp hR).trans (Finset.card_le_card hsub)

/-- Condition 3, from the set: a set without locks in which no entry for
`p` is carried by `f+1` guards has at most `min(c_j(w), f)` senders with
each entry `w`, so at least `2f+1 ≤ Σ_w min(c_j(w), f)`. -/
theorem cond3_of_noShare (hQC : QuorumCounts nset f) (hr : (CodaSys).reachable th st) {i : node}
    {V : view} {q : nodeset} {p : proposer} (hq : NoneSet st i V q)
    (hno : ∀ e, ¬ GuardsShare th st i V q p e) :
    2 * f + 1 ≤ ∑ᶠ w, min (guardCount th st i V p w) f := by
  obtain ⟨hsub, -⟩ := card_unlocked_of_noneSet hQC hq
  set S := members nset q
  set W := (unlockedVotes st i V).image (guardEntry th st i V p)
  rw [guardCount_finsum_eq hr]
  have hmaps : Set.MapsTo (guardEntry th st i V p) (S : Set node) (W : Set entry) :=
    fun s hs => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hsub hs))
  calc 2 * f + 1 ≤ S.card := (hQC.supermajority_iff q).mp hq.1
    _ = ∑ w ∈ W, (S.filter (fun s => guardEntry th st i V p s = w)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ w ∈ W, min (guardCount th st i V p w) f := by
        refine Finset.sum_le_sum (fun w _ => le_min ?_ ?_)
        · -- The senders of `S` with entry `w` are in `U_j(w)`.
          refine Finset.card_le_card (fun s hs => ?_)
          obtain ⟨hsS, hsw⟩ := Finset.mem_filter.mp hs
          exact (mem_guardVotes hr).mpr ⟨hsub hsS, hsw⟩
        · -- More than `f` of them would be `f+1` guards in `q` sharing `w`.
          by_contra hgt
          obtain ⟨R, hR⟩ := hQC.every_set (S.filter (fun s => guardEntry th st i V p s = w))
          refine hno w ⟨R, (hQC.greater_than_third_iff R).mpr (by rw [hR]; omega), fun s hs => ?_⟩
          have hs' : s ∈ S.filter (fun s => guardEntry th st i V p s = w) := by
            rw [← hR]; exact mem_members_iff.mpr hs
          obtain ⟨hsS, hsw⟩ := Finset.mem_filter.mp hs'
          obtain ⟨g, hg⟩ := mem_unlockedVotes.mp (hsub hsS)
          exact ⟨mem_members_iff.mp hsS, g, hg, (guardEntry_eq hr hg).symm.trans hsw⟩

/-- The set of condition 1: `L_ℓ ∪ U` is a lock set for `ℓ`. -/
theorem lockSet_of_cond1 (hQC : QuorumCounts nset f) (hr : (CodaSys).reachable th st) {i : node}
    {V : view} {ℓ : mb} (h₁ : 1 ≤ (lockVotes st i V ℓ).card)
    (h₂ : 2 * f + 1 ≤ (lockVotes st i V ℓ).card + (unlockedVotes st i V).card) :
    ∃ q, LockSet st i V q ℓ := by
  have hdisj : Disjoint (lockVotes st i V ℓ) (unlockedVotes st i V) := by
    rw [Finset.disjoint_left]
    intro s hL hU
    simp only [lockVotes, unlockedVotes, Finset.mem_filter, Finset.mem_univ, true_and] at hL hU
    obtain ⟨g, hg⟩ := hL
    obtain ⟨g', hg'⟩ := hU
    exact (one_accepted_vote2 hr i s V).2.2 ℓ g g' hg hg'
  obtain ⟨q, hq⟩ := hQC.every_set (lockVotes st i V ℓ ∪ unlockedVotes st i V)
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp h₁
  have hs₀' := hs₀
  simp only [lockVotes, Finset.mem_filter, Finset.mem_univ, true_and] at hs₀'
  obtain ⟨g₀, hg₀⟩ := hs₀'
  refine ⟨q, (hQC.supermajority_iff q).mpr ?_, fun s hs => ?_, s₀, g₀, ?_, hg₀⟩
  · rw [hq, Finset.card_union_of_disjoint hdisj]; exact h₂
  · have : s ∈ lockVotes st i V ℓ ∪ unlockedVotes st i V := by rw [← hq]; exact mem_members_iff.mpr hs
    rcases Finset.mem_union.mp this with h | h
    · simp only [lockVotes, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact Or.inl h
    · simp only [unlockedVotes, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact Or.inr h
  · exact mem_members_iff.mp (by rw [hq]; exact Finset.mem_union_left _ hs₀)

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] cnt vord in
/-- The set of condition 2: `U` is a set without locks in which the guards
of `U_j(v)` share `v`. -/
theorem guardsShare_of_cond2 (hQC : QuorumCounts nset f) {i : node} {V : view} {p : proposer}
    {v : entry} (h₁ : 2 * f + 1 ≤ (unlockedVotes st i V).card)
    (h₂ : f + 1 ≤ guardCount th st i V p v) :
    ∃ q, NoneSet st i V q ∧ GuardsShare th st i V q p v := by
  obtain ⟨q, hq⟩ := hQC.every_set (unlockedVotes st i V)
  obtain ⟨R, hR⟩ := hQC.every_set (guardVotes th st i V p v)
  refine ⟨q, ⟨(hQC.supermajority_iff q).mpr (by rw [hq]; exact h₁), fun s hs => ?_⟩,
    R, (hQC.greater_than_third_iff R).mpr (by rw [hR]; exact h₂), fun s hs => ?_⟩
  · have : s ∈ unlockedVotes st i V := by rw [← hq]; exact mem_members_iff.mpr hs
    simpa [unlockedVotes] using this
  · have : s ∈ guardVotes th st i V p v := by rw [← hR]; exact mem_members_iff.mpr hs
    simp only [guardVotes, Finset.mem_filter, Finset.mem_univ, true_and] at this
    obtain ⟨g, hg, he⟩ := this
    refine ⟨mem_members_iff.mp ?_, g, hg, he⟩
    rw [hq]; simp [unlockedVotes]; exact ⟨g, hg⟩

/-- The set of condition 3: keeping, for each entry `w`, `min(c_j(w), f)` of
the senders of `U_j(w)` gives a set without locks of at least `2f+1`
senders in which no entry is carried by `f+1` guards. -/
theorem noShare_of_cond3 (hQC : QuorumCounts nset f) (hr : (CodaSys).reachable th st) {i : node}
    {V : view} {p : proposer} (h : 2 * f + 1 ≤ ∑ᶠ w, min (guardCount th st i V p w) f) :
    ∃ q, NoneSet st i V q ∧ ∀ e, ¬ GuardsShare th st i V q p e := by
  set W := (unlockedVotes st i V).image (guardEntry th st i V p)
  -- For each entry `w`, a subset of `U_j(w)` of `min(c_j(w), f)` senders.
  have hT : ∀ w, ∃ t ⊆ guardVotes th st i V p w, t.card = min (guardCount th st i V p w) f :=
    fun w => Finset.exists_subset_card_eq (min_le_left _ _)
  choose T hTsub hTcard using hT
  have hdisj : (W : Set entry).PairwiseDisjoint T := by
    intro w _ w' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    exact hne (((mem_guardVotes hr).mp (hTsub w hs)).2.symm.trans
      ((mem_guardVotes hr).mp (hTsub w' hs')).2)
  set S := W.biUnion T
  have hcard : S.card = ∑ w ∈ W, min (guardCount th st i V p w) f := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl (fun w _ => hTcard w)
  rw [guardCount_finsum_eq hr] at h
  obtain ⟨q, hq⟩ := hQC.every_set S
  -- A sender of `S` is in `T w` for its own guard entry `w`.
  have hmemS : ∀ s, s ∈ members nset q → s ∈ T (guardEntry th st i V p s) := by
    intro s hs
    rw [hq] at hs
    obtain ⟨w, -, hsw⟩ := Finset.mem_biUnion.mp hs
    have := ((mem_guardVotes hr).mp (hTsub w hsw)).2
    rw [this]; exact hsw
  refine ⟨q, ⟨(hQC.supermajority_iff q).mpr (by rw [hq, hcard]; exact h), fun s hs => ?_⟩,
    fun e ⟨R, hR, hall⟩ => ?_⟩
  · exact mem_unlockedVotes.mp ((mem_guardVotes hr).mp (hTsub _ (hmemS s (mem_members_iff.mpr hs)))).1
  · -- The members of `R` all lie in `T e`, which has at most `f` elements.
    have hsub : members nset R ⊆ T e := by
      intro s hs
      obtain ⟨hsq, g, hg, he⟩ := hall s (mem_members_iff.mp hs)
      have := hmemS s (mem_members_iff.mpr hsq)
      rwa [guardEntry_eq hr hg, he] at this
    have h₁ := (hQC.greater_than_third_iff R).mp hR
    have h₂ := Finset.card_le_card hsub
    have h₃ : (T e).card ≤ f := (hTcard e).trans_le (min_le_right _ _)
    omega

/-- **Appendix B.3 (`app:coda:count`).** At `n = 3f+1` validators with the
quorum predicates read as counts, in every reachable state, the view-change
rule echoes `v` for `p` on some set of accepted `VOTE2` messages of view `V`
exactly when one of the three count conditions holds. -/
theorem vc_rule_by_counts (th : Coda.Theory node nodeset proposer entry mb view) (f : Nat) :
    VcRuleByCountsClaim th f := by
  intro hQC st hr i V p v
  constructor
  · rintro (⟨q, x, hq, rfl⟩ | ⟨q, hq, hg⟩ | ⟨rfl, q, hq, hno⟩)
    · exact Or.inl ⟨x, rfl, cond1_of_lockSet hQC hq⟩
    · exact Or.inr (Or.inl ⟨(card_unlocked_of_noneSet hQC hq).2, cond2_of_guardsShare hQC hg⟩)
    · exact Or.inr (Or.inr ⟨rfl, cond3_of_noShare hQC hr hq hno⟩)
  · rintro (⟨ℓ, rfl, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨rfl, h⟩)
    · obtain ⟨q, hq⟩ := lockSet_of_cond1 hQC hr h₁ h₂
      exact Or.inl ⟨q, ℓ, hq, rfl⟩
    · exact Or.inr (Or.inl (guardsShare_of_cond2 hQC h₁ h₂))
    · exact Or.inr (Or.inr ⟨rfl, noShare_of_cond3 hQC hr h⟩)

end Counts

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.vc_rule_by_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.vc_rule_by_counts

/--
info: 'Coda.one_accepted_vote2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.one_accepted_vote2
