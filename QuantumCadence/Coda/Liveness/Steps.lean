import QuantumCadence.Coda.Schedule

/-! # Coda.Liveness.Steps — one step of Coda, in readable form

The step-level half of the lemma library for Coda's timed claims: what each
action needs (its **enabledness**, as an `iff` with its guards), what it
does (its **effect**), and which actions can change a row (**setters** and
**frames**). Everything is about one transition of the model
([Coda.lean](../../Coda.lean)), at any state, reachable or not; nothing here
uses an invariant, so this file imports the timing model's vocabulary
([Schedule.lean](../Schedule.lean)) and not the proofs. The run-level half
is [Basic.lean](Basic.lean).

## How the statements read

The state is read through the observables of [Schedule.lean](../Schedule.lean)
(`Entered`, `InView`, `GuardIs`, `TimerExpired`, `StartedWith`,
`HasStopped`, `HasDecided`, `Sent`, `Holds`), and through the few more
defined below for the guards that use them (`SentVote2`, `Keeps`,
`InPrevOrCurrent`, `Justified`, the acceptance rows, the view-change sets,
the echo quorums of the two entries). Each is the model's ghost relation or
row of the same meaning, spelled over the observables. All of them unfold to
the model's own rows, so the Veil-generated lemmas (`Coda.<row>.mono`,
`Coda.<action>.frame_<row>`, `Coda.<row>.init`) apply to them directly.

An **enabledness lemma** `<action>_enabled_iff` says: the action is enabled
at `st` exactly when its guards hold there. The guards are the rule's
condition of Algorithm 2 (`alg:fallback`), as the model states it. -/

namespace Coda

open Classical
open QuantumCadence

section ViewOrder

variable {view : Type} [vord : TotalOrderWithMinimum view]

/-! ## The view order

`vord` is Veil's `TotalOrderWithMinimum`; these are the facts about it the
proofs use, by name. -/

/-- `V + 1` is above `V`. -/
theorem vlt_of_next {V W : view} (h : vord.next V W) : vord.lt V W :=
  ((vord.next_def V W).mp h).1

/-- `<` implies `≤`. -/
theorem vle_of_lt {V W : view} (h : vord.lt V W) : vord.le V W :=
  ((vord.le_lt V W).mp h).1

/-- `<` is irreflexive. -/
theorem vlt_irrefl (V : view) : ¬ vord.lt V V :=
  fun h => ((vord.le_lt V V).mp h).2 rfl

/-- `≤` and `>` exclude each other. -/
theorem vnot_le_of_lt {V W : view} (h : vord.lt V W) : ¬ vord.le W V :=
  fun h' => ((vord.le_lt V W).mp h).2 (vord.le_antisymm V W ((vord.le_lt V W).mp h).1 h')

/-- `≤` followed by `<` is `<`. -/
theorem vlt_of_le_of_lt {U V W : view} (h₁ : vord.le U V) (h₂ : vord.lt V W) : vord.lt U W := by
  refine (vord.le_lt U W).mpr ⟨vord.le_trans _ _ _ h₁ (vle_of_lt h₂), ?_⟩
  rintro rfl
  exact vnot_le_of_lt h₂ h₁

/-- View 1 is the minimum. -/
theorem zero_vle (V : view) : vord.le vord.zero V := vord.zero_lt V

/-- No view is below view 1. -/
theorem not_vlt_zero (V : view) : ¬ vord.lt V vord.zero :=
  fun h => vnot_le_of_lt h (zero_vle V)

end ViewOrder

section Steps

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}

/-- The Coda transition system, at the six sorts in scope. -/
local notation "CodaSys" => Coda.relationalTransitionSystem node nodeset proposer entry mb view

/-- The abstract field representation of the Coda state at the canonical
`Classical` instances, as in [Schedule.lean](../Schedule.lean). -/
local macro "afr%" f:ident : term =>
  `(@Coda.instAbstractFieldRepresentation node nodeset proposer entry mb view
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    $f)

/-! ## More observables -/

/-- `i` has broadcast its `VOTE2` of view `V`, with a lock or without
(`vote2_i[V] ≠ NONE`; the model's `sent_vote2`). -/
def SentVote2 (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) : Prop :=
  (∃ x g, Sent st i (.vote2Lock V x g)) ∨ (∃ g, Sent st i (.vote2None V g))

/-- `V` is `i`'s current view or the one below it (the model's
`current_or_previous`). -/
def InPrevOrCurrent (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) :
    Prop :=
  ∃ C, InView st i C ∧ (C = V ∨ vord.next V C)

/-- `i` has started and keeps messages of view `V`: `V` is its previous view
or a later one (the model's `keeps`; Section 5.1 (`sec:coda:description`)). -/
def Keeps (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) : Prop :=
  Started st i ∧ ∀ W, Entered st i W → vord.le W V ∨ vord.next V W

/-- `x` is justified for `i` in view `V`: for every proposer, `i` holds `f+1`
echoes of `x`'s entry in the view below `V` (the model's `justified`). -/
def Justified (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (x : mb) : Prop :=
  ∃ U, vord.next U V ∧
    ∀ P, ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q = true →
      Holds st i S (.echo U P (th.ent x P))

/-- `i` has accepted `s`'s `⟨VOTE2, V, x, g⟩` (`rcv_acc_lock`). -/
noncomputable abbrev AccLock (st : ModelState node nodeset proposer entry mb view) (i s : node)
    (V : view) (x g : mb) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.rcv_acc_lock) st.rcv_acc_lock
    i s V x g = true

/-- `i` has accepted `s`'s `⟨VOTE2, V, NONE, g⟩` (`rcv_acc_none`). -/
noncomputable abbrev AccNone (st : ModelState node nodeset proposer entry mb view) (i s : node)
    (V : view) (g : mb) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.rcv_acc_none) st.rcv_acc_none
    i s V g = true

/-- `q` is a supermajority of accepted `VOTE2`s of `V` whose locks are `x` or
none, at least one `x` (the model's `lock_set`). -/
def LockSet (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view)
    (q : nodeset) (x : mb) : Prop :=
  nset.supermajority q ∧
    (∀ S, nset.member S q = true → (∃ G, AccLock st i S V x G) ∨ (∃ G, AccNone st i S V G)) ∧
    ∃ S G, nset.member S q = true ∧ AccLock st i S V x G

/-- `q` is a supermajority of accepted `VOTE2`s of `V` without a lock (the
model's `none_set`). -/
def NoneSet (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view)
    (q : nodeset) : Prop :=
  nset.supermajority q ∧ ∀ S, nset.member S q = true → ∃ G, AccNone st i S V G

/-- `e` is the entry for `p` in the guards of `f+1` accepted `VOTE2`s of `q`
(the model's `guards_share`). -/
def GuardsShare (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (q : nodeset)
    (p : proposer) (e : entry) : Prop :=
  ∃ R, nset.greater_than_third R ∧
    ∀ S, nset.member S R = true → nset.member S q = true ∧ ∃ G, AccNone st i S V G ∧ th.ent G p = e

/-- For every proposer, `i` holds `2f+1` echoes of view `V` for `x`'s entry:
the condition of `enter_next`. -/
def EchoQuorum (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (x : mb) : Prop :=
  ∀ P, ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q = true → Holds st i S (.echo V P (th.ent x P))

/-- For every proposer, `i` holds `f+1` echoes of view `V` for `x`'s entry:
the condition of `catch_up`. -/
def EchoThird (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) (x : mb) : Prop :=
  ∀ P, ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q = true →
    Holds st i S (.echo V P (th.ent x P))

/-! ## Enabledness

One lemma per action: it is enabled exactly when its guards hold. -/

/-- Unfold enabledness to the guards, on both sides of an `iff` whose right
side is written over the observables: the same simp set normalises both. -/
local macro "coda_enabled" : tactic =>
  `(tactic| simp only [Enabled, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp,
      instIsSubStateOfRefl.getFrom_id, instIsSubReaderOfRefl.readFrom_id, id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.justified, Coda.sent_vote2,
      Coda.lock_set, Coda.none_set, Coda.guards_share,
      exists_and_left, exists_eq', and_true,
      SentVote2, InPrevOrCurrent, Keeps, Justified, LockSet, NoneSet, GuardsShare, EchoQuorum,
      EchoThird, InView, Started, Sent, Holds, not_or, not_exists, not_and, not_forall,
      Classical.not_imp, exists_prop,
      Entered, HasStopped, GuardIs, TimerExpired, HasDecided, StartedWith, AccLock, AccNone,
      and_assoc])

/-- **`vote1` is enabled** (Algorithm 2, lines 34–36
(`ln:core:on_prepare_header`–`ln:core:on_prepare_broadcast_vote1`)) exactly
when `i` is correct, has not stopped, is in view `v`, holds the leader's
`PREPARE(v, x)` with `x` justified, and has no `VOTE1` in `v` yet. -/
theorem vote1_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node) (v : view)
    (x : mb) :
    Enabled CodaSys th st (.vote1 i v x) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InView st i v ∧
        (∃ L, th.leader v L = true ∧ Holds st i L (.prepare v x)) ∧ Justified th st i v x ∧
        ∀ X, ¬ Sent st i (.vote1 v X)) := by
  coda_enabled

/-- **`lock` is enabled** (Algorithm 2, lines 37–40
(`ln:core:on_vote1_quorum_header`–`ln:core:on_vote1_quorum_set_vote2`))
exactly when `i` is correct, has not stopped, is in view `v`, holds `2f+1`
`VOTE1(v, x)`, has no `VOTE2` in `v` yet, and `g` is its guard of `v`. -/
theorem lock_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node) (v : view)
    (x g : mb) :
    Enabled CodaSys th st (.lock i v x g) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InView st i v ∧
        (∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q = true → Holds st i S (.vote1 v x)) ∧
        ¬ SentVote2 st i v ∧ GuardIs st i v g) := by
  coda_enabled

/-- **`timeout` is enabled** (Algorithm 2, lines 43–45
(`ln:core:on_timer_header`–`ln:core:on_timer_set_vote2`)) exactly when `i`
is correct, has not stopped, is in view `v`, its timer of `v` has expired,
it has no `VOTE2` in `v` yet, and `g` is its guard of `v`. -/
theorem timeout_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v : view) (g : mb) :
    Enabled CodaSys th st (.timeout i v g) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InView st i v ∧ TimerExpired st i v ∧
        ¬ SentVote2 st i v ∧ GuardIs st i v g) := by
  coda_enabled

/-- **`decide` is enabled** (Algorithm 2, lines 41–42
(`ln:core:on_vote2_quorum_header`–`ln:core:on_vote2_quorum_if_undecided`))
exactly when `i` is correct, has not stopped, `v` is its current or previous
view, it holds `2f+1` `VOTE2(v, x, ·)` with lock `x`, and it has not
decided. -/
theorem decide_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v : view) (x : mb) :
    Enabled CodaSys th st (.decide i v x) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InPrevOrCurrent st i v ∧
        (∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q = true → ∃ G, Holds st i S (.vote2Lock v x G)) ∧
        ∀ X, ¬ HasDecided st i X) := by
  coda_enabled

/-- **`accept_lock` is enabled** (Algorithm 2, line 17
(`ln:vc:rule_accept_vote2_lock`)) exactly when `i` is correct, has not
stopped, keeps view `v`, holds `s`'s `VOTE2(v, x, g)`, has accepted no
`VOTE2` of `s` in `v`, and holds `f+1` `VOTE1(v, x)`. -/
theorem accept_lock_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i s : node)
    (v : view) (x g : mb) :
    Enabled CodaSys th st (.accept_lock i s v x g) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ Keeps st i v ∧
        Holds st i s (.vote2Lock v x g) ∧
        ((∀ X G, ¬ AccLock st i s v X G) ∧ (∀ G, ¬ AccNone st i s v G)) ∧
        ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q = true → Holds st i S (.vote1 v x)) := by
  coda_enabled

/-- **`accept_none` is enabled** (Algorithm 2, line 18
(`ln:vc:rule_accept_vote2_bot`)) exactly when `i` is correct, has not
stopped, keeps view `v`, holds `s`'s `VOTE2(v, NONE, g)`, and has accepted
no `VOTE2` of `s` in `v`. -/
theorem accept_none_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i s : node)
    (v : view) (g : mb) :
    Enabled CodaSys th st (.accept_none i s v g) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ Keeps st i v ∧
        Holds st i s (.vote2None v g) ∧
        ((∀ X G, ¬ AccLock st i s v X G) ∧ (∀ G, ¬ AccNone st i s v G))) := by
  coda_enabled

/-- **`vc_lock` is enabled** (Algorithm 2, lines 47–48
(`ln:vc:on_vote2_quorum_compute_approved`–`ln:vc:on_vote2_quorum_set_approved_lock`))
exactly when `i` is correct, has not stopped, is in view `v` with its timer
expired, `q` is a lock set for `x`, and `i` has not echoed `x`'s entry for
`p` in `v`. -/
theorem vc_lock_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v : view) (q : nodeset) (x : mb) (p : proposer) :
    Enabled CodaSys th st (.vc_lock i v q x p) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InView st i v ∧ TimerExpired st i v ∧
        LockSet st i v q x ∧ ¬ Sent st i (.echo v p (th.ent x p))) := by
  coda_enabled

/-- **`vc_guard` is enabled** (Algorithm 2, lines 49–51
(`ln:vc:on_vote2_quorum_set_approved_allsafe`–`ln:vc:on_vote2_quorum_guard_echo`))
exactly when `i` is correct, has not stopped, is in view `v` with its timer
expired, `q` is a set without locks whose guards share `e` at `p` among
`f+1` of them, and `i` has not echoed `e` for `p` in `v`. -/
theorem vc_guard_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v : view) (q : nodeset) (p : proposer) (e : entry) :
    Enabled CodaSys th st (.vc_guard i v q p e) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InView st i v ∧ TimerExpired st i v ∧
        NoneSet st i v q ∧ GuardsShare th st i v q p e ∧ ¬ Sent st i (.echo v p e)) := by
  coda_enabled

/-- **`vc_allsafe` is enabled** (Algorithm 2, line 52
(`ln:vc:on_vote2_quorum_allsafe_echo`)) exactly when `i` is correct, has not
stopped, is in view `v` with its timer expired, `q` is a set without locks
whose guards share no entry at `p` among `f+1` of them, and `i` has not
echoed `ALLSAFE` for `p` in `v`. -/
theorem vc_allsafe_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v : view) (q : nodeset) (p : proposer) :
    Enabled CodaSys th st (.vc_allsafe i v q p) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InView st i v ∧ TimerExpired st i v ∧
        NoneSet st i v q ∧ (∀ E, ¬ GuardsShare th st i v q p E) ∧
        ¬ Sent st i (.echo v p th.allsafe)) := by
  coda_enabled

/-- **`amplify` is enabled** (Algorithm 2, line 61
(`ln:vc:upon_echo_amplification`)) exactly when `i` is correct, has not
stopped, `v` is its current or previous view, it holds `f+1` echoes of `e`
for `p` in `v`, and has not echoed it itself. -/
theorem amplify_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v : view) (p : proposer) (e : entry) :
    Enabled CodaSys th st (.amplify i v p e) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ InPrevOrCurrent st i v ∧
        (∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q = true → Holds st i S (.echo v p e)) ∧
        ¬ Sent st i (.echo v p e)) := by
  coda_enabled

/-- **`enter_next` is enabled** (Algorithm 2, lines 53–55
(`ln:vc:upon_enter_next_view`–`ln:vc:upon_enter_enter`)) exactly when `i` is
correct, has not stopped, its current view is at most `v`, `w` is `v + 1`,
and it holds `2f+1` echoes of `v` for every entry of `x`. -/
theorem enter_next_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v w : view) (x : mb) :
    Enabled CodaSys th st (.enter_next i v w x) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ (∃ C, InView st i C ∧ vord.le C v) ∧
        vord.next v w ∧ EchoQuorum th st i v x) := by
  coda_enabled
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    split <;> exact ⟨_, rfl⟩

/-- **`catch_up` is enabled** (Algorithm 2, lines 57–59
(`ln:vc:upon_catch_up`–`ln:vc:upon_catch_up_enter`)) exactly when `i` is
correct, has not stopped, its current view is below `v`, and it holds `f+1`
echoes of `v` for every entry of `x`. -/
theorem catch_up_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i : node)
    (v : view) (x : mb) :
    Enabled CodaSys th st (.catch_up i v x) ↔
      (¬ nset.is_byz i = true ∧ ¬ HasStopped st i ∧ (∃ C, InView st i C ∧ vord.lt C v) ∧
        EchoThird th st i v x) := by
  coda_enabled
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    split <;> exact ⟨_, rfl⟩

/-- **A receive action is enabled** (Section 5.1 (`sec:coda:description`))
exactly when the recipient is correct, the message was sent or its sender is
Byzantine, and the recipient keeps the message's view. -/
theorem recv_enabled_iff (st : ModelState node nodeset proposer entry mb view) (i s : node)
    (msg : Msg proposer entry mb view) :
    Enabled CodaSys th st (msg.recv i s) ↔
      (¬ nset.is_byz i = true ∧ (nset.is_byz s = true ∨ Sent st s msg) ∧ Keeps st i msg.viewOf) := by
  cases msg <;> simp only [Msg.recv, Msg.viewOf] <;> coda_enabled

/-! ## Effects

What an action leaves true in its post-state. -/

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
      instIsSubReaderOfRefl.readFrom_id,
      Entered, InView, GuardIs, TimerExpired, StartedWith, HasStopped, HasDecided, Sent, Holds,
      AccLock, AccNone, Msg.recv] at *)

/-- Read an action's effect off its transition body `h`: expose it, drop
the guards, substitute the post-state and evaluate it. -/
local macro "coda_post" h:ident : tactic =>
  `(tactic| (coda_tr $h:ident
             (repeat (obtain ⟨_, $h:ident⟩ := $h:ident))
             (try (split at $h:ident <;> subst $h:ident)) <;> (try subst $h:ident) <;> coda_effect))

variable {st st' : ModelState node nodeset proposer entry mb view}

/-- **`start i x`'s effect**: `i` has input `x`, entered view 1 with guard
`x`, and broadcast `VOTE1(1, x)`; before the step it had entered no view. -/
theorem start_effect {i : node} {x : mb} (htr : (CodaSys).tr th st (.start i x) st') :
    (∀ V, ¬ Entered st i V) ∧ StartedWith st' i x ∧ Entered st' i vord.zero ∧
      GuardIs st' i vord.zero x ∧ Sent st' i (.vote1 vord.zero x) := by
  coda_tr htr
  obtain ⟨-, -, hne, rfl⟩ := htr
  coda_effect
  exact hne

/-- **`stop i`'s effect**: `i` has stopped. -/
theorem stop_effect {i : node} (htr : (CodaSys).tr th st (.stop i) st') : HasStopped st' i := by
  coda_post htr

/-- **`expire_timer i V`'s effect**: `i`'s timer of `V` has expired. -/
theorem expire_timer_effect {i : node} {V : view} (htr : (CodaSys).tr th st (.expire_timer i V) st') :
    TimerExpired st' i V := by
  coda_post htr

/-- **A receive action's effect**: the recipient holds the message. -/
theorem recv_effect {i s : node} {msg : Msg proposer entry mb view}
    (htr : (CodaSys).tr th st (msg.recv i s) st') : Holds st' i s msg := by
  cases msg <;> simp only [Msg.recv] at htr <;> coda_post htr

/-- **`vote1 i v x`'s effect**: `i` has broadcast `VOTE1(v, x)`. -/
theorem vote1_effect {i : node} {v : view} {x : mb} (htr : (CodaSys).tr th st (.vote1 i v x) st') :
    Sent st' i (.vote1 v x) := by
  coda_post htr

/-- **`lock i v x g`'s effect**: `i` has broadcast `VOTE2(v, x, g)`. -/
theorem lock_effect {i : node} {v : view} {x g : mb} (htr : (CodaSys).tr th st (.lock i v x g) st') :
    Sent st' i (.vote2Lock v x g) := by
  coda_post htr

/-- **`timeout i v g`'s effect**: `i` has broadcast `VOTE2(v, NONE, g)`. -/
theorem timeout_effect {i : node} {v : view} {g : mb} (htr : (CodaSys).tr th st (.timeout i v g) st') :
    Sent st' i (.vote2None v g) := by
  coda_post htr

/-- **`decide i v x`'s effect**: `i` has decided `x`. -/
theorem decide_effect {i : node} {v : view} {x : mb} (htr : (CodaSys).tr th st (.decide i v x) st') :
    HasDecided st' i x := by
  coda_post htr

/-- **`accept_lock i s v x g`'s effect**: `i` has accepted `s`'s
`VOTE2(v, x, g)`. -/
theorem accept_lock_effect {i s : node} {v : view} {x g : mb}
    (htr : (CodaSys).tr th st (.accept_lock i s v x g) st') : AccLock st' i s v x g := by
  coda_post htr

/-- **`accept_none i s v g`'s effect**: `i` has accepted `s`'s
`VOTE2(v, NONE, g)`. -/
theorem accept_none_effect {i s : node} {v : view} {g : mb}
    (htr : (CodaSys).tr th st (.accept_none i s v g) st') : AccNone st' i s v g := by
  coda_post htr

/-- **`vc_lock i v q x p`'s effect**: `i` has echoed `x`'s entry for `p` in
`v`. -/
theorem vc_lock_effect {i : node} {v : view} {q : nodeset} {x : mb} {p : proposer}
    (htr : (CodaSys).tr th st (.vc_lock i v q x p) st') : Sent st' i (.echo v p (th.ent x p)) := by
  coda_post htr

/-- **`vc_guard i v q p e`'s effect**: `i` has echoed `e` for `p` in `v`. -/
theorem vc_guard_effect {i : node} {v : view} {q : nodeset} {p : proposer} {e : entry}
    (htr : (CodaSys).tr th st (.vc_guard i v q p e) st') : Sent st' i (.echo v p e) := by
  coda_post htr

/-- **`vc_allsafe i v q p`'s effect**: `i` has echoed `ALLSAFE` for `p` in
`v`. -/
theorem vc_allsafe_effect {i : node} {v : view} {q : nodeset} {p : proposer}
    (htr : (CodaSys).tr th st (.vc_allsafe i v q p) st') : Sent st' i (.echo v p th.allsafe) := by
  coda_post htr

/-- **`amplify i v p e`'s effect**: `i` has echoed `e` for `p` in `v`. -/
theorem amplify_effect {i : node} {v : view} {p : proposer} {e : entry}
    (htr : (CodaSys).tr th st (.amplify i v p e) st') : Sent st' i (.echo v p e) := by
  coda_post htr

/-- **`enter_next i v w x`'s effect**: `i` has entered `w` with guard `x`. -/
theorem enter_next_effect {i : node} {v w : view} {x : mb}
    (htr : (CodaSys).tr th st (.enter_next i v w x) st') : Entered st' i w ∧ GuardIs st' i w x := by
  coda_post htr

/-- **`catch_up i v x`'s effect**: `i` has entered `v` with guard `x`. -/
theorem catch_up_effect {i : node} {v : view} {x : mb}
    (htr : (CodaSys).tr th st (.catch_up i v x) st') : Entered st' i v ∧ GuardIs st' i v x := by
  coda_post htr

/-! ## Rows along a step

**Monotone rows.** The sent rows, the entered views and guards, the
decision, the stop, the timers and the input record are only ever set. Each
lemma is the Veil-generated `Coda.<row>.mono`, read over the observables.

**Received rows** (`rcv_*`, acceptance included) are cleared only by
`crash` of their owner.

**Setters.** For the rows the timed proofs reason about by their first
setting, which action can set them. -/

/-- A sent message stays sent. -/
theorem sent_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {s : node} {msg : Msg proposer entry mb view}
    (h : Sent st s msg) : Sent st' s msg := by
  cases msg
  · exact Coda.msg_prepare.mono htr _ _ _ h
  · exact Coda.msg_vote1.mono htr _ _ _ h
  · exact Coda.msg_vote2_lock.mono htr _ _ _ _ h
  · exact Coda.msg_vote2_none.mono htr _ _ _ h
  · exact Coda.msg_echo.mono htr _ _ _ _ h

/-- An entered view stays entered. -/
theorem entered_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {V : view} (h : Entered st i V) : Entered st' i V :=
  Coda.local_entered.mono htr _ _ h

/-- A guard stays. -/
theorem guard_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {V : view} {x : mb} (h : GuardIs st i V x) :
    GuardIs st' i V x :=
  Coda.local_guard.mono htr _ _ _ h

/-- An expired timer stays expired. -/
theorem timer_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {V : view} (h : TimerExpired st i V) :
    TimerExpired st' i V :=
  Coda.env_timer.mono htr _ _ h

/-- The input record stays. -/
theorem startedWith_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {x : mb} (h : StartedWith st i x) :
    StartedWith st' i x :=
  Coda.aux_input.mono htr _ _ h

/-- A stopped validator stays stopped. -/
theorem stopped_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} (h : HasStopped st i) : HasStopped st' i :=
  Coda.local_stopped.mono htr _ h

/-- A decision stays. -/
theorem decided_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {x : mb} (h : HasDecided st i x) :
    HasDecided st' i x :=
  Coda.local_decided.mono htr _ _ h

/-- Case-split a step on its label, expose the body, and evaluate the
post-state: what is left is one goal per label, in plain row form. -/
local macro "coda_cases" l:ident h:ident : tactic =>
  `(tactic| (cases $l:ident <;> coda_tr $h:ident <;>
             (repeat (obtain ⟨_, $h:ident⟩ := $h:ident)) <;>
             (try (split at $h:ident <;> subst $h:ident)) <;> (try subst $h:ident) <;> coda_effect))

set_option maxHeartbeats 4000000 in
/-- **A held message stays held**, unless its holder crashes. -/
theorem holds_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i s : node} {msg : Msg proposer entry mb view}
    (hl : l ≠ .crash i) (h : Holds st i s msg) : Holds st' i s msg := by
  cases msg <;> coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **An accepted `VOTE2` with a lock stays accepted**, unless its holder
crashes. -/
theorem accLock_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i s : node} {V : view} {x g : mb}
    (hl : l ≠ .crash i) (h : AccLock st i s V x g) : AccLock st' i s V x g := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **An accepted `VOTE2` without a lock stays accepted**, unless its holder
crashes. -/
theorem accNone_step {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i s : node} {V : view} {g : mb}
    (hl : l ≠ .crash i) (h : AccNone st i s V g) : AccNone st' i s V g := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only `expire_timer i V` sets `i`'s timer of `V`.** -/
theorem timer_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {V : view}
    (h0 : ¬ TimerExpired st i V) (h1 : TimerExpired st' i V) : l = .expire_timer i V := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only `start i x` records the input `x` of `i`.** -/
theorem startedWith_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {x : mb}
    (h0 : ¬ StartedWith st i x) (h1 : StartedWith st' i x) : l = .start i x := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only `stop i` stops `i`.** -/
theorem stopped_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node}
    (h0 : ¬ HasStopped st i) (h1 : HasStopped st' i) : l = .stop i := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only `decide i v x` (for some view `v`) makes `i` decide `x`.** -/
theorem decided_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {x : mb}
    (h0 : ¬ HasDecided st i x) (h1 : HasDecided st' i x) : ∃ v, l = .decide i v x := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only the three entries enter a view**: `start` enters view 1,
`enter_next` enters `V + 1`, `catch_up` enters the view it names. -/
theorem entered_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {W : view}
    (h0 : ¬ Entered st i W) (h1 : Entered st' i W) :
    (∃ x, l = .start i x ∧ W = vord.zero) ∨ (∃ v x, l = .enter_next i v W x) ∨
      (∃ x, l = .catch_up i W x) := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only the three entries set a guard**, the guard they enter with. -/
theorem guard_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {W : view} {x : mb}
    (h0 : ¬ GuardIs st i W x) (h1 : GuardIs st' i W x) :
    (l = .start i x ∧ W = vord.zero) ∨ (∃ v, l = .enter_next i v W x) ∨ l = .catch_up i W x := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only the four echo rules send an echo**: the three view-change rules
of the sender's view and amplification. -/
theorem echo_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {s : node} {V : view} {p : proposer} {e : entry}
    (h0 : ¬ Sent st s (.echo V p e)) (h1 : Sent st' s (.echo V p e)) :
    (∃ q x, l = .vc_lock s V q x p ∧ th.ent x p = e) ∨ (∃ q, l = .vc_guard s V q p e) ∨
      (∃ q, l = .vc_allsafe s V q p ∧ th.allsafe = e) ∨ l = .amplify s V p e := by
  coda_cases l htr <;> simp_all
  -- `vc_lock`: the echoed entry is the lock's entry for `p`.
  obtain ⟨-, -, rfl, h⟩ := h1
  exact h

set_option maxHeartbeats 4000000 in
/-- **Only `start` (in view 1) and `vote1` send a `VOTE1`.** -/
theorem vote1_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {s : node} {V : view} {x : mb}
    (h0 : ¬ Sent st s (.vote1 V x)) (h1 : Sent st' s (.vote1 V x)) :
    (l = .start s x ∧ V = vord.zero) ∨ l = .vote1 s V x := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only `lock` sends a `VOTE2` with a lock.** -/
theorem vote2Lock_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {s : node} {V : view} {x g : mb}
    (h0 : ¬ Sent st s (.vote2Lock V x g)) (h1 : Sent st' s (.vote2Lock V x g)) :
    l = .lock s V x g := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only `timeout` sends a `VOTE2` without a lock.** -/
theorem vote2None_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {s : node} {V : view} {g : mb}
    (h0 : ¬ Sent st s (.vote2None V g)) (h1 : Sent st' s (.vote2None V g)) :
    l = .timeout s V g := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only an entry by the leader sends a `PREPARE`.** -/
theorem prepare_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {s : node} {V : view} {x : mb}
    (h0 : ¬ Sent st s (.prepare V x)) (h1 : Sent st' s (.prepare V x)) :
    th.leader V s = true ∧ ((∃ v, l = .enter_next s v V x) ∨ l = .catch_up s V x) := by
  coda_cases l htr <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Only its receive action makes a validator hold a message.** -/
theorem holds_set {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i s : node} {msg : Msg proposer entry mb view}
    (h0 : ¬ Holds st i s msg) (h1 : Holds st' i s msg) : l = msg.recv i s := by
  cases msg <;> coda_cases l htr <;> simp_all

/-! ## What the first echo and the first entry rest on

The two setters above, combined with the guards of the actions they name:
the form in which the termination proof's first-event arguments (Claims 10,
11 and 14 of Appendix B) read a step. -/

/-- **A new echo rests on the sender's timer, or on `f+1` held echoes.**
If a step makes `s` echo `e` for `p` in view `V`, then before it either `s`
was in view `V` with its timer of `V` expired (the three view-change rules),
or `V` was its current or previous view and it held `f+1` echoes of `e` for
`p` in `V` (amplification). -/
theorem echo_step_guard {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {s : node} {V : view} {p : proposer} {e : entry}
    (h0 : ¬ Sent st s (.echo V p e)) (h1 : Sent st' s (.echo V p e)) :
    ¬ nset.is_byz s = true ∧ ¬ HasStopped st s ∧
      ((InView st s V ∧ TimerExpired st s V) ∨
        (InPrevOrCurrent st s V ∧
          ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q = true → Holds st s S (.echo V p e))) := by
  rcases echo_set htr h0 h1 with ⟨q, x, rfl, -⟩ | ⟨q, rfl⟩ | ⟨q, rfl, -⟩ | rfl
  · obtain ⟨hs, hst, hv, ht, -⟩ := (vc_lock_enabled_iff st s V q x p).mp ⟨_, htr⟩
    exact ⟨hs, hst, Or.inl ⟨hv, ht⟩⟩
  · obtain ⟨hs, hst, hv, ht, -⟩ := (vc_guard_enabled_iff st s V q p e).mp ⟨_, htr⟩
    exact ⟨hs, hst, Or.inl ⟨hv, ht⟩⟩
  · obtain ⟨hs, hst, hv, ht, -⟩ := (vc_allsafe_enabled_iff st s V q p).mp ⟨_, htr⟩
    exact ⟨hs, hst, Or.inl ⟨hv, ht⟩⟩
  · obtain ⟨hs, hst, hv, hq, -⟩ := (amplify_enabled_iff st s V p e).mp ⟨_, htr⟩
    exact ⟨hs, hst, Or.inr ⟨hv, hq⟩⟩

/-- **A new view rests on echoes.** If a step makes `i` enter `W`, then
either it is `i`'s start and `W` is view 1, or before it `i` held `2f+1`
echoes of the view `v` below `W` for every entry of some `x`, with its
current view at most `v` (`enter_next`), or it held `f+1` echoes of `W`
itself for every entry of some `x`, with its current view below `W`
(`catch_up`). -/
theorem entered_step_guard {l : Coda.Label node nodeset proposer entry mb view}
    (htr : (CodaSys).tr th st l st') {i : node} {W : view}
    (h0 : ¬ Entered st i W) (h1 : Entered st' i W) :
    (∃ x, l = .start i x ∧ W = vord.zero) ∨
      (∃ v x, vord.next v W ∧ EchoQuorum th st i v x ∧ ∃ C, InView st i C ∧ vord.le C v) ∨
      (∃ x, EchoThird th st i W x ∧ ∃ C, InView st i C ∧ vord.lt C W) := by
  rcases entered_set htr h0 h1 with h | ⟨v, x, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inl h
  · obtain ⟨-, -, hC, hn, hq⟩ := (enter_next_enabled_iff st i v W x).mp ⟨_, htr⟩
    exact Or.inr (Or.inl ⟨v, x, hn, hq, hC⟩)
  · obtain ⟨-, -, hC, hq⟩ := (catch_up_enabled_iff st i W x).mp ⟨_, htr⟩
    exact Or.inr (Or.inr ⟨x, hq, hC⟩)

end Steps

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.recv_enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.recv_enabled_iff

/--
info: 'Coda.holds_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.holds_step

/--
info: 'Coda.echo_step_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.echo_step_guard

/--
info: 'Coda.entered_step_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.entered_step_guard
