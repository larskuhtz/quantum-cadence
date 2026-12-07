import QuantumCadence.QChorus.Certify
import QuantumCadence.QChorus.Schedule
import QuantumCadence.Coda.Compose
import QuantumCadence.Coda.Liveness.Basic
import QuantumCadence.ByzQuorum
import QuantumCadence.ViewOrder

/-! # System — Quantum Chorus running Coda

Quantum Chorus ([QChorus.lean](QChorus.lean), Algorithm 1 (`alg:qv1`)) is
verified against the contract `FallbackConsensusSafety`
([Interfaces.lean](Interfaces.lean)) as a class constraint: its safety
properties hold for every fallback consensus that meets the contract. Coda
([Coda.lean](Coda.lean), Algorithm 2 (`alg:fallback`)) meets it
(`Coda.fallbackConsensusSafety`, [Coda/Compose.lean](Coda/Compose.lean)).
This file plugs the one into the other. Its end theorems speak about the
composed system — Quantum Chorus running Coda's own transition system as its
fallback consensus — and carry **no contract hypothesis**.

## How to read it

* **The sorts** are fixed the way the paper has them, over five free types:
  validators `node`, quorum sets `nodeset`, `proposer`, Merkle roots `root`,
  `time` and Coda's views `view`. A value is `Option root` (`none` is `⊥`);
  the entry vectors of a `Vote`, of a `PathVote` and a finalized meta-block
  are functions on proposers (`VoteVec`, `PathVec`, `Block`); an entry of
  the fallback consensus is a value or `ALLSAFE` (`Entry`), and its
  meta-blocks are functions too (`FbBlock`).
* **The configuration** (`Config`) is what an execution fixes and the sorts
  do not dictate: which validator each proposer is, the verdict of the
  decode/re-encode check on roots, the three times `D`, `D + Δ`, `D + 2Δ`,
  and Coda's leader schedule. Everything else in the two models'
  configurations is fixed here (`qtheory`, `codaTheory`); in particular the
  fallback consensus starts in Coda's one initial state (`codaStart`).
* **The hypotheses.** A *reachable state* (`Reachable c st`) is a state of
  an execution from an initial state, at a configuration meeting the models'
  assumptions. At these sorts the assumptions are exactly `Config.Valid`
  (`assumptions_iff`): distinct proposers are distinct validators,
  `D ≤ D + Δ ≤ D + 2Δ`, and Coda's leader schedule (one leader per view,
  none in view 1). The other assumptions of the two models — extensionality
  of the projections, `ofVal` injective and never `ALLSAFE`, `⊥` passes the
  check, Coda's `ent_ext` — hold by computation, and "the fallback consensus
  starts in an initial state" holds by the choice of `codaStart`. So every
  end theorem below has `Reachable c st` as its only hypothesis besides the
  antecedent of the paper's statement, and `Reachable.valid` recovers
  `Config.Valid` from it.
* **Who is Byzantine.** Both models are stated against the same predicate,
  `fun n => nset.is_byz n` of their common `ByzNodeSet` instance, so Coda's
  instance is literally the one Quantum Chorus's constraint asks for (`fbOf`);
  no transport between two fault models is needed.
* **Observables.** The end theorems read a state with the vocabulary of
  [QChorus/Schedule.lean](QChorus/Schedule.lean) (`FinalizedAs`,
  `SpecFinalized`, `HoldsVote`, `HoldsChunk`, `SentVote`, `SentPathVote`,
  `SentFinalized`, `SentChunk`; `Correct i` is "`i` is not Byzantine"), Coda's
  output `Coda.Decided` ([Coda/Compose.lean](Coda/Compose.lean)), and the
  few definitions of the section "What a state says" below. No end theorem
  mentions an auxiliary row (`aux_*`): `finalized_available` and the two
  forms of `gadget_backed` are restated over what the validators hold.

## What is proven

The safety properties of Design §5.4 ([Design.md](../docs/Design.md)) at the
composed system: `agreement`, `finalize_once`, `speculation`,
`evidence_sound`, `inclusion_if_recorded`, `finalized_available`,
`gadget_backed` with its run form `gadget_run`, and the message counts
`one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk`; each is
followed by its axiom pin. Two conditions the timed claims of
[QChorus/Claims.lean](QChorus/Claims.lean) take as hypotheses are discharged
at this instance: `VectorsExist` (`vectorsExist`, by computation) and
`FbAcceptsInputs` (`fbAcceptsInputs`, from Coda). `witness_reachable` shows
that `Config.Valid` is satisfiable and that a reachable state exists, so no
end theorem is vacuous for lack of a configuration. -/

-- No `open Veil`: the DSL's scoped keywords collide with contract field names
-- (the Cadence project's CLAUDE.md, "Hard rules").

namespace System

open QuantumCadence
open scoped QuantumCadence.Timed
open QChorus (Correct FinalizedAs SpecFinalized HoldsVote HoldsChunk SentVote SentPathVote
  SentFinalized SentChunk fbPart)

/-! ## The values and the meta-blocks -/

/-- An entry of a meta-block of the fallback consensus (Algorithm 2, line 2
(`ln:core:notation_metablock`)): `ALLSAFE`, or a value — a Merkle root or `⊥`
(`none`). -/
inductive Entry (root : Type) where
  /-- `ALLSAFE`: the fallback consensus outputs nothing for this proposer. -/
  | allsafe : Entry root
  /-- A value: a Merkle root (`some r`) or `⊥` (`none`). -/
  | val (v : Option root) : Entry root
deriving Inhabited

/-- A value for a proposer: a Merkle root `some r`, or `⊥` (`none`). -/
abbrev Val (root : Type) := Option root

/-- The entry vector `E` of a `Vote`: a value per proposer. -/
abbrev VoteVec (proposer root : Type) := proposer → Option root

/-- The entry vector `F` of a `PathVote`: per proposer, whether the entry is
fast (`true`) or fallback (`false`), and its value. -/
abbrev PathVec (proposer root : Type) := proposer → Bool × Option root

/-- A meta-block as Quantum Chorus finalizes it: a root or `⊥` per proposer
(Section 4.1 (`sec:qv:description`)). -/
abbrev Block (proposer root : Type) := proposer → Option root

/-- A meta-block of the fallback consensus: an entry — a value or `ALLSAFE` —
per proposer. -/
abbrev FbBlock (proposer root : Type) := proposer → Entry root

/-- The entry a meta-block of the fallback consensus *strips to* in a
finalized meta-block (Algorithm 1, line 73 (`ln:qv:fallbackdecide`)):
`ALLSAFE` becomes `⊥`, a value stays itself. -/
def strip {root : Type} : Entry root → Option root
  | .allsafe => none
  | .val v => v

/-- The verdict of the decode/re-encode check on a value, from the verdict on
roots: `⊥` passes. -/
def good {root : Type} (goodRoot : root → Bool) : Option root → Bool
  | none => true
  | some r => goodRoot r

/-- The *checked value* of `v`: `v` if it passes the check, `⊥` otherwise. -/
def checked {root : Type} (goodRoot : root → Bool) (v : Option root) : Option root :=
  if good goodRoot v then v else none

/-- The states of the fallback consensus: the states of the Coda model
([Coda.lean](Coda.lean)) at these entries and meta-blocks. -/
abbrev FbState (node nodeset proposer root view : Type) :=
  Coda.ModelState node nodeset proposer (Entry root) (FbBlock proposer root) view

/-- A configuration of the Quantum Chorus model at these sorts. -/
abbrev QTheory (node nodeset proposer root time view : Type) :=
  QChorus.Theory node nodeset proposer (Val root) (VoteVec proposer root) (PathVec proposer root)
    (Block proposer root) (Entry root) (FbBlock proposer root) time (FbState node nodeset proposer root view)

/-- A state of the composed system: a state of the Quantum Chorus model whose
fallback part `fb_st` is a state of Coda. -/
abbrev State (node nodeset proposer root time view : Type) :=
  QChorus.State (QChorus.FieldAbstractType node nodeset proposer (Val root) (VoteVec proposer root)
    (PathVec proposer root) (Block proposer root) (Entry root) (FbBlock proposer root) time
    (FbState node nodeset proposer root view))

/-! ## The configuration -/

/-- **The configuration of the composed system**: what is fixed per execution
and not dictated by the sorts. (`nodeset` is a parameter only so that a
configuration names the quorum sort its system runs over.) -/
structure Config (node nodeset proposer root time view : Type) where
  /-- The validator that is proposer `p`. -/
  pnode : proposer → node
  /-- The verdict of the decode/re-encode check on a Merkle root. -/
  goodRoot : root → Bool
  /-- The deadline `D`. -/
  t_dead : time
  /-- `D + Δ`. -/
  t_path : time
  /-- `D + 2Δ`. -/
  t_adopt : time
  /-- `leader V l`: `l` is the leader of Coda's view `V`. -/
  leader : view → node → Bool

section Config

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [vord : TotalOrderWithMinimum view]

/-- Coda's configuration: `ALLSAFE` is `Entry.allsafe`, a meta-block's entry
for `p` is its value at `p`, and the leader schedule. -/
def codaTheory (c : Config node nodeset proposer root time view) :
    Coda.Theory node nodeset proposer (Entry root) (FbBlock proposer root) view :=
  ⟨Entry.allsafe, fun x p => x p, c.leader⟩

/-- Coda as the fallback consensus: its instance of the contract
`FallbackConsensusSafety` (`Coda.fallbackConsensusSafety`). -/
noncomputable abbrev fbOf (c : Config node nodeset proposer root time view) :
    FallbackConsensusSafety node proposer (Entry root) (FbBlock proposer root)
      (FbState node nodeset proposer root view) (fun n => nset.is_byz n) :=
  Coda.fallbackConsensusSafety (codaTheory c)

/-- **Coda's initial state**: nothing sent, received, entered, decided or
stopped. Coda's initializer (`after_init`) empties every row, so this is its
only initial state (`codaStart_init`). -/
def codaStart : FbState node nodeset proposer root view :=
  { msg_prepare := fun _ _ _ => false, msg_vote1 := fun _ _ _ => false,
    msg_vote2_lock := fun _ _ _ _ => false, msg_vote2_none := fun _ _ _ => false,
    msg_echo := fun _ _ _ _ => false, local_entered := fun _ _ => false,
    local_guard := fun _ _ _ => false, local_decided := fun _ _ => false,
    local_stopped := fun _ => false, rcv_prepare := fun _ _ _ _ => false,
    rcv_vote1 := fun _ _ _ _ => false, rcv_vote2_lock := fun _ _ _ _ _ => false,
    rcv_vote2_none := fun _ _ _ _ => false, rcv_echo := fun _ _ _ _ _ => false,
    rcv_acc_lock := fun _ _ _ _ _ => false, rcv_acc_none := fun _ _ _ _ => false,
    env_timer := fun _ _ => false, aux_input := fun _ _ => false, aux_inp := fun _ _ _ => false,
    aux_echoed := fun _ _ _ => false, aux_vote1ed := fun _ _ => false,
    aux_guarded := fun _ _ => false, aux_v2 := fun _ _ => false, aux_v2lock := fun _ _ _ => false,
    aux_decided := fun _ _ => false, aux_anydecided := fun _ => false }

/-- Quantum Chorus's configuration: everything the sorts dictate is fixed.
`⊥` is `none`; a vote's, a path vote's and a finalized meta-block's entries
are their values at each proposer; `ofVal` is `Entry.val`; the check passes
`⊥` and is `goodRoot` on a root; the fallback consensus starts in
`codaStart`. -/
def qtheory (c : Config node nodeset proposer root time view) : QTheory node nodeset proposer root time view :=
  ⟨c.pnode, none, fun e p => e p, fun f p => (f p).1, fun f p => (f p).2, fun x p => x p,
    Entry.val, good c.goodRoot, c.t_dead, c.t_path, c.t_adopt, codaStart⟩

/-- **The composed system**: the Quantum Chorus model with its fallback
consensus constraint filled by Coda. -/
noncomputable abbrev rts (c : Config node nodeset proposer root time view) :=
  @QChorus.relationalTransitionSystem node nodeset proposer (Val root) (VoteVec proposer root)
    (PathVec proposer root) (Block proposer root) (Entry root) (FbBlock proposer root) time
    (FbState node nodeset proposer root view) _ _ _ _ _ _ _ _ _ _ _ nset cnt _ (fbOf c)

/-- **A reachable state of the composed system** at configuration `c`: a
state of some execution that starts in an initial state, at a configuration
that meets the model's assumptions (`assumptions_iff`: exactly
`Config.Valid`). -/
abbrev Reachable (c : Config node nodeset proposer root time view)
    (st : State node nodeset proposer root time view) : Prop :=
  (rts c).reachable (qtheory c) st

/-- **An execution of the composed system** at configuration `c`: a sequence
of states, from an initial state, with the action taken at each step. -/
abbrev Run (c : Config node nodeset proposer root time view) :=
  LRun (rts c) (qtheory c)

omit [Inhabited time] [LinearOrder time] in
/-- Coda's initial state is `codaStart`. -/
theorem codaStart_init (c : Config node nodeset proposer root time view) :
    (Coda.relationalTransitionSystem node nodeset proposer (Entry root) (FbBlock proposer root) view).init
      (codaTheory c) codaStart := by
  simp only [Coda.relationalTransitionSystem, Coda.Init, Coda.initializer.ext.tr]
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id]
  rfl

/-- **Coda's leader schedule** (Section 5.1 (`sec:coda:description`),
Protocol overview): every view has at most one leader, every view other than
view 1 has one, and view 1 has none. These are the three assumptions of the
Coda model on its configuration besides `ent_ext`, which holds here by
computation. -/
structure LeaderSchedule (leader : view → node → Bool) : Prop where
  /-- A view has at most one leader. -/
  functional : ∀ V l l', leader V l = true → leader V l' = true → l = l'
  /-- Every view other than view 1 has a leader. -/
  exists_leader : ∀ V, V ≠ vord.zero → ∃ l, leader V l = true
  /-- View 1 has no leader. -/
  none_in_view1 : ∀ l, leader vord.zero l = false

/-- **The hypotheses on the configuration**: distinct proposers are distinct
validators; `D ≤ D + Δ ≤ D + 2Δ`; and Coda's leader schedule. -/
structure Config.Valid (c : Config node nodeset proposer root time view) : Prop where
  /-- Distinct proposers are distinct validators. -/
  pnode_injective : ∀ p q, c.pnode p = c.pnode q → p = q
  /-- `D ≤ D + Δ`. -/
  dead_le_path : c.t_dead ≤ c.t_path
  /-- `D + Δ ≤ D + 2Δ`. -/
  path_le_adopt : c.t_path ≤ c.t_adopt
  /-- Coda's leader schedule. -/
  leaders : LeaderSchedule (vord := vord) c.leader

omit [Inhabited time] [LinearOrder time] in
/-- Coda as the fallback consensus starts in `codaStart` exactly when the
leader schedule meets Coda's assumptions: `codaStart` is Coda's initial state
and `ent_ext` holds by computation. -/
theorem fb_init_iff (c : Config node nodeset proposer root time view) :
    (fbOf c).init codaStart ↔ LeaderSchedule (vord := vord) c.leader := by
  show (Coda.relationalTransitionSystem node nodeset proposer (Entry root) (FbBlock proposer root) view).assumptions
      (codaTheory c) ∧ _ ↔ _
  simp only [Coda.relationalTransitionSystem, Coda.Assumptions, Coda.ent_ext, Coda.leader_functional,
    Coda.leader_exists, Coda.no_leader_view1, codaTheory, instIsSubReaderOfRefl.readFrom_id]
  constructor
  · rintro ⟨⟨-, h1, h2, h3⟩, -⟩
    exact ⟨h1, h2, fun l => by simpa using h3 l⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun x y h => funext h, h1, h2, fun l => by simp [h3 l]⟩, codaStart_init c⟩

/-- **The model's assumptions, discharged**: at `qtheory c`, the eight
assumptions of the Quantum Chorus model hold exactly when the configuration
meets `Config.Valid`. `fent_ext`, `ent_ext`, `ofVal_inj`, `ofVal_ne_allsafe`
and `good_bot` hold by computation; `fb_init_ok` is Coda's leader schedule
(`fb_init_iff`); `pnode_inj` and `times_ordered` are the other two fields. -/
theorem assumptions_iff (c : Config node nodeset proposer root time view) :
    (rts c).assumptions (qtheory c) ↔ c.Valid := by
  simp only [QChorus.relationalTransitionSystem, QChorus.Assumptions, QChorus.fb_init_ok,
    QChorus.fent_ext, QChorus.ent_ext, QChorus.ofVal_inj, QChorus.ofVal_ne_allsafe,
    QChorus.good_bot, QChorus.pnode_inj, QChorus.times_ordered, qtheory,
    instIsSubReaderOfRefl.readFrom_id]
  rw [fb_init_iff]
  constructor
  · rintro ⟨hl, -, -, -, -, -, hp, ht1, ht2⟩
    exact ⟨hp, ht1, ht2, hl⟩
  · rintro ⟨hp, ht1, ht2, hl⟩
    refine ⟨hl, fun x y h => funext h, fun x y h => funext h, fun v w h => Entry.val.inj h,
      fun v h => (nomatch (show Entry.val v = Entry.allsafe from h)), rfl, hp, ht1, ht2⟩

/--
info: 'System.assumptions_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.assumptions_iff

/-- **An initial state exists** at every configuration: everything empty,
Coda in `codaStart`, and any time. -/
theorem exists_initial (c : Config node nodeset proposer root time view) :
    ∃ st : State node nodeset proposer root time view, (rts c).init (qtheory c) st := by
  simp only [QChorus.relationalTransitionSystem, QChorus.Init, QChorus.initializer.ext.tr]
  exact ⟨_, default, rfl⟩

/-- At a configuration meeting `Config.Valid`, every initial state is
reachable. -/
theorem reachable_of_initial {c : Config node nodeset proposer root time view}
    {st : State node nodeset proposer root time view} (hc : c.Valid) (hi : (rts c).init (qtheory c) st) :
    Reachable c st :=
  Veil.RelationalTransitionSystem.reachable.init _ ((assumptions_iff c).mpr hc) hi

/-- A reachable state is one of a configuration meeting `Config.Valid`. -/
theorem Reachable.valid {c : Config node nodeset proposer root time view}
    {st : State node nodeset proposer root time view} (hr : Reachable c st) : c.Valid :=
  (assumptions_iff c).mp (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ hr)

omit [Inhabited time] [LinearOrder time] in
/-- **The vectors the handlers build exist** (`QChorus.VectorsExist`), by
computation: vectors are functions. -/
theorem vectorsExist (c : Config node nodeset proposer root time view) :
    QChorus.VectorsExist (fb := fbOf c) (qtheory c) := by
  letI := fbOf c
  exact ⟨fun g => ⟨g, fun _ => rfl⟩, fun g h => ⟨fun p => (g p, h p), fun _ => ⟨rfl, rfl⟩⟩,
    fun g => ⟨g, fun _ => rfl⟩, fun g => ⟨fun p => Entry.val (g p), fun _ => rfl⟩⟩

/--
info: 'System.vectorsExist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.vectorsExist

omit [Inhabited time] [LinearOrder time] in
/-- **Coda accepts its two inputs** (`QChorus.FbAcceptsInputs`), from
`Coda.input_enabled` and `Coda.stop_enabled'`. -/
theorem fbAcceptsInputs (c : Config node nodeset proposer root time view) :
    QChorus.FbAcceptsInputs (nset := nset) (fb := fbOf c) :=
  ⟨fun _ _ x hr hp hns hnin => Coda.input_enabled (codaTheory c) hr hp hns hnin x,
   fun _ _ hr hp hns => Coda.stop_enabled' (codaTheory c) hr hp hns⟩

/--
info: 'System.fbAcceptsInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.fbAcceptsInputs

end Config

/-! ## What a state says

The observables of [QChorus/Schedule.lean](QChorus/Schedule.lean)
(`FinalizedAs`, `SpecFinalized`, `HoldsVote`, `HoldsChunk`, `SentVote`, …)
read a state of the composed system as they read one of Quantum Chorus; the
few below are the ones the end theorems add. -/

section Observables

variable {node nodeset proposer root time view : Type}
  [nset : ByzNodeSet node nodeset]

/-- `i` holds a fast entry for the value `v` at proposer `p`
(`entry_i[p] = ⟨fast, v⟩`). -/
abbrev FastEntry (st : State node nodeset proposer root time view) (i : node) (p : proposer)
    (v : Option root) : Prop :=
  st.local_efast i p v = true

/-- **No evidence of misbehaviour**: any two votes held by correct validators
and attributed to one validator are the same vote. -/
def NoConflictingVotes (st : State node nodeset proposer root time view) : Prop :=
  ∀ j k w e e', Correct j → Correct k → HoldsVote st j w e → HoldsVote st k w e' → e = e'

/-- **Finalized on the fast path**: at every proposer `p`, the entry `x p` is
the checked value of some value `v` such that every correct member of some
supermajority holds a fast entry for `v` at `p`. -/
def FastBacked (c : Config node nodeset proposer root time view) (st : State node nodeset proposer root time view)
    (x : Block proposer root) : Prop :=
  ∀ p, ∃ v, x p = checked c.goodRoot v ∧
    ∃ q, nset.supermajority q ∧ ∀ s, nset.member s q → Correct s → FastEntry st s p v

/-- **Finalized on the fallback path**: Coda has output, at some correct
validator, a meta-block `y` that strips to `x`. -/
def FallbackBacked (st : State node nodeset proposer root time view) (x : Block proposer root) : Prop :=
  ∃ j y, Correct j ∧ Coda.Decided (fbPart st) j y ∧ ∀ p, x p = strip (y p)

end Observables

/-! ## Who writes the finalization records

The two auxiliary rows `aux_fin_fast` and `aux_fin_fb` are written by exactly
one action each, `fast_finalize` and `fallback_finalize`, and both require
their actor to be correct. Along an execution, then, each row turns true only
at a step of that action by a correct validator. Plain Lean over the
generated transition system, generic in the sorts. -/

section History

open Classical

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [time_ord : TotalOrder time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]
  {th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate}
  {st st' : QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)}

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- Expose one action's transition body. -/
local macro "qchorus_tr" h:ident : tactic =>
  `(tactic| (simp only [QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "qchorus_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

set_option maxHeartbeats 2000000 in
/-- `fast_finalize i x` requires `i` correct and adds `x`, and nothing else, to
`aux_fin_fast`. -/
theorem fast_finalize_aux {i : node} {x : fmb} (htr : (QSys).tr th st (.fast_finalize i x) st')
    {y : fmb} (h : st'.aux_fin_fast y = true) :
    ¬ nset.is_byz i = true ∧ (st.aux_fin_fast y = true ∨ y = x) := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  exact ⟨by assumption, h.elim (fun e => .inr e.symm) .inl⟩

set_option maxHeartbeats 2000000 in
/-- `fallback_finalize i z x` requires `i` correct and adds `x`, and nothing
else, to `aux_fin_fb`. -/
theorem fallback_finalize_aux {i : node} {z : mb} {x : fmb}
    (htr : (QSys).tr th st (.fallback_finalize i z x) st') {y : fmb} (h : st'.aux_fin_fb y = true) :
    ¬ nset.is_byz i = true ∧ (st.aux_fin_fb y = true ∨ y = x) := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  exact ⟨by assumption, h.elim (fun e => .inr e.symm) .inl⟩

/-- One step: `aux_fin_fast x` is new only after `fast_finalize j x` by a
correct `j`. -/
theorem aux_fin_fast_step {l : QChorus.Label node nodeset proposer val vvec pvec fmb entry mb time fbstate}
    (htr : (QSys).tr th st l st') {x : fmb} (h : st'.aux_fin_fast x = true) :
    st.aux_fin_fast x = true ∨ ∃ j, ¬ nset.is_byz j = true ∧ l = .fast_finalize j x := by
  cases l with
  | tick => exact .inl (by rwa [QChorus.tick.frame_aux_fin_fast htr] at h)
  | fb_step => exact .inl (by rwa [QChorus.fb_step.frame_aux_fin_fast htr] at h)
  | participate => exact .inl (by rwa [QChorus.participate.frame_aux_fin_fast htr] at h)
  | propose => exact .inl (by rwa [QChorus.propose.frame_aux_fin_fast htr] at h)
  | recv_chunk => exact .inl (by rwa [QChorus.recv_chunk.frame_aux_fin_fast htr] at h)
  | vote => exact .inl (by rwa [QChorus.vote.frame_aux_fin_fast htr] at h)
  | decline => exact .inl (by rwa [QChorus.decline.frame_aux_fin_fast htr] at h)
  | recv_vote => exact .inl (by rwa [QChorus.recv_vote.frame_aux_fin_fast htr] at h)
  | entry_fast => exact .inl (by rwa [QChorus.entry_fast.frame_aux_fin_fast htr] at h)
  | entry_fb_root => exact .inl (by rwa [QChorus.entry_fb_root.frame_aux_fin_fast htr] at h)
  | entry_fb_bot => exact .inl (by rwa [QChorus.entry_fb_bot.frame_aux_fin_fast htr] at h)
  | pathvote => exact .inl (by rwa [QChorus.pathvote.frame_aux_fin_fast htr] at h)
  | speculate => exact .inl (by rwa [QChorus.speculate.frame_aux_fin_fast htr] at h)
  | recv_pathvote => exact .inl (by rwa [QChorus.recv_pathvote.frame_aux_fin_fast htr] at h)
  | note_fast => exact .inl (by rwa [QChorus.note_fast.frame_aux_fin_fast htr] at h)
  | fast_finalize j y =>
    obtain ⟨hj, h | rfl⟩ := fast_finalize_aux htr h
    · exact .inl h
    · exact .inr ⟨j, hj, rfl⟩
  | accept_fast => exact .inl (by rwa [QChorus.accept_fast.frame_aux_fin_fast htr] at h)
  | accept_fb => exact .inl (by rwa [QChorus.accept_fb.frame_aux_fin_fast htr] at h)
  | fix_clean => exact .inl (by rwa [QChorus.fix_clean.frame_aux_fin_fast htr] at h)
  | adopt_fast => exact .inl (by rwa [QChorus.adopt_fast.frame_aux_fin_fast htr] at h)
  | adopt_fb_root => exact .inl (by rwa [QChorus.adopt_fb_root.frame_aux_fin_fast htr] at h)
  | adopt_fb_bot => exact .inl (by rwa [QChorus.adopt_fb_bot.frame_aux_fin_fast htr] at h)
  | fb_input => exact .inl (by rwa [QChorus.fb_input.frame_aux_fin_fast htr] at h)
  | fallback_finalize => exact .inl (by rwa [QChorus.fallback_finalize.frame_aux_fin_fast htr] at h)
  | recv_finalized => exact .inl (by rwa [QChorus.recv_finalized.frame_aux_fin_fast htr] at h)
  | echo_finalize => exact .inl (by rwa [QChorus.echo_finalize.frame_aux_fin_fast htr] at h)
  | halt => exact .inl (by rwa [QChorus.halt.frame_aux_fin_fast htr] at h)

/-- One step: `aux_fin_fb x` is new only after `fallback_finalize j y x` by a
correct `j`. -/
theorem aux_fin_fb_step {l : QChorus.Label node nodeset proposer val vvec pvec fmb entry mb time fbstate}
    (htr : (QSys).tr th st l st') {x : fmb} (h : st'.aux_fin_fb x = true) :
    st.aux_fin_fb x = true ∨ ∃ j y, ¬ nset.is_byz j = true ∧ l = .fallback_finalize j y x := by
  cases l with
  | tick => exact .inl (by rwa [QChorus.tick.frame_aux_fin_fb htr] at h)
  | fb_step => exact .inl (by rwa [QChorus.fb_step.frame_aux_fin_fb htr] at h)
  | participate => exact .inl (by rwa [QChorus.participate.frame_aux_fin_fb htr] at h)
  | propose => exact .inl (by rwa [QChorus.propose.frame_aux_fin_fb htr] at h)
  | recv_chunk => exact .inl (by rwa [QChorus.recv_chunk.frame_aux_fin_fb htr] at h)
  | vote => exact .inl (by rwa [QChorus.vote.frame_aux_fin_fb htr] at h)
  | decline => exact .inl (by rwa [QChorus.decline.frame_aux_fin_fb htr] at h)
  | recv_vote => exact .inl (by rwa [QChorus.recv_vote.frame_aux_fin_fb htr] at h)
  | entry_fast => exact .inl (by rwa [QChorus.entry_fast.frame_aux_fin_fb htr] at h)
  | entry_fb_root => exact .inl (by rwa [QChorus.entry_fb_root.frame_aux_fin_fb htr] at h)
  | entry_fb_bot => exact .inl (by rwa [QChorus.entry_fb_bot.frame_aux_fin_fb htr] at h)
  | pathvote => exact .inl (by rwa [QChorus.pathvote.frame_aux_fin_fb htr] at h)
  | speculate => exact .inl (by rwa [QChorus.speculate.frame_aux_fin_fb htr] at h)
  | recv_pathvote => exact .inl (by rwa [QChorus.recv_pathvote.frame_aux_fin_fb htr] at h)
  | note_fast => exact .inl (by rwa [QChorus.note_fast.frame_aux_fin_fb htr] at h)
  | fast_finalize => exact .inl (by rwa [QChorus.fast_finalize.frame_aux_fin_fb htr] at h)
  | accept_fast => exact .inl (by rwa [QChorus.accept_fast.frame_aux_fin_fb htr] at h)
  | accept_fb => exact .inl (by rwa [QChorus.accept_fb.frame_aux_fin_fb htr] at h)
  | fix_clean => exact .inl (by rwa [QChorus.fix_clean.frame_aux_fin_fb htr] at h)
  | adopt_fast => exact .inl (by rwa [QChorus.adopt_fast.frame_aux_fin_fb htr] at h)
  | adopt_fb_root => exact .inl (by rwa [QChorus.adopt_fb_root.frame_aux_fin_fb htr] at h)
  | adopt_fb_bot => exact .inl (by rwa [QChorus.adopt_fb_bot.frame_aux_fin_fb htr] at h)
  | fb_input => exact .inl (by rwa [QChorus.fb_input.frame_aux_fin_fb htr] at h)
  | fallback_finalize j y z =>
    obtain ⟨hj, h | rfl⟩ := fallback_finalize_aux htr h
    · exact .inl h
    · exact .inr ⟨j, y, hj, rfl⟩
  | recv_finalized => exact .inl (by rwa [QChorus.recv_finalized.frame_aux_fin_fb htr] at h)
  | echo_finalize => exact .inl (by rwa [QChorus.echo_finalize.frame_aux_fin_fb htr] at h)
  | halt => exact .inl (by rwa [QChorus.halt.frame_aux_fin_fb htr] at h)

/-- Along an execution, `aux_fin_fast x` holds only after a step of
`fast_finalize j x` by a correct `j`. -/
theorem aux_fin_fast_history (r : LRun (QSys) th) :
    ∀ n x, (r.at' n).aux_fin_fast x = true →
      ∃ k < n, ∃ j, ¬ nset.is_byz j = true ∧ r.lbl k = .fast_finalize j x
  | 0, x, h => by simp [QChorus.aux_fin_fast.init r.starts x] at h
  | n + 1, x, h => by
    rcases aux_fin_fast_step (r.steps n) h with h' | ⟨j, hj, hl⟩
    · obtain ⟨k, hk, rest⟩ := aux_fin_fast_history r n x h'
      exact ⟨k, by omega, rest⟩
    · exact ⟨n, by omega, j, hj, hl⟩

/-- Along an execution, `aux_fin_fb x` holds only after a step of
`fallback_finalize j y x` by a correct `j`. -/
theorem aux_fin_fb_history (r : LRun (QSys) th) :
    ∀ n x, (r.at' n).aux_fin_fb x = true →
      ∃ k < n, ∃ j y, ¬ nset.is_byz j = true ∧ r.lbl k = .fallback_finalize j y x
  | 0, x, h => by simp [QChorus.aux_fin_fb.init r.starts x] at h
  | n + 1, x, h => by
    rcases aux_fin_fb_step (r.steps n) h with h' | ⟨j, y, hj, hl⟩
    · obtain ⟨k, hk, rest⟩ := aux_fin_fb_history r n x h'
      exact ⟨k, by omega, rest⟩
    · exact ⟨n, by omega, j, y, hj, hl⟩

end History

/-! ## The end theorems -/

section Theorems

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset proposer root time view} {st : State node nodeset proposer root time view}

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  cnt [LinearOrder time] vord in
/-- The model's premise of Lemma 2 (`lem:qv:speculation`), "held votes
attributed to one validator agree at every proposer", is
`NoConflictingVotes`: vectors are functions. -/
theorem noConflictingVotes_iff :
    NoConflictingVotes st ↔
      ∀ j k w p (e e' : VoteVec proposer root), Correct j → Correct k →
        HoldsVote st j w e → HoldsVote st k w e' → e p = e' p :=
  ⟨fun h j k w p e e' hj hk he he' => congrFun (h j k w e e' hj hk he he') p,
   fun h j k w e e' hj hk he he' => funext fun p => h j k w p e e' hj hk he he'⟩

/-- **Agreement** (Lemma 1 (`lem:qv:agreement`)): no two correct validators
finalize different meta-blocks. -/
theorem agreement (hr : Reachable c st) {i i' : node} {x x' : Block proposer root}
    (hi : Correct i) (hi' : Correct i') (hx : FinalizedAs st i x) (hx' : FinalizedAs st i' x') :
    x = x' :=
  QChorus.reachable_agreement (fb := fbOf c) hr i i' x x' ⟨hi, hi', hx, hx'⟩

/--
info: 'System.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.agreement

/-- A correct validator finalizes at most one meta-block (Section 4.1
(`sec:qv:description`), "finalizes at most once"). -/
theorem finalize_once (hr : Reachable c st) {i : node} {x x' : Block proposer root}
    (hi : Correct i) (hx : FinalizedAs st i x) (hx' : FinalizedAs st i x') : x = x' :=
  QChorus.reachable_finalize_once (fb := fbOf c) hr i x x' ⟨hi, hx, hx'⟩

/--
info: 'System.finalize_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.finalize_once

/-- **Speculation** (Lemma 2 (`lem:qv:speculation`)), in the model's
contrapositive form: if there is no evidence of misbehaviour — no two votes
held by correct validators and attributed to one validator differ — then a
meta-block a correct validator speculatively finalized is the meta-block
every correct validator finalizes. -/
theorem speculation (hr : Reachable c st) (hno : NoConflictingVotes st) {s i : node}
    {x y : Block proposer root} (hs : Correct s) (hi : Correct i) (hx : SpecFinalized st s x)
    (hy : FinalizedAs st i y) : x = y :=
  QChorus.reachable_speculation (fb := fbOf c) hr
    (fun j k w p e e' ⟨hj, hk, he, he'⟩ => (noConflictingVotes_iff.mp hno) j k w p e e' hj hk he he')
    s i x y ⟨hs, hi, hx, hy⟩

/--
info: 'System.speculation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.speculation

/-- **No correct validator is ever accused** ("transferable proof of its
misbehavior", Section 4.1 (`sec:qv:description`)): two votes held by correct
validators and attributed to one correct validator are equal, and two chunks
held by correct validators from one correct proposer carry one root. -/
theorem evidence_sound (hr : Reachable c st) :
    (∀ j k w (e e' : VoteVec proposer root), Correct j → Correct k → Correct w →
      HoldsVote st j w e → HoldsVote st k w e' → e = e') ∧
    (∀ j k p (v v' : Option root), Correct j → Correct k → Correct (c.pnode p) →
      HoldsChunk st j p v → HoldsChunk st k p v' → v = v') :=
  have h := QChorus.reachable_evidence_sound (fb := fbOf c) hr
  ⟨fun j k w e e' hj hk hw he he' => h.1 j k w e e' ⟨hj, hk, hw, he, he'⟩,
   fun j k p v v' hj hk hp hv hv' => h.2 j k p v v' ⟨hj, hk, hp, hv, hv'⟩⟩

/--
info: 'System.evidence_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.evidence_sound

/-- **Proposal inclusion** (Lemma 3 (`lem:qv:censorship`), the part after its
first paragraph): if proposer `p` is correct and has sent its chunks under the
root `v`, and every vote a correct validator has sent names `v` for `p`, then
every meta-block a correct validator finalizes has `v` for `p`. -/
theorem inclusion_if_recorded (hr : Reachable c st) {p : proposer} {r : node} {v : Option root}
    (hp : Correct (c.pnode p)) (hsent : SentChunk st p r v)
    (hvotes : ∀ s (e : VoteVec proposer root), Correct s → SentVote st s e → e p = v)
    {i : node} {x : Block proposer root} (hi : Correct i) (hx : FinalizedAs st i x) : x p = v :=
  QChorus.reachable_inclusion_if_recorded (fb := fbOf c) hr p v
    ⟨hp, ⟨r, hsent⟩, fun s e ⟨hs, he⟩ => hvotes s e hs he⟩ i x ⟨hi, hx⟩

/--
info: 'System.inclusion_if_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.inclusion_if_recorded

/-- **Data availability** (Section 4.1 (`sec:qv:availability`)): if a correct
validator finalized a meta-block whose entry for `p` is the root `v`, then
`v` passes the decode/re-encode check, and some correct validator holds votes
naming `v` for `p` from more than a third of the validators. -/
theorem finalized_available (hr : Reachable c st) {i : node} {x : Block proposer root}
    {p : proposer} {v : root} (hi : Correct i) (hx : FinalizedAs st i x) (hxp : x p = some v) :
    c.goodRoot v = true ∧
      ∃ j q, Correct j ∧ nset.greater_than_third q ∧
        ∀ s, nset.member s q → ∃ e : VoteVec proposer root, HoldsVote st j s e ∧ e p = some v := by
  have h := QChorus.reachable_finalized_available (fb := fbOf c) hr i x p
    ⟨hi, hx, by simp [hxp]⟩
  simp only [hxp] at h
  refine ⟨h.1, ?_⟩
  have h2 := QChorus.reachable_avail_held (fb := fbOf c) hr p (some v) h.2
  exact h2

/--
info: 'System.finalized_available' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.finalized_available

/-- A correct validator broadcasts at most one `Vote` (Lemma 6
(`lem:qv:complexity`), the counts). -/
theorem one_vote (hr : Reachable c st) {s : node} {e e' : VoteVec proposer root} (hs : Correct s)
    (he : SentVote st s e) (he' : SentVote st s e') : e = e' :=
  QChorus.reachable_one_vote (fb := fbOf c) hr s e e' ⟨hs, he, he'⟩

/--
info: 'System.one_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_vote

/-- A correct validator broadcasts at most one `PathVote` (Lemma 6
(`lem:qv:complexity`)). -/
theorem one_pathvote (hr : Reachable c st) {s : node} {f f' : PathVec proposer root} (hs : Correct s)
    (hf : SentPathVote st s f) (hf' : SentPathVote st s f') : f = f' :=
  QChorus.reachable_one_pathvote (fb := fbOf c) hr s f f' ⟨hs, hf, hf'⟩

/--
info: 'System.one_pathvote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_pathvote

/-- A correct validator broadcasts at most one `Finalized` message (Lemma 6
(`lem:qv:complexity`)). -/
theorem one_finalized_msg (hr : Reachable c st) {s : node} {x x' : Block proposer root}
    (hs : Correct s) (hx : SentFinalized st s x) (hx' : SentFinalized st s x') : x = x' :=
  QChorus.reachable_one_finalized_msg (fb := fbOf c) hr s x x' ⟨hs, hx, hx'⟩

/--
info: 'System.one_finalized_msg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_finalized_msg

/-- A correct proposer sends each validator at most one chunk (Lemma 6
(`lem:qv:complexity`)). -/
theorem one_chunk (hr : Reachable c st) {p : proposer} {r : node} {v v' : Option root}
    (hp : Correct (c.pnode p)) (hv : SentChunk st p r v) (hv' : SentChunk st p r v') : v = v' :=
  QChorus.reachable_one_chunk (fb := fbOf c) hr p r v v' ⟨hp, hv, hv'⟩

/--
info: 'System.one_chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.one_chunk

/-- **Finalizations through the halting gadget, state form** (Claim 1
(`clm:qv:gadget`)): a meta-block a correct validator finalized is backed on
the fast path (`FastBacked`) or is what a decision of Coda at a correct
validator strips to (`FallbackBacked`). -/
theorem gadget_backed (hr : Reachable c st) {i : node} {x : Block proposer root}
    (hi : Correct i) (hx : FinalizedAs st i x) : FastBacked c st x ∨ FallbackBacked st x := by
  rcases QChorus.reachable_gadget_backed (fb := fbOf c) hr i x ⟨hi, hx⟩ with hf | hf
  · left
    intro p
    obtain ⟨v, hq, hchk⟩ := QChorus.reachable_fin_fast (fb := fbOf c) hr x hf p
    obtain ⟨q, hsup, hmem⟩ := QChorus.reachable_fastq_backed (fb := fbOf c) hr p v hq
    refine ⟨v, ?_, q, hsup, fun s hs hcs => hmem s ⟨hs, hcs⟩⟩
    have h : (good c.goodRoot v = true ∧ x p = v) ∨ (¬ good c.goodRoot v = true ∧ x p = none) := hchk
    unfold checked
    rcases h with ⟨hg, h⟩ | ⟨hg, h⟩ <;> simp [hg, h]
  · right
    obtain ⟨j, y, hj, hd, hs⟩ := QChorus.reachable_fin_fb (fb := fbOf c) hr x hf
    refine ⟨j, y, hj, hd, fun p => ?_⟩
    have h : y p = Entry.val (x p) ∨ (y p = Entry.allsafe ∧ x p = none) := hs p
    rcases h with h | ⟨h, h'⟩
    · simp [h, strip]
    · simp [h, strip, h']

/--
info: 'System.gadget_backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.gadget_backed

/-- **Finalizations through the halting gadget, run form** (Claim 1
(`clm:qv:gadget`)): in every execution of the composed system, if a correct
validator has finalized `x`, then at some earlier step a correct validator
finalized `x` on the fast path (`fast_finalize`) or on the fallback path
(`fallback_finalize`). -/
theorem gadget_run (r : Run c) {n : Nat} {i : node} {x : Block proposer root}
    (hi : Correct i) (hx : FinalizedAs (r.at' n) i x) :
    ∃ k < n, ∃ j, Correct j ∧
      (r.lbl k = .fast_finalize j x ∨ ∃ y, r.lbl k = .fallback_finalize j y x) := by
  rcases QChorus.reachable_gadget_backed (fb := fbOf c) (r.reachable n) i x ⟨hi, hx⟩ with hf | hf
  · obtain ⟨k, hk, j, hj, hl⟩ := aux_fin_fast_history (fb := fbOf c) r n x hf
    exact ⟨k, hk, j, hj, .inl hl⟩
  · obtain ⟨k, hk, j, y, hj, hl⟩ := aux_fin_fb_history (fb := fbOf c) r n x hf
    exact ⟨k, hk, j, hj, .inr ⟨y, hl⟩⟩

/--
info: 'System.gadget_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.gadget_run

end Theorems

/-! ## Non-vacuity of the configuration

One configuration meets `Config.Valid` and has a reachable state, so the end
theorems are not vacuous for lack of a configuration: four validators,
one of them Byzantine, four proposers (each validator is
one), a single root that passes the check, `D = 0`, `D + Δ = 1`,
`D + 2Δ = 2`, views `ℕ` with view 1 the number `0`, and validator `0` the
leader of every later view. -/

section Witness

/-- The quorum system of the witness: `Fin 4` with the `n − f` threshold at
`f = 1` ([ByzQuorum.lean](ByzQuorum.lean)), validator `3` Byzantine. -/
@[implicit_reducible]
def witnessQuorums : ByzNodeSet (Fin 4) (ByzNSet 4) :=
  byzNodeSetFinGen 4 1 (by decide) (fun i => i.val = 3) (by decide)

/-- The counting facts at the witness's quorum system. -/
theorem witnessCounting : ByzNodeSetCounting (Fin 4) (ByzNSet 4) witnessQuorums :=
  byzNodeSetFinGen_counting 4 1 (by decide) (fun i => i.val = 3) (by decide)

attribute [local instance] witnessQuorums witnessCounting natViewOrder

/-- The witness configuration. -/
def witnessConfig : Config (Fin 4) (ByzNSet 4) (Fin 4) Unit ℕ ℕ where
  pnode := id
  goodRoot := fun _ => true
  t_dead := 0
  t_path := 1
  t_adopt := 2
  leader := fun V l => decide (V ≠ 0 ∧ l = 0)

/-- The witness configuration meets `Config.Valid`. -/
theorem witnessConfig_valid : witnessConfig.Valid where
  pnode_injective _ _ h := h
  dead_le_path := by decide
  path_le_adopt := by decide
  leaders :=
    { functional := fun V l l' h h' => by
        simp only [witnessConfig, decide_eq_true_eq] at h h'
        rw [h.2, h'.2]
      exists_leader := fun V hV => ⟨0, decide_eq_true ⟨hV, rfl⟩⟩
      none_in_view1 := fun l => by
        simp only [witnessConfig]
        exact decide_eq_false (fun h => h.1 rfl) }

/-- **The witness**: at `witnessConfig` the composed system has a reachable
state. -/
theorem witness_reachable :
    ∃ st : State (Fin 4) (ByzNSet 4) (Fin 4) Unit ℕ ℕ, Reachable witnessConfig st :=
  let ⟨_, hi⟩ := exists_initial witnessConfig
  ⟨_, reachable_of_initial witnessConfig_valid hi⟩

/--
info: 'System.witness_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.witness_reachable

end Witness

end System
