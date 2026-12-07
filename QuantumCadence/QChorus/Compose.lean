import QuantumCadence.QChorus.Certify
import QuantumCadence.SlotInterfaces

/-! # QChorus.Compose — `QChorus ⊨ SlotConsensusSafety`

The transition system of Quantum Chorus ([QChorus.lean](../QChorus.lean)),
one copy per slot, packaged as the state-level slot-consensus contract of
[SlotInterfaces.lean](../SlotInterfaces.lean), for every fallback consensus
that meets `FallbackConsensusSafety`. The glue ([Glue.lean](../Glue.lean))
consumes the contract; [Composed/System.lean](../Composed/System.lean)
instantiates it here, with Coda as the fallback consensus.

**One instance per slot.** The model of Quantum Chorus is one slot. The
instance runs one independent copy of it per slot, each at its own
configuration `th s`: its proposers, its deadline `D` and the times
`D + Δ`, `D + 2Δ` are the slot's. A state of the instance is a pair
`(s, st)` of a slot and a state of the model; the slot is the contract's
`tag`, and no transition changes it.

**Inputs and internal steps.** The contract's inputs are the model's
actions `participate`, `propose` and `decline` (`Label.isInput`); every
other action is an internal step. So `step`, about which the frames speak,
is exactly the actions the glue does not drive.

Each field and what discharges it.

* **`agreement`, `finalize_once`** — `safety [agreement]` and
  `safety [finalize_once]`, through their reachability projections in
  [Certify.lean](Certify.lean).
* **`halted_finalized`** — `safety [halted_holds_quorum]`, whose quorum
  is for the meta-block the halted validator finalized.
* **`finalized`, `halted`, `participating`, `declined`** — the rows
  `local_finalized`, `local_halted`, `local_participating`,
  `local_declined`; their monotonicity and initial values are Veil's
  generated lemmas.
* **`proposed i v`** — `i` is a proposer `p` of the slot and has sent a
  chunk under the root `v` (`msg_chunk p r v`), which only `propose` writes.
  At every reachable state such a chunk was sent by a participant
  (`chunk_participating`), which the glue's enabledness of `on_propose`
  uses.
* **`deadline_passed`** — the model's clock has reached the deadline `D`
  (`t_dead ≤ now`), the guard of `decline`.
* **the effects and frames of the inputs** — the bodies of `participate`,
  `propose` and `decline`, read once each below, and Veil's generated frame
  lemmas of every other action.
* **`tag_frame`, `step_trans`, `reachable_init`, `reachable_trans`** — by
  construction of the pairs and the model's reachability constructors. -/

-- No `open Veil`: the DSL's scoped keywords may collide with field names
-- (CLAUDE.md, "Tool rules").

namespace QChorus

open Classical

section Inputs

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}

set_option hygiene false in
/-- A label of Quantum Chorus. -/
local notation "QLabel" => QChorus.Label node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- The labels of the slot consensus's inputs: `participate()`,
`propose(P)` and `decline()`. Every other label is an internal step. -/
def Label.isInput : QLabel → Prop
  | .participate _ => True
  | .propose .. => True
  | .decline .. => True
  | _ => False

end Inputs

section Instance

variable {slot node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [time_ord : TotalOrder time]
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

open Lean in
/-- One `case` per listed action: rewrite with its generated frame lemma for
`fld`. -/
local macro "frame_eq " htr:ident fld:ident "[" acts:ident,* "]" : tactic => do
  let mut acc ← `(tactic| skip)
  for a in acts.getElems do
    let lem := mkIdent (`QChorus ++ a.getId ++ Name.mkSimple ("frame_" ++ fld.getId.toString))
    acc ← `(tactic| ($acc; case $a:ident => rw [$lem:ident $htr]))
  return acc

/-- `i` is a proposer of the slot, at configuration `th`, and has sent a
chunk under the root `v`: the record of the input `propose(v)`. -/
def Proposed (th : QTheory) (st : QState) (i : node) (v : val) : Prop :=
  ∃ p, th.pnode p = i ∧ ∃ r, st.msg_chunk p r v = true

section StepFacts

variable {th : QTheory} {st st' : QState}

set_option maxHeartbeats 2000000 in
/-- `participate i` records that `i` participates. -/
theorem participate_effect_tr {i : node} (htr : (QSys).tr th st (.participate i) st') :
    st'.local_participating i = true := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp

set_option maxHeartbeats 2000000 in
/-- `participate i` records nobody else's participation. -/
theorem participate_frame_tr {i j : node} (htr : (QSys).tr th st (.participate i) st') (hne : j ≠ i) :
    st'.local_participating j = st.local_participating j := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  intro h; exact absurd h.symm hne

set_option maxHeartbeats 2000000 in
/-- `propose i p v` records that `i` participates. -/
theorem propose_participates_tr {i : node} {p : proposer} {v : val}
    (htr : (QSys).tr th st (.propose i p v) st') :
    st'.local_participating i = true := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp

set_option maxHeartbeats 2000000 in
/-- `propose i p v` records nobody else's participation. -/
theorem propose_participating_frame_tr {i j : node} {p : proposer} {v : val}
    (htr : (QSys).tr th st (.propose i p v) st') (hne : j ≠ i) :
    st'.local_participating j = st.local_participating j := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  intro h; exact absurd h.symm hne

set_option maxHeartbeats 2000000 in
/-- `propose i p v` is by the validator that is proposer `p`, and sends its
chunk under `v` to every validator. -/
theorem propose_chunk_tr {i : node} {p : proposer} {v : val}
    (htr : (QSys).tr th st (.propose i p v) st') :
    th.pnode p = i ∧ ∀ r, st'.msg_chunk p r v = true := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  assumption

set_option maxHeartbeats 2000000 in
/-- `propose i p v` sends no chunk but `p`'s under `v`. -/
theorem propose_chunk_frame_tr {i : node} {p : proposer} {v : val}
    (htr : (QSys).tr th st (.propose i p v) st') (q : proposer) (r : node) (w : val)
    (hne : q ≠ p ∨ w ≠ v) : st'.msg_chunk q r w = st.msg_chunk q r w := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  intro hq hw
  subst hq; subst hw
  rcases hne with h | h <;> exact absurd rfl h

set_option maxHeartbeats 2000000 in
/-- `decline i e` records that `i` has declined. -/
theorem decline_effect_tr {i : node} {e : vvec} (htr : (QSys).tr th st (.decline i e) st') :
    st'.local_declined i = true := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp

set_option maxHeartbeats 2000000 in
/-- `decline i e` records nobody else's decline. -/
theorem decline_frame_tr {i j : node} {e : vvec} (htr : (QSys).tr th st (.decline i e) st')
    (hne : j ≠ i) : st'.local_declined j = st.local_declined j := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  intro h; exact absurd h.symm hne

/-- **Internal steps leave participation unchanged**: only the inputs
`participate` and `propose` write it. -/
theorem participating_internal {l : QLabel} (hl : ¬ Label.isInput l)
    (htr : (QSys).tr th st l st') : st'.local_participating = st.local_participating := by
  cases l
  case participate => exact absurd trivial hl
  case propose => exact absurd trivial hl
  case decline => exact absurd trivial hl
  frame_eq htr local_participating [tick, fb_step, recv_chunk, vote, recv_vote, entry_fast,
    entry_fb_root, entry_fb_bot, pathvote, speculate, recv_pathvote, note_fast, fast_finalize,
    accept_fast, accept_fb, fix_clean, adopt_fast, adopt_fb_root, adopt_fb_bot, fb_input,
    fallback_finalize, recv_finalized, echo_finalize, halt]

/-- **Internal steps leave declining unchanged**: only the input `decline`
writes it. -/
theorem declined_internal {l : QLabel} (hl : ¬ Label.isInput l)
    (htr : (QSys).tr th st l st') : st'.local_declined = st.local_declined := by
  cases l
  case participate => exact absurd trivial hl
  case propose => exact absurd trivial hl
  case decline => exact absurd trivial hl
  frame_eq htr local_declined [tick, fb_step, recv_chunk, vote, recv_vote, entry_fast,
    entry_fb_root, entry_fb_bot, pathvote, speculate, recv_pathvote, note_fast, fast_finalize,
    accept_fast, accept_fb, fix_clean, adopt_fast, adopt_fb_root, adopt_fb_bot, fb_input,
    fallback_finalize, recv_finalized, echo_finalize, halt]

/-- **Internal steps send no chunk**: only the input `propose` writes
`msg_chunk`. -/
theorem msg_chunk_internal {l : QLabel} (hl : ¬ Label.isInput l)
    (htr : (QSys).tr th st l st') : st'.msg_chunk = st.msg_chunk := by
  cases l
  case participate => exact absurd trivial hl
  case propose => exact absurd trivial hl
  case decline => exact absurd trivial hl
  frame_eq htr msg_chunk [tick, fb_step, recv_chunk, vote, recv_vote, entry_fast,
    entry_fb_root, entry_fb_bot, pathvote, speculate, recv_pathvote, note_fast, fast_finalize,
    accept_fast, accept_fb, fix_clean, adopt_fast, adopt_fb_root, adopt_fb_bot, fb_input,
    fallback_finalize, recv_finalized, echo_finalize, halt]

/-- `Proposed` only ever becomes true. -/
theorem proposed_mono_tr {l : QLabel} (htr : (QSys).tr th st l st') {i : node} {v : val}
    (h : Proposed th st i v) : Proposed th st' i v := by
  obtain ⟨p, hp, r, hr⟩ := h
  exact ⟨p, hp, r, QChorus.msg_chunk.mono htr p r v hr⟩

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate] nset cnt time_ord fb in
/-- An action that leaves `msg_chunk` alone leaves `Proposed` alone. -/
theorem proposed_of_chunk_eq (h : st'.msg_chunk = st.msg_chunk) (i : node) (v : val) :
    Proposed th st' i v ↔ Proposed th st i v := by
  unfold Proposed; rw [h]

end StepFacts

/-- **A chunk of proposer `p` is sent only once `p`'s validator
participates**: only `propose` sends one, and it starts participation. -/
theorem chunk_participating {th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate}
    {st : QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)}
    (hr : (QSys).reachable th st) :
    ∀ p R w, st.msg_chunk p R w = true → st.local_participating (th.pnode p) = true := by
  induction hr with
  | init st _ hi =>
    intro p R w h
    simp [QChorus.msg_chunk.init hi p R w] at h
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro p R w h
    by_cases hin : QChorus.Label.isInput l
    · cases l with
      | participate i =>
        rw [QChorus.participate.frame_msg_chunk htr] at h
        exact QChorus.local_participating.mono htr _ (ih p R w h)
      | decline i e =>
        rw [QChorus.decline.frame_msg_chunk htr] at h
        exact QChorus.local_participating.mono htr _ (ih p R w h)
      | propose i q v =>
        by_cases hq : p = q ∧ w = v
        · obtain ⟨rfl, -⟩ := hq
          rw [(QChorus.propose_chunk_tr htr).1]
          exact QChorus.propose_participates_tr htr
        · have hne : p ≠ q ∨ w ≠ v := by
            by_cases hpq : p = q
            · exact Or.inr fun hw => hq ⟨hpq, hw⟩
            · exact Or.inl hpq
          rw [QChorus.propose_chunk_frame_tr htr p R w hne] at h
          exact QChorus.local_participating.mono htr _ (ih p R w h)
      | _ => exact absurd hin id
    · rw [QChorus.msg_chunk_internal hin htr] at h
      exact QChorus.local_participating.mono htr _ (ih p R w h)

/-- **`QChorus ⊨ SlotConsensusSafety`.** For every assignment `th` of a
configuration of Quantum Chorus to each slot (its proposers and its
deadlines), and every fallback consensus that meets its contract, the
slot-indexed copies of the model are an instance of the state-level
slot-consensus contract, with the fault pattern `nset.is_byz`. The header of
this file lists what discharges each field. -/
@[implicit_reducible]
noncomputable def slotConsensusSafety (th : slot → QTheory) :
    SlotConsensusSafety slot node val fmb (slot × QState) (fun n => nset.is_byz n) where
  init p := (QSys).assumptions (th p.1) ∧ (QSys).init (th p.1) p.2
  step p p' := p'.1 = p.1 ∧ ∃ l, ¬ Label.isInput l ∧ (QSys).tr (th p.1) p.2 l p'.2
  trans p p' := p'.1 = p.1 ∧ (QSys).next (th p.1) p.2 p'.2
  reachable p := (QSys).reachable (th p.1) p.2
  step_trans _ _ h := ⟨h.1, h.2.choose, h.2.choose_spec.2⟩
  reachable_init p h := Veil.RelationalTransitionSystem.reachable.init p.2 h.1 h.2
  reachable_trans p p' hr hn := by
    show (QSys).reachable (th p'.1) p'.2
    rw [hn.1]
    exact Veil.RelationalTransitionSystem.reachable.step p.2 p'.2 hr hn.2
  tag p := p.1
  tag_frame _ _ h := h.1
  finalized p i x := p.2.local_finalized i x = true
  halted p i := p.2.local_halted i = true
  deadline_passed p := time_ord.le (th p.1).t_dead p.2.now
  finalized_mono _ _ i x h hf := QChorus.local_finalized.mono h.2.choose_spec i x hf
  halted_mono _ _ i h hh := QChorus.local_halted.mono h.2.choose_spec i hh
  init_finalized _ i x h hf := by simp [QChorus.local_finalized.init h.2 i x] at hf
  init_halted _ i h hh := by simp [QChorus.local_halted.init h.2 i] at hh
  agreement _ hr i j x y hi hj hx hy := reachable_agreement hr i j x y ⟨hi, hj, hx, hy⟩
  finalize_once _ hr i x y hi hx hy := reachable_finalize_once hr i x y ⟨hi, hx, hy⟩
  halted_finalized _ hr i hi hh :=
    let ⟨x, _, hx, _⟩ := reachable_halted_holds_quorum hr i ⟨hi, hh⟩
    ⟨x, hx⟩
  participate p i p' := p'.1 = p.1 ∧ (QSys).tr (th p.1) p.2 (.participate i) p'.2
  propose p i v p' := p'.1 = p.1 ∧ ∃ q, (QSys).tr (th p.1) p.2 (.propose i q v) p'.2
  decline p i p' := p'.1 = p.1 ∧ ∃ e, (QSys).tr (th p.1) p.2 (.decline i e) p'.2
  participate_trans _ _ _ h := ⟨h.1, _, h.2⟩
  propose_trans _ _ _ _ h := ⟨h.1, _, h.2.choose_spec⟩
  decline_trans _ _ _ h := ⟨h.1, _, h.2.choose_spec⟩
  participating p i := p.2.local_participating i = true
  declined p i := p.2.local_declined i = true
  proposed p i v := Proposed (th p.1) p.2 i v
  participating_mono _ _ i h hp := QChorus.local_participating.mono h.2.choose_spec i hp
  declined_mono _ _ i h hd := QChorus.local_declined.mono h.2.choose_spec i hd
  proposed_mono p p' i v h hp := by
    show Proposed (th p'.1) p'.2 i v
    rw [h.1]
    exact proposed_mono_tr h.2.choose_spec hp
  participate_effect _ _ _ h := participate_effect_tr h.2
  propose_effect p i v p' h := by
    obtain ⟨h1, q, htr⟩ := h
    show Proposed (th p'.1) p'.2 i v
    rw [h1]
    obtain ⟨hq, hc⟩ := propose_chunk_tr htr
    exact ⟨q, hq, default, hc default⟩
  propose_participates _ _ _ _ h := propose_participates_tr h.2.choose_spec
  decline_effect _ _ _ h := decline_effect_tr h.2.choose_spec
  participating_step_frame _ _ i h _ := by
    obtain ⟨-, l, hl, htr⟩ := h
    rw [participating_internal hl htr]
  declined_step_frame _ _ i h _ := by
    obtain ⟨-, l, hl, htr⟩ := h
    rw [declined_internal hl htr]
  proposed_step_frame p p' i v h _ := by
    obtain ⟨h1, l, hl, htr⟩ := h
    show Proposed (th p'.1) p'.2 i v ↔ Proposed (th p.1) p.2 i v
    rw [h1]
    exact proposed_of_chunk_eq (msg_chunk_internal hl htr) i v
  participate_frame _ _ _ j h _ hne := by rw [participate_frame_tr h.2 hne]
  propose_participating_frame _ _ _ _ j h _ hne := by
    rw [propose_participating_frame_tr h.2.choose_spec hne]
  propose_frame p i v p' j w h _ hne := by
    obtain ⟨h1, q, htr⟩ := h
    show Proposed (th p'.1) p'.2 j w ↔ Proposed (th p.1) p.2 j w
    rw [h1]
    obtain ⟨hq, -⟩ := propose_chunk_tr htr
    constructor
    · rintro ⟨q', hq', r, hr⟩
      refine ⟨q', hq', r, ?_⟩
      have hne' : q' ≠ q ∨ w ≠ v := by
        rcases hne with hji | hwv
        · exact Or.inl (fun e => hji (by rw [← hq', ← hq, e]))
        · exact Or.inr hwv
      rwa [propose_chunk_frame_tr htr q' r w hne'] at hr
    · exact proposed_mono_tr htr
  decline_frame _ _ _ j h _ hne := by rw [decline_frame_tr h.2.choose_spec hne]
  participate_declined_frame _ _ _ j h _ := by
    rw [QChorus.participate.frame_local_declined h.2]
  participate_proposed_frame p _ p' j v h _ := by
    show Proposed (th p'.1) p'.2 j v ↔ Proposed (th p.1) p.2 j v
    rw [h.1]
    exact proposed_of_chunk_eq (QChorus.participate.frame_msg_chunk h.2) j v
  propose_declined_frame _ _ _ _ j h _ := by
    rw [QChorus.propose.frame_local_declined h.2.choose_spec]
  decline_participating_frame _ _ _ j h _ := by
    rw [QChorus.decline.frame_local_participating h.2.choose_spec]
  decline_proposed_frame p _ p' j v h _ := by
    show Proposed (th p'.1) p'.2 j v ↔ Proposed (th p.1) p.2 j v
    rw [h.1]
    exact proposed_of_chunk_eq (QChorus.decline.frame_msg_chunk h.2.choose_spec) j v
  init_participating _ i h hp := by simp [QChorus.local_participating.init h.2 i] at hp
  init_declined _ i h hd := by simp [QChorus.local_declined.init h.2 i] at hd
  init_proposed _ i v h hp := by
    obtain ⟨q, -, r, hr⟩ := hp
    simp [QChorus.msg_chunk.init h.2 q r v] at hr

end Instance

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.slotConsensusSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slotConsensusSafety
