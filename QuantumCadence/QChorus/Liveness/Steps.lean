import QuantumCadence.QChorus.Claims

/-! # QChorus.Liveness.Steps — what one step of Quantum Chorus does

The transition-level half of the run-level library for Quantum Chorus
([QChorus.lean](../../QChorus.lean), Algorithm 1 (`alg:qv1`)): facts about
single transitions and about every reachable state, in plain Lean over the
generated transition system. Nothing here is about runs or time; the
run-level half is [Basic.lean](Basic.lean).

* **`QChorus.eager_fires_once`** proves `EagerFiresOnceClaim`
  ([Claims.lean](../Claims.lean)): every one of the eighteen rule actions
  disables itself.
* **Readable rows** (`EntryFast`, `Adopted`, …): the model rows that
  [Schedule.lean](../Schedule.lean) has no observable for, one abbreviation
  each, so that the guards below read in the paper's vocabulary.
* **Facts about reachable states**, each a plain induction over
  reachability (no invariant of the model's certificate is used): a halted
  correct validator has finalized and held a supermajority of `Finalized`
  messages; a correct validator that finalized has broadcast its
  `Finalized` message and is active; a participating correct proposer
  has sent its chunk to every validator under one good root; the fallback
  consensus's state is reachable in its own system; a correct validator
  that stopped in the fallback consensus has halted; a correct validator's
  input to it is its adopted meta-block; adoption happens at `D + 2Δ` or
  later; `now` never decreases.

Enabledness of the actions is [Enabled.lean](Enabled.lean).

The proofs evaluate transition bodies with `simp only [trSimp]` and the
field `get`/`set` simplification, as `Schedule.lean`'s component lemmas do. -/

namespace QChorus

open QuantumCadence
open Classical

section Steps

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

set_option maxHeartbeats 4000000 in
/-- **Every rule action disables itself** (`EagerFiresOnceClaim`,
[Claims.lean](../Claims.lean); Design §5.3, "Fired once"): after a step of
one of the eighteen rule actions, the same action with the same parameters
is not enabled, at every state, reachable or not. Each action's guard reads
a row its own effect sets: "has not voted", "has no entry for `p`", "has not
finalized", "has not halted", and so on (the table of
[QChorusScheduleReport.md](../../../docs/dev/QChorusScheduleReport.md) §3).
The proof evaluates the two transition bodies, the step's and the one that
would follow it, and finds the guard of the second false on the effect of
the first. -/
theorem eager_fires_once : EagerFiresOnceClaim (node := node) (nodeset := nodeset)
    (proposer := proposer) (val := val) (vvec := vvec) (pvec := pvec) (fmb := fmb)
    (entry := entry) (mb := mb) (time := time) (fbstate := fbstate) := by
  intro th st st' l hl htr ⟨st'', htr'⟩
  cases l <;> simp only [IsRule] at hl
  all_goals
    qchorus_tr htr
    qchorus_tr htr'
    repeat (obtain ⟨_, htr⟩ := htr)
    repeat (obtain ⟨_, htr'⟩ := htr')
    qchorus_field_simp
  all_goals (try split at htr)
  all_goals (try (obtain ⟨_, _, rfl⟩ := htr))
  all_goals (try qchorus_field_simp)
  all_goals (try simp_all)
  all_goals grind

end Steps

namespace Liveness

/-! ## Readable rows

The model rows that [Schedule.lean](../Schedule.lean) has no observable for.
Each is one row of Algorithm 1 (`alg:qv1`)'s state, read off a state. -/

section Rows

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

/-- `entry_i[p] = ⟨fast, v⟩` (Algorithm 1, lines 49–50
(`ln:qv:fastroot`–`ln:qv:fastbot`)). -/
abbrev EntryFast (st : QState) (i : node) (p : proposer) (v : val) : Prop :=
  st.local_efast i p v = true

/-- `entry_i[p] = ⟨fallback, v⟩` (Algorithm 1, line 51 (`ln:qv:decode`)). -/
abbrev EntryFb (st : QState) (i : node) (p : proposer) (v : val) : Prop :=
  st.local_efb i p v = true

/-- `i` has seen the fast-path threshold for `v` at `p` (Algorithm 1, line 64
(`ln:qv:fastcheck`)). -/
abbrev FastQuorum (st : QState) (i : node) (p : proposer) (v : val) : Prop :=
  st.local_fastq i p v = true

/-- `i` has accepted the fast entry for `v` at `p` of `s`'s path vote
(Algorithm 1, line 18 (`ln:qv:accept`)). -/
abbrev AcceptedFast (st : QState) (i s : node) (p : proposer) (v : val) : Prop :=
  st.local_accfast i s p v = true

/-- `i` has accepted the fallback entry for `v` at `p` of `s`'s path vote
(Algorithm 1, line 18 (`ln:qv:accept`)). -/
abbrev AcceptedFb (st : QState) (i s : node) (p : proposer) (v : val) : Prop :=
  st.local_accfb i s p v = true

/-- `clean(p) = q` at `i` (Algorithm 1, line 21 (`ln:qv:clean`)). -/
abbrev CleanSet (st : QState) (i : node) (p : proposer) (q : nodeset) : Prop :=
  st.local_clean i p q = true

/-- `adopted_i[p] = v` (Algorithm 1, lines 26–29
(`ln:qv:adoptcheck`–`ln:qv:adoptbot`)). -/
abbrev Adopted (st : QState) (i : node) (p : proposer) (v : val) : Prop :=
  st.local_adopted i p v = true

/-- `i` has input its adopted meta-block to the fallback consensus
(Algorithm 1, line 70 (`ln:qv:input`)). -/
abbrev InputGiven (st : QState) (i : node) : Prop := st.local_input i = true

end Rows

section StepFacts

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

/-- One step, every label: evaluate the transition body `h` of the label
`l` and close the goal by `grind`. -/
local macro "qchorus_step" l:ident h:ident : tactic =>
  `(tactic| (revert $h:ident
             cases $l:ident <;> intro $h:ident <;> qchorus_tr $h <;>
               (repeat (obtain ⟨_, $h:ident⟩ := $h:ident)) <;> (try split at $h:ident) <;>
               (try (obtain ⟨_, _, hpost⟩ := $h:ident; subst hpost)) <;> (try subst $h:ident) <;>
               qchorus_field_simp <;> first | grind | aesop))

variable {th : QTheory} {st st' : QState}

/-! ### One step -/

set_option maxHeartbeats 4000000 in
/-- **`now` never decreases**: `tick t` requires `now ≤ t`, and no other
action writes `now`. -/
theorem now_le_of_tr {l : QLabel} (htr : (QSys).tr th st l st') :
    time_ord.le (Now st) (Now st') := by
  revert htr
  cases l <;> intro htr <;> qchorus_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;>
    (try split at htr) <;> (try (obtain ⟨_, _, rfl⟩ := htr)) <;> qchorus_field_simp <;>
    first | exact time_ord.le_refl _ | assumption

/-- **The fallback consensus's state moves only by its contract**: across any
step of Quantum Chorus, `fb_st` is unchanged or moves by a transition of the
contract (`fbComponent`, [Schedule.lean](../Schedule.lean)). -/
theorem fb_eq_or_trans {l : QLabel} (htr : (QSys).tr th st l st') :
    st'.fb_st = st.fb_st ∨ fb.trans st.fb_st st'.fb_st := by
  by_cases hl : FbLabel l
  · obtain ⟨_, h⟩ := (fbComponent th).step _ _ _ htr hl
    exact Or.inr h
  · exact Or.inl ((fbComponent th).frame _ _ _ htr hl)

/-- A decision of the fallback consensus, once made, stays across every step
of Quantum Chorus. -/
theorem fb_decided_of_tr {l : QLabel} (htr : (QSys).tr th st l st') {i : node} {y : mb}
    (h : fb.decided st.fb_st i y) : fb.decided st'.fb_st i y := by
  rcases fb_eq_or_trans htr with he | ht
  · rw [he]; exact h
  · exact fb.decided_mono _ _ _ _ ht h

/-- An input record of the fallback consensus, once made, stays across every
step of Quantum Chorus. -/
theorem fb_hasInput_of_tr {l : QLabel} (htr : (QSys).tr th st l st') {i : node} {a : mb}
    (h : fb.hasInput st.fb_st i a) : fb.hasInput st'.fb_st i a := by
  rcases fb_eq_or_trans htr with he | ht
  · rw [he]; exact h
  · exact fb.hasInput_mono _ _ _ _ ht h

/-- A stop record of the fallback consensus, once made, stays across every
step of Quantum Chorus. -/
theorem fb_stopped_of_tr {l : QLabel} (htr : (QSys).tr th st l st') {i : node}
    (h : fb.stopped st.fb_st i) : fb.stopped st'.fb_st i := by
  rcases fb_eq_or_trans htr with he | ht
  · rw [he]; exact h
  · exact fb.stopped_mono _ _ _ ht h

/-! ### Preservation, one step at a time

Each lemma says that one step preserves a statement about every correct
validator; the next section closes the induction over reachability. -/

set_option maxHeartbeats 4000000 in
/-- One step preserves "a halted correct validator has finalized". -/
theorem halted_finalized_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i, Correct i → Halted st i → HasFinalized st i) :
    ∀ i, Correct i → Halted st' i → HasFinalized st' i := by
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- Only `halt i x` makes `i` halted. -/
theorem halted_new {l : QLabel} (htr : (QSys).tr th st l st') {i : node}
    (h0 : ¬ Halted st i) (h1 : Halted st' i) : ∃ x, l = .halt i x := by
  qchorus_step l htr

/-- `halt i x` requires a supermajority of held `⟨Finalized, x⟩` (Algorithm 1,
line 76 (`ln:qv:halt`)). -/
theorem halt_guard {i : node} {x : fmb} (htr : (QSys).tr th st (.halt i x) st') :
    ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q = true → HoldsFinalized st i S x := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  assumption

/-- `decline i e` requires that `i` does not participate and that time has
reached `D` ([FixedSchedule.md](../../../docs/FixedSchedule.md) §2.2). -/
theorem decline_guard {i : node} {e : vvec} (htr : (QSys).tr th st (.decline i e) st') :
    ¬ Participating st i ∧ time_ord.le th.t_dead (Now st) := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  simp_all

/-- One step preserves "a halted correct validator holds `⟨Finalized, x⟩` from a
supermajority". -/
theorem halted_quorum_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i, Correct i → Halted st i → ∃ x q, nset.supermajority q ∧
      ∀ S, nset.member S q = true → HoldsFinalized st i S x) :
    ∀ i, Correct i → Halted st' i → ∃ x q, nset.supermajority q ∧
      ∀ S, nset.member S q = true → HoldsFinalized st' i S x := by
  intro i hi hh
  by_cases h0 : Halted st i
  · obtain ⟨x, q, hq, hS⟩ := ih i hi h0
    exact ⟨x, q, hq, fun S hm => QChorus.rcv_finalized.mono htr _ _ _ (hS S hm)⟩
  · obtain ⟨x, rfl⟩ := halted_new htr h0 hh
    obtain ⟨q, hq, hS⟩ := halt_guard htr
    exact ⟨x, q, hq, fun S hm => QChorus.rcv_finalized.mono htr _ _ _ (hS S hm)⟩

set_option maxHeartbeats 4000000 in
/-- One step preserves "a correct validator that finalized `x` has broadcast
`⟨Finalized, x⟩`". -/
theorem finalized_sent_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i x, Correct i → FinalizedAs st i x → SentFinalized st i x) :
    ∀ i x, Correct i → FinalizedAs st' i x → SentFinalized st' i x := by
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- One step preserves "a correct validator that finalized is active". -/
theorem finalized_active_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i x, Correct i → FinalizedAs st i x → Active st i) :
    ∀ i x, Correct i → FinalizedAs st' i x → Active st' i := by
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- One step preserves "a sent chunk is a correct proposer's, under a good
root". -/
theorem sentChunk_good_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ p r v, SentChunk st p r v → Correct (th.pnode p) ∧ th.good v = true ∧ v ≠ th.bot) :
    ∀ p r v, SentChunk st' p r v → Correct (th.pnode p) ∧ th.good v = true ∧ v ≠ th.bot := by
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- One step preserves "a participating correct proposer has sent its chunk to
every validator under one good root", given that distinct proposers are
distinct validators. -/
theorem proposer_chunks_tr (hinj : ∀ p q, th.pnode p = th.pnode q → p = q)
    {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ p, Correct (th.pnode p) → Participating st (th.pnode p) →
      ∃ v, v ≠ th.bot ∧ th.good v = true ∧ ∀ R, SentChunk st p R v) :
    ∀ p, Correct (th.pnode p) → Participating st' (th.pnode p) →
      ∃ v, v ≠ th.bot ∧ th.good v = true ∧ ∀ R, SentChunk st' p R v := by
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- One step preserves "an adoption by a correct validator means `now ≥
t_adopt`". -/
theorem adopted_after_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i p v, Correct i → Adopted st i p v → time_ord.le th.t_adopt (Now st)) :
    ∀ i p v, Correct i → Adopted st' i p v → time_ord.le th.t_adopt (Now st') := by
  have h0 := time_ord.le_trans
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- One step preserves "a correct validator that has declined has `now ≥
t_dead`". -/
theorem declined_after_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i, Correct i → Declined st i → time_ord.le th.t_dead (Now st)) :
    ∀ i, Correct i → Declined st' i → time_ord.le th.t_dead (Now st') := by
  have h0 := time_ord.le_trans
  qchorus_step l htr

/-- What `fb_input i a` does to the rows the input link reads: it requires
`i` not to have input and a value adopted for every proposer with `a`'s
entries, sets `local_input i`, and keeps the adoptions. -/
theorem fb_input_guard {i : node} {a : mb} (htr : (QSys).tr th st (.fb_input i a) st') :
    (∀ P, ∃ v, Adopted st i P v ∧ fb.ent a P = th.ofVal v) ∧ InputGiven st' i ∧
      st'.local_adopted = st.local_adopted := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  grind

set_option maxHeartbeats 4000000 in
/-- Only `fb_input i a` sets `i`'s input row. -/
theorem inputGiven_new {l : QLabel} (htr : (QSys).tr th st l st') {i : node}
    (h0 : ¬ InputGiven st i) (h1 : InputGiven st' i) : ∃ a, l = .fb_input i a := by
  qchorus_step l htr

/-- One step preserves "a correct validator that gave its input has adopted a
value for every proposer". -/
theorem inputGiven_adopted_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i, Correct i → InputGiven st i → ∀ P, ∃ U, Adopted st i P U) :
    ∀ i, Correct i → InputGiven st' i → ∀ P, ∃ U, Adopted st' i P U := by
  intro i hi hin P
  by_cases h0 : InputGiven st i
  · obtain ⟨U, hU⟩ := ih i hi h0 P
    exact ⟨U, QChorus.local_adopted.mono htr _ _ _ hU⟩
  · obtain ⟨a, rfl⟩ := inputGiven_new htr h0 hin
    obtain ⟨hg, -, had⟩ := fb_input_guard htr
    obtain ⟨v, hv, -⟩ := hg P
    exact ⟨v, by simp only [Adopted, had]; exact hv⟩

set_option maxHeartbeats 4000000 in
/-- One step preserves "the fallback consensus's state is reachable". -/
theorem fb_reachable_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : fb.reachable st.fb_st) : fb.reachable st'.fb_st := by
  rcases fb_eq_or_trans htr with he | ht
  · rw [he]; exact ih
  · exact fb.reachable_trans _ _ ih ht

set_option maxHeartbeats 4000000 in
/-- One step preserves "a correct validator stopped in the fallback consensus
has halted", by the contract's frame fields for `stopped`. -/
theorem stopped_halted_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i, Correct i → fb.stopped st.fb_st i → Halted st i) :
    ∀ i, Correct i → fb.stopped st'.fb_st i → Halted st' i := by
  have h1 := fb.stopped_step_frame
  have h2 := fb.stopped_input_frame
  have h3 := fb.stopped_stop_frame
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- One step preserves "a correct validator's input to the fallback consensus
is its adopted meta-block", by the contract's frame fields for `hasInput`. -/
theorem hasInput_adopted_tr {l : QLabel} (htr : (QSys).tr th st l st')
    (ih : ∀ i a, Correct i → fb.hasInput st.fb_st i a →
      InputGiven st i ∧ ∀ P, ∃ U, Adopted st i P U ∧ fb.ent a P = th.ofVal U) :
    ∀ i a, Correct i → fb.hasInput st'.fb_st i a →
      InputGiven st' i ∧ ∀ P, ∃ U, Adopted st' i P U ∧ fb.ent a P = th.ofVal U := by
  -- the rows are only ever set: what held before holds after
  have keep : ∀ i a, Correct i → fb.hasInput st.fb_st i a →
      InputGiven st' i ∧ ∀ P, ∃ U, Adopted st' i P U ∧ fb.ent a P = th.ofVal U := by
    intro i a hi h
    obtain ⟨h1, h2⟩ := ih i a hi h
    refine ⟨QChorus.local_input.mono htr _ h1, fun P => ?_⟩
    obtain ⟨U, hU, he⟩ := h2 P
    exact ⟨U, QChorus.local_adopted.mono htr _ _ _ hU, he⟩
  intro i a hi h
  by_cases hl : FbLabel l
  · cases l with
    | fb_step n =>
      exact keep i a hi ((fb.hasInput_step_frame _ _ _ _ (fb_step_fb htr) hi).mp h)
    | fb_input j b =>
      rcases fb.hasInput_input_frame _ _ _ _ _ _ (fb_input_fb htr) hi h with h' | ⟨rfl, rfl⟩
      · exact keep i a hi h'
      · obtain ⟨hg, hin, had⟩ := fb_input_guard htr
        refine ⟨hin, fun P => ?_⟩
        obtain ⟨v, hv, he⟩ := hg P
        exact ⟨v, by simp only [Adopted, had]; exact hv, he⟩
    | halt j x =>
      exact keep i a hi ((fb.hasInput_stop_frame _ _ _ _ _ (halt_fb htr) hi).mp h)
    | _ => exact absurd hl id
  · have hfr : st'.fb_st = st.fb_st := (fbComponent th).frame _ _ _ htr hl
    rw [hfr] at h
    exact keep i a hi h

/-! ### Every reachable state

Each fact below is an induction over reachability: the initial state, then
one step at a time by the lemma of the previous section. None uses an
invariant of the model's certificate. -/

/-- A row that is `false` is not `true`. -/
theorem bool_contra {b : Bool} (h1 : b = true) (h0 : b = false) : False := by
  rw [h0] at h1; cases h1

/-- A reachable state's configuration meets the model's assumptions. -/
theorem assumptions_of_reachable (hr : (QSys).reachable th st) : (QSys).assumptions th := by
  induction hr with
  | init _ ha _ => exact ha
  | step _ _ _ _ ih => exact ih

/-- Distinct proposers are distinct validators (the model's `pnode_inj`),
read off the assumptions. -/
theorem pnode_inj_of (ha : (QSys).assumptions th) : ∀ p q, th.pnode p = th.pnode q → p = q := by
  have h := ha.2.2.2.2.2.2.1
  simp only [QChorus.pnode_inj] at h
  qchorus_field_simp
  exact h

/-- **A halted correct validator has finalized** (Algorithm 1, line 76
(`ln:qv:halt`): halting finalizes first unless already finalized). -/
theorem halted_finalized (hr : (QSys).reachable th st) :
    ∀ i, Correct i → Halted st i → HasFinalized st i := by
  induction hr with
  | init st _ hinit => intro i _ h; exact (bool_contra h (QChorus.local_halted.init hinit i)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact halted_finalized_tr htr ih

/-- **A halted correct validator holds `⟨Finalized, x⟩` from a supermajority**,
for some `x`: the guard of the halting rule (Algorithm 1, line 76
(`ln:qv:halt`)), kept because received messages are never erased. -/
theorem halted_quorum (hr : (QSys).reachable th st) :
    ∀ i, Correct i → Halted st i → ∃ x q, nset.supermajority q ∧
      ∀ S, nset.member S q = true → HoldsFinalized st i S x := by
  induction hr with
  | init st _ hinit => intro i _ h; exact (bool_contra h (QChorus.local_halted.init hinit i)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact halted_quorum_tr htr ih

/-- **A correct validator that finalized `x` has broadcast `⟨Finalized, x⟩`**:
each of the four finalizing handlers broadcasts what it finalizes. The
converse of the model's invariant `finalized_msg_backed`. -/
theorem finalized_sent (hr : (QSys).reachable th st) :
    ∀ i x, Correct i → FinalizedAs st i x → SentFinalized st i x := by
  induction hr with
  | init st _ hinit => intro i x _ h; exact (bool_contra h (QChorus.local_finalized.init hinit i x)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact finalized_sent_tr htr ih

/-- **A correct validator that finalized is active**: every finalizing
handler requires participation or a decline, neither of which is ever
undone. -/
theorem finalized_active (hr : (QSys).reachable th st) :
    ∀ i x, Correct i → FinalizedAs st i x → Active st i := by
  induction hr with
  | init st _ hinit => intro i x _ h; exact (bool_contra h (QChorus.local_finalized.init hinit i x)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact finalized_active_tr htr ih

/-- **A chunk that was sent is a correct proposer's, under a good root**: only
`propose` sends chunks, and it requires `good v` and `v ≠ ⊥`. -/
theorem sentChunk_good (hr : (QSys).reachable th st) :
    ∀ p r v, SentChunk st p r v → Correct (th.pnode p) ∧ th.good v = true ∧ v ≠ th.bot := by
  induction hr with
  | init st _ hinit => intro p r v h; exact (bool_contra h (QChorus.msg_chunk.init hinit p r v)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact sentChunk_good_tr htr ih

/-- **A participating correct proposer has sent its chunk to every validator,
under one good root `v ≠ ⊥`** (Algorithm 1, line 36 (`ln:qv:disseminate`)): a
proposer starts participating only by `propose`, which sends the chunks
(`participate` excludes proposers; distinct proposers are distinct
validators). -/
theorem proposer_chunks (hr : (QSys).reachable th st) :
    ∀ p, Correct (th.pnode p) → Participating st (th.pnode p) →
      ∃ v, v ≠ th.bot ∧ th.good v = true ∧ ∀ R, SentChunk st p R v := by
  have hinj := pnode_inj_of (assumptions_of_reachable hr)
  induction hr with
  | init st _ hinit =>
    intro p _ h; exact (bool_contra h (QChorus.local_participating.init hinit (th.pnode p))).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact proposer_chunks_tr hinj htr ih

/-- **The fallback consensus's state is reachable in its own transition
system**, so the contract's properties apply to it: it starts initial and
moves only by the contract's transitions. -/
theorem fb_reachable (hr : (QSys).reachable th st) : fb.reachable st.fb_st := by
  induction hr with
  | init st ha hinit => exact fb.reachable_init _ (fb_init_fb ha hinit)
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact fb_reachable_tr htr ih

/-- **A correct validator that stopped in the fallback consensus has halted**:
it starts not stopped, and by the contract's frame fields only its own stop
input, which only `halt` gives, makes it stopped. -/
theorem stopped_halted (hr : (QSys).reachable th st) :
    ∀ i, Correct i → fb.stopped st.fb_st i → Halted st i := by
  induction hr with
  | init st ha hinit => intro i _ h; exact absurd h (fb.init_stopped _ _ (fb_init_fb ha hinit))
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact stopped_halted_tr htr ih

/-- **A correct validator's input to the fallback consensus is its adopted
meta-block**: its input row is set, and every entry of the input is `ofVal`
of the value it adopted for that proposer. It starts with no input, and by
the contract's frame fields only its own input, which only `fb_input` gives,
creates its input record. (The model's invariant `input_adopted`, here by a
plain induction.) -/
theorem hasInput_adopted (hr : (QSys).reachable th st) :
    ∀ i a, Correct i → fb.hasInput st.fb_st i a →
      InputGiven st i ∧ ∀ P, ∃ U, Adopted st i P U ∧ fb.ent a P = th.ofVal U := by
  induction hr with
  | init st ha hinit =>
    intro i a _ h; exact absurd h (fb.init_hasInput _ _ _ (fb_init_fb ha hinit))
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact hasInput_adopted_tr htr ih

/-- A correct validator that gave its input has adopted a value for every
proposer. -/
theorem inputGiven_adopted (hr : (QSys).reachable th st) :
    ∀ i, Correct i → InputGiven st i → ∀ P, ∃ U, Adopted st i P U := by
  induction hr with
  | init st _ hinit => intro i _ h; exact (bool_contra h (QChorus.local_input.init hinit i)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact inputGiven_adopted_tr htr ih

/-- **Adoption happens at `D + 2Δ` or later**: a state in which a correct
validator has adopted a value has `now ≥ t_adopt` (every adoption rule
requires it, and `now` never decreases). -/
theorem adopted_after (hr : (QSys).reachable th st) :
    ∀ i p v, Correct i → Adopted st i p v → time_ord.le th.t_adopt (Now st) := by
  induction hr with
  | init st _ hinit => intro i p v _ h; exact (bool_contra h (QChorus.local_adopted.init hinit i p v)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact adopted_after_tr htr ih

/-- **Declining happens at `D` or later**: a state in which a correct
validator has declined has `now ≥ t_dead` (`decline` requires it,
[FixedSchedule.md](../../../docs/FixedSchedule.md) §2.2, and `now` never
decreases). -/
theorem declined_after (hr : (QSys).reachable th st) :
    ∀ i, Correct i → Declined st i → time_ord.le th.t_dead (Now st) := by
  induction hr with
  | init st _ hinit => intro i _ h; exact (bool_contra h (QChorus.local_declined.init hinit i)).elim
  | step st st' _ hn ih => obtain ⟨l, htr⟩ := hn; exact declined_after_tr htr ih

/-- **No correct input to the fallback consensus before `D + 2Δ`**: if a
correct validator has input to the fallback consensus, `now ≥ t_adopt`. Needs a
proposer: with none, `fb_input` adopts nothing and is not tied to the
clock. -/
theorem input_after [Nonempty proposer] (hr : (QSys).reachable th st) {i : node} {a : mb}
    (hi : Correct i) (h : fb.hasInput st.fb_st i a) : time_ord.le th.t_adopt (Now st) := by
  obtain ⟨-, had⟩ := hasInput_adopted hr i a hi h
  obtain ⟨U, hU, -⟩ := had (Classical.arbitrary proposer)
  exact adopted_after hr i _ U hi hU

end StepFacts

end Liveness

end QChorus

/-! ## The pinned trust base

Every result of this file rests on the standard trio and nothing else. -/

/--
info: 'QChorus.eager_fires_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.eager_fires_once

/--
info: 'QChorus.Liveness.now_le_of_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.now_le_of_tr

/--
info: 'QChorus.Liveness.fb_eq_or_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.fb_eq_or_trans

/--
info: 'QChorus.Liveness.halted_finalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.halted_finalized

/--
info: 'QChorus.Liveness.halted_quorum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.halted_quorum

/--
info: 'QChorus.Liveness.finalized_sent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.finalized_sent

/--
info: 'QChorus.Liveness.finalized_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.finalized_active

/--
info: 'QChorus.Liveness.sentChunk_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.sentChunk_good

/--
info: 'QChorus.Liveness.proposer_chunks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.proposer_chunks

/--
info: 'QChorus.Liveness.fb_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.fb_reachable

/--
info: 'QChorus.Liveness.stopped_halted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.stopped_halted

/--
info: 'QChorus.Liveness.hasInput_adopted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.hasInput_adopted

/--
info: 'QChorus.Liveness.inputGiven_adopted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.inputGiven_adopted

/--
info: 'QChorus.Liveness.adopted_after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.adopted_after

/--
info: 'QChorus.Liveness.input_after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.input_after

/--
info: 'QChorus.Liveness.declined_after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.declined_after
