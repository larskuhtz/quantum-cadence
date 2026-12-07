import QuantumCadence.QChorus.Liveness.Steps

/-! # QChorus.Liveness.Enabled — when each action of Quantum Chorus is enabled

Part of the run-level library for Quantum Chorus
([QChorus.lean](../../QChorus.lean), Algorithm 1 (`alg:qv1`)); the facts about
reachable states it uses are [Steps.lean](Steps.lean), and its consumer is
[Basic.lean](Basic.lean).

* **Every rule action and every reception, as an `iff`** with the action's
  condition read off the state in the vocabulary of
  [Schedule.lean](../Schedule.lean) (`enabled_<action>_iff`).
* **The configuration conditions turned into enabledness**: `fb_input` and
  `halt` are enabled exactly where their own guards hold under
  `FbAcceptsInputs` (`fb_input_enabled_iff_of`, `halt_enabled_iff_of`), and
  each of the six actions that take a vector as parameter is enabled for
  some vector whenever the paper's handler runs, under `VectorsExist`
  (`vote_enabled_of`, `pathvote_enabled_of`, `speculate_enabled_of`,
  `fast_finalize_enabled_of`, `fallback_finalize_enabled_of`,
  `fb_input_enabled_of`). -/

namespace QChorus

namespace Liveness

open QuantumCadence
open Classical

/-! ## Enabledness

One lemma per rule action and per reception: the action is enabled exactly
when its condition, read off the state, holds. Every handler requires its
validator to be correct and not to have halted; most require it to participate
(`Running`), the receptions of votes, path votes and `Finalized` messages and
the two rules of the halting gadget require it to be active (`Listening`), and
the four steps of an empty outcome admit a validator that has declined for
`⊥` only; the remaining conjuncts are the action's own guard (Design §5.3). For `fb_input` and `halt`, which give the fallback
consensus an input, the last conjunct is that the fallback consensus accepts
it; `fb_input_enabled_iff_of` and `halt_enabled_iff_of` drop it under
`FbAcceptsInputs`. -/

section Enabled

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

/-- The conditions most handlers of `i` have: `i` is correct, participates,
and has not halted. -/
abbrev Running (st : QState) (i : node) : Prop :=
  Correct i ∧ Participating st i ∧ ¬ Halted st i

/-- The conditions of the receptions of votes, path votes and `Finalized`
messages and of the two rules of the halting gadget: `i` is correct, is
active (participates or has declined), and has not halted. -/
abbrev Listening (st : QState) (i : node) : Prop :=
  Correct i ∧ Active st i ∧ ¬ Halted st i

/-- The conditions of the four steps of an empty outcome (a fast entry, the
fast-path threshold, the path vote, the fast finalization): `i` is correct,
has not halted, and participates, or has declined and the step is the one
for `⊥` (`c`). -/
abbrev RunningOrDeclined (st : QState) (i : node) (c : Prop) : Prop :=
  Correct i ∧ (Participating st i ∨ (Declined st i ∧ c)) ∧ ¬ Halted st i

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate] cnt time_ord fb in
/-- A running validator is listening. -/
theorem Running.listening {st : QState} {i : node} (h : Running st i) : Listening st i :=
  ⟨h.1, Or.inl h.2.1, h.2.2⟩

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate] cnt time_ord fb in
/-- A running validator meets the conditions of the steps of an empty
outcome. -/
theorem Running.orDeclined {st : QState} {i : node} {c : Prop} (h : Running st i) :
    RunningOrDeclined st i c :=
  ⟨h.1, Or.inl h.2.1, h.2.2⟩

/-- Evaluate an enabledness statement: unfold `Enabled` and the transition
body, and simplify the field-representation `get`/`set` pair. -/
local macro "qchorus_enabled" : tactic =>
  `(tactic| (simp only [Enabled, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct,
               Running, Listening, RunningOrDeclined, Active, Declined, Correct, Participating,
               Halted, HoldsChunk, HoldsVote, HoldsPathVote,
               HoldsFinalized, SentChunk, SentVote, SentPathVote, SentFinalized, FinalizedAs,
               SpecFinalized, Now, EntryFast, EntryFb, FastQuorum, AcceptedFast, AcceptedFb,
               CleanSet, Adopted, InputGiven]
             simp only [trSimp]
             simp +unfoldPartialApp [
               Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
               Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
               Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
               instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
               instIsSubReaderOfRefl.readFrom_id, and_assoc]))

variable {th : QTheory} {st : QState}

set_option maxHeartbeats 4000000

/-! ### Receptions -/

/-- `recv_chunk i p v` (Algorithm 1, line 37 (`ln:qv:chunk`)): `i` is running,
`v` is a root, the chunk is attributed to a Byzantine proposer or was sent to
`i`, `i` holds no chunk of `p`, and time has not passed `D`. -/
theorem enabled_recv_chunk_iff {i : node} {p : proposer} {v : val} :
    Enabled QSys th st (.recv_chunk i p v) ↔
      Running st i ∧ v ≠ th.bot ∧ (¬ Correct (th.pnode p) ∨ SentChunk st p i v) ∧
        (∀ w, ¬ HoldsChunk st i p w) ∧ time_ord.le (Now st) th.t_dead := by
  qchorus_enabled

/-- `recv_vote i s e`: `i` is listening (correct, active, not halted), the
vote is attributed to a Byzantine validator or was sent by `s`, and `i` holds
no vote of `s`. -/
theorem enabled_recv_vote_iff {i s : node} {e : vvec} :
    Enabled QSys th st (.recv_vote i s e) ↔
      Listening st i ∧ (¬ Correct s ∨ SentVote st s e) ∧ ∀ E, ¬ HoldsVote st i s E := by
  qchorus_enabled

/-- `recv_pathvote i s f`: `i` is listening (correct, active, not halted),
the path vote is attributed to a Byzantine validator or was sent by `s`, and
`i` holds no path vote of `s`. -/
theorem enabled_recv_pathvote_iff {i s : node} {f : pvec} :
    Enabled QSys th st (.recv_pathvote i s f) ↔
      Listening st i ∧ (¬ Correct s ∨ SentPathVote st s f) ∧ ∀ F, ¬ HoldsPathVote st i s F := by
  qchorus_enabled

/-- `recv_finalized i s x`: `i` is listening (correct, active, not halted),
the message is attributed to a Byzantine validator or was sent by `s`, and
`i` holds no `Finalized` message of `s`. -/
theorem enabled_recv_finalized_iff {i s : node} {x : fmb} :
    Enabled QSys th st (.recv_finalized i s x) ↔
      Listening st i ∧ (¬ Correct s ∨ SentFinalized st s x) ∧ ∀ X, ¬ HoldsFinalized st i s X := by
  qchorus_enabled

/-! ### Rule actions -/

/-- `vote i e` (Step 2, Algorithm 1, line 46 (`ln:qv:vote`)): `i` is running and
has not voted, time has reached `D` or `i` holds a chunk of every proposer,
and `e` carries, per proposer, the root of the chunk `i` holds, or `⊥`. -/
theorem enabled_vote_iff {i : node} {e : vvec} :
    Enabled QSys th st (.vote i e) ↔
      Running st i ∧ (∀ E, ¬ SentVote st i E) ∧
        (time_ord.le th.t_dead (Now st) ∨ ∀ P, ∃ w, HoldsChunk st i P w) ∧
        ∀ P, (∃ w, HoldsChunk st i P w ∧ th.vent e P = w) ∨
          ((∀ w, ¬ HoldsChunk st i P w) ∧ th.vent e P = th.bot) := by
  qchorus_enabled

/-- `entry_fast i p v` (Step 3, Algorithm 1, lines 49–50
(`ln:qv:fastroot`–`ln:qv:fastbot`)): `i` is correct and has not halted, and
participates or has declined with `v = ⊥`; it has no entry for `p` and has
not path-voted, and a supermajority of the votes it holds name `v` at `p`. -/
theorem enabled_entry_fast_iff {i : node} {p : proposer} {v : val} :
    Enabled QSys th st (.entry_fast i p v) ↔
      RunningOrDeclined st i (v = th.bot) ∧ (∀ w, ¬ EntryFast st i p w ∧ ¬ EntryFb st i p w) ∧
        (∀ F, ¬ SentPathVote st i F) ∧
        ∃ q, nset.supermajority q ∧
          ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = v := by
  qchorus_enabled

/-- `entry_fb_root i p v` (Step 3, Algorithm 1, line 51 (`ln:qv:decode`)): `i`
is running, has no entry for `p` and has not path-voted, time has reached
`D + Δ`, it holds votes of a supermajority, no supermajority of its votes
names one value at `p`, and the good root `v` is named at `p` by `f+1` of
them. -/
theorem enabled_entry_fb_root_iff {i : node} {p : proposer} {v : val} :
    Enabled QSys th st (.entry_fb_root i p v) ↔
      Running st i ∧ (∀ w, ¬ EntryFast st i p w ∧ ¬ EntryFb st i p w) ∧
        (∀ F, ¬ SentPathVote st i F) ∧ time_ord.le th.t_path (Now st) ∧
        (∃ q, nset.supermajority q ∧ ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E) ∧
        (¬ ∃ q w, nset.supermajority q ∧
          ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = w) ∧
        v ≠ th.bot ∧ th.good v = true ∧
        ∃ q, nset.greater_than_third q ∧
          ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = v := by
  qchorus_enabled
  all_goals aesop

/-- `entry_fb_bot i p` (Step 3, Algorithm 1, line 51 (`ln:qv:decode`)): as
`entry_fb_root` up to "no supermajority names one value", and no root is named
at `p` by `f+1` held votes, or one that is fails the check. -/
theorem enabled_entry_fb_bot_iff {i : node} {p : proposer} :
    Enabled QSys th st (.entry_fb_bot i p) ↔
      Running st i ∧ (∀ w, ¬ EntryFast st i p w ∧ ¬ EntryFb st i p w) ∧
        (∀ F, ¬ SentPathVote st i F) ∧ time_ord.le th.t_path (Now st) ∧
        (∃ q, nset.supermajority q ∧ ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E) ∧
        (¬ ∃ q w, nset.supermajority q ∧
          ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = w) ∧
        ((¬ ∃ q w, nset.greater_than_third q ∧ w ≠ th.bot ∧
            ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = w) ∨
         (∃ q w, nset.greater_than_third q ∧ w ≠ th.bot ∧ th.good w = false ∧
            ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = w)) := by
  qchorus_enabled
  all_goals aesop

/-- `pathvote i f` (Step 3, Algorithm 1, line 58 (`ln:qv:pathvote`)): `i` is
correct and has not halted, and participates or has declined with `f` fast
for `⊥` at every proposer; it has not path-voted, and `f` carries `i`'s entry
for every proposer, fast or fallback. -/
theorem enabled_pathvote_iff {i : node} {f : pvec} :
    Enabled QSys th st (.pathvote i f) ↔
      RunningOrDeclined st i (∀ P, th.pfast f P = true ∧ th.pval f P = th.bot) ∧
        (∀ F, ¬ SentPathVote st i F) ∧
        ∀ P, (th.pfast f P = true ∧ EntryFast st i P (th.pval f P)) ∨
          (th.pfast f P = false ∧ EntryFb st i P (th.pval f P)) := by
  qchorus_enabled

/-- `speculate i x` (Algorithm 1, lines 60–62
(`ln:qv:speccheck`–`ln:qv:speculate`)): `i` is running, has neither finalized
nor speculated, and has sent a path vote all of whose entries are fast, with
`x` the checked values of their values. -/
theorem enabled_speculate_iff {i : node} {x : fmb} :
    Enabled QSys th st (.speculate i x) ↔
      Running st i ∧ (∀ X, ¬ FinalizedAs st i X) ∧ (∀ X, ¬ SpecFinalized st i X) ∧
        ∃ F, SentPathVote st i F ∧ ∀ P, th.pfast F P = true ∧
          ((th.good (th.pval F P) = true ∧ th.fent x P = th.pval F P) ∨
           (th.good (th.pval F P) = false ∧ th.fent x P = th.bot)) := by
  qchorus_enabled

/-- `note_fast i p v` (Algorithm 1, line 64 (`ln:qv:fastcheck`)): `i` is
correct and has not halted, and participates or has declined with `v = ⊥`; it
has not seen the threshold for `p`, a supermajority of its path votes are fast
for `v` at `p`, and, if `v` is a root, `f+1` of its votes name `v` at `p`. -/
theorem enabled_note_fast_iff {i : node} {p : proposer} {v : val} :
    Enabled QSys th st (.note_fast i p v) ↔
      RunningOrDeclined st i (v = th.bot) ∧ (∀ w, ¬ FastQuorum st i p w) ∧
        (∃ q, nset.supermajority q ∧ ∀ S, nset.member S q = true →
          ∃ F, HoldsPathVote st i S F ∧ th.pfast F p = true ∧ th.pval F p = v) ∧
        (v = th.bot ∨ ∃ q, nset.greater_than_third q ∧
          ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = v) := by
  qchorus_enabled
  intros
  split <;> exact ⟨_, rfl⟩

/-- `fast_finalize i x` (Algorithm 1, line 65 (`ln:qv:fastdecide`)): `i` is
correct and has not halted, and participates or has declined with `x` the
empty meta-block; it has not finalized, and for every proposer has seen the
threshold for a value whose checked value is `x`'s entry. -/
theorem enabled_fast_finalize_iff {i : node} {x : fmb} :
    Enabled QSys th st (.fast_finalize i x) ↔
      RunningOrDeclined st i (∀ P, th.fent x P = th.bot) ∧ (∀ X, ¬ FinalizedAs st i X) ∧
        ∀ P, ∃ v, FastQuorum st i P v ∧
          ((th.good v = true ∧ th.fent x P = v) ∨ (th.good v = false ∧ th.fent x P = th.bot)) := by
  qchorus_enabled

/-- `accept_fast i s p v` (Step 4, Algorithm 1, line 18 (`ln:qv:accept`)): `i` is
running, holds a path vote of `s` fast for `v` at `p`, holds `f+1` votes naming
`v` at `p`, and has not accepted it yet. -/
theorem enabled_accept_fast_iff {i s : node} {p : proposer} {v : val} :
    Enabled QSys th st (.accept_fast i s p v) ↔
      Running st i ∧ (∃ F, HoldsPathVote st i s F ∧ th.pfast F p = true ∧ th.pval F p = v) ∧
        (∃ q, nset.greater_than_third q ∧
          ∀ S, nset.member S q = true → ∃ E, HoldsVote st i S E ∧ th.vent E p = v) ∧
        ¬ AcceptedFast st i s p v := by
  qchorus_enabled

/-- `accept_fb i s p v` (Step 4, Algorithm 1, line 18 (`ln:qv:accept`)): `i` is
running, holds a path vote of `s` with a fallback entry for `v` at `p`, and has
not accepted it yet. -/
theorem enabled_accept_fb_iff {i s : node} {p : proposer} {v : val} :
    Enabled QSys th st (.accept_fb i s p v) ↔
      Running st i ∧ (∃ F, HoldsPathVote st i s F ∧ th.pfast F p = false ∧ th.pval F p = v) ∧
        ¬ AcceptedFb st i s p v := by
  qchorus_enabled

/-- `fix_clean i p q` (Step 4, Algorithm 1, line 21 (`ln:qv:clean`)): `i` is
running, has no clean set for `p`, `q` is a supermajority, `i` has accepted an
entry for `p` of every member, and the accepted fast entries of members
agree. -/
theorem enabled_fix_clean_iff {i : node} {p : proposer} {q : nodeset} :
    Enabled QSys th st (.fix_clean i p q) ↔
      Running st i ∧ (∀ Q, ¬ CleanSet st i p Q) ∧ nset.supermajority q ∧
        (∀ S, nset.member S q = true → ∃ v, AcceptedFast st i S p v ∨ AcceptedFb st i S p v) ∧
        ∀ S S' v v', nset.member S q = true ∧ nset.member S' q = true ∧
          AcceptedFast st i S p v ∧ AcceptedFast st i S' p v' → v = v' := by
  qchorus_enabled

/-- `adopt_fast i p u v` (Step 5, Algorithm 1, lines 26–29
(`ln:qv:adoptcheck`–`ln:qv:adoptbot`)): `i` is running, time has reached
`D + 2Δ`, nothing is adopted for `p`, a member of the clean set of `p` has an
accepted fast entry for `u`, and `v` is the checked value of `u`. -/
theorem enabled_adopt_fast_iff {i : node} {p : proposer} {u v : val} :
    Enabled QSys th st (.adopt_fast i p u v) ↔
      Running st i ∧ time_ord.le th.t_adopt (Now st) ∧ (∀ w, ¬ Adopted st i p w) ∧
        (∃ Q S, CleanSet st i p Q ∧ nset.member S Q = true ∧ AcceptedFast st i S p u) ∧
        ((th.good u = true ∧ v = u) ∨ (th.good u = false ∧ v = th.bot)) := by
  qchorus_enabled

/-- `adopt_fb_root i p u` (Step 5): `i` is running, time has reached `D + 2Δ`,
nothing is adopted for `p`, no member of the clean set of `p` has an accepted
fast entry, `f+1` members' accepted fallback entries carry the root `u`. -/
theorem enabled_adopt_fb_root_iff {i : node} {p : proposer} {u : val} :
    Enabled QSys th st (.adopt_fb_root i p u) ↔
      Running st i ∧ time_ord.le th.t_adopt (Now st) ∧ (∀ w, ¬ Adopted st i p w) ∧
        (∃ Q, CleanSet st i p Q ∧ (∀ S w, nset.member S Q = true → ¬ AcceptedFast st i S p w) ∧
          ∃ q, nset.greater_than_third q ∧
            ∀ S, nset.member S q = true → nset.member S Q = true ∧ AcceptedFb st i S p u) ∧
        u ≠ th.bot := by
  qchorus_enabled

/-- `adopt_fb_bot i p` (Step 5, Algorithm 1, line 29 (`ln:qv:adoptbot`)): as
`adopt_fb_root` up to "no fast entry", and no root is carried by the accepted
fallback entries of `f+1` members. -/
theorem enabled_adopt_fb_bot_iff {i : node} {p : proposer} :
    Enabled QSys th st (.adopt_fb_bot i p) ↔
      Running st i ∧ time_ord.le th.t_adopt (Now st) ∧ (∀ w, ¬ Adopted st i p w) ∧
        ∃ Q, CleanSet st i p Q ∧ (∀ S w, nset.member S Q = true → ¬ AcceptedFast st i S p w) ∧
          ¬ ∃ q w, nset.greater_than_third q ∧ w ≠ th.bot ∧
            ∀ S, nset.member S q = true → nset.member S Q = true ∧ AcceptedFb st i S p w := by
  qchorus_enabled
  all_goals aesop

/-- `fb_input i a` (Step 5, Algorithm 1, line 70 (`ln:qv:input`)): `i` is running
and has not input, `a`'s entry for each proposer is `ofVal` of the value `i`
adopted for it, and the fallback consensus accepts the input. -/
theorem enabled_fb_input_iff {i : node} {a : mb} :
    Enabled QSys th st (.fb_input i a) ↔
      Running st i ∧ ¬ InputGiven st i ∧ (∀ P, ∃ v, Adopted st i P v ∧ fb.ent a P = th.ofVal v) ∧
        ∃ n, fb.input st.fb_st i a n := by
  qchorus_enabled

/-- `fallback_finalize i y x` (Step 6, Algorithm 1, line 73
(`ln:qv:fallbackdecide`)): `i` is running, has not finalized, the fallback
consensus has output `y` at `i`, and `y` strips to `x`. -/
theorem enabled_fallback_finalize_iff {i : node} {y : mb} {x : fmb} :
    Enabled QSys th st (.fallback_finalize i y x) ↔
      Running st i ∧ (∀ X, ¬ FinalizedAs st i X) ∧ fb.decided st.fb_st i y ∧
        ∀ P, fb.ent y P = th.ofVal (th.fent x P) ∨
          (fb.ent y P = fb.allsafe ∧ th.fent x P = th.bot) := by
  qchorus_enabled

/-- `echo_finalize i x` (Algorithm 1, line 74 (`ln:qv:echo`)): `i` is
listening (correct, active, not halted), has not finalized, and holds
`⟨Finalized, x⟩` from `f+1` validators. -/
theorem enabled_echo_finalize_iff {i : node} {x : fmb} :
    Enabled QSys th st (.echo_finalize i x) ↔
      Listening st i ∧ (∀ X, ¬ FinalizedAs st i X) ∧
        ∃ q, nset.greater_than_third q ∧ ∀ S, nset.member S q = true → HoldsFinalized st i S x := by
  qchorus_enabled

/-- `halt i x` (Algorithm 1, line 76 (`ln:qv:halt`)): `i` is listening
(correct, active, not halted), holds `⟨Finalized, x⟩` from a supermajority,
and the fallback consensus accepts its stop. -/
theorem enabled_halt_iff {i : node} {x : fmb} :
    Enabled QSys th st (.halt i x) ↔
      Listening st i ∧
        (∃ q, nset.supermajority q ∧ ∀ S, nset.member S q = true → HoldsFinalized st i S x) ∧
        ∃ n, fb.stop st.fb_st i n := by
  qchorus_enabled
  intro _ _ _ q hq hS
  constructor
  · rintro ⟨_, h⟩
    split at h <;> (obtain ⟨n, hn, -⟩ := h; exact ⟨n, hn⟩)
  · rintro ⟨n, hn⟩
    by_cases hc : ∀ X, st.local_finalized i X = false
    · exact ⟨_, by rw [if_pos hc]; exact ⟨n, hn, rfl⟩⟩
    · exact ⟨_, by rw [if_neg hc]; exact ⟨n, hn, rfl⟩⟩

/-! ### Enabled under the configuration conditions

`fb_input` and `halt` take the fallback consensus's input relations; under
`FbAcceptsInputs` they are enabled exactly where their own guards hold. The
six actions that take a vector as parameter are enabled for some vector
whenever the paper's handler would run, under `VectorsExist`. -/

/-- **`fb_input` is enabled exactly where its guard holds**, if the fallback
consensus accepts its inputs: a running validator that has not input and has
adopted a value for every proposer can input the meta-block of those
values. -/
theorem fb_input_enabled_iff_of (hacc : FbAcceptsInputs (fb := fb))
    (hr : (QSys).reachable th st) {i : node} {a : mb} :
    Enabled QSys th st (.fb_input i a) ↔
      Running st i ∧ ¬ InputGiven st i ∧ ∀ P, ∃ v, Adopted st i P v ∧ fb.ent a P = th.ofVal v := by
  rw [enabled_fb_input_iff]
  refine ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, ?_⟩⟩
  exact hacc.1 _ i a (fb_reachable hr) h1.1
    (fun hs => h1.2.2 (stopped_halted hr i h1.1 hs))
    (fun y hy => h2 (hasInput_adopted hr i y h1.1 hy).1)

/-- **`halt` is enabled exactly where its guard holds**, if the fallback
consensus accepts its inputs: a running validator holding `⟨Finalized, x⟩` from
a supermajority can halt. -/
theorem halt_enabled_iff_of (hacc : FbAcceptsInputs (fb := fb))
    (hr : (QSys).reachable th st) {i : node} {x : fmb} :
    Enabled QSys th st (.halt i x) ↔
      Listening st i ∧
        ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q = true → HoldsFinalized st i S x := by
  rw [enabled_halt_iff]
  refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩⟩
  exact hacc.2 _ i (fb_reachable hr) h1.1 (fun hs => h1.2.2 (stopped_halted hr i h1.1 hs))

/-- **`vote` is enabled for some entry vector** when the paper's Step 2 runs:
a running validator that has not voted, once time has reached `D` or it holds
a chunk of every proposer. The vector is the roots of the held chunks, `⊥`
elsewhere. -/
theorem vote_enabled_of (hv : VectorsExist th) {i : node} (ha : Running st i)
    (hnv : ∀ E, ¬ SentVote st i E)
    (htime : time_ord.le th.t_dead (Now st) ∨ ∀ P, ∃ w, HoldsChunk st i P w) :
    ∃ e, Enabled QSys th st (.vote i e) := by
  obtain ⟨e, he⟩ := hv.vote_vectors
    (fun P => if h : ∃ w, HoldsChunk st i P w then h.choose else th.bot)
  refine ⟨e, enabled_vote_iff.mpr ⟨ha, hnv, htime, fun P => ?_⟩⟩
  by_cases h : ∃ w, HoldsChunk st i P w
  · exact Or.inl ⟨h.choose, h.choose_spec, by rw [he P, dif_pos h]⟩
  · exact Or.inr ⟨fun w hw => h ⟨w, hw⟩, by rw [he P, dif_neg h]⟩

/-- **`pathvote` is enabled for some path-vote vector** when the paper's Step 3
handler sends it: a running validator that has not path-voted and has an entry
for every proposer. The vector carries those entries. -/
theorem pathvote_enabled_of (hv : VectorsExist th) {i : node} (ha : Running st i)
    (hnp : ∀ F, ¬ SentPathVote st i F)
    (hent : ∀ P, ∃ v, EntryFast st i P v ∨ EntryFb st i P v) :
    ∃ f, Enabled QSys th st (.pathvote i f) := by
  obtain ⟨f, hf⟩ := hv.pathvote_vectors
    (fun P => if ∃ v, EntryFast st i P v then true else false)
    (fun P => if h : ∃ v, EntryFast st i P v then h.choose else (hent P).choose)
  refine ⟨f, enabled_pathvote_iff.mpr ⟨ha.orDeclined, hnp, fun P => ?_⟩⟩
  obtain ⟨hf1, hf2⟩ := hf P
  by_cases h : ∃ v, EntryFast st i P v
  · refine Or.inl ⟨by rw [hf1, if_pos h], ?_⟩
    rw [hf2, dif_pos h]; exact h.choose_spec
  · refine Or.inr ⟨by rw [hf1, if_neg h], ?_⟩
    rw [hf2, dif_neg h]
    rcases (hent P).choose_spec with h' | h'
    · exact absurd ⟨_, h'⟩ h
    · exact h'

/-- **`speculate` is enabled for some meta-block** when the paper's handler
speculates: a running validator that has neither finalized nor speculated and
has sent a path vote whose entries are all fast. The meta-block is the checked
values of the entries. -/
theorem speculate_enabled_of (hv : VectorsExist th) {i : node} (ha : Running st i)
    (hnf : ∀ X, ¬ FinalizedAs st i X) (hns : ∀ X, ¬ SpecFinalized st i X) {F : pvec}
    (hF : SentPathVote st i F) (hfast : ∀ P, th.pfast F P = true) :
    ∃ x, Enabled QSys th st (.speculate i x) := by
  obtain ⟨x, hx⟩ := hv.finalized_vectors
    (fun P => if th.good (th.pval F P) = true then th.pval F P else th.bot)
  refine ⟨x, enabled_speculate_iff.mpr ⟨ha, hnf, hns, F, hF, fun P => ⟨hfast P, ?_⟩⟩⟩
  by_cases h : th.good (th.pval F P) = true
  · exact Or.inl ⟨h, by rw [hx P, if_pos h]⟩
  · exact Or.inr ⟨by simpa using h, by rw [hx P, if_neg h]⟩

/-- **`fast_finalize` is enabled for some meta-block** when the paper's fast
path finalizes: a running validator that has not finalized and has seen the
fast-path threshold for every proposer. The meta-block is the checked values
of the thresholds' values. -/
theorem fast_finalize_enabled_of (hv : VectorsExist th) {i : node} (ha : Running st i)
    (hnf : ∀ X, ¬ FinalizedAs st i X) (hq : ∀ P, ∃ v, FastQuorum st i P v) :
    ∃ x, Enabled QSys th st (.fast_finalize i x) := by
  obtain ⟨x, hx⟩ := hv.finalized_vectors
    (fun P => if th.good (hq P).choose = true then (hq P).choose else th.bot)
  refine ⟨x, enabled_fast_finalize_iff.mpr ⟨ha.orDeclined, hnf, fun P => ⟨(hq P).choose, (hq P).choose_spec, ?_⟩⟩⟩
  by_cases h : th.good (hq P).choose = true
  · exact Or.inl ⟨h, by rw [hx P, if_pos h]⟩
  · exact Or.inr ⟨by simpa using h, by rw [hx P, if_neg h]⟩

/-- **`fallback_finalize` is enabled for some meta-block** when the fallback
consensus has output `y` at a running validator that has not finalized: the
meta-block `y` strips to. That one exists needs more than `VectorsExist`:
every entry of `y` must be `ALLSAFE` or `ofVal` of a value. The contract's
`obligation` gives it, since every other decided entry is a correct
validator's input entry, and every correct input is `ofVal` of adopted values
(`hasInput_adopted`). -/
theorem fallback_finalize_enabled_of (hv : VectorsExist th) (hr : (QSys).reachable th st)
    {i : node} (ha : Running st i) (hnf : ∀ X, ¬ FinalizedAs st i X) {y : mb}
    (hy : fb.decided st.fb_st i y) :
    ∃ x, Enabled QSys th st (.fallback_finalize i y x) := by
  obtain ⟨x, hx⟩ := hv.finalized_vectors
    (fun P => if h : ∃ v, fb.ent y P = th.ofVal v then h.choose else th.bot)
  refine ⟨x, enabled_fallback_finalize_iff.mpr ⟨ha, hnf, hy, fun P => ?_⟩⟩
  by_cases h : ∃ v, fb.ent y P = th.ofVal v
  · exact Or.inl (by rw [hx P, dif_pos h]; exact h.choose_spec)
  · refine Or.inr ⟨?_, by rw [hx P, dif_neg h]⟩
    by_contra hne
    obtain ⟨w, b, hw, hb, he⟩ := fb.obligation _ (fb_reachable hr) i y P ha.1 hy hne
    obtain ⟨-, had⟩ := hasInput_adopted hr w b hw hb
    obtain ⟨U, -, hU⟩ := had P
    exact h ⟨U, he ▸ hU⟩

/-- **`fb_input` is enabled for some meta-block** when the paper's Step 5 inputs:
a running validator that has not input and has adopted a value for every
proposer, if the fallback consensus accepts its inputs. The meta-block is
`ofVal` of the adopted values. -/
theorem fb_input_enabled_of (hv : VectorsExist th) (hacc : FbAcceptsInputs (fb := fb))
    (hr : (QSys).reachable th st) {i : node} (ha : Running st i) (hni : ¬ InputGiven st i)
    (had : ∀ P, ∃ v, Adopted st i P v) :
    ∃ a, Enabled QSys th st (.fb_input i a) := by
  obtain ⟨a, he⟩ := hv.input_vectors (fun P => (had P).choose)
  exact ⟨a, (fb_input_enabled_iff_of hacc hr).mpr
    ⟨ha, hni, fun P => ⟨(had P).choose, (had P).choose_spec, he P⟩⟩⟩

end Enabled

end Liveness

end QChorus

/-! ## The pinned trust base

Every result of this file rests on the standard trio and nothing else. -/

/--
info: 'QChorus.Liveness.enabled_recv_chunk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_recv_chunk_iff

/--
info: 'QChorus.Liveness.enabled_recv_vote_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_recv_vote_iff

/--
info: 'QChorus.Liveness.enabled_recv_pathvote_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_recv_pathvote_iff

/--
info: 'QChorus.Liveness.enabled_recv_finalized_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_recv_finalized_iff

/--
info: 'QChorus.Liveness.enabled_vote_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_vote_iff

/--
info: 'QChorus.Liveness.enabled_entry_fast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_entry_fast_iff

/--
info: 'QChorus.Liveness.enabled_entry_fb_root_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_entry_fb_root_iff

/--
info: 'QChorus.Liveness.enabled_entry_fb_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_entry_fb_bot_iff

/--
info: 'QChorus.Liveness.enabled_pathvote_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_pathvote_iff

/--
info: 'QChorus.Liveness.enabled_speculate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_speculate_iff

/--
info: 'QChorus.Liveness.enabled_note_fast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_note_fast_iff

/--
info: 'QChorus.Liveness.enabled_fast_finalize_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_fast_finalize_iff

/--
info: 'QChorus.Liveness.enabled_accept_fast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_accept_fast_iff

/--
info: 'QChorus.Liveness.enabled_accept_fb_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_accept_fb_iff

/--
info: 'QChorus.Liveness.enabled_fix_clean_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_fix_clean_iff

/--
info: 'QChorus.Liveness.enabled_adopt_fast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_adopt_fast_iff

/--
info: 'QChorus.Liveness.enabled_adopt_fb_root_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_adopt_fb_root_iff

/--
info: 'QChorus.Liveness.enabled_adopt_fb_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_adopt_fb_bot_iff

/--
info: 'QChorus.Liveness.enabled_fb_input_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_fb_input_iff

/--
info: 'QChorus.Liveness.enabled_fallback_finalize_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_fallback_finalize_iff

/--
info: 'QChorus.Liveness.enabled_echo_finalize_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_echo_finalize_iff

/--
info: 'QChorus.Liveness.enabled_halt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.enabled_halt_iff

/--
info: 'QChorus.Liveness.fb_input_enabled_iff_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.fb_input_enabled_iff_of

/--
info: 'QChorus.Liveness.halt_enabled_iff_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.halt_enabled_iff_of

/--
info: 'QChorus.Liveness.vote_enabled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.vote_enabled_of

/--
info: 'QChorus.Liveness.pathvote_enabled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.pathvote_enabled_of

/--
info: 'QChorus.Liveness.speculate_enabled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.speculate_enabled_of

/--
info: 'QChorus.Liveness.fast_finalize_enabled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.fast_finalize_enabled_of

/--
info: 'QChorus.Liveness.fallback_finalize_enabled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.fallback_finalize_enabled_of

/--
info: 'QChorus.Liveness.fb_input_enabled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.fb_input_enabled_of
