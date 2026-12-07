import Veil
import QuantumCadence.Tooling
import QuantumCadence.QuorumCounting
import QuantumCadence.Interfaces

/-! # NoCorroboration — mutation test of the acceptance rule

A copy of the Quantum Chorus model ([QChorus.lean](../QChorus.lean)) with one
change: `accept_fast` accepts a fast entry without the `f+1` corroborating
votes that Algorithm 1, line 18 (`ln:qv:accept`) requires. The copy is
generated from the model; it leaves out the proof invariants, the auxiliary
records (`aux_*`, which no action reads) and the two safety properties stated
over them (`gadget_backed`, `finalized_available`). Every action and every
other safety property is the model's.

**What the trace below shows.** The mutant lets a correct validator adopt,
for a correct proposer, a value other than the proposer's root although
every vote a correct validator sent names that root: the state the model's
invariant `incl_adopt` excludes, and the step of Lemma 3
(`lem:qv:censorship`) that the corroboration rule carries. A Byzantine
validator's fast entry, never corroborated, enters a clean set next to a
correct fallback entry and decides the adoption. The file builds only while
that trace is satisfiable: a `sat trace` that has no satisfying run is an
error. This is the protocol rule's reason to exist; do not "fix" the file.

From that state three more steps reach the violation of the safety property
`inclusion_if_recorded`: the validator inputs its adoption, the fallback
consensus decides it (its contract allows a decision on the one input made,
by its obligation), and the validator finalizes a meta-block without the
root. The same construction, with a second correct validator that
speculates on the root, violates **speculation** (Lemma 2
(`lem:qv:speculation`)) with no evidence of misbehaviour. Neither full run is
pinned: the trace pipeline's simplification of runs of fifteen or more steps
of this model exceeds its fixed step budget (`simp` "maximum number of steps
exceeded"), which no option raises.

Agreement survives the mutation: a fast finalization rests on a supermajority
of fast path votes, which meets every clean set in a correct validator whose
fast entry is accepted (with or without corroboration), so every clean set
holds that fast entry and adoption follows it. -/

/-- The action tags the trace query ranges over, declared by hand in the
shape `#gen_spec` gives this class: `#gen_spec` emits it only together with
the explicit-state scaffolding, which the module turns off. It stands outside
the module, as in the model. -/
class QChorusNoCorroboration.ActionTag_EnumClass (ActionTag : outParam Type) where
  tick : ActionTag
  fb_step : ActionTag
  participate : ActionTag
  propose : ActionTag
  recv_chunk : ActionTag
  vote : ActionTag
  decline : ActionTag
  recv_vote : ActionTag
  entry_fast : ActionTag
  entry_fb_root : ActionTag
  entry_fb_bot : ActionTag
  pathvote : ActionTag
  speculate : ActionTag
  recv_pathvote : ActionTag
  note_fast : ActionTag
  fast_finalize : ActionTag
  accept_fast : ActionTag
  accept_fb : ActionTag
  fix_clean : ActionTag
  adopt_fast : ActionTag
  adopt_fb_root : ActionTag
  adopt_fb_bot : ActionTag
  fb_input : ActionTag
  fallback_finalize : ActionTag
  recv_finalized : ActionTag
  echo_finalize : ActionTag
  halt : ActionTag
  «distinct» : distinctN [tick, fb_step, participate, propose, recv_chunk, vote, decline, recv_vote, entry_fast, entry_fb_root, entry_fb_bot, pathvote, speculate, recv_pathvote, note_fast, fast_finalize, accept_fast, accept_fb, fix_clean, adopt_fast, adopt_fb_root, adopt_fb_bot, fb_input, fallback_finalize, recv_finalized, echo_finalize, halt]
  «complete» : ∀ (x : ActionTag), x = tick ∨ x = fb_step ∨ x = participate ∨ x = propose ∨ x = recv_chunk ∨ x = vote ∨ x = decline ∨ x = recv_vote ∨ x = entry_fast ∨ x = entry_fb_root ∨ x = entry_fb_bot ∨ x = pathvote ∨ x = speculate ∨ x = recv_pathvote ∨ x = note_fast ∨ x = fast_finalize ∨ x = accept_fast ∨ x = accept_fb ∨ x = fix_clean ∨ x = adopt_fast ∨ x = adopt_fb_root ∨ x = adopt_fb_bot ∨ x = fb_input ∨ x = fallback_finalize ∨ x = recv_finalized ∨ x = echo_finalize ∨ x = halt

veil module QChorusNoCorroboration

/-! ## Sorts and configuration -/

/-- The validators. -/
type node
/-- Sets of validators, with the quorum predicates of `ByzNodeSet`. -/
type nodeset
/-- The proposers of the slot. -/
type proposer
/-- A value for a proposer: a Merkle root or `⊥`. -/
type val
/-- An entry vector of a `Vote`: one value per proposer. -/
type vvec
/-- An entry vector of a `PathVote`: per proposer, fast or fallback, and a
value. -/
type pvec
/-- A meta-block as Quantum Chorus finalizes it: a root or `⊥` per
proposer. -/
type fmb
/-- An entry of a meta-block of the fallback consensus: a value or
`ALLSAFE`. -/
type entry
/-- A meta-block of the fallback consensus. -/
type mb
/-- Time. -/
type time
/-- The states of the fallback consensus. -/
type fbstate

/-- The quorum system: "`2f+1` validators" is `nset.supermajority q`, "`f+1`
validators" is `nset.greater_than_third q`, and at most `f` validators are
Byzantine (`is_byz`). -/
instantiate nset : ByzNodeSet node nodeset
/-- Three counting facts about quorums beyond intersection
([QuorumCounting.lean](QuorumCounting.lean)). -/
instantiate cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset
open ByzNodeSet
/-- Time is totally ordered. -/
instantiate time_ord : TotalOrder time
/-- **The fallback consensus**: any implementation of the contract
`FallbackConsensusSafety` ([Interfaces.lean](Interfaces.lean)), over the
validators, the proposers and the fallback consensus's own meta-blocks. Its
entry projection is `fb.ent` and its `ALLSAFE` is `fb.allsafe`. -/
instantiate fb : FallbackConsensusSafety node proposer entry mb fbstate
  (fun n => nset.is_byz n)

/-- The validator that is proposer `p`. -/
immutable function pnode : proposer → node
/-- The value `⊥`: no root. -/
immutable individual bot : val
/-- `vent e p`: the entry for proposer `p` of the vote entry vector `e`. -/
immutable function vent : vvec → proposer → val
/-- `pfast f p`: the entry for proposer `p` of the path-vote vector `f` is a
fast entry (`true`) or a fallback entry (`false`). -/
immutable function pfast : pvec → proposer → Bool
/-- `pval f p`: the value of the entry for proposer `p` of `f`. -/
immutable function pval : pvec → proposer → val
/-- `fent x p`: the entry for proposer `p` of the finalized meta-block `x`. -/
immutable function fent : fmb → proposer → val
/-- `ofVal v`: the value `v` as an entry of the fallback consensus. -/
immutable function ofVal : val → entry
/-- `good v`: the decode/re-encode check for `v` passes. -/
immutable relation good (v : val)
/-- The deadline `D`. -/
immutable individual t_dead : time
/-- `D + Δ`, the time of the path vote. -/
immutable individual t_path : time
/-- `D + 2Δ`, the time of adoption. -/
immutable individual t_adopt : time
/-- The initial state of the fallback consensus. -/
immutable individual fb_init : fbstate

/-! ## State -/

/-- Proposer `p` has sent validator `r` its chunk under root `v`
(Algorithm 1, line 36 (`ln:qv:disseminate`)); the sender is `pnode p`. -/
relation msg_chunk (p : proposer) (r : node) (v : val)
/-- Validator `s` has broadcast its `Vote` with entry vector `e`. -/
relation msg_vote (s : node) (e : vvec)
/-- Validator `s` has broadcast its `PathVote` with entry vector `f`. -/
relation msg_pathvote (s : node) (f : pvec)
/-- Validator `s` has broadcast `⟨Finalized, x⟩`. -/
relation msg_finalized (s : node) (x : fmb)

/-- Validator `i` takes part in the slot. -/
relation local_participating (i : node)
/-- Validator `i` has declined the slot: it had not started participating
when the deadline passed, and broadcast the vote that is `⊥` for every
proposer ([FixedSchedule.md](../docs/FixedSchedule.md) §2.2). Written by
`decline` alone. -/
relation local_declined (i : node)
/-- Validator `i` has halted. -/
relation local_halted (i : node)
/-- `chunk_i[p]`: `i` holds a valid chunk of proposer `p` under root `v`. -/
relation rcv_chunk (i : node) (p : proposer) (v : val)
/-- `votes_i`: `i` holds the `Vote` of `s` with entry vector `e`. -/
relation rcv_vote (i : node) (s : node) (e : vvec)
/-- `entry_i[p] = ⟨fast, v⟩`. -/
relation local_efast (i : node) (p : proposer) (v : val)
/-- `entry_i[p] = ⟨fallback, v⟩`. -/
relation local_efb (i : node) (p : proposer) (v : val)
/-- `pathVotes_i`: `i` holds the `PathVote` of `s` with entry vector `f`. -/
relation rcv_pathvote (i : node) (s : node) (f : pvec)
/-- `i` has seen the fast-path threshold for `p`: a supermajority of its path
votes are fast for `v` at `p`, and, if `v` is a root, it holds `f+1` votes
positive for `v` at `p`. -/
relation local_fastq (i : node) (p : proposer) (v : val)
/-- `i` has accepted the fast entry for `v` at `p` of `s`'s path vote
(Algorithm 1, line 18 (`ln:qv:accept`)). -/
relation local_accfast (i : node) (s : node) (p : proposer) (v : val)
/-- `i` has accepted the fallback entry for `v` at `p` of `s`'s path vote. -/
relation local_accfb (i : node) (s : node) (p : proposer) (v : val)
/-- `clean(p)`: the clean set `q` that `i` obtained for `p`. -/
relation local_clean (i : node) (p : proposer) (q : nodeset)
/-- `adopted_i[p] = v`. -/
relation local_adopted (i : node) (p : proposer) (v : val)
/-- `i` has input its adopted meta-block to the fallback consensus. -/
relation local_input (i : node)
/-- `i` holds `⟨Finalized, x⟩` from `s` (at most one per validator). -/
relation rcv_finalized (i : node) (s : node) (x : fmb)
/-- `i` has speculatively finalized `x`. -/
relation local_spec (i : node) (x : fmb)
/-- `i` has finalized `x`. -/
relation local_finalized (i : node) (x : fmb)

/-- Global time. -/
individual now : time
/-- The state of the fallback consensus, changed only through the contract's
operations. -/
individual fb_st : fbstate


#gen_state

/-! ## Assumptions on the configuration -/

/-- The fallback consensus starts in one of its initial states. -/
assumption [fb_init_ok] fb.init fb_init
/-- A finalized meta-block is determined by its entries. -/
assumption [fent_ext] ∀ (x y : fmb), (∀ (P : proposer), fent x P = fent y P) → x = y
/-- A meta-block of the fallback consensus is determined by its entries. -/
assumption [ent_ext] ∀ (x y : mb), (∀ (P : proposer), fb.ent x P = fb.ent y P) → x = y
/-- Distinct values are distinct entries. -/
assumption [ofVal_inj] ∀ (v w : val), ofVal v = ofVal w → v = w
/-- No value is the entry `ALLSAFE`. -/
assumption [ofVal_ne_allsafe] ∀ (v : val), ofVal v ≠ fb.allsafe
/-- `⊥` passes the check: its checked value is `⊥`. -/
assumption [good_bot] good bot
/-- Distinct proposers are distinct validators. -/
assumption [pnode_inj] ∀ (p q : proposer), pnode p = pnode q → p = q
/-- `D ≤ D + Δ ≤ D + 2Δ`. -/
assumption [times_ordered] time_ord.le t_dead t_path ∧ time_ord.le t_path t_adopt

/-- `w` is the checked value of `v`: `v` if its check passes, `⊥`
otherwise. Used in the properties; the actions spell it out. -/
ghost relation chk_is (v : val) (w : val) := (good v ∧ w = v) ∨ (¬ good v ∧ w = bot)

/-- The fallback consensus's meta-block `y` strips to the finalized meta-block
`x`: every `ALLSAFE` entry of `y` is `⊥` in `x`, every other entry is the
same value (Algorithm 1, line 73 (`ln:qv:fallbackdecide`)). Used in the
properties; the action spells it out. -/
ghost relation strips_to (y : mb) (x : fmb) :=
  ∀ (P : proposer), fb.ent y P = ofVal (fent x P) ∨ (fb.ent y P = fb.allsafe ∧ fent x P = bot)

/-! ## Initial state -/

-- Action bodies elaborate one nested state update per statement; `after_init`
-- and the longer handlers exceed the default recursion depth (CLAUDE.md,
-- "Hard rules").
set_option maxRecDepth 8192

/-- Nothing sent, held or computed; the fallback consensus in its initial
state; any time. -/
after_init {
  msg_chunk P R V := false
  msg_vote S E := false
  msg_pathvote S F := false
  msg_finalized S X := false
  local_participating I := false
  local_declined I := false
  local_halted I := false
  rcv_chunk I P V := false
  rcv_vote I S E := false
  local_efast I P V := false
  local_efb I P V := false
  rcv_pathvote I S F := false
  local_fastq I P V := false
  local_accfast I S P V := false
  local_accfb I S P V := false
  local_clean I P Q := false
  local_adopted I P V := false
  local_input I := false
  rcv_finalized I S X := false
  local_spec I X := false
  local_finalized I X := false
  now := *
  fb_st := fb_init
}

/-! ## Environment and the fallback consensus -/

/-- Time advances. -/
action tick (t : time) {
  require time_ord.le now t
  now := t
}

/-- An internal step of the fallback consensus: any step its contract
allows. -/
action fb_step (n : fbstate) {
  require fb.step fb_st n
  fb_st := n
}

/-! ## Step 1: dissemination -/

/-- "Upon starting", for a validator that is not a proposer: it starts
taking part in the slot. Also after it has declined, or halted while
declined: it continues from the state it is in, with its vote cast. -/
action participate (i : node) {
  require ¬ is_byz i
  require ∀ P, pnode P ≠ i
  require ¬ local_participating i
  local_participating i := true
}

/-- "Upon starting", for the validator `i` that is proposer `p`: it starts
taking part and sends every validator its chunk of its proposal, under the
proposal's root `v` (Algorithm 1, line 36 (`ln:qv:disseminate`)). The root
of a correct proposer's encoding passes the check. Also after the proposer
has declined; its chunks are then recorded by nobody, since time has passed
`D`. -/
action propose (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require pnode p = i
  require ¬ local_participating i
  require ¬ ∃ R w, msg_chunk p R w
  require good v
  require v ≠ bot
  local_participating i := true
  msg_chunk p R v := true
}

/-- `i` receives a valid chunk of proposer `p` under root `v`, if it holds no
chunk of `p` yet and time has not passed `D` (Algorithm 1, line 37
(`ln:qv:chunk`)). A chunk carries a Merkle root and `⊥` is not one, so a
chunk under `⊥` is never held, even from a Byzantine proposer. -/
action recv_chunk (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require v ≠ bot
  require is_byz (pnode p) ∨ msg_chunk p i v
  require ∀ w, ¬ rcv_chunk i p w
  require time_ord.le now t_dead
  rcv_chunk i p v := true
}

/-! ## Step 2: the vote -/

/-- Step 2: when time reaches `D`, or earlier once it holds a chunk of every
proposer, `i` broadcasts its one `Vote`: for each proposer the root of the
chunk it holds, or `⊥` if it holds none (Algorithm 1, line 46
(`ln:qv:vote`)). -/
action vote (i : node) (e : vvec) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∀ E, ¬ msg_vote i E
  require time_ord.le t_dead now ∨ ∀ P, ∃ w, rcv_chunk i P w
  require ∀ P, (∃ w, rcv_chunk i P w ∧ vent e P = w) ∨
    ((∀ w, ¬ rcv_chunk i P w) ∧ vent e P = bot)
  msg_vote i e := true
}

/-- **Declining** ([FixedSchedule.md](../docs/FixedSchedule.md) §2.2): an
input, like starting to participate. A correct validator that does not
participate, has not halted and has not voted, at or after the deadline `D`,
broadcasts the `Vote` whose entry is `⊥` for every proposer, and records that
it has declined. This is the vote Step 2 has a validator cast that holds no
chunk (Algorithm 1, line 46 (`ln:qv:vote`)): a validator that has not
participated holds none, since recording a chunk needs participation
(`recv_chunk`).

From then on the validator takes the steps of an empty outcome and of the
halting gadget without participating: it receives votes, path votes and
`Finalized` messages, forms fast entries and the fast-path threshold for
`⊥`, sends a path vote that is fast for `⊥` at every proposer, finalizes the
empty meta-block on the fast path, and finalizes and halts through the
halting gadget with any meta-block. It takes no other step until it
participates. It may participate later (`participate`, `propose`); its vote
stays the one cast here. -/
action decline (i : node) (e : vvec) {
  require ¬ is_byz i
  require ¬ local_participating i
  require ¬ local_halted i
  require ∀ E, ¬ msg_vote i E
  require time_ord.le t_dead now
  require ∀ P, vent e P = bot
  local_declined i := true
  msg_vote i e := true
}

/-- `i` receives the `Vote` of `s`, at most one per sender (Rules, Algorithm 1,
line 15 (`ln:qv:allornothing`)). A validator that has declined receives votes
too. -/
action recv_vote (i : node) (s : node) (e : vvec) {
  require ¬ is_byz i
  require local_participating i ∨ local_declined i
  require ¬ local_halted i
  require is_byz s ∨ msg_vote s e
  require ∀ E, ¬ rcv_vote i s E
  rcv_vote i s e := true
}

/-! ## Step 3: the path vote -/

/-- Step 3, first two cases: a supermajority of the votes `i` holds name `v`
for `p` (positive entries for the root `v`, or negative entries if `v` is
`⊥`), so `i`'s entry for `p` is fast for `v` (Algorithm 1, lines 49–50
(`ln:qv:fastroot`–`ln:qv:fastbot`)). A validator that has declined and does
not participate forms fast entries for `⊥` only. -/
action entry_fast (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require local_participating i ∨ (local_declined i ∧ v = bot)
  require ¬ local_halted i
  require ∀ w, ¬ local_efast i p w ∧ ¬ local_efb i p w
  require ∀ F, ¬ msg_pathvote i F
  require ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = v
  local_efast i p v := true
}

/-- Step 3, third case, at `D + Δ` with votes from a supermajority held: no
value is named for `p` by a supermajority of them, and the root `v`, named by
`f+1` of them, passes the check, so `i`'s entry for `p` is fallback for `v`
(Algorithm 1, line 51 (`ln:qv:decode`)). Ties between roots are broken
arbitrarily. -/
action entry_fb_root (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∀ w, ¬ local_efast i p w ∧ ¬ local_efb i p w
  require ∀ F, ¬ msg_pathvote i F
  require time_ord.le t_path now
  require ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E
  require ¬ ∃ q w, nset.supermajority q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = w
  require v ≠ bot
  require good v
  require ∃ q, nset.greater_than_third q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = v
  local_efb i p v := true
}

/-- Step 3, the remaining cases, at `D + Δ` with votes from a supermajority
held and no value named for `p` by a supermajority of them: no root is named
by `f+1` of them, or one that is fails the check, so `i`'s entry for `p` is
fallback for `⊥` (Algorithm 1, line 51 (`ln:qv:decode`)). -/
action entry_fb_bot (i : node) (p : proposer) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∀ w, ¬ local_efast i p w ∧ ¬ local_efb i p w
  require ∀ F, ¬ msg_pathvote i F
  require time_ord.le t_path now
  require ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E
  require ¬ ∃ q w, nset.supermajority q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = w
  require (¬ ∃ q w, nset.greater_than_third q ∧ w ≠ bot ∧
              ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = w) ∨
          (∃ q w, nset.greater_than_third q ∧ w ≠ bot ∧ ¬ good w ∧
              ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = w)
  local_efb i p bot := true
}

/-- Step 3: with an entry for every proposer, `i` broadcasts its one
`PathVote`, which carries those entries (Algorithm 1, line 58
(`ln:qv:pathvote`)). A validator that has declined and does not participate
sends only the path vote that is fast for `⊥` at every proposer. -/
action pathvote (i : node) (f : pvec) {
  require ¬ is_byz i
  require local_participating i ∨ (local_declined i ∧ ∀ P, pfast f P = true ∧ pval f P = bot)
  require ¬ local_halted i
  require ∀ F, ¬ msg_pathvote i F
  require ∀ P, (pfast f P = true ∧ local_efast i P (pval f P)) ∨
    (pfast f P = false ∧ local_efb i P (pval f P))
  msg_pathvote i f := true
}

/-- Step 3: if every entry of its path vote is fast and it has not finalized,
`i` speculatively finalizes the meta-block of the checked values of its
entries (Algorithm 1, lines 60–62 (`ln:qv:speccheck`–`ln:qv:speculate`)). -/
action speculate (i : node) (x : fmb) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∀ X, ¬ local_finalized i X
  require ∀ X, ¬ local_spec i X
  require ∃ F, msg_pathvote i F ∧ ∀ P, pfast F P = true ∧
    ((good (pval F P) ∧ fent x P = pval F P) ∨ (¬ good (pval F P) ∧ fent x P = bot))
  local_spec i x := true
}

/-- `i` receives the `PathVote` of `s`, at most one per sender (Rules). A
validator that has declined receives path votes too. -/
action recv_pathvote (i : node) (s : node) (f : pvec) {
  require ¬ is_byz i
  require local_participating i ∨ local_declined i
  require ¬ local_halted i
  require is_byz s ∨ msg_pathvote s f
  require ∀ F, ¬ rcv_pathvote i s F
  rcv_pathvote i s f := true
}

/-! ## The fast path -/

/-- The fast-path threshold for `p`: a supermajority of the path votes `i`
holds are fast for `v` at `p`, and, if `v` is a root, `i` holds `f+1` votes
positive for `v` at `p` (Algorithm 1, line 64 (`ln:qv:fastcheck`)). A
validator that has declined and does not participate sees the threshold for
`⊥` only. -/
action note_fast (i : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require local_participating i ∨ (local_declined i ∧ v = bot)
  require ¬ local_halted i
  require ∀ w, ¬ local_fastq i p w
  require ∃ q, nset.supermajority q ∧
    ∀ S, nset.member S q → ∃ F, rcv_pathvote i S F ∧ pfast F p = true ∧ pval F p = v
  require v = bot ∨
    ∃ q, nset.greater_than_third q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = v
  local_fastq i p v := true
}

/-- The fast path: with the threshold seen for every proposer, `i` finalizes
the meta-block of the checked values and broadcasts `⟨Finalized, x⟩`, unless
it has finalized (Algorithm 1, line 65 (`ln:qv:fastdecide`)). A validator
that has declined and does not participate finalizes only the empty
meta-block, `⊥` at every proposer, on the fast path. -/
action fast_finalize (i : node) (x : fmb) {
  require ¬ is_byz i
  require local_participating i ∨ (local_declined i ∧ ∀ P, fent x P = bot)
  require ¬ local_halted i
  require ∀ X, ¬ local_finalized i X
  require ∀ P, ∃ v, local_fastq i P v ∧ ((good v ∧ fent x P = v) ∨ (¬ good v ∧ fent x P = bot))
  local_finalized i x := true
  msg_finalized i x := true
}

/-! ## Step 4: acceptance and clean sets -/

/-- **Mutated** Step 4: `i` accepts the fast entry for `v` at `p` of the path
vote it holds from `s` upon receipt, without the `f+1` corroborating votes
that Algorithm 1, line 18 (`ln:qv:accept`) requires. -/
action accept_fast (i : node) (s : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∃ F, rcv_pathvote i s F ∧ pfast F p = true ∧ pval F p = v
  -- MUTATION: the corroboration guard (`f+1` held votes naming `v` at `p`)
  -- is removed here.
  require ¬ local_accfast i s p v
  local_accfast i s p v := true
}

/-- Step 4: `i` accepts the fallback entry for `v` at `p` of the path vote it
holds from `s`, upon receipt (Algorithm 1, line 18 (`ln:qv:accept`)). -/
action accept_fb (i : node) (s : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∃ F, rcv_pathvote i s F ∧ pfast F p = false ∧ pval F p = v
  require ¬ local_accfb i s p v
  local_accfb i s p v := true
}

/-- Step 4: `i` obtains a clean set for `p`: `2f+1` validators whose entries
for `p` it has accepted, and whose accepted fast entries all carry the same
value (Algorithm 1, line 21 (`ln:qv:clean`)). -/
action fix_clean (i : node) (p : proposer) (q : nodeset) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∀ Q, ¬ local_clean i p Q
  require nset.supermajority q
  require ∀ S, nset.member S q → ∃ v, local_accfast i S p v ∨ local_accfb i S p v
  require ∀ S S' v v', nset.member S q ∧ nset.member S' q ∧
    local_accfast i S p v ∧ local_accfast i S' p v' → v = v'
  local_clean i p q := true
}

/-! ## Step 5: adoption and input -/

/-- Step 5, from `D + 2Δ`: the clean set of `p` holds a fast entry for `u`, so
`i` adopts the checked value `v` of `u` (Algorithm 1, lines 26–29
(`ln:qv:adoptcheck`–`ln:qv:adoptbot`); the first two cases of the rule). -/
action adopt_fast (i : node) (p : proposer) (u : val) (v : val) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require time_ord.le t_adopt now
  require ∀ w, ¬ local_adopted i p w
  require ∃ Q S, local_clean i p Q ∧ nset.member S Q ∧ local_accfast i S p u
  require (good u ∧ v = u) ∨ (¬ good u ∧ v = bot)
  local_adopted i p v := true
}

/-- Step 5, from `D + 2Δ`: the clean set of `p` holds no fast entry, and `f+1`
of its fallback entries carry the root `u`, so `i` adopts `u` (Algorithm 1,
lines 26–29 (`ln:qv:adoptcheck`–`ln:qv:adoptbot`); the third case). -/
action adopt_fb_root (i : node) (p : proposer) (u : val) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require time_ord.le t_adopt now
  require ∀ w, ¬ local_adopted i p w
  require ∃ Q, local_clean i p Q ∧ (∀ S w, nset.member S Q → ¬ local_accfast i S p w) ∧
    ∃ q, nset.greater_than_third q ∧ ∀ S, nset.member S q → nset.member S Q ∧ local_accfb i S p u
  require u ≠ bot
  local_adopted i p u := true
}

/-- Step 5, from `D + 2Δ`: the clean set of `p` holds no fast entry, and no root
is carried by `f+1` of its fallback entries, so `i` adopts `⊥` (Algorithm 1,
line 29 (`ln:qv:adoptbot`)). -/
action adopt_fb_bot (i : node) (p : proposer) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require time_ord.le t_adopt now
  require ∀ w, ¬ local_adopted i p w
  require ∃ Q, local_clean i p Q ∧ (∀ S w, nset.member S Q → ¬ local_accfast i S p w) ∧
    ¬ ∃ q w, nset.greater_than_third q ∧ w ≠ bot ∧
      ∀ S, nset.member S q → nset.member S Q ∧ local_accfb i S p w
  local_adopted i p bot := true
}

/-- Step 5: with a value adopted for every proposer, `i` inputs the meta-block
`a` of the adopted values to the fallback consensus (Algorithm 1, line 70
(`ln:qv:input`)). -/
action fb_input (i : node) (a : mb) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ¬ local_input i
  require ∀ P, ∃ v, local_adopted i P v ∧ fb.ent a P = ofVal v
  let n :| fb.input fb_st i a n
  local_input i := true
  fb_st := n
}

/-! ## Step 6 and the halting gadget -/

/-- Step 6: the fallback consensus has output `y` at `i`; `i` replaces every
`ALLSAFE` entry by `⊥`, finalizes the result `x` and broadcasts
`⟨Finalized, x⟩`, unless it has finalized (Algorithm 1, line 73
(`ln:qv:fallbackdecide`)). -/
action fallback_finalize (i : node) (y : mb) (x : fmb) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∀ X, ¬ local_finalized i X
  require fb.decided fb_st i y
  require ∀ P, fb.ent y P = ofVal (fent x P) ∨ (fb.ent y P = fb.allsafe ∧ fent x P = bot)
  local_finalized i x := true
  msg_finalized i x := true
}

/-- `i` receives `⟨Finalized, x⟩` from `s`, at most one per sender (Rules).
A validator that has declined receives them too. -/
action recv_finalized (i : node) (s : node) (x : fmb) {
  require ¬ is_byz i
  require local_participating i ∨ local_declined i
  require ¬ local_halted i
  require is_byz s ∨ msg_finalized s x
  require ∀ X, ¬ rcv_finalized i s X
  rcv_finalized i s x := true
}

/-- The halting gadget: holding `⟨Finalized, x⟩` from `f+1` validators, `i`
finalizes `x` and broadcasts `⟨Finalized, x⟩`, unless it has finalized
(Algorithm 1, line 74 (`ln:qv:echo`)). A validator that has declined takes
this step too, for any meta-block. -/
action echo_finalize (i : node) (x : fmb) {
  require ¬ is_byz i
  require local_participating i ∨ local_declined i
  require ¬ local_halted i
  require ∀ X, ¬ local_finalized i X
  require ∃ q, nset.greater_than_third q ∧ ∀ S, nset.member S q → rcv_finalized i S x
  local_finalized i x := true
  msg_finalized i x := true
}

/-- The halting gadget: holding `⟨Finalized, x⟩` from `2f+1` validators, `i`
finalizes `x` and broadcasts `⟨Finalized, x⟩`, unless it has finalized, and
halts; halting stops its part in the fallback consensus (Algorithm 1,
line 76 (`ln:qv:halt`)). A validator that has declined takes this step too,
for any meta-block; to the fallback consensus it is a stop before any
input. -/
action halt (i : node) (x : fmb) {
  require ¬ is_byz i
  require local_participating i ∨ local_declined i
  require ¬ local_halted i
  require ∃ q, nset.supermajority q ∧ ∀ S, nset.member S q → rcv_finalized i S x
  if ∀ X, ¬ local_finalized i X then
    local_finalized i x := true
    msg_finalized i x := true
  else
    pure ()
  local_halted i := true
  let n :| fb.stop fb_st i n
  fb_st := n
}

/-! ## Safety properties (Design §5.4)

"Correct" is `¬ is_byz`. Every property holds in every reachable state, for
every fallback consensus that meets its contract. -/

/-- **Agreement** (Lemma 1 (`lem:qv:agreement`)): no two correct validators
finalize different meta-blocks. -/
safety [agreement] ∀ (I I' : node) (X X' : fmb),
  ¬ is_byz I ∧ ¬ is_byz I' ∧ local_finalized I X ∧ local_finalized I' X' → X = X'

/-- A correct validator finalizes at most one meta-block (Section 4.1,
"finalizes at most once"). -/
safety [finalize_once] ∀ (I : node) (X X' : fmb),
  ¬ is_byz I ∧ local_finalized I X ∧ local_finalized I X' → X = X'

/-- **Speculation** (Lemma 2 (`lem:qv:speculation`)), in contrapositive form:
if any two votes held by correct validators and attributed to one validator
agree at every proposer (no evidence of misbehaviour), then every meta-block a
correct validator speculatively finalized equals every meta-block a correct
validator finalized. -/
safety [speculation]
  (∀ (J K W : node) (P : proposer) (E E' : vvec),
     ¬ is_byz J ∧ ¬ is_byz K ∧ rcv_vote J W E ∧ rcv_vote K W E' → vent E P = vent E' P) →
  ∀ (S I : node) (X Y : fmb),
    ¬ is_byz S ∧ ¬ is_byz I ∧ local_spec S X ∧ local_finalized I Y → X = Y

/-- **No correct validator is ever accused** ("transferable proof of its
misbehavior", Section 4.1): two votes held by correct validators and
attributed to one correct validator are equal, and two chunks held by correct
validators from one correct proposer carry one root. -/
safety [evidence_sound]
  (∀ (J K W : node) (E E' : vvec),
     ¬ is_byz J ∧ ¬ is_byz K ∧ ¬ is_byz W ∧ rcv_vote J W E ∧ rcv_vote K W E' → E = E') ∧
  (∀ (J K : node) (P : proposer) (V V' : val),
     ¬ is_byz J ∧ ¬ is_byz K ∧ ¬ is_byz (pnode P) ∧ rcv_chunk J P V ∧ rcv_chunk K P V' → V = V')

/-- **Proposal inclusion, state part** (Lemma 3 (`lem:qv:censorship`), the part
after its first paragraph): if proposer `p` is correct and sent its chunks
under root `v`, and every vote sent by a correct validator has `v` at `p`,
then every meta-block finalized by a correct validator has `v` at `p`. -/
safety [inclusion_if_recorded] ∀ (P : proposer) (V : val),
  ¬ is_byz (pnode P) ∧ (∃ (R : node), msg_chunk P R V) ∧
  (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = V) →
  ∀ (I : node) (X : fmb), ¬ is_byz I ∧ local_finalized I X → fent X P = V

/-- A correct validator broadcasts at most one `Vote` (Lemma 6
(`lem:qv:complexity`)): the row `msg_vote S` is the set of `Vote` messages
`S` has sent, and it has at most one element. A second broadcast of the same
message is not represented. -/
safety [one_vote] ∀ (S : node) (E E' : vvec),
  ¬ is_byz S ∧ msg_vote S E ∧ msg_vote S E' → E = E'

/-- A correct validator broadcasts at most one `PathVote` (Lemma 6
(`lem:qv:complexity`)): the set of `PathVote` messages it has sent has at
most one element. -/
safety [one_pathvote] ∀ (S : node) (F F' : pvec),
  ¬ is_byz S ∧ msg_pathvote S F ∧ msg_pathvote S F' → F = F'

/-- A correct validator broadcasts at most one `Finalized` message (Lemma 6
(`lem:qv:complexity`)): the set of `Finalized` messages it has sent has at
most one element. -/
safety [one_finalized_msg] ∀ (S : node) (X X' : fmb),
  ¬ is_byz S ∧ msg_finalized S X ∧ msg_finalized S X' → X = X'

/-- A correct proposer sends at most one chunk to each validator (Lemma 6
(`lem:qv:complexity`)): the set of chunks it has sent to a validator has at
most one element. -/
safety [one_chunk] ∀ (P : proposer) (R : node) (V V' : val),
  ¬ is_byz (pnode P) ∧ msg_chunk P R V ∧ msg_chunk P R V' → V = V'

/-! ### Declining ([FixedSchedule.md](../docs/FixedSchedule.md) §3.1)

A validator is *active* if it participates or has declined. What a validator
that is not active, or that does not participate, has done. -/

/-- **Silence before the slot**: a correct validator that neither
participates nor has declined has sent no `Vote`, `PathVote` or `Finalized`
message, holds no message of the slot, and has finalized nothing ("a
validator keeps no message of the slot that arrives before it starts
participating", Section 4.1 (`sec:qv:description`), with "or declines"). -/
safety [silent_unless_active] ∀ (I : node),
  ¬ is_byz I ∧ ¬ local_participating I ∧ ¬ local_declined I →
    (∀ (E : vvec), ¬ msg_vote I E) ∧ (∀ (F : pvec), ¬ msg_pathvote I F) ∧
    (∀ (X : fmb), ¬ msg_finalized I X) ∧
    (∀ (P : proposer) (V : val), ¬ rcv_chunk I P V) ∧
    (∀ (S : node) (E : vvec), ¬ rcv_vote I S E) ∧
    (∀ (S : node) (F : pvec), ¬ rcv_pathvote I S F) ∧
    (∀ (S : node) (X : fmb), ¬ rcv_finalized I S X) ∧
    (∀ (X : fmb), ¬ local_finalized I X)

/-- **No fallback step without participating**: a correct validator that
does not participate holds no chunk, has no fallback entry, has accepted no
entry of a path vote, has no clean set, has adopted nothing, has not
speculatively finalized, and has given the fallback consensus no input. -/
safety [nonpart_no_fallback] ∀ (I : node),
  ¬ is_byz I ∧ ¬ local_participating I →
    (∀ (P : proposer) (V : val), ¬ rcv_chunk I P V) ∧
    (∀ (P : proposer) (V : val), ¬ local_efb I P V) ∧
    (∀ (S : node) (P : proposer) (V : val), ¬ local_accfast I S P V ∧ ¬ local_accfb I S P V) ∧
    (∀ (P : proposer) (Q : nodeset), ¬ local_clean I P Q) ∧
    (∀ (P : proposer) (V : val), ¬ local_adopted I P V) ∧
    (∀ (X : fmb), ¬ local_spec I X) ∧
    ¬ local_input I ∧ (∀ (A : mb), ¬ fb.hasInput fb_st I A)

/-- **A decline is the empty vote**: the vote of a correct validator that
has declined has the entry `⊥` for every proposer. -/
safety [declined_vote_empty] ∀ (I : node) (E : vvec) (P : proposer),
  ¬ is_byz I ∧ local_declined I ∧ msg_vote I E → vent E P = bot

/-- **Only the empty outcome without participating**: every fast entry and
every fast-path threshold of a correct validator that does not participate
is for `⊥`, and its path vote, if it sent one, is fast for `⊥` at every
proposer. -/
safety [nonpart_empty_only] ∀ (I : node),
  ¬ is_byz I ∧ ¬ local_participating I →
    (∀ (P : proposer) (V : val), local_efast I P V → V = bot) ∧
    (∀ (P : proposer) (V : val), local_fastq I P V → V = bot) ∧
    (∀ (F : pvec) (P : proposer), msg_pathvote I F → pfast F P = true ∧ pval F P = bot)

/-- **What a validator finalizes without participating**: a meta-block
finalized by a correct validator that does not participate is the empty one,
`⊥` at every proposer, or the validator holds `⟨Finalized, x⟩` for it from
`f+1` validators (the halting gadget). -/
safety [nonpart_finalized] ∀ (I : node) (X : fmb),
  ¬ is_byz I ∧ ¬ local_participating I ∧ local_finalized I X →
    (∀ (P : proposer), fent X P = bot) ∨
    ∃ (Q : nodeset), nset.greater_than_third Q ∧ ∀ (S : node), nset.member S Q → rcv_finalized I S X

/-- **Exclusion** ([FixedSchedule.md](../docs/FixedSchedule.md) §3.1), the
counterpart for `⊥` of `inclusion_if_recorded`: if no vote sent by a correct
validator names a root for proposer `p`, every meta-block finalized by a
correct validator has `⊥` at `p`. With `declined_vote_empty`: in a slot in
which every correct validator's vote is its decline vote, only the empty
meta-block is finalized. -/
safety [exclusion_if_unvoted] ∀ (P : proposer),
  (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = bot) →
  ∀ (I : node) (X : fmb), ¬ is_byz I ∧ local_finalized I X → fent X P = bot

/-- **A halted validator holds its quorum** ([FixedSchedule.md](../docs/FixedSchedule.md)
§7): a correct validator that has halted holds `⟨Finalized, x⟩` from `2f+1`
validators for the meta-block `x` it finalized. -/
safety [halted_holds_quorum] ∀ (I : node),
  ¬ is_byz I ∧ local_halted I →
    ∃ (X : fmb) (Q : nodeset), local_finalized I X ∧ nset.supermajority Q ∧
      ∀ (S : node), nset.member S Q → rcv_finalized I S X

/- No `#model_check` here; see the model file. -/
set_option veil.gen.modelCheckScaffolding false
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option veil.smt.trust false
set_option veil.smt.timeout 600

#gen_spec

-- One correct validator, which is the (only) proposer, and one Byzantine
-- validator. The correct validator holds its own vote for its root `v` and a
-- Byzantine vote naming something else, so no value has a supermajority and
-- its entry is fallback for `v`. Its clean set is its own fallback entry and
-- the Byzantine validator's fast entry, accepted without corroboration; it
-- adopts the checked value of that entry, which is not `v`.
sat trace [adoption_excludes_proposer] {
  propose
  recv_chunk
  vote
  recv_vote
  recv_vote
  entry_fb_root
  pathvote
  recv_pathvote
  recv_pathvote
  accept_fb
  accept_fast
  fix_clean
  adopt_fast
  -- Proposer `P` sent a chunk under its root `V` (only a correct proposer
  -- sends chunks, `propose`), every vote a correct validator sent names `V`
  -- at `P`, and a correct validator adopted for `P` a value other than `V`.
  assert (∃ (P : proposer) (U : val) (I : node) (R : node) (V : val),
    msg_chunk P R V ∧ ¬ is_byz I ∧ local_adopted I P U ∧ U ≠ V ∧
    ∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = V)
}

end QChorusNoCorroboration
