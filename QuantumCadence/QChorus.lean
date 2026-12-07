import Veil
import QuantumCadence.Tooling
import QuantumCadence.QuorumCounting
import QuantumCadence.Interfaces

/-! # QChorus — the Veil model of Quantum Chorus

The slot consensus of the paper, Algorithm 1 (`alg:qv1`), for one slot, as a
transition system of correct validators, the network between them and an
abstract fallback consensus. The paper target is
[Design.md](../docs/Design.md) §0; the model's design, row by row and action
by action, is Design §5, and every place where the model admits more
behaviours than the pseudocode is a row of Design §8.

This is a **model file** of the verified-module family: it elaborates the
transition system and persists the statements of its verification conditions,
and proves nothing itself. The proofs are the per-action files under
[QChorus/Proofs](QChorus/Proofs), composed by
[QChorus/Certify.lean](QChorus/Certify.lean), which ends in the
`#veil_status QChorus` pin.

## How to read it

* **Validators and the network** (Design §3). A correct validator's actions
  read its own state only: its received messages (`rcv_*`), its other local
  state (`local_*`), what it has sent (`msg_*`), global time (`now`) and the
  configuration. The only read of another validator's state is a receive
  action `recv_<type> i s …`, whose guard `is_byz s ∨ msg_<type> s …` says
  that `i` may receive a message attributed to `s` if `s` sent it or `s` is
  Byzantine. Byzantine validators have no actions: that disjunct is their
  whole behaviour. `scripts/locality.py` checks these rules.
* **The fallback consensus** is not modelled here. The model holds an
  abstract state `fb_st` of it and consumes the contract
  `FallbackConsensusSafety` ([Interfaces.lean](Interfaces.lean)) as a class
  constraint (`instantiate fb`): `fb_input` and `halt` give its inputs, the
  internal step `fb_step` is any step the contract allows, and
  `fallback_finalize` reads its output. Nothing about the fallback consensus
  is assumed beyond the contract's fields.
* **Declining** ([FixedSchedule.md](../docs/FixedSchedule.md) §2.2). A
  validator that has not started participating when the deadline passes
  may decline (`decline`): it votes `⊥` for every proposer. Every handler
  requires its validator to participate, except the receptions of votes,
  path votes and `Finalized` messages, the steps of an empty outcome (a
  fast entry, the fast-path threshold, the path vote and the fast
  finalization, each for `⊥` only) and the two rules of the halting
  gadget, which also admit a validator that has declined.
* **Per-proposer steps** (Design §5.3). Where the paper computes one thing per
  proposer inside a handler (an entry, an adopted value, the fast-path
  threshold), the model computes each in a step of its own and records it;
  the handler's remaining step requires the record for every proposer.
* **Values.** `val` holds the Merkle roots and `⊥` (`bot`). `good v` is the
  verdict of the decode/re-encode check for `v`
  ([Encoding.lean](Encoding.lean) justifies treating it as one verdict per
  root). The *checked value* of `v` is `v` if `good v` and `bot` otherwise;
  the guards spell it out as `(good v ∧ w = v) ∨ (¬ good v ∧ w = bot)`.
* **Meta-blocks.** Vectors with one entry per proposer are opaque sorts read
  through projections: a vote's entry vector (`vvec`, `vent`), a path vote's
  entry vector (`pvec`, `pfast`, `pval`), a meta-block as Quantum Chorus
  finalizes it (`fmb`, `fent`: a root or `⊥` per proposer), and a meta-block
  of the fallback consensus (`mb`, the contract's `fb.ent`, whose entries
  also include `fb.allsafe`).

The safety properties (Design §5.4) are the `safety` declarations after the
actions; the `invariant`s after them are the proof's lemmas, kernel-checked
like everything else and not part of the audit surface. -/

/-- The action tags the trace queries range over, in the shape `#gen_spec`
gives this class. `#gen_spec` emits it only together with the explicit-state
scaffolding, which the module turns off (before its `#gen_spec`), so it is
declared here, outside the module so that the module holds only the commands
[scripts/locality.py](../scripts/locality.py) reads. -/
class QChorus.ActionTag_EnumClass (ActionTag : outParam Type) where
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

veil module QChorus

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

/-- Auxiliary: the votes `i` held when it computed its fallback entry for
`p`. Read by no action. -/
relation aux_seen (i : node) (p : proposer) (s : node) (e : vvec)
/-- Auxiliary: some correct validator has seen the fast-path threshold for
`v` at `p`. Read by no action. -/
relation aux_fastq (p : proposer) (v : val)
/-- Auxiliary: some correct validator finalized `x` on the fast path. Read by
no action. -/
relation aux_fin_fast (x : fmb)
/-- Auxiliary: some correct validator finalized `x` on the fallback path.
Read by no action. -/
relation aux_fin_fb (x : fmb)
/-- Auxiliary: some correct validator holds `f+1` votes naming `v` at `p`
(for a root `v`: positive for `v`). Read by no action. -/
relation aux_avail (p : proposer) (v : val)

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
  aux_seen I P S E := false
  aux_fastq P V := false
  aux_fin_fast X := false
  aux_fin_fb X := false
  aux_avail P V := false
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
  aux_seen i p S E := rcv_vote i S E
  aux_avail p v := true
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
  aux_seen i p S E := rcv_vote i S E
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
  aux_fastq p v := true
  if v ≠ bot then
    aux_avail p v := true
  else
    pure ()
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
  aux_fin_fast x := true
}

/-! ## Step 4: acceptance and clean sets -/

/-- Step 4: `i` accepts the fast entry for `v` at `p` of the path vote it holds
from `s`, once it holds `f+1` votes naming `v` at `p` (Algorithm 1, line 18
(`ln:qv:accept`)). -/
action accept_fast (i : node) (s : node) (p : proposer) (v : val) {
  require ¬ is_byz i
  require local_participating i
  require ¬ local_halted i
  require ∃ F, rcv_pathvote i s F ∧ pfast F p = true ∧ pval F p = v
  require ∃ q, nset.greater_than_third q ∧ ∀ S, nset.member S q → ∃ E, rcv_vote i S E ∧ vent E p = v
  require ¬ local_accfast i s p v
  local_accfast i s p v := true
  aux_avail p v := true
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
  aux_fin_fb x := true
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

/-- **Finalizations through the halting gadget** (Claim 1 (`clm:qv:gadget`)):
every meta-block a correct validator finalizes, some correct validator
finalized on the fast path or on the fallback path. -/
safety [gadget_backed] ∀ (I : node) (X : fmb),
  ¬ is_byz I ∧ local_finalized I X → aux_fin_fast X ∨ aux_fin_fb X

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

/-- **Data availability** (Section 4.1 (`sec:qv:availability`)): if a correct
validator finalized a meta-block whose entry for `p` is a root `v`, then `v`
passes the check, and some correct validator holds `f+1` votes positive for
`v` at `p` (`aux_avail`; the invariant `avail_held` unfolds it). -/
safety [finalized_available] ∀ (I : node) (X : fmb) (P : proposer),
  ¬ is_byz I ∧ local_finalized I X ∧ fent X P ≠ bot → good (fent X P) ∧ aux_avail P (fent X P)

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

/-! ## Invariants (the proof's lemmas; not audit surface)

The plan is [docs/dev/QChorusInvariants.md](../docs/dev/QChorusInvariants.md). -/

/-- The fallback consensus's state is reachable in its own transition
system, so the contract's properties apply to it. -/
invariant [fb_reachable] fb.reachable fb_st

/-! ### Held messages were sent, one per sender -/

/-- A vote held from a correct sender was sent. -/
invariant [rcv_vote_backed] ∀ (I S : node) (E : vvec),
  ¬ is_byz I ∧ ¬ is_byz S ∧ rcv_vote I S E → msg_vote S E
/-- A path vote held from a correct sender was sent. -/
invariant [rcv_pathvote_backed] ∀ (I S : node) (F : pvec),
  ¬ is_byz I ∧ ¬ is_byz S ∧ rcv_pathvote I S F → msg_pathvote S F
/-- A `Finalized` message held from a correct sender was sent. -/
invariant [rcv_finalized_backed] ∀ (I S : node) (X : fmb),
  ¬ is_byz I ∧ ¬ is_byz S ∧ rcv_finalized I S X → msg_finalized S X
/-- A chunk held from a correct proposer was sent. -/
invariant [rcv_chunk_backed] ∀ (I : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ ¬ is_byz (pnode P) ∧ rcv_chunk I P V → msg_chunk P I V
/-- A correct validator holds at most one vote per sender. -/
invariant [rcv_vote_unique] ∀ (I S : node) (E E' : vvec),
  ¬ is_byz I ∧ rcv_vote I S E ∧ rcv_vote I S E' → E = E'
/-- A correct validator holds at most one path vote per sender. -/
invariant [rcv_pathvote_unique] ∀ (I S : node) (F F' : pvec),
  ¬ is_byz I ∧ rcv_pathvote I S F ∧ rcv_pathvote I S F' → F = F'
/-- A correct validator holds at most one chunk per proposer. -/
invariant [rcv_chunk_unique] ∀ (I : node) (P : proposer) (V V' : val),
  ¬ is_byz I ∧ rcv_chunk I P V ∧ rcv_chunk I P V' → V = V'
/-- A proposer that sent a chunk is correct, and sent one good root to
everybody. -/
invariant [chunk_sent] ∀ (P : proposer) (R R' : node) (V V' : val),
  msg_chunk P R V ∧ msg_chunk P R' V' → ¬ is_byz (pnode P) ∧ good V ∧ V ≠ bot ∧ V = V'

/-! ### Finalization -/

/-- A correct validator's `Finalized` message reports its finalization. -/
invariant [finalized_msg_backed] ∀ (I : node) (X : fmb),
  ¬ is_byz I ∧ msg_finalized I X → local_finalized I X

/-! ### Votes and entries -/

/-- A correct validator's vote reports the chunks it held. -/
invariant [vote_chunks] ∀ (S : node) (E : vvec) (P : proposer),
  ¬ is_byz S ∧ msg_vote S E ∧ vent E P ≠ bot → rcv_chunk S P (vent E P)
/-- A correct validator has at most one entry per proposer. -/
invariant [entry_unique] ∀ (I : node) (P : proposer) (V V' : val),
  ¬ is_byz I →
    (local_efast I P V ∧ local_efast I P V' → V = V') ∧
    (local_efb I P V ∧ local_efb I P V' → V = V') ∧
    ¬ (local_efast I P V ∧ local_efb I P V')
/-- A correct path vote carries its sender's entries. -/
invariant [pathvote_entries] ∀ (S : node) (F : pvec) (P : proposer),
  ¬ is_byz S ∧ msg_pathvote S F →
    (pfast F P = true ∧ local_efast S P (pval F P)) ∨ (pfast F P = false ∧ local_efb S P (pval F P))
/-- A correct fast entry rests on a supermajority of held votes naming its
value. -/
invariant [efast_backed] ∀ (I : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_efast I P V →
    ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ E, rcv_vote I S E ∧ vent E P = V
/-- Correct fast entries for one proposer agree. -/
invariant [efast_agree] ∀ (I I' : node) (P : proposer) (V V' : val),
  ¬ is_byz I ∧ ¬ is_byz I' ∧ local_efast I P V ∧ local_efast I' P V' → V = V'
/-- The snapshot of a fallback entry is part of the held votes. -/
invariant [snap_held] ∀ (I : node) (P : proposer) (S : node) (E : vvec),
  ¬ is_byz I ∧ aux_seen I P S E → rcv_vote I S E
/-- The snapshot of a fallback entry covers a supermajority. -/
invariant [snap_super] ∀ (I : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_efb I P V →
    ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q → ∃ E, aux_seen I P S E
/-- A correct fallback entry for a root: the root passes the check and `f+1`
votes of the snapshot name it. -/
invariant [snap_root] ∀ (I : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_efb I P V ∧ V ≠ bot →
    good V ∧ ∃ Q, nset.greater_than_third Q ∧ ∀ S, nset.member S Q → ∃ E, aux_seen I P S E ∧ vent E P = V
/-- A correct fallback entry for `⊥`: no root is named by `f+1` votes of the
snapshot, or one that is fails the check. -/
invariant [snap_bot] ∀ (I : node) (P : proposer),
  ¬ is_byz I ∧ local_efb I P bot →
    (¬ ∃ Q W, nset.greater_than_third Q ∧ W ≠ bot ∧
        ∀ S, nset.member S Q → ∃ E, aux_seen I P S E ∧ vent E P = W) ∨
    (∃ Q W, nset.greater_than_third Q ∧ W ≠ bot ∧ ¬ good W ∧
        ∀ S, nset.member S Q → ∃ E, aux_seen I P S E ∧ vent E P = W)

/-! ### Acceptance, clean sets, adoption, input -/

/-- An accepted fast entry is the entry of a held path vote. -/
invariant [accfast_held] ∀ (I S : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_accfast I S P V → ∃ F, rcv_pathvote I S F ∧ pfast F P = true ∧ pval F P = V
/-- An accepted fallback entry is the entry of a held path vote. -/
invariant [accfb_held] ∀ (I S : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_accfb I S P V → ∃ F, rcv_pathvote I S F ∧ pfast F P = false ∧ pval F P = V
/-- An accepted fast entry is corroborated by `f+1` held votes naming its
value. -/
invariant [accfast_corrob] ∀ (I S : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_accfast I S P V →
    ∃ Q, nset.greater_than_third Q ∧ ∀ S', nset.member S' Q → ∃ E, rcv_vote I S' E ∧ vent E P = V
/-- A clean set is recorded once. -/
invariant [clean_unique] ∀ (I : node) (P : proposer) (Q Q' : nodeset),
  ¬ is_byz I ∧ local_clean I P Q ∧ local_clean I P Q' → Q = Q'
/-- A clean set is a supermajority. -/
invariant [clean_super] ∀ (I : node) (P : proposer) (Q : nodeset),
  ¬ is_byz I ∧ local_clean I P Q → nset.supermajority Q
/-- Every member of a clean set has an accepted entry. -/
invariant [clean_accepted] ∀ (I : node) (P : proposer) (Q : nodeset) (S : node),
  ¬ is_byz I ∧ local_clean I P Q ∧ nset.member S Q → ∃ V, local_accfast I S P V ∨ local_accfb I S P V
/-- The accepted fast entries of a clean set agree. -/
invariant [clean_agree] ∀ (I : node) (P : proposer) (Q : nodeset) (S S' : node) (V V' : val),
  ¬ is_byz I ∧ local_clean I P Q ∧ nset.member S Q ∧ nset.member S' Q ∧
  local_accfast I S P V ∧ local_accfast I S' P V' → V = V'
/-- A value is adopted once per proposer. -/
invariant [adopted_unique] ∀ (I : node) (P : proposer) (U U' : val),
  ¬ is_byz I ∧ local_adopted I P U ∧ local_adopted I P U' → U = U'
/-- An adoption reads a clean set. -/
invariant [adopted_clean] ∀ (I : node) (P : proposer) (U : val),
  ¬ is_byz I ∧ local_adopted I P U → ∃ Q, local_clean I P Q
/-- Adoption, fast case: with a fast entry in the clean set, the adopted value
is its checked value. -/
invariant [adopted_fast] ∀ (I : node) (P : proposer) (U : val) (Q : nodeset) (S : node) (W : val),
  ¬ is_byz I ∧ local_adopted I P U ∧ local_clean I P Q ∧ nset.member S Q ∧ local_accfast I S P W →
    chk_is W U
/-- Adoption, fallback case with a root: `f+1` fallback entries of the clean
set carry it. -/
invariant [adopted_fb_root] ∀ (I : node) (P : proposer) (U : val) (Q : nodeset),
  ¬ is_byz I ∧ local_adopted I P U ∧ local_clean I P Q ∧
  (∀ S W, nset.member S Q → ¬ local_accfast I S P W) ∧ U ≠ bot →
    ∃ Q', nset.greater_than_third Q' ∧ ∀ S, nset.member S Q' → nset.member S Q ∧ local_accfb I S P U
/-- Adoption, fallback case with `⊥`: no root is carried by `f+1` fallback
entries of the clean set. -/
invariant [adopted_fb_bot] ∀ (I : node) (P : proposer) (Q : nodeset),
  ¬ is_byz I ∧ local_adopted I P bot ∧ local_clean I P Q ∧
  (∀ S W, nset.member S Q → ¬ local_accfast I S P W) →
    ¬ ∃ Q' W, nset.greater_than_third Q' ∧ W ≠ bot ∧
      ∀ S, nset.member S Q' → nset.member S Q ∧ local_accfb I S P W
/-- A correct validator's input to the fallback consensus is its adopted
meta-block. -/
invariant [input_adopted] ∀ (I : node) (A : mb),
  ¬ is_byz I ∧ fb.hasInput fb_st I A →
    local_input I ∧ ∀ P, ∃ U, local_adopted I P U ∧ fb.ent A P = ofVal U

/-! ### Agreement -/

/-- The fast-path threshold seen by a correct validator is recorded. -/
invariant [fastq_aux] ∀ (I : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_fastq I P V → aux_fastq P V
/-- A fast-path threshold rests on the fast entries of a supermajority's
correct members. -/
invariant [fastq_backed] ∀ (P : proposer) (V : val),
  aux_fastq P V → ∃ Q, nset.supermajority Q ∧ ∀ S, nset.member S Q ∧ ¬ is_byz S → local_efast S P V
/-- Fast-path thresholds for one proposer agree. -/
invariant [fastq_agree] ∀ (P : proposer) (V V' : val),
  aux_fastq P V ∧ aux_fastq P V' → V = V'
/-- A fast finalization holds, at every proposer, the checked value of a
fast-path threshold. -/
invariant [fin_fast] ∀ (X : fmb),
  aux_fin_fast X → ∀ P, ∃ V, aux_fastq P V ∧ chk_is V (fent X P)
/-- A fallback finalization strips a decision of the fallback consensus at a
correct validator. -/
invariant [fin_fb] ∀ (X : fmb),
  aux_fin_fb X → ∃ I Y, ¬ is_byz I ∧ fb.decided fb_st I Y ∧ strips_to Y X
/-- A fast-path threshold fixes every correct adoption: the adopted value is
its checked value. -/
invariant [fastq_adopt] ∀ (P : proposer) (V U : val) (I : node),
  aux_fastq P V ∧ ¬ is_byz I ∧ local_adopted I P U → chk_is V U
/-- A fast-path threshold fixes every correct input: its entry is the checked
value of the threshold's value. -/
invariant [fastq_input] ∀ (P : proposer) (V : val) (I : node) (A : mb),
  aux_fastq P V ∧ ¬ is_byz I ∧ fb.hasInput fb_st I A →
    (good V ∧ fb.ent A P = ofVal V) ∨ (¬ good V ∧ fb.ent A P = ofVal bot)
/-- A fallback finalization agrees with every fast-path threshold. -/
invariant [fastq_fin_fb] ∀ (P : proposer) (V : val) (X : fmb),
  aux_fastq P V ∧ aux_fin_fb X → chk_is V (fent X P)
/-- A fast finalization fixes every correct input. -/
invariant [fin_fast_input] ∀ (X : fmb) (I : node) (A : mb) (P : proposer),
  aux_fin_fast X ∧ ¬ is_byz I ∧ fb.hasInput fb_st I A → fb.ent A P = ofVal (fent X P)

/-! ### Availability -/

/-- `aux_avail` unfolded: some correct validator holds `f+1` votes naming the
value. -/
invariant [avail_held] ∀ (P : proposer) (V : val),
  aux_avail P V →
    ∃ J Q, ¬ is_byz J ∧ nset.greater_than_third Q ∧ ∀ S, nset.member S Q → ∃ E, rcv_vote J S E ∧ vent E P = V
/-- A correct fast-path threshold for a root is available. -/
invariant [fastq_avail] ∀ (I : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_fastq I P V ∧ V ≠ bot → aux_avail P V
/-- An accepted fast entry is available. -/
invariant [accfast_avail] ∀ (I S : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_accfast I S P V → aux_avail P V
/-- A correct fallback entry for a root is available. -/
invariant [efb_avail] ∀ (I : node) (P : proposer) (V : val),
  ¬ is_byz I ∧ local_efb I P V ∧ V ≠ bot → aux_avail P V
/-- A root a correct validator adopts passes the check and is available. -/
invariant [adopted_avail] ∀ (I : node) (P : proposer) (U : val),
  ¬ is_byz I ∧ local_adopted I P U ∧ U ≠ bot → good U ∧ aux_avail P U
/-- A root a correct validator inputs passes the check and is available. -/
invariant [input_avail] ∀ (I : node) (A : mb) (P : proposer) (U : val),
  ¬ is_byz I ∧ fb.hasInput fb_st I A ∧ fb.ent A P = ofVal U ∧ U ≠ bot → good U ∧ aux_avail P U

/-! ### Proposal inclusion -/

/-- If every correct vote has the good root `v` at `p`, every correct fast entry
for `p` names `v`. -/
invariant [incl_efast] ∀ (P : proposer) (V : val),
  good V ∧ V ≠ bot ∧ (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = V) →
  ∀ (I : node) (W : val), ¬ is_byz I ∧ local_efast I P W → W = V
/-- If every correct vote has the good root `v` at `p`, every correct fallback
entry for `p` names `v`. -/
invariant [incl_efb] ∀ (P : proposer) (V : val),
  good V ∧ V ≠ bot ∧ (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = V) →
  ∀ (I : node) (W : val), ¬ is_byz I ∧ local_efb I P W → W = V
/-- If every correct vote has the good root `v` at `p`, every correct adoption for
`p` is `v`. -/
invariant [incl_adopt] ∀ (P : proposer) (V : val),
  good V ∧ V ≠ bot ∧ (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = V) →
  ∀ (I : node) (U : val), ¬ is_byz I ∧ local_adopted I P U → U = V
/-- If every correct vote has the good root `v` at `p`, every correct input has
`v` at `p`. -/
invariant [incl_input] ∀ (P : proposer) (V : val),
  good V ∧ V ≠ bot ∧ (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = V) →
  ∀ (I : node) (A : mb), ¬ is_byz I ∧ fb.hasInput fb_st I A → fb.ent A P = ofVal V

/-! ### Exclusion -/

/-- If no correct vote names a root for `p`, every correct fast entry for `p`
is `⊥`. -/
invariant [excl_efast] ∀ (P : proposer),
  (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = bot) →
  ∀ (I : node) (W : val), ¬ is_byz I ∧ local_efast I P W → W = bot
/-- If no correct vote names a root for `p`, every correct fallback entry for
`p` is `⊥`. -/
invariant [excl_efb] ∀ (P : proposer),
  (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = bot) →
  ∀ (I : node) (W : val), ¬ is_byz I ∧ local_efb I P W → W = bot
/-- If no correct vote names a root for `p`, every correct adoption for `p`
is `⊥`. -/
invariant [excl_adopt] ∀ (P : proposer),
  (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = bot) →
  ∀ (I : node) (U : val), ¬ is_byz I ∧ local_adopted I P U → U = bot
/-- If no correct vote names a root for `p`, every correct input has `⊥` at
`p`. -/
invariant [excl_input] ∀ (P : proposer),
  (∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = bot) →
  ∀ (I : node) (A : mb), ¬ is_byz I ∧ fb.hasInput fb_st I A → fb.ent A P = ofVal bot

/-! ### Declining -/

/-- A correct validator that has declined has sent a vote. -/
invariant [declined_voted] ∀ (I : node),
  ¬ is_byz I ∧ local_declined I → ∃ (E : vvec), msg_vote I E

/-! ### Speculation -/

/-- A speculation holds, at every proposer, the checked value of the
speculator's fast entry. -/
invariant [spec_entries] ∀ (S : node) (X : fmb),
  ¬ is_byz S ∧ local_spec S X → ∀ P, ∃ V, local_efast S P V ∧ chk_is V (fent X P)
/-- With no evidence of misbehaviour, a correct fallback entry is the checked
value of every correct fast entry for the same proposer. -/
invariant [spec_efb]
  (∀ (J K W : node) (P : proposer) (E E' : vvec),
     ¬ is_byz J ∧ ¬ is_byz K ∧ rcv_vote J W E ∧ rcv_vote K W E' → vent E P = vent E' P) →
  ∀ (S C : node) (P : proposer) (V W : val),
    ¬ is_byz S ∧ ¬ is_byz C ∧ local_efast S P V ∧ local_efb C P W → chk_is V W
/-- With no evidence of misbehaviour, every correct adoption is the checked
value of every correct fast entry for the same proposer. -/
invariant [spec_adopt]
  (∀ (J K W : node) (P : proposer) (E E' : vvec),
     ¬ is_byz J ∧ ¬ is_byz K ∧ rcv_vote J W E ∧ rcv_vote K W E' → vent E P = vent E' P) →
  ∀ (S I : node) (P : proposer) (V U : val),
    ¬ is_byz S ∧ ¬ is_byz I ∧ local_efast S P V ∧ local_adopted I P U → chk_is V U

/- No `#model_check` in this module: the explicit-state scaffolding (label
enumeration instances, whose derivation grows steeply with the number of
actions) is not generated. -/
set_option veil.gen.modelCheckScaffolding false

/- The large invariant clump needs raised elaboration budgets before
`#gen_spec` (CLAUDE.md, "Hard rules"). -/
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/- Proof reconstruction on: captured at `#gen_spec` for the background
`doesNotThrow` dischargers this file runs. The proof files set it
themselves. -/
set_option veil.smt.trust false

/- The VC registry: `#gen_spec` persists every verification condition's
statement, which the proof files read. -/
set_option veil.gen.vcRegistry true

/- Proof cache for the `doesNotThrow` dischargers (every hit is
kernel-checked). -/
set_option veil.cache.proofs true

/- Solver budget, captured at `#gen_spec`. -/
set_option veil.smt.timeout 180

#gen_spec

/-! ## Non-vacuity witnesses

Each run below reaches one of the protocol's outcomes from an initial state,
with every configuration assumption in force: a speculative finalization, a
finalization on the fast path, one on the fallback path (through the
fallback consensus's contract operations), one through the halting gadget's
echo, and a halt; and, for declining, an empty fast finalization by a
validator that only declined, a halt with a non-empty meta-block by one, and
a fallback entry of a validator that declined and then participated. A `sat` verdict rests on the solver's model and is not
kernel-checked; a wrong one would overstate non-vacuity, never make a safety
property false. -/

-- Traces come last: no `set_option … in` may follow a trace block.
-- The configuration assumptions are satisfiable.
sat trace [initial_state] { }

-- A speculative finalization: one correct validator, which is the proposer,
-- holds its own chunk and vote, enters a fast entry, sends its path vote and
-- speculates.
sat trace [speculation_reachable] {
  propose
  recv_chunk
  vote
  recv_vote
  entry_fast
  pathvote
  speculate
  assert (∃ i x, ¬ is_byz i ∧ local_spec i x)
}

-- A finalization on the fast path.
sat trace [fast_reachable] {
  propose
  recv_chunk
  vote
  recv_vote
  entry_fast
  pathvote
  recv_pathvote
  note_fast
  fast_finalize
  assert (∃ i x, ¬ is_byz i ∧ local_finalized i x ∧ aux_fin_fast x)
}

-- A finalization on the fallback path: acceptance, a clean set, adoption,
-- the input to the fallback consensus, a step of it that decides, and the
-- fallback finalization.
sat trace [fallback_reachable] {
  propose
  recv_chunk
  vote
  recv_vote
  entry_fast
  pathvote
  recv_pathvote
  accept_fast
  fix_clean
  adopt_fast
  fb_input
  fb_step
  fallback_finalize
  assert (∃ i x, ¬ is_byz i ∧ local_finalized i x ∧ aux_fin_fb x)
}

-- A finalization through the halting gadget's echo: a second correct
-- validator, not a proposer, finalizes on `f+1` `Finalized` messages.
sat trace [echo_reachable] {
  propose
  recv_chunk
  vote
  recv_vote
  entry_fast
  pathvote
  recv_pathvote
  note_fast
  fast_finalize
  participate
  recv_finalized
  echo_finalize
  assert (∃ i j x, ¬ is_byz i ∧ ¬ is_byz j ∧ i ≠ j ∧ local_finalized i x ∧ local_finalized j x)
}

-- A correct validator halts on `2f+1` `Finalized` messages.
sat trace [halt_reachable] {
  propose
  recv_chunk
  vote
  recv_vote
  entry_fast
  pathvote
  recv_pathvote
  note_fast
  fast_finalize
  recv_finalized
  halt
  assert (∃ i x, ¬ is_byz i ∧ local_halted i ∧ local_finalized i x)
}

-- Declining ([FixedSchedule.md](../docs/FixedSchedule.md) §2.2): a correct
-- validator that never participates declines after the deadline, voting `⊥`
-- for every proposer, and then finalizes the empty meta-block on the fast path: it holds a
-- supermajority of votes that are `⊥` for the proposer, forms the fast
-- entry for `⊥`, sends its path vote, holds a supermajority of path votes
-- fast for `⊥`, and finalizes.
sat trace [decline_empty_fast] {
  decline
  recv_vote
  entry_fast
  pathvote
  recv_pathvote
  note_fast
  fast_finalize
  assert (∃ i x, ¬ is_byz i ∧ local_declined i ∧ ¬ local_participating i ∧
    local_finalized i x ∧ ∀ p, fent x p = bot)
}

-- A validator that is behind halts with a non-empty outcome without
-- participating ([FixedSchedule.md](../docs/FixedSchedule.md) §4.2): the
-- proposer finalizes a meta-block with its root on the fast path; a second correct validator, which has not
-- participated, declines, receives `Finalized` messages from a supermajority
-- and halts through the halting gadget with that meta-block.
sat trace [decline_halt_nonempty] {
  propose
  recv_chunk
  vote
  recv_vote
  entry_fast
  pathvote
  recv_pathvote
  note_fast
  fast_finalize
  decline
  recv_finalized
  halt
  assert (∃ i x p, ¬ is_byz i ∧ local_declined i ∧ ¬ local_participating i ∧
    local_halted i ∧ local_finalized i x ∧ fent x p ≠ bot)
}

-- A validator that declined may start participating later and then take
-- the steps of the fallback path: it declines, starts participating, holds
-- votes, and forms a fallback entry for a proposer, its own vote for which
-- is `⊥`.
sat trace [decline_participate_fallback] {
  decline
  participate
  recv_vote
  recv_vote
  entry_fb_bot
  assert (∃ i p v, ¬ is_byz i ∧ local_declined i ∧ local_participating i ∧ local_efb i p v)
}

end QChorus
