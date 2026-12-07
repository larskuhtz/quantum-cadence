import QuantumCadence.QChorus
import QuantumCadence.PartProjection
import QuantumCadence.QuorumCounts
import Mathlib.Data.Fintype.Card

/-! # QChorus.Schedule — the timed vocabulary and the premises of Quantum Chorus

This file states, apart from any proof, **what is assumed of a timed run** of
Quantum Chorus ([QChorus.lean](../QChorus.lean), Algorithm 1 (`alg:qv1`)):
every premise of [Design.md](../../docs/Design.md) §7.1 that speaks about
Quantum Chorus's labels is a named `Prop` here, with the paper sentence it
formalizes. The claims that use them are stated in
[Claims.lean](Claims.lean). The premises are fixed, type-checked and citable
on their own, so none can become a hypothesis because a proof needs it.

`grep -nE '^(def|structure|abbrev|noncomputable def) ' QuantumCadence/QChorus/Schedule.lean`
prints the whole list.

## The vocabulary

* **The run** (`QRun`): a labelled timed run (`TLRun`,
  [Timed.lean](../Timed.lean)) of the model's transition system: states,
  the action that fired at each step, a clock reading at each step, and the
  run's GST.
* **What a state says** about a validator: it participates, has declined,
  is active (participates or has declined), has halted,
  holds a chunk, a vote, a path vote or a `Finalized` message, has sent one,
  has finalized or speculatively finalized; and the fallback consensus's
  state (`Participating`, `Halted`, `HoldsChunk`, …). Each is one row of the
  model, read off the state.
* **What a run says** about a validator, by a time: it participates, is
  active, has declined, has halted, has finalized, has finalized the empty
  meta-block (`ParticipatesBy`, `ActiveBy`, `DeclinedBy`, `HaltedBy`,
  `FinalizedBy`, `FinalizedEmptyBy`); no correct validator participates
  before a time (`NoneParticipatesBefore`). "By
  time `t`" is "at some step whose clock reads at most `t`"; each of these
  facts stays true once true.
* **The two label classes** (`IsRule`, `IsReception`), written out as
  enumerations of the model's actions, and the validator a label belongs to
  (`Label.actor`).

## The premises (Design §7.1)

* **(N-delivery)** `NDelivery`: a message a correct validator sent is, within
  `Δ` of `max(τ, GST)`, held by every correct recipient that can keep it;
  a vote with a positive entry, or a path vote with an entry not fast for
  `⊥`, only by one that participates (`VoteNotOwed`, `PathVoteNotOwed`).
* **(L-eager)** `LEager`: the clock does not move past GST while a rule of a
  correct validator is enabled.
* **(L-instant)** `LInstant`: a chunk or a vote delivered at an instant counts
  for the vote, or the fallback entry, formed at that instant.
* **(L-finite)** `LFinite`: time diverges. Every run satisfies it
  (`lFinite`): it is a field of the run type.
* **(S-clock)** `SClock`: the run's clock is the model's `now`, and it stops
  at each of the three deadlines.
* **(S-config)** `SConfig`: `t_path = D + Δ`, `t_adopt = D + 2Δ`.
* **(S-timely)** `STimely`: the slot is timely.
* **The fallback part** `FbAdmissible`: once a correct validator has input
  to it, the fallback consensus's part of the run is admissible for its
  contract; `FbBoundedAdmissible`: the same for the runs under which the
  fallback consensus decides within its latency constant.

Besides these, four conditions on the configuration, none of them a premise
about runs, are stated here because the claims need them as hypotheses:
`FbAcceptsInputs` (the fallback consensus accepts its two inputs, Design
§4.2), `VectorsExist` (the vectors the handlers build exist),
`CorrectQuorumExists` (the correct validators form a supermajority) and
`FewFaults` (at most `⌊f/2⌋` Byzantine validators, for Lemma 7
(`lem:qv:acc-half`)). Each one's doc comment says why it is needed and where
it is discharged. Lemma 7 also takes `QuantumCadence.QuorumCounts` (the
quorum predicates are counts), stated in
[QuorumCounts.lean](../QuorumCounts.lean).

Three caller conditions, antecedents of claims in rely form that the protocol
running the slot discharges ([FixedSchedule.md](../../docs/FixedSchedule.md)
§5.2): `NoEarlyStart` (no correct validator participates before the slot's
starting time `D − Δ`), `PunctualActivity` (every correct validator is
active by `max(GST, D)`) and `SyncParticipationWithin` (once one correct
validator participates, all do within a tolerance).

(C-none), (T-punctual) and (L-rotation) are Coda's premises and reach
Quantum Chorus only through `FbAdmissible`; (T-bounded) and the named
rotation window only through `FbBoundedAdmissible`.

## Time

The model orders time with Veil's `TotalOrder`. Here `time` is a linear
order, and the model is instantiated with the order it induces
(`open scoped QuantumCadence.Timed`, the bridge of
[Timed.lean](../Timed.lean)), so that a guard `time_ord.le now t` *is*
`now ≤ t`. The premises that add times take `[AddCommMonoid time]`; the
claims add `[IsOrderedCancelAddMonoid time]`.

## What this file does not do

Prove anything about the protocol. Its theorems are about its own
definitions: the label classes are decidable and every label in them has an
actor, every run satisfies (L-finite), and the fallback consensus is a
component of the model (`fbComponent`). -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed

/-! ## The two label classes -/

section Labels

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}

set_option hygiene false in
/-- A label of Quantum Chorus: the action that fired, with its parameters. -/
local notation "QLabel" => QChorus.Label node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- **The rule actions** (the eager class of Design §7.1): the eighteen
actions of Algorithm 1 (`alg:qv1`) that a correct validator takes "as soon as
its condition holds". Written out action by action; an action not listed
here is not a rule action. The inputs `participate`, `propose` and `decline`
are not: their caller decides when they happen. -/
def IsRule : QLabel → Prop
  | .vote .. => True
  | .entry_fast .. => True
  | .entry_fb_root .. => True
  | .entry_fb_bot .. => True
  | .pathvote .. => True
  | .speculate .. => True
  | .note_fast .. => True
  | .fast_finalize .. => True
  | .accept_fast .. => True
  | .accept_fb .. => True
  | .fix_clean .. => True
  | .adopt_fast .. => True
  | .adopt_fb_root .. => True
  | .adopt_fb_bot .. => True
  | .fb_input .. => True
  | .fallback_finalize .. => True
  | .echo_finalize .. => True
  | .halt .. => True
  | _ => False

/-- **The receptions**: the four actions by which a validator receives a
message (Design §3.2, rule L2). Written out action by action; an action not
listed here is not a reception. -/
def IsReception : QLabel → Prop
  | .recv_chunk .. => True
  | .recv_vote .. => True
  | .recv_pathvote .. => True
  | .recv_finalized .. => True
  | _ => False

/-- The validator whose action a label is, if any: the first parameter of
every handler. The environment's `tick` and the fallback consensus's
internal step `fb_step` belong to no validator. -/
def Label.actor : QLabel → Option node
  | .tick _ => none
  | .fb_step _ => none
  | .participate i => some i
  | .propose i _ _ => some i
  | .recv_chunk i _ _ => some i
  | .vote i _ => some i
  | .decline i _ => some i
  | .recv_vote i _ _ => some i
  | .entry_fast i _ _ => some i
  | .entry_fb_root i _ _ => some i
  | .entry_fb_bot i _ => some i
  | .pathvote i _ => some i
  | .speculate i _ => some i
  | .recv_pathvote i _ _ => some i
  | .note_fast i _ _ => some i
  | .fast_finalize i _ => some i
  | .accept_fast i _ _ _ => some i
  | .accept_fb i _ _ _ => some i
  | .fix_clean i _ _ => some i
  | .adopt_fast i _ _ _ => some i
  | .adopt_fb_root i _ _ => some i
  | .adopt_fb_bot i _ => some i
  | .fb_input i _ => some i
  | .fallback_finalize i _ _ => some i
  | .recv_finalized i _ _ => some i
  | .echo_finalize i _ => some i
  | .halt i _ => some i

/-- `i`'s fallback-entry step for some proposer (Algorithm 1, line 51
(`ln:qv:decode`)): the label `entry_fb_root i p v` or `entry_fb_bot i p`. The
steps at which `i` reads its held votes once `D + Δ` has come. -/
def IsFallbackEntryOf (i : node) : QLabel → Prop
  | .entry_fb_root j _ _ => j = i
  | .entry_fb_bot j _ => j = i
  | _ => False

instance instDecidableIsRule : DecidablePred (IsRule (node := node) (nodeset := nodeset)
    (proposer := proposer) (val := val) (vvec := vvec) (pvec := pvec) (fmb := fmb)
    (entry := entry) (mb := mb) (time := time) (fbstate := fbstate)) :=
  fun l => by cases l <;> unfold IsRule <;> infer_instance

instance instDecidableIsReception : DecidablePred (IsReception (node := node)
    (nodeset := nodeset) (proposer := proposer) (val := val) (vvec := vvec) (pvec := pvec)
    (fmb := fmb) (entry := entry) (mb := mb) (time := time) (fbstate := fbstate)) :=
  fun l => by cases l <;> unfold IsReception <;> infer_instance

/-- Every rule action is some validator's. -/
theorem IsRule.actor_isSome {l : QLabel} (h : IsRule l) : ∃ i, l.actor = some i := by
  cases l <;> simp_all [IsRule, Label.actor]

/-- Every reception is some validator's. -/
theorem IsReception.actor_isSome {l : QLabel} (h : IsReception l) : ∃ i, l.actor = some i := by
  cases l <;> simp_all [IsReception, Label.actor]

/-- No label is both a rule action and a reception. -/
theorem not_isRule_and_isReception (l : QLabel) : ¬ (IsRule l ∧ IsReception l) := by
  cases l <;> simp [IsRule, IsReception]

end Labels

/-! ## What a state says -/

section States

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

/-- Validator `i` is **correct**: not Byzantine. -/
abbrev Correct [nset : ByzNodeSet node nodeset] (i : node) : Prop := ¬ nset.is_byz i = true

/-- `i` participates in the slot (it has started running the slot
consensus). -/
abbrev Participating (st : QState) (i : node) : Prop := st.local_participating i = true

/-- `i` has declined the slot ([FixedSchedule.md](../../docs/FixedSchedule.md)
§2.2): it had not started participating when the deadline passed, and voted
`⊥` for every proposer. -/
abbrev Declined (st : QState) (i : node) : Prop := st.local_declined i = true

/-- `i` is **active** in the slot: it participates or has declined
([FixedSchedule.md](../../docs/FixedSchedule.md) §2). -/
abbrev Active (st : QState) (i : node) : Prop := Participating st i ∨ Declined st i

/-- `i` has halted (Algorithm 1, line 76 (`ln:qv:halt`)). -/
abbrev Halted (st : QState) (i : node) : Prop := st.local_halted i = true

/-- `i` holds a chunk of proposer `p` under the root `v` (`chunk_i[p]`). -/
abbrev HoldsChunk (st : QState) (i : node) (p : proposer) (v : val) : Prop :=
  st.rcv_chunk i p v = true

/-- `i` holds the `Vote` of `s`, with entry vector `e` (in `votes_i`). -/
abbrev HoldsVote (st : QState) (i s : node) (e : vvec) : Prop := st.rcv_vote i s e = true

/-- `i` holds the `PathVote` of `s`, with entry vector `f` (in
`pathVotes_i`). -/
abbrev HoldsPathVote (st : QState) (i s : node) (f : pvec) : Prop :=
  st.rcv_pathvote i s f = true

/-- `i` holds `⟨Finalized, x⟩` from `s`. -/
abbrev HoldsFinalized (st : QState) (i s : node) (x : fmb) : Prop :=
  st.rcv_finalized i s x = true

/-- Proposer `p` has sent validator `r` its chunk under root `v` (Algorithm 1,
line 36 (`ln:qv:disseminate`)). -/
abbrev SentChunk (st : QState) (p : proposer) (r : node) (v : val) : Prop :=
  st.msg_chunk p r v = true

/-- `s` has broadcast its `Vote` with entry vector `e` (Algorithm 1, line 46
(`ln:qv:vote`)). -/
abbrev SentVote (st : QState) (s : node) (e : vvec) : Prop := st.msg_vote s e = true

/-- `s` has broadcast its `PathVote` with entry vector `f` (Algorithm 1,
line 58 (`ln:qv:pathvote`)). -/
abbrev SentPathVote (st : QState) (s : node) (f : pvec) : Prop := st.msg_pathvote s f = true

/-- `s` has broadcast `⟨Finalized, x⟩`. -/
abbrev SentFinalized (st : QState) (s : node) (x : fmb) : Prop := st.msg_finalized s x = true

/-- `i` has finalized the meta-block `x`. -/
abbrev FinalizedAs (st : QState) (i : node) (x : fmb) : Prop := st.local_finalized i x = true

/-- `i` has finalized (some meta-block). -/
abbrev HasFinalized (st : QState) (i : node) : Prop := ∃ x, FinalizedAs st i x

/-- `i` has speculatively finalized the meta-block `x` (Algorithm 1, line 62
(`ln:qv:speculate`)). -/
abbrev SpecFinalized (st : QState) (i : node) (x : fmb) : Prop := st.local_spec i x = true

/-- The model's clock `now`. -/
abbrev Now (st : QState) : time := st.now

/-- The state of the fallback consensus, held abstractly. -/
abbrev fbPart (st : QState) : fbstate := st.fb_st

end States

/-! ## Timed runs -/

section Runs

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time]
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

/-- **A timed run of Quantum Chorus** at the configuration `th`: the object
every premise and claim is about. At each index `n` it has a state
`r.at' n`, the label `r.lbl n` of the action that fired from it, and a clock
reading `r.clk n`; the clock never runs backwards and passes every time; the
run has a global stabilisation time `r.gst`. -/
abbrev QRun (th : QTheory) := TLRun QSys th time

variable {th : QTheory}

/-! ### What a run says, by a time -/

/-- `i` participates by time `S`: at some step whose clock reads at most `S`. -/
def ParticipatesBy (r : QRun th) (i : node) (S : time) : Prop :=
  ∃ n, r.clk n ≤ S ∧ Participating (r.at' n) i

/-- `i` is active by time `S`: at some step whose clock reads at most `S`, it
participates or has declined. -/
def ActiveBy (r : QRun th) (i : node) (S : time) : Prop :=
  ∃ n, r.clk n ≤ S ∧ Active (r.at' n) i

/-- `i` has declined by time `S`: at some step whose clock reads at most `S`,
it has declined ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2). -/
def DeclinedBy (r : QRun th) (i : node) (S : time) : Prop :=
  ∃ n, r.clk n ≤ S ∧ Declined (r.at' n) i

/-- `i` has halted by time `H`. -/
def HaltedBy (r : QRun th) (i : node) (H : time) : Prop :=
  ∃ n, r.clk n ≤ H ∧ Halted (r.at' n) i

/-- `i` has finalized by time `T`. -/
def FinalizedBy (r : QRun th) (i : node) (T : time) : Prop :=
  ∃ n, r.clk n ≤ T ∧ HasFinalized (r.at' n) i

/-- `i` has finalized the **empty meta-block**, `⊥` at every proposer, by
time `T`. -/
def FinalizedEmptyBy (r : QRun th) (i : node) (T : time) : Prop :=
  ∃ n x, r.clk n ≤ T ∧ FinalizedAs (r.at' n) i x ∧ ∀ p, th.fent x p = th.bot

/-- **No correct validator participates before time `u`**: at no step whose
clock reads less than `u`. -/
def NoneParticipatesBefore (r : QRun th) (u : time) : Prop :=
  ∀ n i, Correct i → r.clk n < u → ¬ Participating (r.at' n) i

/-- **Every correct validator participates** at some point of the run ("every
correct validator starts participating in the slot", Lemma 4
(`lem:qv:termination`)). -/
def AllParticipate (r : QRun th) : Prop :=
  ∀ i, Correct i → ∃ n, Participating (r.at' n) i

/-! ### (N-delivery) -/

/-- **A delivery step**: index `n` is at or after `N`, its clock lies in the
window `[max(τ, GST), max(τ, GST) + Δ]` with `τ` the clock at `N`, and at `n`
the recipient holds the message (`held`) or its receive action for it
(`recv`) is disabled. -/
def DeliveryStep (Δ : time) [Add time] (r : QRun th) (N : Nat) (held : QState → Prop) (recv : QLabel)
    (n : Nat) : Prop :=
  N ≤ n ∧ r.ref N ≤ r.clk n ∧ r.clk n ≤ r.ref N + Δ ∧
    (held (r.at' n) ∨ ¬ Enabled QSys th (r.at' n) recv)

/-- **A vote not owed to a recipient that does not participate**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.1): at the state `st`,
`i` does not participate, and the vote `e` has a positive entry (a root,
not `⊥`, for some proposer). A validator that has only declined reads, in
its allowed steps, only the votes of the empty outcome; an implementation
may drop the others until it participates. -/
def VoteNotOwed (th : QTheory) (st : QState) (i : node) (e : vvec) : Prop :=
  ¬ Participating st i ∧ ∃ p, th.vent e p ≠ th.bot

/-- **A path vote not owed to a recipient that does not participate**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.1): at the state `st`,
`i` does not participate, and the path vote `f` has an entry that is not
fast for `⊥`. -/
def PathVoteNotOwed (th : QTheory) (st : QState) (i : node) (f : pvec) : Prop :=
  ¬ Participating st i ∧ ∃ p, ¬ (th.pfast f p = true ∧ th.pval f p = th.bot)

/-- **(N-delivery)** — "After GST, message delays are bounded by the known
`Δ`: for every time `τ`, a message of a correct validator that remains alive
throughout `[τ, max(τ, GST) + Δ]` is received by every correct recipient
during `[max(τ, GST), max(τ, GST) + Δ]`" (Section 3 (`sec:model`)).

For each of the four messages: if a correct validator has sent it by the
step `N` (whose clock is `τ`), and the recipient is correct, then there is a
step in the window `[max(τ, GST), max(τ, GST) + Δ]`, at or after `N`, at
which the recipient holds the message or its receive action for it is
disabled. A message of Algorithm 1 is alive from its send on: "Algorithm 1
never abandons a broadcast or a point-to-point send, also not when the
validator halts, so all its messages are forever-alive" (Section 4.1
(`sec:qv:description`)). The disjunct "disabled" is the paper's "received",
for a recipient that does not keep the message at that time (it is not
active yet, has halted, already holds one from that sender, or, for a chunk,
it does not participate or time has passed `D`): "A validator keeps no
message of the slot that arrives before it starts participating" (Section 4.1
(`sec:qv:description`)), read as "before it participates or declines"
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2). A chunk goes to the one recipient it is addressed
to; the other three messages are broadcasts.

For votes and path votes the premise is the weaker form of
[FixedSchedule.md](../../docs/FixedSchedule.md) §5.1: the step may also be
one at which the recipient does not participate and the message is one a
validator that has only declined does not read (`VoteNotOwed`,
`PathVoteNotOwed`). So a validator that has only declined is owed the votes
with every entry `⊥`, the path votes with every entry fast for `⊥`, and
every `Finalized` message; a participant is owed everything, counted from
every time `τ` and so again from the time it starts participating. The
paper's validator keeps no message that arrives before it participates
and relies on retransmission; this form holds of an implementation that
drops the other votes and path votes of a declined slot as well as of one
that keeps everything. -/
structure NDelivery [Add time] (Δ : time) (r : QRun th) : Prop where
  /-- A chunk a correct proposer sent to a correct validator. -/
  chunk : ∀ N p i v, Correct (th.pnode p) → Correct i → SentChunk (r.at' N) p i v →
    ∃ n, DeliveryStep Δ r N (fun st => HoldsChunk st i p v) (.recv_chunk i p v) n
  /-- A correct validator's `Vote`. -/
  vote : ∀ N s e i, Correct s → Correct i → SentVote (r.at' N) s e →
    ∃ n, DeliveryStep Δ r N (fun st => HoldsVote st i s e ∨ VoteNotOwed th st i e)
      (.recv_vote i s e) n
  /-- A correct validator's `PathVote`. -/
  pathvote : ∀ N s f i, Correct s → Correct i → SentPathVote (r.at' N) s f →
    ∃ n, DeliveryStep Δ r N (fun st => HoldsPathVote st i s f ∨ PathVoteNotOwed th st i f)
      (.recv_pathvote i s f) n
  /-- A correct validator's `⟨Finalized, x⟩`. -/
  finalized : ∀ N s x i, Correct s → Correct i → SentFinalized (r.at' N) s x →
    ∃ n, DeliveryStep Δ r N (fun st => HoldsFinalized st i s x) (.recv_finalized i s x) n

/-! ### (L-eager) -/

/-- **(L-eager)** — "Every rule fires as soon as its condition holds, and a
handler runs to completion before the next one starts" (Section 4.1
(`sec:qv:description`)); "Local computation is instantaneous" (Section 3
(`sec:model`)); and "all correct validators are continuously online from GST
onward" (Section 3 (`sec:model`)).

At a step from which a rule action (`IsRule`) of a correct validator is
enabled — for some choice of its parameters — the clock does not move to a
time after GST: before GST it may advance up to GST, and from GST on it
stands still until no rule action of a correct validator is enabled. Before
GST nothing else is promised, since a correct validator may be crashed. The
premise is satisfiable only because every rule action disables itself
(`QChorus.EagerFiresOnceClaim`, [Claims.lean](Claims.lean)). -/
def LEager (r : QRun th) : Prop :=
  ∀ n, (∃ i l, Correct i ∧ IsRule l ∧ l.actor = some i ∧ Enabled QSys th (r.at' n) l) →
    r.clk n < r.clk (n + 1) → r.clk (n + 1) ≤ r.gst

/-! ### (L-instant) -/

/-- **(L-instant)** — no sentence of the paper: its tacit assumption that a
message delivered at an instant is handled before a rule that time reaching
that instant triggers ([Status.md](../../docs/Status.md), finding P1). The
proofs of Lemma 3 (`lem:qv:censorship`) and Lemma 7 (`lem:qv:acc-half`) need
it: "the delay bound of Section 3 delivers the chunk during `[D − Δ, D]`, and
the validator records it" and "by time `D + Δ`, `p_w` has received the
`Vote`s of all `n − t` correct validators".

For a chunk a correct proposer sent to a correct validator `i` by the step
`N` (clock `τ`): there is a delivery step of (N-delivery) for it that comes
no later than every step at which `i` casts its vote at a time
`max(τ, GST) + Δ` or later. For a correct validator's vote and a correct
recipient `i`: there is a delivery step for it that comes no later than
every step at which `i` computes a fallback entry (`IsFallbackEntryOf`) at a
time `max(τ, GST) + Δ` or later. "No later" is on the index: at the same
clock reading, the delivery comes first. -/
structure LInstant [Add time] (Δ : time) (r : QRun th) : Prop where
  /-- A chunk delivered by `max(τ, GST) + Δ` counts for the vote. -/
  chunk_before_vote : ∀ N p i v, Correct (th.pnode p) → Correct i → SentChunk (r.at' N) p i v →
    ∃ n, DeliveryStep Δ r N (fun st => HoldsChunk st i p v) (.recv_chunk i p v) n ∧
      ∀ m e, r.lbl m = .vote i e → r.ref N + Δ ≤ r.clk m → n ≤ m
  /-- A vote delivered by `max(τ, GST) + Δ` counts for the fallback
  entries. -/
  vote_before_entry : ∀ N s e i, Correct s → Correct i → SentVote (r.at' N) s e →
    ∃ n, DeliveryStep Δ r N (fun st => HoldsVote st i s e) (.recv_vote i s e) n ∧
      ∀ m, IsFallbackEntryOf i (r.lbl m) → r.ref N + Δ ≤ r.clk m → n ≤ m

/-! ### (L-finite) -/

/-- **(L-finite)** — "each validator executes only finitely many handlers in
any finite time interval" (Section 3 (`sec:model`)): time diverges, so only
finitely many steps of the run lie before any time. -/
def LFinite (r : QRun th) : Prop :=
  ∀ t, ∃ n, t ≤ r.clk n

/-- **Every run satisfies (L-finite)**: it is a field of the run type
(`TLRun.clk_unbounded`). So no claim lists it. -/
theorem lFinite (r : QRun th) : LFinite r := r.clk_unbounded

/-! ### (S-clock) -/

/-- **(S-clock)** — "As in Cadence, validators have synchronized clocks"
(Section 3 (`sec:model`)); "upon time reaches `D`" (Algorithm 1, line 46
(`ln:qv:vote`)).

The run's clock is the model's `now` at every step, and no step moves the
clock from before one of the three deadlines `D`, `D + Δ`, `D + 2Δ`
(`t_dead`, `t_path`, `t_adopt`) to after it: the clock stops at each, so the
rules that time reaching a deadline triggers fire at that time. -/
structure SClock (r : QRun th) : Prop where
  /-- One clock: the run's clock is the model's `now`. -/
  clock_is_now : ∀ n, r.clk n = Now (r.at' n)
  /-- The clock stops at each deadline. -/
  stops_at_deadlines : ∀ n d, (d = th.t_dead ∨ d = th.t_path ∨ d = th.t_adopt) →
    r.clk n < d → r.clk (n + 1) ≤ d

/-! ### (S-config) and (S-timely) -/

/-- **(S-config)** — Step 3 forms the path vote "once `2f+1` valid votes have
been received and time has reached `D + Δ`", and Step 5 adopts "once (1)
time has reached `D + 2Δ`" (Section 4.1 (`sec:qv:description`)): the model's
`t_path` is `D + Δ` and its `t_adopt` is `D + 2Δ`. A property of the
configuration; the model itself does no arithmetic. -/
def SConfig [AddCommMonoid time] (th : QTheory) (Δ : time) : Prop :=
  th.t_path = th.t_dead + Δ ∧ th.t_adopt = th.t_dead + 2 • Δ

/-- **(S-timely)**, the slot is timely — "Each slot of Quantum Cadence has a
deadline `D`, and we call `D − Δ` the slot's starting time. … We call a slot
timely if its starting time `D − Δ` is at least GST and every correct
validator starts participating in it by `D − Δ`" (Section 3 (`sec:model`)).

The starting time `s` is the time with `s + Δ = D`. -/
def STimely [Add time] (Δ : time) (r : QRun th) : Prop :=
  ∃ s, s + Δ = th.t_dead ∧ r.gst ≤ s ∧ ∀ i, Correct i → ParticipatesBy r i s

/-! ### Caller conditions

Not premises about the environment: antecedents of a claim in rely form,
which the protocol that runs a slot discharges when it composes Quantum
Chorus in ([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2). -/

/-- **No start before `D − Δ`** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§5.2) — a correct validator that participates at time `u` has `D ≤ u + Δ`:
the slot's starting time `D − Δ` is not after `u`. The caller discharges it
from its rule of opening a slot no earlier than its starting time. -/
def NoEarlyStart [Add time] (Δ : time) (r : QRun th) : Prop :=
  ∀ n i, Correct i → Participating (r.at' n) i → th.t_dead ≤ r.clk n + Δ

/-- **Punctual activity** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§5.2, (G-decline)) — every correct validator is active (participates or has
declined) by `max(GST, D)`. The caller discharges it from declining a slot
it has not opened when the slot's deadline passes. -/
def PunctualActivity (r : QRun th) : Prop :=
  ∀ i, Correct i → ActiveBy r i (max r.gst th.t_dead)

/-- **Synchronized participation at tolerance `d`**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2) — once a correct
validator participates at time `u`, every correct validator participates by
`max(u, GST) + d`. The caller discharges it from the totality of its
openings of the slot. -/
def SyncParticipationWithin [Add time] (d : time) (r : QRun th) : Prop :=
  ∀ n i, Correct i → Participating (r.at' n) i →
    ∀ j, Correct j → ParticipatesBy r j (max (r.clk n) r.gst + d)

end Runs

/-! ## Conditions on the configuration

None of these is a premise about runs. Each is a property of the
configuration — the vectors, the fallback consensus, the quorum system —
that the abstract model cannot state and that is true at the concrete
instance. -/

section Configuration

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [nset : ByzNodeSet node nodeset]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- **The vectors the handlers build exist**: for every choice of one value
per proposer there is a vote entry vector, a finalized meta-block and a
fallback-consensus meta-block of `ofVal` values with exactly those entries,
and for every choice of a flag and a value per proposer a path-vote entry
vector. The model's `vote`, `pathvote`, `speculate`, `fast_finalize`,
`fallback_finalize` and `fb_input` take the vector they send, finalize or
input as a parameter, and are enabled only for a vector with the entries the
paper's handler computes; without these, a handler of the paper could be
disabled in the model. They are not first-order, so the model does not state
them; they are a hypothesis of the claims (Design §7.1), and at the concrete
instance, where the vectors are functions, each holds by computation
(`System.vectorsExist`). -/
structure VectorsExist (th : QTheory) : Prop where
  /-- Every choice of a value per proposer is a vote's entry vector. -/
  vote_vectors : ∀ g : proposer → val, ∃ e, ∀ p, th.vent e p = g p
  /-- Every choice of a flag and a value per proposer is a path vote's entry
  vector. -/
  pathvote_vectors : ∀ (g : proposer → Bool) (h : proposer → val),
    ∃ f, ∀ p, th.pfast f p = g p ∧ th.pval f p = h p
  /-- Every choice of a value per proposer is a finalized meta-block. -/
  finalized_vectors : ∀ g : proposer → val, ∃ x, ∀ p, th.fent x p = g p
  /-- Every choice of a value per proposer is, through `ofVal`, a meta-block
  of the fallback consensus. -/
  input_vectors : ∀ g : proposer → val, ∃ a, ∀ p, fb.ent a p = th.ofVal (g p)

/-- **The fallback consensus accepts its two inputs** (Design §4.2,
`input_enabled` and `stop_enabled`): in a reachable state of the fallback
consensus, a correct party that has not stopped and has input nothing yet
can input any meta-block, and a correct party that has not stopped can stop.
Quantum Chorus gives its inputs through the contract's relations (`fb_input`
"inputs `a` to the fallback consensus", Algorithm 1, line 70
(`ln:qv:input`); `halt` stops its part), so each of the two handlers is
enabled only where the fallback consensus accepts the input. It is a
hypothesis of the claims and not a field of the contract's timed level,
because two claims that need its stop half take no timed instance (Design
§4.2); for Coda it is proven (`System.fbAcceptsInputs`). -/
def FbAcceptsInputs : Prop :=
  (∀ st p x, fb.reachable st → ¬ nset.is_byz p = true → ¬ fb.stopped st p →
    (∀ y, ¬ fb.hasInput st p y) → ∃ st', fb.input st p x st') ∧
  (∀ st p, fb.reachable st → ¬ nset.is_byz p = true → ¬ fb.stopped st p →
    ∃ st', fb.stop st p st')

/-- **The correct validators form a supermajority**: some supermajority has
only correct members. With `n ≥ 3f+1` validators and at most `f` Byzantine
there are `n − f ≥ 2f+1` correct ones, but the intersection axioms of
`ByzNodeSet` do not say so, and a liveness argument needs it: progress may
rest on correct validators' messages only. Proven, not assumed, at the
concrete family (`byzNodeSetFinGen_honest`, [ByzQuorum.lean](../ByzQuorum.lean)). -/
def CorrectQuorumExists : Prop :=
  ∃ q, nset.supermajority q ∧ ∀ a, nset.member a q = true → ¬ nset.is_byz a = true

/-- **At most `⌊f/2⌋` validators are Byzantine** (Lemma 7
(`lem:qv:acc-half`): "Suppose … that at most `⌊f/2⌋` validators are
Byzantine"). `f / 2` is natural-number division, `⌊f/2⌋`. -/
def FewFaults [Fintype node] (f : Nat) : Prop :=
  (Finset.univ.filter (fun a => nset.is_byz a = true)).card ≤ f / 2

end Configuration

/-! ## The fallback consensus, as a component of Quantum Chorus -/

section Component

open Classical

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

variable {th : QTheory} {st st' : QState}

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
/-- The fallback consensus's internal step moves its state by one of the
contract's internal steps. -/
theorem fb_step_fb {n : fbstate} (htr : (QSys).tr th st (.fb_step n) st') :
    fb.step st.fb_st st'.fb_st := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  assumption

set_option maxHeartbeats 2000000 in
/-- `fb_input i a` gives the fallback consensus the input "`i` inputs `a`". -/
theorem fb_input_fb {i : node} {a : mb} (htr : (QSys).tr th st (.fb_input i a) st') :
    fb.input st.fb_st i a st'.fb_st := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  assumption

set_option maxHeartbeats 2000000 in
/-- `halt i x` gives the fallback consensus the input "`i` stops". -/
theorem halt_fb {i : node} {x : fmb} (htr : (QSys).tr th st (.halt i x) st') :
    fb.stop st.fb_st i st'.fb_st := by
  qchorus_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  qchorus_field_simp
  split at htr <;> (obtain ⟨n, hn, rfl⟩ := htr; exact hn)

set_option maxHeartbeats 2000000 in
/-- The fallback consensus starts in one of its initial states. -/
theorem fb_init_fb (ha : (QSys).assumptions th) (hi : (QSys).init th st) : fb.init st.fb_st := by
  simp only [QChorus.relationalTransitionSystem, QChorus.Init, QChorus.initializer.ext.tr] at hi
  obtain ⟨_, rfl⟩ := hi
  exact ha.1

/-- The labels of Quantum Chorus that move the fallback consensus: its
internal step and the two inputs Quantum Chorus gives it. -/
def FbLabel : QLabel → Prop
  | .fb_step _ => True
  | .fb_input .. => True
  | .halt .. => True
  | _ => False

/-- **The fallback consensus is a component of Quantum Chorus**: its state is
`fb_st`; `fb_step`, `fb_input` and `halt` move it by transitions of its
contract (`step`, `input`, `stop`), and every other action leaves it alone.
The part the premise `FbAdmissible` speaks of, through the stutter lift of
[PartProjection.lean](../PartProjection.lean). -/
noncomputable def fbComponent (th : QTheory) :
    Component QSys th (contractRTS fb.toTransitionSystemSafety) () where
  proj st := st.fb_st
  isSub := FbLabel
  init s ha hi := ⟨trivial, fb_init_fb ha hi⟩
  frame s l s' htr hl := by
    cases l with
    | tick => exact QChorus.tick.frame_fb_st htr
    | fb_step => exact absurd trivial hl
    | participate => exact QChorus.participate.frame_fb_st htr
    | propose => exact QChorus.propose.frame_fb_st htr
    | recv_chunk => exact QChorus.recv_chunk.frame_fb_st htr
    | vote => exact QChorus.vote.frame_fb_st htr
    | decline => exact QChorus.decline.frame_fb_st htr
    | recv_vote => exact QChorus.recv_vote.frame_fb_st htr
    | entry_fast => exact QChorus.entry_fast.frame_fb_st htr
    | entry_fb_root => exact QChorus.entry_fb_root.frame_fb_st htr
    | entry_fb_bot => exact QChorus.entry_fb_bot.frame_fb_st htr
    | pathvote => exact QChorus.pathvote.frame_fb_st htr
    | speculate => exact QChorus.speculate.frame_fb_st htr
    | recv_pathvote => exact QChorus.recv_pathvote.frame_fb_st htr
    | note_fast => exact QChorus.note_fast.frame_fb_st htr
    | fast_finalize => exact QChorus.fast_finalize.frame_fb_st htr
    | accept_fast => exact QChorus.accept_fast.frame_fb_st htr
    | accept_fb => exact QChorus.accept_fb.frame_fb_st htr
    | fix_clean => exact QChorus.fix_clean.frame_fb_st htr
    | adopt_fast => exact QChorus.adopt_fast.frame_fb_st htr
    | adopt_fb_root => exact QChorus.adopt_fb_root.frame_fb_st htr
    | adopt_fb_bot => exact QChorus.adopt_fb_bot.frame_fb_st htr
    | fb_input => exact absurd trivial hl
    | fallback_finalize => exact QChorus.fallback_finalize.frame_fb_st htr
    | recv_finalized => exact QChorus.recv_finalized.frame_fb_st htr
    | echo_finalize => exact QChorus.echo_finalize.frame_fb_st htr
    | halt => exact absurd trivial hl
  step s l s' htr hl := by
    cases l with
    | fb_step n => exact ⟨(), fb.step_trans _ _ (fb_step_fb htr)⟩
    | fb_input i a => exact ⟨(), fb.input_trans _ _ _ _ (fb_input_fb htr)⟩
    | halt i x => exact ⟨(), fb.stop_trans _ _ _ (halt_fb htr)⟩
    | _ => exact absurd hl id

end Component

/-! ## The fallback consensus meets its contract -/

section Premise

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]
  {th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate}

/-- **The fallback consensus meets its contract** — once a correct validator
has input to it, the fallback consensus's part of the run is admissible for
its contract.

The part's run is the stutter lift of
[PartProjection.lean](../PartProjection.lean): the run's states read at
`fb_st`, its clock and its GST, with every step that is a transition of the
fallback contract — a real step, or a stutter its `trans` allows — counted
as one of the part's. `T.Admissible` is the contract's own field
(`FallbackConsensusTemporal`, [Interfaces.lean](../Interfaces.lean)): what an
implementation promises its timed properties under (for Coda: Design §7.1
over Coda's labels). It is restated nowhere, so the fallback's timing model
reaches Quantum Chorus only through `T`. The guard asks nothing of a run in
which no correct validator inputs: every use of a field of `T` has a correct
input. -/
def FbAdmissible {Δ : time}
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ)
    (r : QRun th) : Prop :=
  (∃ n i a, Correct i ∧ fb.hasInput (fbPart (r.at' n)) i a) →
    ∃ p : (stutterComp (fbComponent th)).Projection (liftRun (fbComponent th) r).toLRun,
      T.Admissible (partRun p)

/-- **The fallback consensus's part of the run is admissible for the bound**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2, §6) — once a correct
validator has input to it, the fallback consensus's part of the run (the
stutter lift of `FbAdmissible`) is in `Adm`, the runs under which the
fallback consensus promises to decide within its latency constant
(`FallbackConsensusSafety.BoundedDecision`,
[Interfaces.lean](../Interfaces.lean)). `Adm` is the implementation's own
predicate; for Coda it is admissibility with (T-bounded) and a named
rotation window. -/
def FbBoundedAdmissible (Adm : TimedRun fbstate time fb.init fb.trans → Prop)
    (r : QRun th) : Prop :=
  (∃ n i a, Correct i ∧ fb.hasInput (fbPart (r.at' n)) i a) →
    ∃ p : (stutterComp (fbComponent th)).Projection (liftRun (fbComponent th) r).toLRun,
      Adm (partRun p)

end Premise

end QChorus

/-! ## The pinned trust base

Definitions, and a few lemmas about them; the component's facts rest on the
standard trio and nothing else. -/

/--
info: 'QChorus.fbComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.fbComponent

/--
info: 'QChorus.lFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.lFinite
