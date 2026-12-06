/-
A chapter of the guide. The safety results of the composed system, each after the definitions its statement uses.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "The safety claims" =>
%%%
file := "safety"
%%%

_Each safety result of Quantum Chorus running Coda as Lean states it, after the definitions its statement uses; no assumption about timing appears in this chapter._

A safety result has the form "in every reachable state, …". This chapter
first fixes what a state, a configuration and a reachable state are, then
the few words the statements use to read a state, and then gives the
results. All of them are in {src}`QuantumCadence/System.lean`.

# The setting

The statements are generic in six types: the validators `node`, sets of
validators `nodeset`, the proposers `proposer`, Merkle roots `root`,
`time`, and Coda's views `view`. A value for a proposer is a root or `⊥`,
written `Option root` with `none` for `⊥`, and the vectors of the paper
are functions on proposers:

{defn System.VoteVec}

{defn System.Block}

*The quorum system.* The paper counts: `2f + 1` validators, `f + 1`
validators, at most `f` Byzantine among `n = 3f + 1`. The models do not
count. They are stated over any quorum system `nset` of Veil's class
`ByzNodeSet`: a predicate `is_byz` on validators, a membership relation,
and two predicates on sets, `supermajority` for "at least `2f + 1`" and
`greater_than_third` for "at least `f + 1`", with the facts about them
that the proofs use:

{defn ByzNodeSet}

{defn QuantumCadence.ByzNodeSetCounting}

Every `n ≥ 3f + 1` with at most `f` Byzantine validators gives such a
system, with the thresholds `n − f` and `f + 1`. The last section of this
chapter states the results for exactly that system, where none of this
abstraction is left.

*The configuration* is what one execution fixes:

{defn System.Config}

{defn System.Config.Valid}

{defn System.LeaderSchedule}

The times `D + Δ` and `D + 2Δ` are fields of their own because the model
does no arithmetic; a safety result needs only their order. The two
accountability results add, as a hypothesis, that they are what their
names say.

*States and reachability.* A state of the composed system is a state of
the Quantum Chorus model whose fallback part is a state of the Coda model.
`rts c` is the transition system that Veil generates from the Quantum
Chorus model, with Coda's transition system in the place of the fallback
consensus ({chapter Modules}[chapter 5] shows that step):

{defn System.Reachable}

`reachable` is Veil's definition, and it is the expected one: a state is
reachable if it is an initial state at a configuration that meets the
model's assumptions, or if it follows a reachable state by one action.

{defn Veil.RelationalTransitionSystem.reachable}

The model's assumptions on the configuration are, at these types, exactly
`Config.Valid`, and they can be met:

{claim System.assumptions_iff}

{claim System.witness_reachable}

# Reading a state

{defn QChorus.Correct}

Each of the following reads one row of the state. The rows are declared in
the model with the pseudocode's variable they stand for
({chapter Models}[chapter 4]): `local_finalized i x` is "`finalized_i =
x`", `rcv_vote i s e` is "`i` holds the `Vote` of `s` with entry vector
`e`", `msg_vote s e` is "`s` has broadcast that `Vote`".

These definitions belong to the Quantum Chorus model and are written over
its generic types: `QState` is the model's state, `val` a value, `vvec` an
entry vector, `fmb` a meta-block. In the composed system `val` is
`Option root`, `vvec` is `VoteVec proposer root` and `fmb` is
`Block proposer root`.

{defn QChorus.FinalizedAs}

{defn QChorus.SpecFinalized}

{defn QChorus.HoldsVote}

{defn QChorus.HoldsChunk}

{defn QChorus.SentVote}

{defn QChorus.SentChunk}

"Holds" always means "has received and recorded". A validator records at
most one vote, one path vote, one `Finalized` message and one chunk per
sender, as the rules of {cite}`alg:qv1` read at most one.

# The results

Every statement below has the hypothesis `Reachable c st` and, besides it,
only the antecedent of the paper's sentence. The one exception is the run
form of the halting gadget, which is about an execution.

## Agreement

{claim System.agreement}

{claim System.finalize_once}

Together: in a reachable state there is at most one meta-block that any
correct validator has finalized. The statement covers all three ways to
finalize (fast path, fallback path, halting gadget), since `FinalizedAs`
reads the one record that all three write.

## Speculation

{cite}`lem:qv:speculation` says that if a correct validator speculatively
finalizes `x` and a correct validator finalizes a different block, then
the correct validators together hold a proof of misbehaviour. The theorem
is the contrapositive. The proof of misbehaviour is two different votes of
one validator, held by correct validators:

{defn System.NoConflictingVotes}

{claim System.speculation}

That the evidence can only name a Byzantine validator is the next result.

## Equivocation evidence never names a correct validator

{claim System.evidence_sound}

This covers the evidence that is an equivocation: two votes of one
validator, two chunks of one proposer. The accountability results of
{chapter Timed}[chapter 3] also conclude two kinds of evidence that are
not equivocations (a chunk together with negative votes; path votes with
fallback entries). Nothing is proven here about whom those name. Outside
a timely slot they can concern a correct proposer: before GST its chunks
may reach nobody in time.

## Proposal inclusion, the part without timing

The paper's proof of {cite}`lem:qv:censorship` has two parts: in a timely
slot every correct validator votes for the correct proposer's root; and if
they all do, the finalized block has that root. The second part holds in
every reachable state:

{claim System.inclusion_if_recorded}

The first part needs the timing premises and is in
{chapter Timed}[chapter 3], where the two are combined.

## Data availability

{claim System.finalized_available}

A set that `greater_than_third` accepts has a correct member, so some
correct validator voted for the root, which it does only when it holds a
valid chunk under it. Retrieval of the proposal from the chunks is outside
the protocol and outside this development, as in the paper.

## The halting gadget

A validator can finalize because others report that they did. The claim
is that every finalization goes back to one on the fast path or on the
fallback path. It is stated twice: over executions, and over what a
reachable state holds. An execution is a sequence of states from an
initial state, with the action taken at each step
({chapter Timed}[chapter 3] quotes `LRun`):

{defn System.Run}

{claim System.gadget_run}

In the two definitions that follow, `FastEntry st s p v` reads the row
"`s` has a fast entry for `v` at `p`" ({decl}`System.FastEntry`),
`checked` replaces a root that fails the encoding check by `⊥`
({decl}`System.checked`), `fbPart st` is Coda's state inside `st`,
`Coda.Decided` reads Coda's decision record, and `strip` replaces an
`ALLSAFE` entry by `⊥` ({decl}`System.strip`).

{defn System.FastBacked}

{defn System.FallbackBacked}

{claim System.gadget_backed}

## Send counts

Of {cite}`lem:qv:complexity`, the part that is about the protocol's
behaviour: each message is sent at most once. The lemma's signature count
is not formalized.

{claim System.one_vote}

{claim System.one_pathvote}

{claim System.one_finalized_msg}

{claim System.one_chunk}

# The same results at the paper's quorum system

The statements above are for any quorum system of the two classes. In
{src}`QuantumCadence/System/PaperSetting.lean` they are restated, by
instantiation and with nothing new proven, for the system the paper has in
mind: validators `Fin n` with `3f + 1 ≤ n`, any predicate `is_byz` on them
that holds of at most `f`, and sets of validators as duplicate-free lists.

{defn System.PaperSetting.quorums}

The bound `hbyz` that the quorum system takes is written over the list of
all validators. It says that at most `f` validators are Byzantine:

{claim System.PaperSetting.byz_bound_iff}

In the statements of that file, `Q` is this quorum system, and `Correct`,
`Reachable` and the other words are the definitions of this chapter at
`Q`. What the abstract words mean at `Q`:

{claim System.PaperSetting.correct_iff}

{claim System.PaperSetting.supermajority_iff}

{claim System.PaperSetting.greater_than_third_iff}

With these, agreement reads without any abstraction:

{claim System.PaperSetting.agreement}

The other results of this chapter and the timed results of the next are
there under the same names. Every statement gains one hypothesis, the
instance `NeZero n`, which follows from `3f + 1 ≤ n`
({decl}`System.PaperSetting.neZero`); Lean needs it to name a default
validator. The result for {cite}`lem:qv:acc-half` has, in place of its two
abstract counting hypotheses, `n = 3 * f + 1` and a bound of `f / 2` on the
number of Byzantine validators
({decl}`System.PaperSetting.accountability_half`).

# What these results do not assume

* Nothing about time. `now` is a row of the state that an action can
  advance; no safety result reads it.
* Nothing about the network. A message a correct validator sent may be
  received at any later step or never, in any order.
* Nothing about Byzantine validators except that there are few enough of
  them for the quorum system, and that they cannot make a correct
  validator hold a message attributed to a correct sender who did not send
  it. {chapter Models}[Chapter 4] shows where the models say this.
* Nothing about Coda beyond its model: the fallback part of the state
  moves by Coda's own actions.
