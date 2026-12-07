/-
A chapter of the guide. How the two Veil models are read against the paper's pseudocode.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "Reading the models" =>
%%%
file := "models"
%%%

_How to read the two models against the pseudocode: the notation, how the network and Byzantine validators are modelled, and where a model allows more than the paper._

Everything proven is proven about the models. This chapter is for checking
that the models are the paper's protocols. It takes the Quantum Chorus
model, {src}`QuantumCadence/QChorus.lean`, as the example; the Coda model,
{src}`QuantumCadence/Coda.lean`, is written the same way and its
differences are in the last section but two.

# What to read

In each model file, three parts are the model: the declarations of the
state, the actions, and the `safety` properties. The `invariant`
declarations that follow are lemmas of the proofs. They are checked like
everything else and can be skipped.

# The model explorer

The same three parts can be read in the {explorer "index"}[model explorer],
a set of pages that a script generates from the model files when this
guide is built: one page for {explorer "qchorus"}[Quantum Chorus], one for
{explorer "coda"}[Coda], and one each for the two models of the fixed
schedule, {explorer "gate"}[the gate] and {explorer "glue"}[the glue]
({chapter FixedSchedule}[chapter 6]). On the page of Quantum Chorus:

* {explorer "qchorus" "props"}[Properties]: each property with the rows it
  speaks of;
* {explorer "qchorus" "vocab"}[Vocabulary]: each row with the actions that
  set it, their conditions, and the actions that read it;
* {explorer "qchorus" "actions"}[Actions]: each action with its code, in
  which every name leads to its declaration, and with the lines of the
  pseudocode that its description cites;
* {explorer "qchorus" "map"}[Map]: which action can enable which, and
  through which row;
* {explorer "qchorus" "paper"}[Paper lines]: each labelled line of the
  pseudocode with the actions that cite it;
* {explorer "qchorus" "impl"}[Messages and storage]: what a validator
  sends, holds and stores;
* {explorer "qchorus" "runs"}[Runs]: the runs that the build finds for the
  model's reachability queries, step by step, each step with the code of
  its action and the change it makes to the state.

Everything there is either quoted from the model files or derived from
their text by the script, and marked as one or the other. Under each
quotation of a model command in this guide, the link "Explorer" leads to
the command's card.

# The state

The state is a collection of rows, each a relation that is true or false
of its arguments. The prefix of a row's name says whose it is:

* `msg_…`: a message a validator has sent. `msg_vote s e` says that `s`
  has broadcast a `Vote` with entry vector `e`.
* `rcv_…`: a message a validator holds. `rcv_vote i s e` says that `i`
  holds the vote of `s`.
* `local_…`: the rest of a validator's own state, such as
  `local_finalized i x`.
* `now` is global time, and `fb_st` the state of the fallback consensus.
* `aux_…`: history kept for the statements and the proofs. No action reads
  an auxiliary row, so they cannot influence what the protocol does.

{model "QuantumCadence/QChorus.lean" "relation msg_vote"}

{model "QuantumCadence/QChorus.lean" "relation rcv_vote"}

{model "QuantumCadence/QChorus.lean" "relation local_finalized"}

A row never becomes false again in the Quantum Chorus model: the paper's
validator keeps everything in persistent memory. Initially every row is
false.

# An action

{model "QuantumCadence/QChorus.lean" "action vote"}

This is Step 2 of the paper, "upon time reaches `D` or a chunk of every
proposer is held", for validator `i`. Read it as follows.

* The parameters, here `i` and `e`, are arbitrary. The action is a family
  of steps, one for each choice of parameters that meets the `require`
  lines.
* Each `require` line is a condition on the state before the step. A
  capital letter is universally quantified: `∀ E, ¬ msg_vote i E` says
  that `i` has not voted.
* An assignment changes one row at the given arguments, and nothing else
  changes.
* `¬ is_byz i` is in every action of a validator: the actions are the
  behaviour of correct validators.

The vector `e` is a parameter and the last `require` pins it down: for
each proposer it has the root of the chunk that `i` holds, or `⊥` if `i`
holds none. Vectors are an abstract type read through projections
(`vent e P`), because the proofs are found by a solver that works in
first-order logic.

What the notation means is not left to this explanation. For every rule
and every reception of both models, a theorem proven from the transition
system that Veil generated states when the action is enabled:

{claim QChorus.Liveness.enabled_vote_iff}

`Running st i` says that `i` is correct, participates and has not halted.
The effect of an action is visible in the same way in the witness runs of
{chapter Timed}[chapter 3], where each step between two explicitly given
states is proven to be a transition.

# The network and the Byzantine validators

{model "QuantumCadence/QChorus.lean" "action recv_vote"}

This one action is the whole model of the network and of the adversary for
votes, and the other message types have the same pattern.

* *A correct sender.* If `s` is correct, `i` can receive the vote only if
  `s` sent it (`msg_vote s e`). Messages are authenticated: nobody can
  make `i` hold a vote of a correct `s` that `s` did not send.
* *A Byzantine sender.* If `s` is Byzantine, `i` can receive any vote
  attributed to `s`, with any content, and different validators can
  receive different ones. Byzantine validators have no actions and no
  state of their own; this disjunct is all they do, and it is the most
  they could do.
* *The network.* Nothing forces a reception. A sent message can be
  received at any later step, by some recipients and not others, or never.
  The timed premises of {chapter Timed}[chapter 3] are what forces
  delivery, after GST.
* *One per sender.* `∀ E, ¬ rcv_vote i s E`: a validator records the
  first vote it receives from each sender, as the rules of the paper read
  at most one.

A Byzantine proposer is handled the same way in `recv_chunk`. The only
other use of `is_byz` in the actions is the line `¬ is_byz i` at the head
of each. How many validators can be Byzantine is a matter of the quorum
system ({chapter Safety}[chapter 2]).

# Time

{model "QuantumCadence/QChorus.lean" "action tick"}

Time is a row that only moves forward. Actions that wait for a deadline
require that `now` has reached it. The model does not say how fast time
passes or that anything happens in time; the premises about runs do.

# Per-proposer steps

Where the paper computes one thing per proposer inside a handler, the
model takes one step per proposer and records the result, and the
handler's remaining step requires the record for every proposer. The path
vote is the example: `entry_fast`, `entry_fb_root` and `entry_fb_bot`
compute the entry for one proposer each, and `pathvote` requires an entry
for all of them. This splits a handler into several steps, between which
other steps can happen, so the model has more interleavings than the
pseudocode. Every proof holds for all of them.

# From the pseudocode to the actions

:::table +header
*
  * {cite}`alg:qv1`
  * Actions
*
  * Step 1, dissemination
  * `participate`, `propose`, `recv_chunk`
*
  * Step 2, the vote
  * `vote`, `recv_vote`
*
  * Step 3, the path vote and speculation
  * `entry_fast`, `entry_fb_root`, `entry_fb_bot`, `pathvote`, `speculate`, `recv_pathvote`
*
  * The fast path
  * `note_fast`, `fast_finalize`
*
  * Step 4, acceptance and clean sets
  * `accept_fast`, `accept_fb`, `fix_clean`
*
  * Step 5, adoption and input
  * `adopt_fast`, `adopt_fb_root`, `adopt_fb_bot`, `fb_input`
*
  * Step 6 and the halting gadget
  * `fallback_finalize`, `recv_finalized`, `echo_finalize`, `halt`
*
  * Declining, not in {cite}`alg:qv1` (the fixed schedule)
  * `decline`
*
  * Environment
  * `tick`, `fb_step`
:::

Each action's description cites its lines. A line-by-line comparison of
{cite}`alg:qv1` with the model, by an independent reviewer, is {src}`docs/dev/AuditQChorus.md` §1; the one for
{cite}`alg:fallback` is {src}`docs/dev/AuditCoda.md`. The explorer has
the table in the other direction, from each labelled line of the pseudocode
to the actions that cite it: {explorer "qchorus" "paper"}[Quantum Chorus],
{explorer "coda" "paper"}[Coda].

# The fallback consensus inside Quantum Chorus

The Quantum Chorus model does not contain Coda. It holds an abstract state
`fb_st` of some fallback consensus and uses it only through the operations
of the contract:

{model "QuantumCadence/QChorus.lean" "action fb_input"}

{model "QuantumCadence/QChorus.lean" "action fb_step"}

{model "QuantumCadence/QChorus.lean" "action fallback_finalize"}

`fb.input`, `fb.step` and `fb.decided` are fields of the contract
({chapter Modules}[chapter 5]). In the composed system they are Coda's
input action, Coda's own steps and Coda's decision record.

# The safety properties in the model

The properties are declared in the model, in its own vocabulary:

{model "QuantumCadence/QChorus.lean" "safety [agreement]"}

The end theorems of {chapter Safety}[chapter 2] are these properties at
the composed system, restated over the observables.
{decl}`QChorus.invariants_of_reachable` says that every declared property
holds in every reachable state. The explorer lists all of them, each with
the rows it speaks of: {explorer "qchorus" "props"}[Quantum Chorus],
{explorer "coda" "props"}[Coda].

# The Coda model

The same notation and the same pattern for messages. Three things are
particular to it.

*Crashes.* Coda's received messages are volatile, and a crash erases them:

{model "QuantumCadence/Coda.lean" "action crash"}

The action has no condition. A validator can crash at any time in the
model; the timed results assume none does after GST.

*Timers.* A view timer's expiry is an event of the environment that reads
nothing:

{model "QuantumCadence/Coda.lean" "action expire_timer"}

So the safety results hold however timers behave, and the timed results
assume they run for `5Δ`.

*Inputs and stopping* are actions that the consumer triggers:

{model "QuantumCadence/Coda.lean" "action start"}

{model "QuantumCadence/Coda.lean" "action stop"}

# Each validator acts on what it knows

A model is one global state, and an action could be written to read
another validator's rows, which no real validator can. The rules that
exclude this are: an action of validator `i` reads only rows of `i`, the
configuration and global time; it reads another validator's `msg_` row
only in a receive action, in the form shown above; it writes only rows of
`i`; and no action reads an `aux_` row. The script
{src}`scripts/locality.py` checks these rules, and it
runs on every model file on every commit.

# Where a model allows more than the pseudocode

A model that allows more behaviours than the protocol is safe to prove
safety about: what holds for more executions holds for the protocol's. For
the timed results the same is true as long as the premises are about the
model's runs. The list of such places is {src}`docs/Design.md` §8. The
main ones:

* any sent message can be received at any time, with no retransmission
  logic;
* handlers are split into per-proposer steps;
* "the first clean set" is any clean set, recorded once;
* a set of "`2f + 1` validators" is any set the threshold predicate
  accepts, so at least `2f + 1`;
* a Byzantine validator's vote may name any value;
* Coda's timers and crashes are unconstrained in the model.

The opposite direction is the dangerous one: a guard that excludes
something the paper's validator can do. Both audits searched for one, rule
by rule, and found none.

# Two tests that the models can fail

A model in which nothing can go wrong would also pass every proof. Two
files change a model and require the build to find a run that the proven
invariants exclude:

* {src}`QuantumCadence/QChorus/NoCorroboration.lean` removes the
  corroboration that {cite}`ln:qv:accept` requires before a fast entry is
  accepted. A correct validator can then adopt, for a correct proposer, a
  value other than the proposer's root although every correct vote names
  the root.
* {src}`QuantumCadence/Coda/NoAcceptance.lean` removes the acceptance rule
  of {cite}`ln:vc:rule_accept_vote2_lock`, and a validator can then adopt
  a guard that no correct validator's input justifies.

Each run stops at the first state that an invariant of the unchanged
model excludes, a few steps before the safety property itself is
violated; the remaining steps are described in the files and are not
checked, because the tool that searches for runs does not handle runs of
that length. The build fails if the run stops existing.
