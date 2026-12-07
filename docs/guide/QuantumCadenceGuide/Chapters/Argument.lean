/-
A chapter of the guide. How the case for correctness is put together: what the kernel settles and what is left to judge.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "The argument" =>
%%%
file := "argument"
%%%

_How the case for correctness is put together, what Lean's kernel settles, and the five things that remain for you to judge._

A machine-checked proof moves the question. It no longer matters whether
the proofs are right: the kernel checks them. What matters is whether the
theorems say what the paper claims, about the protocol the paper
describes, from assumptions the paper makes. This chapter lays out which
parts of the development carry that weight. They are a small part of it.

# The three layers

*Models.* Each protocol is a transition system: a state, an initial
condition, and one action per rule of the pseudocode. Quantum Chorus is
{src}`QuantumCadence/QChorus.lean`, Coda is {src}`QuantumCadence/Coda.lean`.
An action looks like this:

{model "QuantumCadence/QChorus.lean" "action vote"}

A `require` line is a condition for the step; an assignment is its effect.
The validator `i` and the vector `e` are parameters: the step may happen
for any values that meet the conditions. {chapter Models}[Chapter 4]
explains the notation and the modelling of the network and of Byzantine
validators.

*Statements.* A safety statement speaks about every reachable state of a
model, and a timed statement about every run that meets named premises:

{claim System.agreement}

{claim System.termination}

Every word in such a statement is a definition that can be looked up. The
two chapters that follow quote the ones a statement rests on and link the
others. `Reachable c st` says that
`st` is a state of some execution of the model. `Correct i` says that `i`
is not Byzantine. `FinalizedAs st i x` reads one row of the state. The
premises `NDelivery`, `LEager`, `SClock`, `CodaAdmissible` and
`AllParticipate` are properties of a run.

*Proofs.* Everything else in the repository: the inductive invariants
behind each safety statement, the libraries about runs behind each timed
statement, and the proofs themselves. None of it has to be read. If a
proof were wrong, or an invariant false, the kernel would reject the
theorem and the build would fail.

# What the kernel settles

Under each statement in this guide there is a line of this form:

> Checked by Lean's kernel; axioms: `propext`, `Classical.choice`, `Quot.sound`.

It is computed, while the guide is built, from the proof term that the
kernel accepted. Those three are the standard axioms of Lean's logic;
anything else in the list, in particular `sorryAx` (an unfinished proof)
or an axiom that records an unchecked solver answer, fails the build. So
for each statement shown, the kernel has checked that it follows from the
definitions it mentions and from nothing else.

Safety statements are proven with an SMT solver's help. The solver's
answers are not trusted: each one is turned into a Lean proof term and
checked by the kernel, and the axiom line would show it if one were not.
{chapter Checking}[Chapter 7] says how to re-run all of it.

# What is left for you to judge

Five things, the first three being where a mistake would matter most.

*1. The models are the paper's protocols.* A theorem about a model that
leaves out a behaviour of the real protocol says nothing about that
behaviour. The part to read is each model's state, its actions and its
`safety` declarations; what comes after them in the files are the
invariants of the proofs. The {explorer "index"}[model explorer] presents
these parts for reading. What supports the reading:

* every action cites the lines of the pseudocode it models;
* for every rule and every reception, a kernel-checked theorem states its
  enabling condition in plain logic ({decl}`QChorus.Liveness.enabled_vote_iff` for the action
  above), so the meaning of the notation is not taken on trust;
* a script checks that each action reads and writes only what its own
  validator could ({src}`scripts/locality.py`);
* {src}`docs/Design.md` §8 lists every place where a model admits more
  behaviours than the pseudocode, and two independent audits looked for a
  guard that excludes one ({src}`docs/dev/AuditQChorus.md`,
  {src}`docs/dev/AuditCoda.md`); they found none;
* two mutation tests remove a check from a model and show that a proven
  invariant then fails ({src}`QuantumCadence/QChorus/NoCorroboration.lean`,
  {src}`QuantumCadence/Coda/NoAcceptance.lean`).

*2. The statements say what the paper's lemmas say.* Each end theorem
carries the paper's sentence in its description, and the statement is a
few lines. {chapter Safety}[Chapter 2] and {chapter Timed}[chapter 3] go
through them and say where a statement differs in form from the lemma.

*3. The premises are what the paper assumes.* A timed result holds for
runs that meet its premises. Each premise is a definition of a few lines
with the paper's sentence in its description
({chapter Timed}[chapter 3]). A set of premises that no run can meet would
make a result empty, so concrete runs are exhibited, which together meet
every premise of the results about one slot, and one run of the composed
fixed-schedule system meets every premise of its claims
({chapter FixedSchedule}[chapter 6]). The antecedents of the two
accountability results are met by none of them.

*4. The definitions mean what their names say.* `FinalizedAs`,
`HoldsVote`, `HaltedBy` and the like. Each is one line that reads a row of
the state, and each is quoted where it is first used.

*5. The tool that reads the models.* The statements are about a transition
system, a Lean definition that Veil generates from the text of a model.
The kernel checks the theorems against that generated definition, not
against the text. That the two agree is the one place where a tool other
than the kernel is trusted for the meaning of a statement. The enabling
conditions of item 1 and the witness runs, whose every step is proven
to be a transition, are checked against the generated definition, so a
translation that dropped a guard or an effect would have to do it in a way
that all of them miss.

# What you do not have to read

* The invariants in the model files after the `safety` declarations, and
  the proof files under `Proofs/`.
* The libraries about runs (`Liveness/`, {src}`QuantumCadence/Timed.lean`
  beyond the definition of a timed run,
  {src}`QuantumCadence/PartProjection.lean` beyond what
  {chapter Timed}[chapter 3] quotes).
* How the witness runs are constructed. Their end statements, which say
  that the premises hold in them, are quoted in
  {chapter Timed}[chapter 3].

# How the two protocols are put together

Quantum Chorus hands its adopted meta-block to a fallback consensus and
finalizes what that outputs. The paper specifies the fallback consensus by
four properties and then gives Coda as an implementation. The development
follows the same split:

* a *contract*, {src}`QuantumCadence/Interfaces.lean`, states the four
  properties over an abstract state;
* the Quantum Chorus model holds such an abstract state and its results
  are proven for every implementation of the contract;
* Coda is proven to implement the contract;
* {src}`QuantumCadence/System.lean` puts Coda's transition system in the
  place of the abstract state. Its theorems are the ones on the front
  page. None of them assumes that some fallback consensus meets the
  contract. The three timed results that need Coda to make progress keep
  one premise about Coda's part of the run, `CodaAdmissible`
  ({chapter Timed}[chapter 3]).

The protocol that runs the slots on a fixed schedule is built the same
way, one level up: a gate and the glue are models of their own, the glue
holds the gate and one Quantum Chorus instance per slot through two more
contracts, and the composed system puts the gate and Quantum Chorus over
Coda in their places ({chapter FixedSchedule}[chapter 6]).

{chapter Modules}[Chapter 5] shows the contract and both sides of it. A
reader who only wants the end results can skip it: the statements of
chapters 2 and 3 do not mention the contract, with one exception that
chapter 3 explains.
