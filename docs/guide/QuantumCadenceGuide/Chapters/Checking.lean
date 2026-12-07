/-
A chapter of the guide. How to re-run every check, and what a green build establishes.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "Checking it yourself" =>
%%%
file := "checking"
%%%

_How to re-run every check yourself, what a green build establishes, and a few ways to probe the development that take minutes._

Nothing in this guide has to be taken from the guide. Every statement it
quotes is read from the source at the time the guide is built, and the
build that checks the proofs is one command.

# The build

```
git clone https://github.com/larskuhtz/quantum-cadence
cd quantum-cadence
scripts/container.sh build
```

This runs `lake build` in a published container image that holds the Lean
toolchain and the dependencies at the pinned versions. It needs podman or
docker (`RUNTIME=docker`), about 40 GB of memory at the default settings
(`JOBS` and `MEMORY` lower both), and takes minutes on a workstation. The
header of {src}`scripts/container.sh` says how it works. The image is
named by digest, so the command checks the same thing next year.

A green build means that Lean's kernel has checked every theorem in the
repository. A proof that an SMT solver found is no exception: the solver's
answer is reconstructed as a Lean proof term, and the kernel checks the
term.

# What the build checks besides the proofs

The build fails, not just the proofs, if one of the following stops
holding.

*The axioms of every end result.* {src}`QuantumCadence.lean` is the index
of the development. For each result it has the paper's sentence and a
check of this form:

```
/-- info: 'System.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms System.agreement
```

`#print axioms` reports what the kernel-checked proof term depends on, and
`#guard_msgs` fails the build if the report differs from the comment. An
unfinished proof would show up as `sorryAx`, a solver answer taken on
trust as an axiom of its own.

*That every verification condition of a model is proven.* A model with
`a` actions and `p` properties has a verification condition for each pair,
and one for each property at the initial state. The proofs are spread over
one file per action. {src}`QuantumCadence/QChorus/Certify.lean`,
{src}`QuantumCadence/Coda/Certify.lean`,
{src}`QuantumCadence/Gate/Certify.lean` and
{src}`QuantumCadence/Glue/Certify.lean` each end with a check that every
one of them has a theorem with exactly the expected statement, over the
three standard axioms, and the count is pinned there.

*The two mutation tests* ({chapter Models}[chapter 4]): the build fails if
a changed model stops having the run that the unchanged model excludes.

*The witness runs* ({chapter Timed}[chapter 3]) are theorems like any
other.

# What runs on every commit

The workflow {src}`.github/workflows/verify.yml` runs on every pull
request and on every commit of the main branch:

* the build above, from an empty state. There is no proof cache in it, so
  every solver call is made and every hand-written proof is elaborated;
* a check that the build log has no failed, crashed or timed-out
  verification condition, no `sorry` and no warning;
* {src}`scripts/locality.py` on every model file, with its own tests;
* {src}`scripts/paper-cites.sh`: every reference to the paper names a
  label of the paper and gives the reference the PDF shows;
* {src}`scripts/links.py`: every link in the documentation names a file;
* the build of this guide, against the modules just verified.

# Probing

A reader who wants more than a green build can try to break something.
Each of these takes minutes, using `scripts/container.sh scratch FILE` for
a scratch file or a rebuild of one module.

*Weaken a guard.* Delete a `require` line of an action in
{src}`QuantumCadence/QChorus.lean`, for instance the line of `vote` that
forbids a second vote, and build `QuantumCadence.QChorus.Proofs.Vote`. The
verification conditions that depended on the line fail, each with a
counterexample state.

*Strengthen a claim.* Change a `safety` declaration to say more than the
paper does and rebuild the proof files. Either a verification condition
fails, or the model was stronger than the paper says.

*Ask for a run.* Veil can search for a run of a model that reaches a
described state. The model files contain such queries (`sat trace`), which
show that the interesting states are reachable: a fast-path finalization,
a fallback finalization, a view change in Coda. Adding one is a few lines.
The runs found for the existing queries are shown step by step in the
model explorer ({explorer "qchorus" "runs"}[Quantum Chorus],
{explorer "coda" "runs"}[Coda]).

*Look a statement up.* In an editor with Lean support, every name in a
statement leads to its definition. `#print axioms` on any theorem gives
its axiom list.

# What a green build does not establish

That the models are the paper's protocols, that the statements are the
paper's lemmas, and that the premises are acceptable. These are the
judgements of {chapter Argument}[chapter 1], and the chapters between
exist to make them possible. {chapter Open}[The next chapter] lists what
is known to be missing.
