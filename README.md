# Quantum Cadence — machine-checked verification

A Lean 4 / [Veil](https://github.com/larskuhtz/veil) development that
formalizes the Quantum Cadence protocol and proves the properties its paper
states: the slot consensus **Quantum Chorus** and the fallback consensus
**Coda** it runs on.

**Read online:** [the guide](https://larskuhtz.github.io/quantum-cadence/) ·
[the model explorer](https://larskuhtz.github.io/quantum-cadence/explorer/)

**State: the lemmas of the paper about the two protocols are proven,
except the memory bound of Coda.** Proven: every safety property
of Quantum Chorus and of Coda (Lemmas 1, 2, 11, 13, 14, the send counts of
Lemma 6, and the state-level part of Lemma 3), for the composed system and
module by module through a contract; and every timed lemma (Lemmas 3, 4, 5,
7, 8 and 12, with the claims they rest on), for every run that meets named
premises about the network and the clocks; and the count of a view's
broadcasts (Lemma 9) with the counting form of the view-change rule. Not formalized:
Lemma 10, which counts words of an implementation's memory. Four runs
show that the premises of the timed results can hold together, one of
them a run of the composed system in which Coda runs.
On `master`, Section 6 of the paper (the Conductor) is out of scope.
[docs/Status.md](docs/Status.md) says exactly where the work stands.

**The fixed schedule (branch `fixed-schedule`).** A change to the protocol
that replaces the Conductor's outline by a gate on a schedule fixed from
genesis, with validators that are behind *declining* a slot, is formalized
on its own branch: the gate, declining in Quantum Chorus, the glue and the
composed system of one Quantum Chorus over Coda per slot, with safety of the
logs, bounded concurrency, and liveness, recovery and censorship resistance
within a constant. The constant rests on a premise about Coda's timers that
the paper does not state. The change, its claims and where it departs from
the paper: [docs/FixedSchedule.md](docs/FixedSchedule.md).

## What to read

**Start with the guide**, published at
<https://larskuhtz.github.io/quantum-cadence/> (its sources:
[docs/guide/](docs/guide/QuantumCadenceGuide.lean)).
It is written for an auditor who trusts Lean's kernel and nothing else: what
is proven, as Lean states it, from which premises, how to read the models,
and what is left to judge. `scripts/container.sh guide` renders it into
`site/`; every statement on its pages is quoted from the sources and every
axiom line is computed when it is built. The workflow below builds it on
every commit and publishes the one of `master` to GitHub Pages.

Beside the guide, the same build generates the **model explorer**,
published at <https://larskuhtz.github.io/quantum-cadence/explorer/> (its
generator: [scripts/explorer.py](scripts/explorer.py)): pages for reading
the two models, with each property's vocabulary, each state row's writers and
readers, each action's code with linked names, and the runs of the models'
reachability queries step by step. They are generated from the model files
and the build output; nothing on them is written by hand.

| If you want to know | Read |
|---|---|
| what is proven, in the paper's words, and from which axioms | [QuantumCadence.lean](QuantumCadence.lean), the index page |
| the end theorems with no quorum abstraction left, for `n ≥ 3f+1` validators | [QuantumCadence/System/PaperSetting.lean](QuantumCadence/System/PaperSetting.lean) |
| what the protocols are taken to be | the two models: [QuantumCadence/QChorus.lean](QuantumCadence/QChorus.lean) (Algorithm 1), [QuantumCadence/Coda.lean](QuantumCadence/Coda.lean) (Algorithm 2), and the contract between them, [QuantumCadence/Interfaces.lean](QuantumCadence/Interfaces.lean) |
| what the timed results assume | [docs/Premises.md](docs/Premises.md) |
| why the models are written as they are, and at which abstraction | [docs/Design.md](docs/Design.md) |
| where a model deliberately allows more than the paper's pseudocode | Design §8 |
| what was found about the paper itself | [docs/Status.md](docs/Status.md), "Findings about the paper" |
| how the paper's labels map to the references used here | [docs/paper-labels.tsv](docs/paper-labels.tsv) |
| how to work on the code | [CLAUDE.md](CLAUDE.md) |

## Checking it yourself

    scripts/container.sh build

runs `lake build` in a published container image that holds the Lean
toolchain and every dependency. A green build means every proof in the
repository was checked by the Lean kernel; no solver result is trusted
without a reconstructed, kernel-checked proof. The script's header says how
it works and what it needs (podman or docker).

    scripts/paper-cites.sh

checks every citation of the paper against the label map, and
`scripts/links.py` that every relative link names a file.

Every pull request and every commit on `master` is checked by the
[verify workflow](.github/workflows/verify.yml): the same build, from
scratch and without a proof cache, in the same image, with both checks, the
locality check of the two models, and the build of the guide.

## Method

The method is that of the Cadence verification project: each protocol is a
Veil model whose safety properties are inductive invariants discharged by an
SMT solver and re-checked by the Lean kernel; the protocols meet through a
contract class; liveness and every timed claim are plain Lean theorems over
runs of the models, from named premises, each with a run that shows the
premises can hold together.
