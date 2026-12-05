# Quantum Cadence — machine-checked verification

A Lean 4 / [Veil](https://github.com/larskuhtz/veil) development that
formalizes the Quantum Cadence protocol and proves the properties its paper
states: the slot consensus **Quantum Chorus** and the fallback consensus
**Coda** it runs on.

**State: design complete and reviewed; no protocol result is proven yet.**
[docs/Status.md](docs/Status.md) says exactly where the work stands and what
comes next. This page will carry the list of proven results, each with its
premises, once there are any.

## What to read

| If you want to know | Read |
|---|---|
| what will be proven, about which model, under which premises | [docs/Design.md](docs/Design.md) |
| where the model deliberately allows more than the paper's pseudocode | Design §8 |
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

checks every citation of the paper against the label map.

## Method

The method is that of the Cadence verification project: each protocol is a
Veil model whose safety properties are inductive invariants discharged by an
SMT solver and re-checked by the Lean kernel; the protocols meet through a
contract class; liveness and every timed claim are plain Lean theorems over
runs of the models, from named premises, each with a run that shows the
premises can hold together.
