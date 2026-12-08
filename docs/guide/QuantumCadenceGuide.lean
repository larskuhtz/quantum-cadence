/-
The guide to the Quantum Cadence verification: the front page, and the
chapters in reading order.

A Verso document, and so a Lean program that imports the development: every
declaration it names is resolved in the compiled environment, every statement
and model command it shows is quoted from the source file, and every axiom
line is computed while it builds
([Elements.lean](QuantumCadenceGuide/Elements.lean) lists the elements). A
renamed or removed declaration, a vanished model command, an unknown paper
label or an axiom beyond Lean's standard three fails the build.

Each chapter is a file of its own under
[Chapters](QuantumCadenceGuide/Chapters) and a page of its own on the site.
This file holds the front page and the order of the chapters; the chapter
list ([ChapterList.lean](QuantumCadenceGuide/ChapterList.lean)) reads that
order, and each chapter's title and opener, from the files.
-/
import QuantumCadenceGuide.Elements
import QuantumCadenceGuide.Chapters.Argument
import QuantumCadenceGuide.Chapters.Safety
import QuantumCadenceGuide.Chapters.Timed
import QuantumCadenceGuide.Chapters.Models
import QuantumCadenceGuide.Chapters.Modules
import QuantumCadenceGuide.Chapters.FixedSchedule
import QuantumCadenceGuide.Chapters.Checking
import QuantumCadenceGuide.Chapters.Open

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "Quantum Cadence Verification" =>

%%%
shortTitle := "Quantum Cadence Verification"
%%%

_What is proven about Quantum Cadence's slot consensus, from which premises, and what is left to the reader's judgement._

:::claims (title := "What this project claims")

*The paper.* The development corresponds to commit `4e799f2` of the paper
repository of _Quantum Cadence: Post-Quantum Consensus with Multiple
Concurrent Proposers_: the slot consensus *Quantum Chorus*
({cite}`alg:qv1`) and the fallback consensus *Coda* ({cite}`alg:fallback`)
that it runs, for one slot, with `n ≥ 3f + 1` validators of which at most
`f` are Byzantine; and a protocol that runs the slots on a fixed schedule,
which is not the paper's (below).

*Safety.* For Quantum Chorus running Coda, in every reachable state, with
no assumption about timing and for every behaviour of the network and of
the Byzantine validators:

* *Agreement*, {cite}`lem:qv:agreement`: no two correct validators finalize
  different meta-blocks. {decl}`System.agreement`
* *Speculation*, {cite}`lem:qv:speculation`: a speculatively finalized
  meta-block is the finalized one unless correct validators hold two
  different votes of one validator. {decl}`System.speculation`
* *Proposal inclusion*, the part of {cite}`lem:qv:censorship` that needs
  no timing: if all correct validators voted for a correct proposer's root,
  every finalized meta-block has it. {decl}`System.inclusion_if_recorded`
* *Data availability*, {cite}`sec:qv:availability`: a finalized root passes
  the encoding check and is backed by votes that include a correct
  validator's. {decl}`System.finalized_available`
* *Equivocation evidence never names a correct validator*: two different
  votes attributed to one validator, or two chunks of one proposer under
  different roots, held by correct validators, are never those of a correct
  one. {decl}`System.evidence_sound`
* *The halting gadget*, {cite}`clm:qv:gadget`, and the send counts of
  {cite}`lem:qv:complexity`. {decl}`System.gadget_run`,
  {decl}`System.one_vote`

*Liveness and timing.* For every run of the same system that meets the
premises named in each statement:

* *Proposal inclusion*, {cite}`lem:qv:censorship`: in a timely slot the
  finalized meta-block has the root of every correct proposer.
  {decl}`System.proposal_inclusion`
* *Termination*, {cite}`lem:qv:termination`: if every correct validator
  participates, every correct validator finalizes.
  {decl}`System.termination`
* *Halting*, {cite}`lem:qv:eventualhalting` and {cite}`clm:qv:halting`,
  with their bounds. {decl}`System.eventual_halting`,
  {decl}`System.halting_by`, {decl}`System.finalize_after_halt`,
  {decl}`System.halting_bound`
* *Accountability*, {cite}`lem:qv:acc-half` and {cite}`lem:qv:acc-f`: in a
  timely slot, if a correct validator has not finalized by `D + 2Δ` (at
  `n = 3f + 1` with at most `⌊f/2⌋` faults), correct validators hold
  evidence against a proposer; if one has not finalized by `D + 4Δ`, they
  hold evidence against a proposer or two different votes of one
  validator. {decl}`System.accountability_half`,
  {decl}`System.accountability_f`

*The modules.* Quantum Chorus is proven for every fallback consensus that
meets a contract, and Coda is proven to meet it: agreement
({cite}`lem:coda:agreement`), strong unanimity
({cite}`lem:coda:strong_unanimity`), obligation
({cite}`lem:coda:obligation`), termination with the paper's bound
({cite}`lem:coda:termination`, {decl}`Coda.termination_gst`), and the
two-delay decision of the leaderless view.
{decl}`Coda.fallbackConsensusFull`. The broadcast count of
a view, {cite}`lem:coda:message_complexity`, is proven too.
{decl}`Coda.message_complexity`

*Slots on a fixed schedule.* The paper outlines the protocol that runs
the slots ({cite}`sec:conductor`) and does not specify it. In its place the
development formalizes a different one ({chapter FixedSchedule}[chapter 6]):
a gate opens slot `s` at its starting time once every slot `B` below it is
halted in, and a validator that has not opened a slot by its deadline
declines it, voting `⊥` and taking part only in the empty outcome and the
halting gadget. For it, in every reachable state or for every run that
meets the premises named in each statement:

* *Logs*: two correct validators' logs agree position by position and have
  no gap, and so do their lists of blocks, in every reachable state.
  {decl}`Composed.system_positional_log_safety`,
  {decl}`Composed.system_positional_block_safety`
* *Bounded concurrency*: a correct validator participates in at most `B`
  slots it has not halted in, and runs Coda in none other.
  {decl}`Composed.boundedConcurrency`
* *Totality*: correct validators open every slot, within `3Δ` of one
  another after GST. {decl}`Composed.totality`
* *Liveness, recovery, censorship resistance*: every slot `s` is in every
  correct log, and halted in, by `max(GST, D_s) + Λ` with
  `Λ = 9Δ + (9k + 5)Δ`; if `Δ + Λ ≤ B·τ`, every slot that starts at
  `GST + Λ` or later is timely, and every correct log has every correct
proposer's root in it.
  {decl}`Composed.liveness`, {decl}`Composed.recovery`,
  {decl}`Composed.censorship`
* *One slot with declining*: the paper's halting bounds hold with
  "participates" read as "participates or has declined"; a slot that every
  correct validator declines ends empty; halting is bounded by
  `4Δ + ℓ_fb` once all participate. {decl}`QChorus.halting_totality`,
  {decl}`QChorus.empty_termination`, {decl}`QChorus.bounded_halting`
* *Coda's latency constant* `ℓ_fb = (9k + 5)Δ`, for a leader schedule with
  a correct leader in every `k` consecutive views, under a premise on view
  timers that the paper does not state. Under the paper's premises Coda's
  decision has no constant bound after GST, and the constants above rest
  on this premise. {decl}`Coda.bounded_decision`

*What the claims rest on.*

* *The models.* The two protocols are written as transition systems. That
  they are the paper's protocols is a matter of reading them against the
  pseudocode; {chapter Models}[chapter 4] says how, and lists every place
  where a model allows more than the pseudocode. The
  {explorer "index"}[model explorer] presents them for reading.
* *The premises of the timed results*, each a named definition quoted in
  {chapter Timed}[chapter 3]: message delivery within `Δ` after GST,
  rules that fire as soon as they are enabled, synchronized clocks, a
  timely slot, and for Coda no crash after GST, punctual view timers and a
  leader schedule that keeps reaching a correct leader. Coda's premises
  are assumed of Coda's part of the run (`System.CodaAdmissible`); they
  are not derived from premises on the run of the whole system. One
  premise is not in the paper: a message that arrives at an instant is
  handled before the rules that time reaching that instant triggers. The
  proofs of two lemmas of the paper need it; by our reading each lemma
  fails in the paper's model without it (the counter-runs are described in
  prose and are not formalized).
* *Cryptography, abstracted.* A message attributed to a correct validator
  was sent by it. The erasure code and the Merkle commitment appear as one
  verdict per root, "the decode and re-encode check passes", which
  {src}`QuantumCadence/Encoding.lean` justifies.
* *Trusted tools.* Lean's kernel, and Veil's translation of the text of a
  model into the transition system that the theorems are about. No result
  of an SMT solver is trusted: each is rebuilt as a Lean proof and checked
  by the kernel.

*What is not proven.* {cite}`lem:coda:memory_complexity`, which counts
words of an implementation's memory, and the system-wide message total
that the second sentence of {cite}`lem:coda:message_complexity` derives
from the proven count. Of
{cite}`lem:qv:complexity`, only that each message is sent at most once.
The paper's outline of the Conductor is not formalized; the fixed schedule
takes its place. The composed premises are shown to hold together in a
regular run, in runs with a stall before GST (one over the gate's full
width, with a backlog opened at GST), in a run with a mixed slot in which
Coda receives inputs and decides, and in a run with a Byzantine validator
whose messages are counted. No run has Coda change views under Quantum
Chorus, and in no composed run does a Byzantine validator send something
a correct one would not. {chapter Open}[Chapter 8] has the full list.

Every theorem is checked by Lean's kernel from Lean's three standard
axioms, and {src}`QuantumCadence.lean` pins the axioms of each.
:::

Quantum Cadence is a Byzantine fault-tolerant consensus protocol with
several proposers per slot, designed for post-quantum signatures. This
project
verifies its slot consensus with machine-checked proofs. The two
protocols of the paper are written as models in Veil, a language for
describing distributed protocols as state machines, embedded in the Lean
proof assistant. Every statement on these pages is the declaration as it
is in the development, quoted when this guide is built, and the line
under each statement that names its axioms is computed from the compiled
proof at the same time. A declaration that is renamed, removed or made to
depend on a further axiom fails the build of this guide.

The guide is written for a reader who wants to be convinced, and who
trusts Lean's kernel but not the authors. It is one argument, read front
to back; each chapter opens with a line that says what it covers.

{chapterList}

*The model explorer.* Beside the chapters, the
{explorer "index"}[model explorer] presents the models for reading,
{explorer "qchorus"}[Quantum Chorus], {explorer "coda"}[Coda],
{explorer "gate"}[the gate] and {explorer "glue"}[the glue]: for each
property the state it speaks of, for each part of the state the actions
that change it and the actions that read it, each action's code with every
name linked to its declaration, and runs of the models step by step. Its
pages are generated from the model files when this guide is built.

{include 1 QuantumCadenceGuide.Chapters.Argument}

{include 1 QuantumCadenceGuide.Chapters.Safety}

{include 1 QuantumCadenceGuide.Chapters.Timed}

{include 1 QuantumCadenceGuide.Chapters.Models}

{include 1 QuantumCadenceGuide.Chapters.Modules}

{include 1 QuantumCadenceGuide.Chapters.FixedSchedule}

{include 1 QuantumCadenceGuide.Chapters.Checking}

{include 1 QuantumCadenceGuide.Chapters.Open}

