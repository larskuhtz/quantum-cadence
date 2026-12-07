# Project: Quantum Cadence — machine-checked verification (Veil / Lean 4)

Standalone Lean 4 project for the formal verification of the Quantum Cadence
protocol: the slot consensus **Quantum Chorus** and its fallback consensus
**Coda**. **The audience is auditors who do not necessarily know Lean or
formal verification.** That governs every decision here: claims are stated in
the paper's vocabulary, evidence is machine-derived, and what a human has to
believe is a short named list.

Read first: [docs/Status.md](docs/Status.md) (where the work stands, the
stages and their exit criteria, the open questions) and
[docs/Design.md](docs/Design.md) (what is formalized, at which abstraction,
with which statements and premises). A decision recorded in Design.md is
changed there first, then in the code.

This project follows the method of the Cadence verification project (a
sibling checkout, `../cadence`), with the lessons of that project applied
from the start. [docs/dev/](docs/dev/) holds working notes: digests of that
project's architecture and lessons, the design review, spike reports. They
are not part of the audit surface.

## The audit surface

An auditor reads, and has to believe, only:

1. the two Veil models (`QuantumCadence/QChorus.lean`, `QuantumCadence/Coda.lean`),
2. the contract between them ([QuantumCadence/Interfaces.lean](QuantumCadence/Interfaces.lean)),
3. the end theorems and their named premises, on the index page
   ([QuantumCadence.lean](QuantumCadence.lean)),
4. the locality rules (Design §3.2), which a script checks.

The guide ([docs/guide/](docs/guide/QuantumCadenceGuide.lean)) presents
exactly this surface to an auditor, in reading order.

Everything else (invariants, proof files, lemma libraries) is kernel-checked
and is not read. Keep it that way: a change that makes an auditor read more,
or remember a side condition, needs a reason.

## Build

* **`scripts/container.sh build [TARGET …]`** (podman). It runs `lake build`
  inside the Cadence project's published development image, whose built
  dependency tree has exactly this repository's pins. The script's header
  explains the mechanism. A native build needs Node for Veil's widget step.
* **A target without `+` is the library, and the library is every file
  under `QuantumCadence/`** (a glob). `scripts/container.sh build` with no
  target, or with `QuantumCadence`, builds files the root module does not
  import, work in progress included. One module is `+QuantumCadence.Coda.Certify`
  or the bare dotted name of a module below the root; the root module is
  `+QuantumCadence`.
* **`scripts/container.sh scratch FILE`** runs one file with the solver's
  native plugins loaded. Bare `lake env lean FILE` aborts on the first solver
  call without a Lean diagnostic.
* One volume per concurrent build: `VOLUME=qc-lake-<name> scripts/container.sh …`.
  Two builds in one volume corrupt each other. A new volume starts from the
  image's dependency tree only; to start from everything already built,
  clone the main one (seconds):
  `podman volume create qc-lake-<name> && podman volume export qc-lake-dev | podman volume import qc-lake-<name> -`.
  The source tree is shared by all volumes, so an edit to a model file or
  to `Interfaces.lean` makes every volume re-check the family that imports
  it.
* **At `Fin (3 * f + 1)`, pass the quorum system explicitly.** Veil
  declares a global `ByzNodeSet (Fin (3 * f + 1)) (ByzNSet (3 * f + 1))`
  instance with exactly `f` Byzantine validators. A statement at that type
  that leaves `[nset : ByzNodeSet …]` to instance search gets it silently,
  and then, for one, `FewFaults f` is false for `f ≥ 1`. `QuorumCounts B f`
  ([QuorumCounts.lean](QuantumCadence/QuorumCounts.lean)) takes the quorum
  system explicitly for this reason; for a definition that takes it as an
  instance, write `@QChorus.FewFaults … B _ f` with the intended `B`
  ([QChorus/ConcreteQuorum.lean](QuantumCadence/QChorus/ConcreteQuorum.lean)
  shows the form).
* When reading output, count **all** markers: `✅` proved, `❌`
  counterexample, `💥` solver crash, `⏱` timeout, `♻` proof-cache replay
  (kernel-checked). Grepping only `❌` hides failures.
* **The proof cache hides derivation drift.** Entries are keyed by VC
  statement, not by proof script. After a statement-preserving change to a
  manual cell, to solver options or to the discharge pipeline, solve the
  affected cells cold once (`set_option veil.cache.proofs false` in a scratch
  run) before trusting the script.
* The solver budget is `veil.smt.timeout 180`, set file-level before
  `#gen_spec` in a model with an in-file sweep, and by `veil_proof_options`
  ([QuantumCadence/ProofPrelude.lean](QuantumCadence/ProofPrelude.lean)) in
  proof files. A local green run is not evidence that a near-limit cell fits
  the budget on a slower machine.
* A green build prints no warnings. Any warning is worth reading.

## Checks besides the build

* `scripts/paper-cites.sh` — every paper citation against the label map.
* `scripts/links.py` — every relative link names a file.
* The locality check (Design §3.2) on every model file.
* `scripts/container.sh guide` — the guide builds: every declaration it
  names resolves, every quoted statement is found, every axiom line is
  standard.
* [scripts/explorer.py](scripts/explorer.py), run by the guide's build — the
  model explorer's pages are generated and every link into them resolves;
  `scripts/explorer-test.sh` tests the generator's own failure conditions.
* CI ([verify.yml](.github/workflows/verify.yml)) runs all of them with a
  cold build on every pull request and every commit of `master`.

## The guide

A Verso document under [docs/guide/](docs/guide/QuantumCadenceGuide.lean),
behind `-Kenv=dev` so that a normal build never sees Verso.
`scripts/container.sh guide` builds and renders it into `site/`
(`GUIDE_KEEP_CONFIG=1` for the editing loop, `GUIDE_REF` for the revision
its links name). [Elements.lean](docs/guide/QuantumCadenceGuide/Elements.lean)
lists the elements; the rules for writing a chapter:

* **A statement is never typed into the guide.** `{claim X}` and `{defn X}`
  quote the declaration from its source file, `{model "file" "header"}` a
  Veil command; `{decl}` links a name. A name that does not resolve fails
  the build, which is the point.
* **The explanation of a declaration is its doc comment**, shown with it.
  Prose in a chapter says what the doc comment cannot: why the declaration
  is there, how it differs from the paper, what to be sceptical about. If a
  chapter has to explain what a declaration means, improve the doc comment.
* **Cite the paper with `{cite}`** and a file with `{src}`; a relative
  Markdown link in chapter prose does not resolve on the site.
* **A block element stands on its own line** with a blank line before it.
* A chapter is a file under `Chapters/` with a title, a `file := "…"` and an
  italic opener; the root file includes it. The chapter list reads all three.
* **When a result, a premise or a finding changes, the guide changes with
  it**: the front page's claims box, the chapter that quotes it, and the
  chapter "What is not proven, and what was found".

## The model explorer

Pages generated from the two model files by
[scripts/explorer.py](scripts/explorer.py) into `site/explorer/` when the
guide is built: per property the rows it uses, per row the actions that
write and read it, per action its code with linked names, maps of which
action can enable which, the pseudocode lines cited, and the runs of the
`sat trace` queries step by step. Nothing on them is written by hand:

* **Quoted or derived, and marked.** Text comes verbatim from the model
  files, the build output or the label map; everything else is computed
  from the model text with the locality check's parser. Do not add
  explanatory prose to the script: what a declaration means belongs in its
  doc comment, where the explorer and the guide both show it.
* **It fails closed.** A construct the script does not read, a configured
  name that is gone, a run that changes a row its action does not write, a
  broken link: each stops the guide's build. The script's header has the
  list. A new model construct therefore needs the script extended, like the
  locality check.
* **A doc comment or a comment in front of a `sat trace` is audit surface**:
  it is shown on the pages as written.
* A new model file gets an entry in the script's `MODELS` table and in
  `explorerPage` ([Model.lean](docs/guide/QuantumCadenceGuide/Model.lean)).

## Hard rules

Statement and model rules (this project's own):

* **Statements before proofs.** Every claim and every premise is a named
  `Prop`-valued definition, reviewed before its proof. A premise is never
  introduced because a proof needed it; if a proof needs one, that is a
  finding, recorded in Design §7.1 and Status.md first.
* **The model is never narrower than the paper.** A guard the pseudocode
  does not have is a defect. Every place the model is wider is a row of
  Design §8.
* **The locality rules have no exceptions** (Design §3.2). A read that fits
  no rule is a gap in the model, to be fixed, not argued.
* **No Byzantine actions.** A Byzantine validator's whole behaviour is the
  disjunct `is_byz s` in a receive action.
* **Every rule action disables itself** (Design §5.3, §7.1): the eagerness
  premise is unsatisfiable otherwise, and every timed claim would be vacuous.
* **The eager class and the reception class are enumerations**, never
  complements. A new action is in neither until someone puts it there.
* **A non-vacuity witness with every timed claim.**
* **Contract properties are never restated in a consumer.** If Quantum
  Chorus needs something `FallbackConsensusSafety` does not say, add the
  field to the class and prove it for Coda.
* **Only first-order fields in a `…Safety` contract fragment.** Temporal and
  quantitative obligations go in the `…Temporal` class.
* **No full contract instance is fabricated.** `FallbackConsensus` is built
  only as `{ safetyInstance, temporalInstance with }`, with a `_toSafety`
  `rfl` lemma. Never add an axiom, and never weaken a class field to make an
  instance possible.
* **Counting lives in plain Lean** at the concrete family `Fin n`,
  `n = 3f+1`. The Veil models keep thresholds first-order over the abstract
  quorum sort.

Tool rules (each has bitten the Cadence project):

* **A doc comment goes directly in front of what it documents.** In front of
  a `set_option … in`, or of a command that declares nothing (`#gen_spec`),
  it is an error. Block comments nest: `/-` or `-/` inside prose opens or
  closes one ("pre-/post-state").
* **Universal indices in bulk assignments are single capital letters**, and
  not ones that name a declaration in scope.
* **No `decide (…)` in update right-hand sides.**
* **Keep action parameter lists ≤ 10.**
* **Raise `maxRecDepth` and the `synthInstance.*` limits file-level**, before
  the command that needs them; a `set_option … in` wrapped around a Veil
  command breaks the module state.
* **A `def` whose type is a class needs `@[implicit_reducible]`.**
* **`simp` and `dsimp` do not see through instances by default**: write
  `simp +instances only […]`, the flag before `only`.
* **Do not `open Veil` in a file that writes a contract instance** if a field
  name collides with a Veil keyword (`includes`); `hiding` cannot name a
  field.
* **Invariants live in the model; proofs live in the proof files.** A manual
  cell is `#prove_vc <Module> <action> <property> by <tac>` before the file's
  `#prove_action`. Its statement comes from the model's registry. Look a
  conjunct of the invariant clump up by name (`veil_inv_have`), never by
  position.
* **Never apply a generated VC theorem by hand** in a composition file; use
  `#gen_composition` and the generated step lemmas.

## Verification-status invariants (keep true)

* **No trusted solver step**: every module elaborates with
  `veil.smt.trust false`.
* **No `sorryAx`, no project axiom**: every pin is exactly
  `[propext, Classical.choice, Quot.sound]`.
* **Every end result has its pin on the index page**, and every
  `#veil_status` pin reads `n/n real`.
* **Mutation tests keep failing.** A file that pins a counterexample builds
  only while the model checker still finds it; do not "fix" it.

## Documentation rules

* **Cite the paper as its rendered PDF shows it, with the LaTeX label in
  parentheses**: "Lemma 3 (`lem:qv:censorship`)", "Algorithm 1, line 46
  (`ln:qv:vote`)", "Algorithm 2, lines 53–55
  (`ln:vc:upon_enter_next_view`–`ln:vc:upon_enter_enter`)". The label map
  [docs/paper-labels.tsv](docs/paper-labels.tsv) is the authority; run
  `scripts/paper-cites.sh` after editing citations. The target revision of
  the paper has one home: Design §0.
* **Cite Lean code by declaration name**, never by line number.
* **A reference to a file is a Markdown link relative to the file it is
  written in**, in Lean comments and in `docs/` alike.
* **Three layers of comment in a Lean file, by reader.** `/-! … -/` for the
  reader of the file; `/-- … -/` says what one declaration is and means,
  directly in front of it; `--` and `/- … -/` are short notes for whoever
  edits the code. None of them carries history.
* **Every repeated fact has one home.** A count lives in a machine-checked
  pin where one exists; every other mention is qualitative with a pointer.
* **Living documents are in the present tense.** How something came to be
  goes in a ledger (the session log of Status.md for now), not in the text
  that describes what is.
* **Findings about the paper** are recorded in Status.md, each with the
  premise or statement it led to.

## Git

Commit after each stage or coherent unit, with a message that says what is
now true. Never force-push.
