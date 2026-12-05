# Lessons from the Cadence verification, for a fresh start (Quantum Cadence)

Sources: `docs/History.md` (read in full, in five ranges), `docs/AuditReport.md`, `docs/TODO.md`, `docs/Architecture.md`, `docs/MvbaPlan.md`, `docs/Dependencies.md`, `docs/Premises.md`, `docs/PaperAlignment.md` §0–§2, `docs/Documentation.md`, `docs/CompositionContracts.md` §1–2 and §7, `docs/Locality.md` §7, `docs/ChorusDesign.md` §8–§10, `CLAUDE.md`, `.claude/skills/cadence-verification/SKILL.md`, and the git log (604 commits). "BH" stands for History.md § "Build history". R/S/K/D/X numbers are History's names for sessions and stages.

---

## 1. Timeline of the effort

| When | Phase | What it produced |
|---|---|---|
| Builds #1–#9 (before July 2026; undated) | First models | Chorus model, sweep from 13 ❌ / 576 VCs to green. #4: every VC green, but `#gen_spec` died in `whnf` because the model-check scaffolding is O(nᵏ) in the action count. It was gated off in #5. #6 was the first full safety discharge (1066 VCs, about 3 h, solver **trusted**). #9 refactored the encoding (enums, atomic `vote`, bulk updates): 1960 VCs in 16 min. |
| #10–#13 (to early July) | First paper alignment | Real finalization rule (commitQC/MVBA). The "model-fidelity concession" was removed. Proposal inclusion, hiding and speculative safety were added. 11 manual cells, rising to 14 in #11 from clump growth. #12 found that every recorded sweep had run at a different timeout than claimed ("configuration honesty"). |
| #14–#26 (2026-07-07 to 07-11 and after) | Trust base and pipeline | `veil.smt.trust false` everywhere (#16–17). One proof file per action plus three-axiom pins (#18, 07-11). Persistent VC registry and a kernel-replay proof cache (#19–24). Model / `Proofs/` / `Certify` layout, with the Python generators deleted (#25). `#veil_status` audit command (#26). Proof-term slimming (#27–29). |
| 2026-08-17 to 08-25 | Standalone repo and external audit | Repository extracted, with CI and images. Aristotle audit (`AuditReport.md`, of `bfeee8c`). Fixes: `well_encoded` (Finding 1), locality table (Finding 2), CI monitor (Finding 4). Counting theorems, progress dichotomy, (A-mvba) decomposed. |
| 2026-09-01 to 09-04 | Port and contracts | Lean 4.32 port. Bool-atom fold. **Contracts as two-level type classes over explicit state** (09-04), validated by spikes with negative controls. |
| 2026-09-08 to 09-10 | MVBA instantiation and tool integration | MVBA single-view spike, then the full view/timeout/lock model, provider, and NoLock mutation test (all 09-08). `#gen_composition` (09-09). Step lemmas and `step_property`; interface redesign (residual structures gone); **Chorus consumes MVBA as a class** (cold re-solve, 25 GB peak); cheap non-SMT rung (all 09-10). |
| 2026-09-14 to 09-28 | Untimed liveness | `Mvba.termination` (09-15). Chorus run-level liveness stages 1–5: projection, label classification, named premises, `TerminationClaim` stated before its proof. `Chorus.termination` (09-29) retired (A-mvba). |
| 2026-09-16 to 10-02 | Timed bounds (MVBA leg, then Chorus leg) | Timing model, `bounded_termination`, `mvbaTemporal` (to 09-28). Witness, clock moved into `TimedRun` (09-29). Fairness reworked three times (R3–R6, 09-29/30). Hop table (S2). Findings F1–F15. Totality, `5Δ+ℓ+9δ`, Chorus temporal instance (to 10-02). |
| 2026-10-01 to 10-02 | Paper retarget | Label map and citation checker (1135 citations). R14–R17 moved to a single paper target `48cac9a`, through the meta-block representation (R15) and the CommitQC route (R16). |
| 2026-10-02 to 10-04 | Conductor bounds and composition | Kick-off plan with F16–F24 before any Lean. K0–K8: Totality, Boundedness, Recovery; composed Corollary 4, Lemma 5, Liveness, Censorship; **composed witness** (56-step plateau run, R32). |
| 2026-10-06 to 10-13 | Guide, locality, audits | Verso guide, every status box computed (D1–D12). `Locality.md` as one rule set (R35). Every model rebuilt to conform (R35–R41; Chorus manual cells 19 → 44, later 64). Fresh-reader audits. |

Effort shape: 48 commits in August, 259 in September, 297 in October. The protocol content was essentially done by early July. Almost everything after that was trust base, composition, liveness/bounds, paper alignment and auditability, and each of those forced model rework.

---

## 2. Reversals and rework

Each entry gives: what was done first, what replaced it, the cost, and the rule to follow from the start.

**2.1 The model-fidelity concession** (BH "Build #3 failure table", "Fix 5"; reversed in Build #10). First, guards on `aggregate_fastqc_*` read the MVBA's decision state so that cross-path agreement would go through. The belief was that safety needed timing. The paper's proof showed safety is a pure quorum argument once the real finalization rule is modelled. The model had also treated speculative commit as final. Reversed in #10 with a large re-solve.
*Rule:* model the paper's exact finalization rule and port its agreement proof from day one. Never add a guard just to make an invariant pass.

**2.2 Contracts restated as guards, then class constraints** (MvbaPlan §1 and §10; CompositionContracts §1; BH 2026-09-04 and 09-10). First, the glue, Conductor and Chorus inlined the sub-protocols' properties as `require`s on oracle actions (`mvba_decide_pos`, …), audited by reading. Then came a first-draft plan to lift contract properties into standalone definitions. That plan was superseded once it became clear the contracts *hid a state index*. The replacement is two-level type classes over an **explicit abstract state**:
- a first-order `…Safety` fragment, which the consumer `instantiate`s, so the axioms become solver hypotheses;
- an `…Temporal` class for run-quantified obligations, joined by `{safety, temporal with}` with a `…_toSafety` `rfl` lemma.

The residual structures that restated unproven obligations at implementation types went too. Cost: a cold Chorus re-solve (6726 ✅, 28 min, 25 GB peak), a re-pin, and spikes 01–10.
*Rules:* contracts are classes over explicit state from day one. Never restate a contract property in a consumer. Only first-order fields go in the fragment (Veil gives every field to the solver, so a run-quantified field aborts every VC). Allow one stated, documented bridge where the class parameter cannot mention consumer state (the certificate check, MvbaPlan §1.1).

**2.3 Monolithic sweep, then per-action proof files** (BH #14–#25; Dependencies §1). With proof reconstruction on, persisting about 3800 proofs in one environment needed 15 GB on top of the sweep's 15 GB, which does not fit in 32 GB. An interim stage persisted `sorryAx` stubs. The fix:
- the model file records VC *statements* in a registry and runs no solver;
- one file per action re-proves those statements, about 5 GB each;
- `#gen_composition` assembles the files.

Model-only build went from 1050 s to 90 s. Editor open went from 11 min / 16 GB to 72 s / 6.8 GB.
*Rule:* start in the registry, proof-file and certificate shape for any model that will exceed about 15 actions × 20 invariants. Keep small models in-file.

**2.4 Hand-written manual theorems, then `#prove_vc` cells** (BH #10, 2026-08-24). First, manual proofs restated VC types over about 40 lines of binders and projected invariants by position (`hinv.2.2.1`). Reordering broke them silently. Replaced by `#prove_vc <M> <action> <prop> by tac`, with the statement taken from the registry and projection by name (`veil_inv_have`). Hand-assembled reachability inductions (Composition.lean, 1105 → 647 lines) and 38-case two-state proofs were replaced by generated `.mono`/`.frame_`/`.init` lemmas and `step_property` cells.
*Rule:* never restate a generated statement by hand. Never index the clump by position.

**2.5 Trusted solver steps** (BH #6–#17; "SMT trust mode"). Safety was first discharged with cvc5 trusted. Making reconstruction permanent roughly doubled CPU and drove 2.3. *Rule:* run `trust false` from the first sweep, and pin `#print axioms` with `#guard_msgs` from the first theorem.

**2.6 Value representation** (R15, PaperAlignment §8.1, MvbaPlan §1.2). First, the MVBA's value *was* the entry vector, which made `Recover` the identity. Replaced by two sorts `value` (meta-block representation) and `evec` (entries), joined by immutable `ent`, with agreement over entries. The collapse had hidden behaviour (different certificates for the same entries) and a paper ambiguity (P11). Cost: one contract edit, which moves every consumer VC, and two families re-solved cold.
*Rule:* model the paper's data type as defined, not the projection the safety proof needs. Split sorts early.

**2.7 Network abstraction and locality, repaired late** (BH "Modelling contract — load-bearing assumption"; AuditReport Finding 2; R34–R41). The monotone network is sound only if messages are read positively. The hand audit table was wrong: seven negative self-row reads were unlisted. Later fresh-reader audits found:
- guards over a ghost covering all validators' state (`mvba_invoked`);
- a negative read of a shared record;
- certificates "formed anywhere" and adopted by anyone ((N4), R3);
- `enter_window` reading a global decision (F22);
- an unindexed interface operation in a guard (R41).

R35 rebuilt Chorus to one idiom: sender-indexed messages, certificates formed in local state and then sent, `aux_*` records read by no action. Cost: +1274 cells, manual cells 19 → 44, two CI failures, and the same work again for MVBA (R36), Conductor (R37), receiver checks (R38/39) and reader indices (R41).
*Rule:* write `Locality.md` (actors, the kinds of state, permissions for correct actors, prohibitions B1–B4 for Byzantine ones) **before the first action**, and audit each action against it as it is written. It still is not machine-checked (TODO "A locality checker").

**2.8 Paper alignment and retargeting** ("Paper alignment before the single target"; R13–R17). Until 2026-10-01 the components targeted different revisions: arXiv v2, two supplement commits for the MVBA, and a post-v2 commit for one field. The paper repo had no tags, so e-prints were mapped to commits by diffing. The "hybrid target" produced a spurious finding (F13) and rejected designs. R13 froze one commit, tagged the old state, and re-reviewed. R14 added the label map and checker; R15–R16 did the model work; R17 closed. Model headers were made to name **no** revision, so a re-pin edits no model file (a comment edit rebuilds the whole family).
*Rule:* one pinned paper revision from day one, with one home for it. Cite the rendered PDF with labels, and check citations mechanically.

**2.9 Where the clock lives** (§6.2.1 "The clock belongs to the run"). First `MVBATemporal.clock : state → time`, then a product-state lift, which left a seam. Finally `TimedRun` carries `clk : ℕ → T`, and models stay untimed.
*Rule:* time lives in the run, never in Veil state. Bounds are plain Lean over timed runs of the generated transition system. This "route (a)" kept the whole liveness and bounds effort at **zero new VCs**.

**2.10 Fairness, reworked three times** (§6.2.4, §6.4.7; R3–R6, 2026-09-29/30). Weak fairness over plain `Enabled` was unsatisfiable: idempotent actions and assembly labels differing only in quorum `q` stay enabled forever after firing. R3 patched the premise (`EnabledMove`, TLA+ ⟨A⟩_v). R4/R5 instead gave every fair action a fired-once guard on its own record. The acceptance lemma `Chorus.justice_enabledMove` found 6 self-re-enabling families beyond the 2 the plan had listed. Byzantine branches inside fair actions were split into unfair `byz_*` actions. R6 flipped back to plain `Enabled` with `*_iff_move` bridges. Cost: three sessions, two cold re-solves.
*Rule:* every fair action gets the paper's "upon first" guard on a local record from the start. Prove the acceptance lemma rather than trusting an inventory. Keep adversary and anonymous assemblies out of fairness. Make the fair-label class explicit (complement-defined `JusticeLabel` silently made every new action fair, including `abandon` and `tick`).

**2.11 Label parameters that defeat fairness** (§4.6 Finding 2). `mvba_propose i v mvba_next` carried a successor state in the label, so per-label fairness could never force it. The model fix did not build (the executable monitor needs enumerable types), so the fix went into the premise (`WeaklyFairFamily`).
*Rule:* labels carry who acts on what. Witnesses and results (successor, quorum `q`) go in the body or are existentially closed in fairness.

**2.12 The module interface modelled late** (§6.4.1, S1; §4.7 "participation edit"; R8 C15; "missing halt"). Adding `participate`/`abandon`, gating every send, and adding a decided validator's halt (found only by building the witness) forced cold re-solves. It also forced restated, already-finished termination claims and new caller premises (`AllParticipate`, `NoAbandonBeforeFinalizing`). The decision handoff was first an internal oracle step with its timing assumed inside `Admissible`; it became a contract input (`accept`).
*Rule:* model every input, output, participation, abandon and halt rule of the module statement on day one. Caller conditions go in **rely form** (antecedents of the field), never inside `Admissible` (F1, F17).

**2.13 Sends split from their rule** (F15, R18 → R19). Re-dissemination was a separate step requiring the sender still active *at delivery*, so an abandonment could drop an already-sent message. That shrank the run set the safety claims cover. Fixed by bulk delivery inside the atomic rule, and the same shape elsewhere was fixed in the same re-solve.
*Rule:* model a send inside the rule that sends it.

**2.14 Premises too strong, vacuous or missing.** The recurring "F11 kind":
- network premises held every label to Δ regardless of history (messages before GST, Byzantine senders, far-ahead views), so paper runs were inadmissible. Replaced by a hop table with per-row gates and owed-conditions, owed only between correct validators (F5, C16);
- F11: a row owed on the fast path the paper never takes; found by the witness;
- F27: time had no ordered cancellative addition;
- F28: start times could be bounded (`StartsUnbounded`);
- F30: `window := Fin 1` satisfied every premise yet the claim was false;
- F26: the ACS contract never said inputs are accepted, so an empty `propose` met every field;
- model assumption `leader_honest_cofinal`: unused, and as an assumption it restricted the *safety* claims; removed in R23;
- F25: the model silently covered only `p ≥ 1` of the paper's range, a safety-coverage gap present since the first model.

*Rule:* timing premises name only environment events, sentence by sentence from the paper's network model. Run an independence ("used in") analysis. Look for degenerate instances (`Fin 1`, bounded sequences, empty relations) of every configuration premise.

**2.15 Contract fields corrected.** `quiescence` was quantified over unreachable states (R20/S5). Monotonicity fields needed `reachable st`. ACS Validity counts pairs, not validators (F18/P16). The rule kept: correct a field that misstates the paper; never weaken it to fit an instance.

**2.16 Statement corrections in the liveness proofs** (§4.5). Three relations were written as overwrites rather than `old || new`, so no monotonicity lemma held; they were rewritten monotone. Planned invariants turned out unnecessary, because run-level "first-flip" lemmas sufficed.
*Rule:* write updates monotone by syntax (`:= true`). Derive one-shot facts at run level instead of adding clump conjuncts.

---

## 3. Audit findings, and which classes recurred

**External audit** (`AuditReport.md`, Aristotle, 2026-08, of `bfeee8c`). Verdict: sound, faithful within declared abstractions. Findings:
1. An abstraction (DA re-encode) was load-bearing for speculative safety, and the docs understated its consequence. Fixed by modelling the check's *verdict* as an immutable predicate (`well_encoded`). That also cut manual cells 14 → 11, because the explicit hypothesis made divergent cells tractable.
2. The locality/M-frame audit table was wrong in two rows: an unlisted category of self-row negative reads.
3. Inclusion holds only at Merkle-root granularity, with the synchrony premise assumed. Scope note.
4. **No in-build non-vacuity witness for the largest model.** Still only partly closed: Chorus has no `sat trace`, because label enumeration is disabled and `decide` appears in `vote`'s bulk update. It is covered by a plain-Lean witness run instead.
5. A timing argument became a guard (`open_slot`).
6. Composition is contract-level, not refinement. One contract field was discharged by `rfl` (no content).
7. Stale prose.
8. Reproduction friction (batch size, `LD_LIBRARY_PATH`).

The auditor singled out three strengths: quorum axioms **proven** for a concrete family, so they cannot be contradictory; trust off and pinned; a named assumption inventory greppable at use sites. It also noted a `sorry` in a dependency (lean-smt) that only the axiom pins rule out.

**Later review passes in History.md**: the R16 "our modelling error" (phase gates the paper does not have); R21 independence analysis; R34–R41 fresh-reader locality audits; D11/D12 guide read-throughs; the MVBA supplement reviews (C1–C19, C16); findings P1–P20 sent to the paper's authors.

**Recurring classes:**
1. **Model narrower than the paper.** Guards the paper lacks, sends gated on the sender's later state, interface steps missing, `p ≥ 1` only, extra waits (F12). Safety cannot detect over-restriction. *This was the most common class.*
2. **Premises stronger than the paper's network**, making claims vacuous for real runs (F5, F11, F14, C16). Found by witnesses and by writing claims down.
3. **Configuration premises satisfiable degenerately** (F26, F28, F30), or a liveness claim false at the concrete instantiation while safety stayed green (§4.6 Finding 1: `mval_neg` gave non-proposers an entry, so `mvba_propose` was never enabled).
4. **Locality violations** missed by hand audit (four rounds).
5. **Abstraction consequences understated** in docs (Finding 1).
6. **Drifted numbers and inert configuration.** #12's timeout; a pre-port timing retired as impossible; `#veil_status` figures superseded; CI percentages mis-stated; Lean line-number citations drifting within a week; the "14 manual cells" spelled out in six files.
7. **Hybrid targets** causing spurious findings.

None of the 31 F-findings and none of the audit findings was a protocol bug. All were statement, premise or model-fidelity problems. The v1 receipt bug, found by the model checker, was a real paper bug.

---

## 4. Solver and performance traps, and how to shape a model

**Model shape (the transferable core):**
- **No ∃-quorum ghosts in guards that downstream VCs must re-derive.** They push quorum reasoning into every consumer and diverge e-matching. Materialise certificates as network relations formed by an explicit assembly action whose guard is the signature quorum (`msg_commitqc_*`/`broadcast_commitqc_*`). Record witnessed quorums in `aux_*` history relations read by no action (SKILL §6, BH #10). The MVBA followed this from its first spike and needed **no** manual cells at single-view scale.
- **Backing invariants for every certificate.** A certificate implies a supermajority of signatures, otherwise intersection never fires. Supermajority ∩ (f+1) facts need honest-counting axioms beyond intersection: `ByzNodeSetCounting`, proven for the concrete family (BH Build #1 table).
- **Thresholds stay first-order.** "At least f+1 correct signers" is outside `ByzNodeSet`'s language. Phrase arguments as two-supermajority intersection with an honest common member, and push counting into plain-Lean theorems over the concrete instance (Counting.lean, Pigeonhole.lean; MvbaPlan §2.6 correction).
- **Views as an abstract `TotalOrderWithMinimum`** with a `next` relation; no arithmetic reaches the solver. View-indexed local state stays monotone (`entered i v`, `voted i v`, "current view = max entered").
- **Non-inductive lemmas need EPR-style strengthening.** Lock persistence is proven in the paper by induction on views. Use a Paxos-EPR invariant over *all* lower views (`prepqc_blocks_lower_commits` with a ghost `blocked`).
- **Clump size dominates cost.** Proof witnesses had a flat size distribution dominated by the 97-conjunct clump (#14–15). One added invariant tipped three green cells into divergence (#11). A helper invariant naming a sub-protocol output of the current state cost 146 s of 180 on CI (8 s locally). A cell's time can vary 2.6–13.9 s with SMT declaration order under null edits. Cure: a helper invariant or a derivable guard stating what the solver re-derives.
- **Every axiom of an instantiated class is a hypothesis of every cell.** Adding the MVBA constraint doubled one step cell (61 → 120 s). `veil_smt_ignore` of unused fields measured no gain. Withheld fields still made one Conductor cell diverge (F26, undiagnosed). Keep fragments minimal and put non-solver fields in the upper class.
- **Atomic actions with bulk updates** (`vote`) beat chains of decomposed per-proposer steps. But an existential quorum witness inside a bulk update is a hard shape, and `decide (…)` in update right-hand sides breaks the trace pipeline (`Classical.propDecidable`). Decompose into per-tuple actions instead (`record_skip`).
- **Updates monotone by syntax** (`:= true`), so generated `.mono` lemmas apply. `old || e` is not recognised.
- **Action parameter lists ≤ 10.** Label enumeration derivation blows up. Model-check scaffolding is O(nᵏ) and unusable around 40 actions, so mutation tests run on a restricted mutant with a fixed scheduler, `sequential := true`.
- **Supplying a bridge fact as an explicit hypothesis** (`no_invalid_encoding`) can make divergent cells tractable.

**Tooling traps:**
- Solver options are captured at `#gen_spec`. `set_option … in #check_invariants` is silently inert (#12).
- `maxRecDepth` and `synthInstance.*` must be raised before `#gen_spec`, or clump pre-simplification fails **as a warning** and every VC re-simplifies. The first attempt burned 9+ CPU-hours.
- **Divergent vs slow.** If different subsets time out across budgets, it is e-matching divergence: write a manual cell. If a cell completes near budget, it is slow: raise the budget (60 → 180 s on 2026-09-10).
- **CI is the budget authority.** 6–17 s locally became 53–63 s on a 4-core runner; 18.9 s became 183 s (R35). Policy: cells over about 15–25 s cold locally become manual.
- **The cache hides derivation drift.** It is keyed by statement, so an edited tactic is not elaborated on a warm hit; solve cold once. An option that changes only proof terms (Bool-atom fold) needs a cache purge to show any effect.
- **Memory.** Info-tree retention in generated declarations OOM-killed CI at 13 GB. Fixed in the fork. Local macOS RSS did not predict the CI cgroup; measure on CI.
- **Wins worth having from day one:**
  - cheap non-SMT frame rung (80–96% of cells solver-free);
  - step rung via `grind`;
  - shared frame bridge, which halved cold CPU;
  - Bool-atom fold (replay 402 → 79 ms);
  - `unveil_local` instead of `unveil` for manual cells (0.4 s vs 22 s).
  - `precompileModules` was measured three ways and did not pay.
- **Hand proofs over generated systems.** Stay in the generated instance regime (no `DecidableEq` binders, `open Classical`). `first | …` over 40 frame lemmas times out in `whnf`; use `cases l`. A `match` on a label type does not reduce cross-module, so export `_iff`/`_cases` lemmas.

**What made manual cells necessary:** quorum-intersection cells (cert uniqueness, lock persistence, cross-view agreement), cells tipped into divergence by clump growth, and frame cells too slow on CI after the locality rebuild (64 Chorus, 9 MVBA today, per Architecture §2).

---

## 5. What made the result auditable (and when it arrived)

| Device | Introduced | Day one? |
|---|---|---|
| `veil.smt.trust false` everywhere | #16, 2026-07-10 (after ~6 builds trusted) | **Yes** |
| `#print axioms` pinned with `#guard_msgs` at the three standard axioms; index page `Cadence.lean` listing every end theorem and its pin | #18 (07-11); index 2026-08-17 | **Yes** |
| `#veil_status` coverage pin (n/n real), predicted by formula `(A+1)(I+1)+A·S` before each build | #26 | **Yes** |
| Quorum interface **proven** for a concrete family (`byzNodeSetFin`), not assumed | early | **Yes** |
| Named assumption inventory (Architecture §4) with tags appearing verbatim at use sites (`grep '(A-'`) | before the audit | **Yes** |
| Claims as `Prop` definitions written before any proof; premises as named `Prop`s, so none can become a hypothesis because a proof needed it | 2026-09-16 (liveness stage 2) | **Yes** |
| `Premises.md` ledger: role / plausible / satisfiable / used in / paper, plus independence analysis | R21–R23, R33 | **Yes** |
| Non-vacuity witnesses: one instance and run meeting all of a claim's premises (MVBA 09-29, Chorus R10 10-01, composed R32 10-04). Each found real bugs (missing halt, F11) | late | **Yes**: build the witness with the claim |
| Mutation tests: pinned counterexample, so a green build *requires* the violation (v1 refutation; NoLock) | 2026-08 / 09-08 | Yes, one per key guard |
| Spikes with negative controls for every tool mechanism a design rests on (`spikes/01–14`) | 2026-09-03 | Yes |
| Locality rules as a written checker spec plus a per-action audit table | R35, 2026-10-07 | **Yes**, before the first action |
| Paper label map and citation checker; single target in one home; target tags | R14, 2026-10-01 | **Yes** |
| Trust-surface page computed from oleans (`scripts/TrustSurface.lean`): footprints, declared axioms (none), which contracts have instances | 2026-10-06 | Yes |
| Guide whose every status box is computed from the build (Verso) | D1–D12, October | Later is fine, but keep its "states no fact of its own" rule |
| One home per fact; living docs in present tense; history in a ledger, superseded content marked, not edited | R33, after the "14 manual cells in six files" drift | **Yes** |
| File-relative links, checked; cite Lean by declaration name, never line number | 2026-09-29 onward | Yes |
| `…_toSafety` `rfl` lemmas; "no full instance fabricated" rule; ideal model as consistency witness of an assumed module | 2026-09-10 / 10-06 | Yes |
| Exhaustive, disjoint label classification pinned by theorem (`label_classified`) | 2026-09-16 | Yes |
| Model-conformance monitor (outside the trust base) | early | Optional |

Key observation from CompositionContracts §7 ("Vacuity does not compose"): per-module `sat trace`s say nothing about the composition. A witness of the **composed** system is required, and liveness is the principled fix.

---

## 6. Process lessons

- **Validate pipeline and structural changes on the small model first.** FallbackReceipt was the "cheap validation leg"; the MVBA was single view first, then full. The Conductor and glue are about 1 min cold. Keep models build-independent (none imports the big one; contracts live in their own file) so editing a small model never re-runs the big family.
- **Scratch loop.** `#prove_vc` cells in a scratch file importing the built model, run through `scripts/scratch.sh` (plain `lake env lean` lacks the solver plugins and aborts with no diagnostic). End the tactic early to read the goal. Scratch-proven cells warm the cache.
- **Budget re-solves.** Any edit to the large model file, even a comment, rebuilds its proof family. Any edit to a contract class moves every consumer VC. **Bundle** every model- and contract-touching change of a phase into one cold re-solve. Classify each planned change as cold or warm up front. One expensive build at a time.
- **Workshop statements before Lean.** The plans repeatedly say "the dominant risk is statement churn", and the outcome agreed: F1–F31 were statement and premise issues. Order of work: statements only (S2), then proofs, then witness. Statement fixes go in one commit ahead of the proofs. Proving each claim and building the witness are the bug-finders.
- **Stage with explicit reassessment points** ("reassess after step N"), each stage independently mergeable. Sizing estimates were roughly right in sessions but wrong about where the cost lay: frame and stability lemmas, inventories (fairness), and churn.
- **Session protocol.** One worktree branch and PR per session off master; the next starts after merge. A design document (with costed alternatives and a predicted pin) goes before the build. Owner decisions are flagged and recorded per finding. Each session record lists:
  - families cold/warm;
  - pins predicted vs actual;
  - ✅/❌/💥/⏱/♻ counts;
  - declarations re-established;
  - findings opened/closed;
  - "plan changes made in Rn".
- **Parallel legs** need collision rules: shared files are read-only, contract edits are joint decisions, one leg owns each shared concept, and re-solves are serialised.
- **Kick-off and done records** per stage, with "corrections to the plan" and "what an auditor should know", made resumption across sessions possible. CLAUDE.md (hard rules, each "has bitten before") and the skill file carried the working knowledge.
- **Distinguish "our modelling error" from "paper finding"** in the record, and keep a findings page for the authors. Report slack (F4: the proof gives 4Δ where the paper says 5Δ) as separate `_sharp`/`_tight` theorems, keeping contract fields at the paper's values.
- **Time-box optional work** and record why it was declined (the second Chorus witness through the MVBA arm, which is still open).

---

## 7. Recommendations for a fresh start (prioritised)

1. **Day-one trust scaffolding.** Index page with `#guard_msgs` axiom pins, `trust false`, `#veil_status` pins with the cell formula, CI cold-solve on the slowest target runner, all before the first invariant.
2. **Pin one paper revision** (main body plus any supplement) with one home, a generated label map, and the citation checker. Model headers name no revision.
3. **Write `Locality.md` before any action.** Actors, kinds of state (`msg_*` sender-indexed, `local_*` owner-indexed, `aux_*` unread, environment), permissions and Byzantine prohibitions. Keep the audit table per action from the first commit. A post-quantum, certificate-free, signature-free design makes this *more* critical: without signatures, "who may write `msg_x i …`" is the whole authentication model and must be stated as a rule about channels, not signatures. Plan for the mechanical locality checker (TODO's V line) early.
4. **Model the whole module interface on day one.** Inputs, outputs, participate/abandon, halt-after-decide, decision handoff. Caller conditions in rely form.
5. **Contracts as two-level classes over explicit state**, consumed by `instantiate`. Never restate. Minimal first-order fragment. One documented bridge at most.
6. **Shape for the solver:**
   - certificates materialised by assembly actions;
   - backing invariants;
   - honest-counting class proven for the concrete quorum family;
   - views as abstract orders;
   - monotone syntactic updates;
   - parameters ≤ 10, no `decide` in updates;
   - EPR-style strengthening for view-change locks.

   For a **signature-free BA**, thresholds are over *received messages from distinct senders* (e.g. f+1 echo amplification, 2f+1 ready). Encode "received from sender j" as sender-indexed relations, and thresholds as `∃ q, quorum q ∧ ∀ j ∈ q, msg … j`, formed once by the receiving validator into a local record (the "own assembly" rule of R3/R4), never as a guard ghost consumers re-derive. Expect quorum-intersection manual cells. Spike them at single-round scale first.
7. **Use the family shape (registry / proof files / certificate) for any large model.** Validate every pipeline change on a small sibling model.
8. **Fairness by construction.** Fired-once guards on every fair action, adversary steps as separate unfair actions, an explicit fair-label class, acceptance lemma proven, labels without witness or result parameters.
9. **Liveness and bounds in plain Lean over runs.** The clock in `TimedRun`. Claims and named premises as `Prop` definitions before proofs. Premises name only environment events, with an owed-condition per hop and obligations only between correct parties. A non-vacuity witness built *with* each claim. A composed witness. If the signature-free BA is **randomised**, probability-1 termination is outside this deductive framework (History "From Liveness.md" §2): decide early whether to restrict to a deterministic partially synchronous variant or to axiomatise the coin and argue the probability on paper.
10. **Docs discipline from the start.** One home per fact, present-tense living docs plus a History ledger, file-relative checked links, cite Lean by name. Assumption tags greppable at use sites. A premises ledger with "used in" and degenerate-instance checks.

**Open items not to inherit** (TODO.md, ChorusDesign §9–§10):
- **No locality checker.** The locality rules are hand-audited and a violation does not fail the build. This is the top item of the assumption inventory. Design the new models so the rules are syntactically checkable (naming prefixes, index positions, polarity), and build the checker early.
- **The async-soundness simulation is meta-level** (ChorusDesign §10.1). Consider proving the monotone → async simulation, or a per-action monotonicity frame check, rather than arguing it.
- **No in-build `sat trace` for the big model.** Its causes were label enumeration disabled for size and `decide` in a bulk update. Avoid both, or plan a plain-Lean witness from the start.
- **A primitive class with no instance** (`ThresholdIBE`), which could be contradictory. Give every crypto/primitive class (in a PQ setting: whatever replaces threshold IBE, plus hash/commitment classes) a model instance.
- **An assumed module with only an ideal model** (ACS). Prefer instantiating sub-protocols, as the MVBA was.
- **Composition is contract-level, not refinement.** Single slot only. No epochs or proposer rotation. A fast-path-only witness leaves the fallback/MVBA bridge satisfied vacuously (TODO "A Chorus run through the MVBA arm").
- **`veil_smt_ignore`d fields still perturb queries** (undiagnosed); keep fragments minimal instead.
- **Liveness inside Veil** (liveness-to-safety, fairness syntax) is still fork work.
- **The monitor's MVBA leg is a non-deciding stub.**
