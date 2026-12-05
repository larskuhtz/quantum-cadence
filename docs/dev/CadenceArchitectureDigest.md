# Cadence formalization — architecture digest for Quantum Cadence

Source: `/home/lkuhtz/c/fv/cadence` at `master` (HEAD `0d69ef5`), read-only. Lean
`leanprover/lean4:v4.32.0`, Veil fork `larskuhtz/veil @ port/integration`.
All file paths below are relative to that repository root; declarations are
cited by name. Verbatim excerpts are marked as such; everything else is a
summary.

The one-paragraph picture: each protocol is a **Veil model** (a relational
transition system over first-order state, with `safety`/`invariant` clauses).
Small models are swept in-file; large ones are a **file family** — a model file
that only persists VC *statements*, one proof file per action, and a
`Certify.lean` that composes the per-action preservation lemmas into
`invariants_of_reachable` and pins `#veil_status`. Modules talk to each other
only through **two-level contract classes** in `Cadence/Interfaces.lean`: a
first-order `XSafety` fragment that a consumer model `instantiate`s (so the
contract's axioms become solver hypotheses), and an `XTemporal` level over
explicit timed runs, consumed only in plain Lean. A provider proves
`XSafety` from its certificate in a `Compose.lean`, proves `XTemporal` from
named premises in plain Lean, and joins the two by `{ S, T with }`.
Liveness lives entirely outside Veil, over labelled timed runs
(`Fairness.lean`, `Timed.lean`). Every end theorem's axiom footprint is pinned
on one page (`Cadence.lean`).

---

## 1. Veil as used here

### 1.1 DSL commands and tactics (one line each)

Declarations inside `veil module M … end M`:

| Command | Meaning |
|---|---|
| `veil module M` / `end M` | open/close a Veil module (namespace + module state). |
| `type t` | an uninterpreted sort (becomes a type parameter of the generated `State`, `Theory`, `Label`). |
| `enum Phase = { a, b, c }` | a finite enumerated sort (generates `Phase_EnumClass`; consumers carry `[Phase_Enum : Chorus.Phase_EnumClass Phase]`). |
| `instantiate x : C args` | a class constraint on the module: every field (axiom) of `C` becomes a hypothesis of every VC. Used for `ByzNodeSet`, `ByzNodeSetCounting`, `TotalOrderWithMinimum`, `FaultModel`, and the contract fragments (`MVBASafety`, `SlotConsensusSafety`, `OrchestratorSafety`, `ACSSafety`). |
| `relation r (a : A) (b : B)` | mutable Bool-valued relation (state). |
| `function f : A → B` / `function f (a : A) : B` | mutable function (e.g. `local_path : node → PathChoice`; the glue's `sc_state (s : slot) : scstate`). |
| `individual x : T` | mutable 0-ary state (e.g. `phase : Phase`, `mvba_st : mstate`). |
| `immutable relation / function / individual` | configuration, fixed per execution; bundled into the generated `M.Theory` structure (e.g. `Mvba.Theory = ⟨ent, valid, leader⟩`). |
| `#gen_state` | close the state declarations; generates `M.State`, field representation, `Theory`. Needs raised budgets at Chorus scale (Veil raises heartbeats internally). |
| `assumption [name] φ` | axiom about **immutable** components only (e.g. `leader_functional`, `[mvba_init] mvba.init mvba_init_state`); ends up as the `assumptions` conjunct of the system's `init`. |
| `ghost relation g (args) := φ` | derived predicate (macro over state), used in guards/invariants (certificates as `∃ q, supermajority q ∧ ∀ r, member r q → msg_… r …`). `theory ghost relation` = over immutable state only. |
| `after_init { r A B := false … }` | initial state; capital single letters are universal indices in bulk assignments. |
| `action a (p : P) … { require φ; r p := true; x := e }` | a transition; `require` = guard; assignments are the update (bulk updates with capital indices allowed). ≤ 10 parameters (label enumeration blows up). |
| `safety [name] φ` | a headline safety property (checked like an invariant; separate name class for readers). |
| `invariant [name] φ` | an inductive-strengthening conjunct. Order is thematic; proofs look conjuncts up by name. |
| `step_property [name] { … r' … }` | a two-state fact (primed = post-state) checked per action like an invariant; exported as `M.<name>_step`, `M.reachable_<name>_step`. Costs one cell per action. |
| `#gen_spec` | assemble the spec: generates VCs, `M.relationalTransitionSystem`, `trSimp` lemmas, generated step lemmas (`M.f.mono`, `M.a.frame_f`, `M.f.init`), and (with `veil.gen.vcRegistry`) persists every VC statement in the olean. Solver options for in-file dischargers are **captured here**. |
| `#check_invariants` / `#check_action a` | in-file sweep (small models only; Cadence glue and Conductor). |
| `#gen_theorems` | persist each in-file discharged VC as a named kernel-checked theorem plus per-action preservation lemmas (small models). |
| `#prove_vc M a p by tac` | (cross-file) prove one registry cell by hand; the statement comes from the registry, the following `#prove_action` consumes it after a statement check. |
| `#prove_action M a` | (cross-file) re-create every registered VC of action `a`, discharge (cheap rung, then cvc5 with reconstruction), persist as theorems, emit `M.Proofs.step_<a>` (or `init_case`). |
| `#gen_proof_files M` | one-time scaffold of the proof family (files then hand-owned). |
| `#gen_composition M` | (run in `namespace M`) assemble preservation lemmas into `M.invariants_of_reachable` + one `M.reachable_<property>` per conjunct, extracting the canonical instantiation from `M.relationalTransitionSystem`. |
| `#veil_status M [table]` | audit: per registry cell, is a real, statement-matching, kernel-checked theorem in scope, and the axiom union. Pinned with `#guard_msgs`. |
| `#check_invariants M`, `#check_action M a`, `#check_vc M a p` | cross-file check forms (no persistence). |
| `#check_invariant name`, `#check_vc a p` | this repo's own targeted in-file checks (`Cadence/Tooling.lean`). |
| `#model_check interpreted { sorts := … } { theory := … } (sequential := true)` | explicit-state exhaustive check of a concrete instance; prints violation trace. Requires `veil.gen.modelCheckScaffolding` (on by default; Chorus turns it off). |
| `sat trace { a1 a2 … assert φ }` | SMT reachability sanity check (non-vacuity of a scenario). `sat` verdict is trusted (non-load-bearing). Must come last in the file. |
| `#gen_monitor` | emits a trace-conformance monitor (only in `Cadence/Monitor/`). |
| `attribute [veil_smt_ignore] C.field` | withhold a class field from the solver (it stays a declared axiom). Used once: six `MVBASafety` fields with `∃` conclusions no consumer cell reads. |

Tactics used in manual cells (all Veil's own, from `Veil/Frontend/DSL/Tactic.lean`):

| Tactic | Meaning |
|---|---|
| `unveil_local` | open a VC goal in local-WP form without simplifying the invariant clump (≈0.4 s vs ≈22 s for `unveil` on Chorus). Introduces `st`, `th`, `hinv`, guards. |
| `veil_inv_have h := <invariant>` | project one conjunct of the clump **by name** (index derived from the model's `Invariants`, with a length check). |
| `veil_solve_wp` | the automatic discharger's solver step (cvc5 + reconstruction). |
| `veil_solve_frame` / `veil_solve_step_frame` | the cheap rungs (frame projection; `grind` for step properties). |
| `trSimp` simp set | exactly each action's `derived_eq`/`tr` lemmas; used by hand-written two-state facts (`mvba_tr` macro). Do not use `actSimp`/`nextSimp` there. |

### 1.2 The smallest full family: `FallbackReceipt`

Files: `Cadence/FallbackReceipt.lean` (518 lines, model), `Cadence/FallbackReceipt/Proofs/*.lean`
(10 files × 32 lines: one per action + `Init`), `Cadence/FallbackReceipt/Certify.lean` (41 lines),
`Cadence/FallbackReceipt/Totality.lean` (276 lines, plain-Lean pigeonhole over the certificate).

**Model skeleton (verbatim excerpts, header prose elided).**

```lean
import Veil
import Cadence.Tooling

/-! # FallbackReceipt — the fallback receipt/propose layer … (long header) -/

veil module FallbackReceipt

/-- Validator identity. -/
type node
/-- Validator sets, with the quorum predicates of `ByzNodeSet`. -/
type nodeset
type proposer
type merkle_root

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet

/-- `r`'s vote carries a verified FastQC for `(p, m)`. -/
relation carried_fastqc (r : node) (p : proposer) (m : merkle_root)
relation carried_pos (r : node) (p : proposer) (m : merkle_root)
relation carried_neg (r : node) (p : proposer)
relation accepted (r : node)
relation built_fastqc (p : proposer) (m : merkle_root)
relation built_equiv (p : proposer)
relation built_fbqc_pos (p : proposer) (m : merkle_root)
relation built_fbqc_neg (p : proposer)
individual proposed : Bool

#gen_state

/-- `|M_i| ≥ 2f+1` — the propose trigger … -/
ghost relation received_supermajority :=
  ∃ q, nset.supermajority q ∧ ∀ r, nset.member r q → accepted r

/-- `f+1` matching positive signed entries in `M_i` … -/
ghost relation fbqc_pos_available (p : proposer) (m : merkle_root) :=
  ∃ q, nset.greater_than_third q ∧
    ∀ r, nset.member r q → accepted r ∧ carried_pos r p m

after_init {
  carried_fastqc R P M := false
  carried_pos R P M := false
  carried_neg R P := false
  accepted R := false
  built_fastqc P M := false
  built_equiv P := false
  built_fbqc_pos P M := false
  built_fbqc_neg P := false
  proposed := false
}

/-- `r`'s own positive signed entry for `(p, m)` arrives in its vote. -/
action deliver_entry_pos (r : node) (p : proposer) (m : merkle_root) {
  require ¬ accepted r
  require ∀ M, ¬ carried_fastqc r p M
  require ∀ M, ¬ carried_pos r p M
  require ¬ carried_neg r p
  carried_pos r p m := true
}

/-- Third case, positive: … `f+1` matching positive signed entries form a FallbackQC. -/
action build_entry_fbqc_pos (p : proposer) (m : merkle_root) (q : nodeset) {
  require ¬ proposed
  require received_supermajority
  require ¬ entry_built p
  require ∀ M, ¬ ev_fastqc p M
  require ¬ equiv_available p
  require nset.greater_than_third q
  require ∀ r, nset.member r q → accepted r ∧ carried_pos r p m
  built_fbqc_pos p m := true
}

safety [certified_propose]
  proposed →
    ∀ (P : proposer),
      (∃ M, ev_fastqc P M) ∨ equiv_available P ∨
      (∃ M, fbqc_pos_available P M) ∨ fbqc_neg_available P

invariant [accepted_entries_complete]
  ∀ (R : node) (P : proposer),
    accepted R →
      (∃ M, carried_fastqc R P M) ∨ (∃ M, carried_pos R P M) ∨
      carried_neg R P

invariant [carried_pos_unique]
  ∀ (R : node) (P : proposer) (M M2 : merkle_root),
    carried_pos R P M ∧ carried_pos R P M2 → M = M2
-- … 18 more invariants (exclusions, "built ⇒ backed", lifted propose guards)

set_option veil.smt.trust false
set_option veil.gen.vcRegistry true
set_option veil.cache.proofs true

#gen_spec

#model_check interpreted
  { node := Fin (3 * 1 + 1), nodeset := ByzNSet (3 * 1 + 1),
    proposer := Fin 1, merkle_root := Fin 2 } {}

end FallbackReceipt
```

Notable design points: the model is one receiving validator (all state local);
"build totality" (one of three cases always applies) is deliberately **not** a
declared invariant because partitioning a quorum by value needs set
comprehension (outside `ByzNodeSet`'s first-order language) and is not even true
in every model of the axioms; it is proven in plain Lean over the concrete family
`byzNodeSetFin n f` in `Totality.lean` (`build_totality_of_reachable`) from the
SMT-proven `accepted_entries_complete`, lifted via the certificate. The
`#model_check` at n=4 is a redundant regression (23 975 states).

**One proof file, verbatim** (`Cadence/FallbackReceipt/Proofs/BuildEntryFbqcPos.lean`, minus the header docstring):

```lean
import Cadence.FallbackReceipt
import Cadence.ProofPrelude

open Veil FallbackReceipt

-- The no-trusted-solver rule … stays written out per proof file so
-- it remains greppable; …
set_option veil.smt.trust false
veil_proof_options

namespace FallbackReceipt.Proofs

#prove_action FallbackReceipt build_entry_fbqc_pos

end FallbackReceipt.Proofs
```

Larger families add `veil_large_clump_budgets` after `veil_proof_options` and
put manual cells before `#prove_action`. A manual cell (verbatim, from
`Cadence/Mvba/Proofs/TimeoutQc.lean`):

```lean
#prove_vc Mvba timeout_qc tc_lock_backed by
  unveil_local
  veil_inv_have h_tc_lock_backed := tc_lock_backed
  clear hinv
  intro _ _ _ _ _ _ _ _ _ _ _ S V W E hl
  obtain ⟨h1, h2, q, hq, hm⟩ := h_tc_lock_backed S V W E hl
  refine ⟨h1, h2, q, hq, fun r hr => ?_⟩
  rcases hm r hr with h | ⟨W', ⟨x, hx⟩, hle⟩
  · exact Or.inl h
  · exact Or.inr ⟨W', ⟨x, fun _ => hx⟩, hle⟩

#prove_action Mvba timeout_qc
```

Argument-carrying cells (quorum intersection) look like `Chorus/Proofs/Vote.lean`'s
`fb_neg_no_pos_quorum`: `unveil_local`, several `veil_inv_have`, `clear hinv`,
then an explicit `cnt.supermajorities_share_third qv x hqv_sup hsup` and case
analysis on `if i = r then … else …` post-state rows. One cell there opts out
of the Bool-atom fold: `set_option veil.smt.foldBoolAtoms false in
#prove_vc Chorus vote fastqc_complete_implies_mvba_evidence by veil_solve_wp`.

**Certify, verbatim** (`Cadence/FallbackReceipt/Certify.lean`, minus prose):

```lean
import Cadence.FallbackReceipt.Proofs.Init
import Cadence.FallbackReceipt.Proofs.DeliverEntryFastqc
-- … one import per action …
import Cadence.FallbackReceipt.Proofs.Propose

open Veil FallbackReceipt

namespace FallbackReceipt

#gen_composition FallbackReceipt

end FallbackReceipt

/--
info: 'FallbackReceipt.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FallbackReceipt.invariants_of_reachable

/-- info: #veil_status FallbackReceipt: 220/220 real; axioms: propext, Classical.choice, Quot.sound -/
#guard_msgs in
#veil_status FallbackReceipt
```

**`Cadence/ProofPrelude.lean` in full (82 lines), verbatim:**

```lean
import Veil

/-! # Shared prelude for the per-action proof files

The verified-module file family ([Architecture.md](../docs/Architecture.md)
§6) puts one `<Model>/Proofs/<Action>.lean` file per action next to the
model. Those files are generated from a common scaffold and are, apart from
the action name and the occasional manual cell, identical. This module
carries the parts they share:

* **`veil_proof_options`** and **`veil_large_clump_budgets`** — the
  option blocks each proof file must set, together with the reasoning for
  each option, stated once instead of once per file. One option is
  deliberately *not* here: `veil.smt.trust false` stays written out in
  every proof file, so the repository's no-trusted-solver rule remains
  checkable by grepping the files that rely on it rather than by reading
  this macro.

The two tactics the manual cells use — `unveil_local`, the cheap
counterpart of `unveil` that leaves the invariant clump unsimplified, and
`veil_inv_have h := <invariant>`, which projects a single conjunct out of
that clump *by invariant name* — are Veil's own
(`Veil/Frontend/DSL/Tactic.lean`), where they are also the two halves of
the discharger's cheap first rung `veil_solve_frame`
([Dependencies.md](../docs/Dependencies.md)). They need no `open` beyond
`Veil`.

Nothing here is part of any theorem's trust base: these commands only set
options. -/

open Lean Elab Command

/-- The option block every Veil proof file in this development sets — except
`veil.smt.trust false`, which each file writes out itself: the
no-trusted-solver rule is the repository's headline claim ([README.md](../README.md)),
and keeping the literal in every file keeps it greppable.

* `veil.smt.timeout 180` — three times Veil's 60 s default. Not because
  any cell needs 180 s to solve, but because the budget has to be sized for
  the *slowest machine that runs the family cold*, and that is CI (a 4-core
  `ubuntu-24.04-arm` runner at `BATCH=1`, with no proof cache), not a
  workstation: on the same file, `fb_sign_neg × inclusion_no_honest_fb_neg`
  took 6.2–17.0 s on a workstation and 62.5 s on CI — a *completed* solve
  that overran the default. Raising the budget is close to free: a timeout
  bounds a **failing** search only, so a green run costs the same wall clock
  either way. It is not a licence to ignore a slow cell — a cell that starts
  needing minutes is diverging, and the remedy for that is a manual proof,
  not a bigger number ([CLAUDE.md](../CLAUDE.md), "Build", "Distinguish
  *slow* from *divergent*").
* `veil.cache.proofs true` — consume the proof-cache entries earlier
  solves stored and store fresh ones. Every hit is kernel-replayed
  (`veil.cache.kernelReplay`), so the cache skips *search*, not checking.
* `linter.unreachableTactic` / `linter.unusedTactic` off — a kernel-replay
  hit consumes a manual `#prove_vc … by <tac>` cell at the command level
  and never elaborates the `by` suffix, which those two linters would
  otherwise flag. That is by design here — and it also means a warm cache
  green-lights a cell without exercising its tactic script, so an edited
  cell must be solved cold once (the cache discipline in
  [CLAUDE.md](../CLAUDE.md), "Build"). `linter.unusedTactic` is Mathlib's, so it is switched off only
  where an import registers it (the Chorus family, through
  [Primitives.lean](Primitives.lean)); elsewhere there is nothing to switch off. -/
elab "veil_proof_options" : command => do
  for stx in #[← `(command| set_option veil.smt.timeout 180),
               ← `(command| set_option veil.cache.proofs true),
               ← `(command| set_option linter.unreachableTactic false)] do
    elabCommand stx
  if (← getOptionDecls).contains `linter.unusedTactic then
    elabCommand (← `(command| set_option linter.unusedTactic false))

/-- The elaboration budgets a model with a large invariant clump needs.

These mirror the budgets the defining model file sets before `#gen_spec`:
on the cross-file path the VC statements are re-created in *this* file, so
this file has to afford the same instance search and recursion depth. Too
small a budget shows up as an elaboration failure, not as an unsound
proof. -/
elab "veil_large_clump_budgets" : command => do
  for stx in #[← `(command| set_option synthInstance.maxHeartbeats 2000000),
               ← `(command| set_option synthInstance.maxSize 4096),
               ← `(command| set_option maxRecDepth 8192),
               ← `(command| set_option maxHeartbeats 1000000)] do
    elabCommand stx
```

(Doc drift spotted: the prose says CI runs at `BATCH=1`; `scripts/revalidate.sh`
records CI moved to `JOBS=2` on 2026-10-03.)

### 1.3 Which options are set where, and why

There are **no package-level `leanOptions`** (`lakefile.lean` says so on purpose:
options live next to their reasoning, and solver options are captured at
`#gen_spec`, so a package default would be an invisible second place).

| Option | Where | Why |
|---|---|---|
| `veil.smt.trust false` | every model file just before `#gen_spec` (governs the in-file background `doesNotThrow` dischargers / in-file sweeps), **and written literally** in every proof file (read at tactic runtime on the cross-file path) | every cvc5 `unsat` is reconstructed and kernel-checked; headline claim, kept greppable. |
| `veil.gen.vcRegistry true` | family model files (Chorus, Mvba, FallbackReceipt) before `#gen_spec` | persist VC statements (≈2 KB/VC of olean); the proof files' only statement source. |
| `veil.cache.proofs true` | model files (for background dischargers) and every proof file (via `veil_proof_options`) | content-addressed cache in `.lake/build/veilcache/`, keyed by VC **statement**; hits are kernel-replayed; skips search only. Hides derivation drift: an edited manual cell must be solved cold once. |
| `veil.smt.timeout 180` | proof files (`veil_proof_options`); the two small models set it in the model file before `#gen_spec` | sized for cold CI (4-core runner, `JOBS=2`, no cache; cells 3–8× slower). |
| `veil.vc.cheapRung` | **not set in this repo** — on by default in the fork | each cell's discharger is `first | veil_solve_frame <inv> | veil_solve_wp`; closes frame cells (≈80–90 % of Chorus cells) with no solver. Step-property cells get `first | veil_solve_step_frame | veil_solve_step` (`grind`, heartbeat-bounded by `veil.vc.stepRungHeartbeats`). Rung-closed cells never enter the cache. `veil.vc.frameBridge` (default on) proves the local-WP bridge once per action. |
| `veil.smt.foldBoolAtoms` | default on in the fork; turned off for exactly one cell with `set_option … in` | shrinks reconstructed proof terms (per-cell replay 402 ms → 79 ms; warm suite 654 s → 389 s; proof olean ~30 MB → 11–12 MB). Toggling needs a cold re-solve (cache keyed by statement). |
| `synthInstance.maxHeartbeats 2000000`, `synthInstance.maxSize 4096`, `maxRecDepth 8192`, `maxHeartbeats` (2–4M) | file-level, before `#gen_spec` in Chorus/Mvba; mirrored by `veil_large_clump_budgets` | otherwise the invariant clump's pre-simplification instance (`LocalRProp`) fails **as a warning** and every VC re-simplifies the clump (minutes → hours). `maxRecDepth` also before action declarations (each statement nests an `openStateAround`). Never `set_option … in` around a Veil command. |
| `veil.gen.modelCheckScaffolding false` | Chorus only | label enumeration instances are O(nᵏ) in actions; at 56 actions `#gen_spec` cannot elaborate. |
| `veil.gen.executableActions true` | Chorus only | emits executable extraction for the conformance monitor. |
| `veil.report.witnessSizes true` | Chorus only | diagnostic. |
| `linter.unreachableTactic/unusedTactic false` | proof files | cache hits never elaborate `by` blocks. |

---

## 2. Fault and network abstraction

### 2.1 How the models represent the network

- **Global monotone message pool, not per-validator inboxes.** Every message type
  is its own `msg_*` relation with the **sender first** (e.g. Mvba
  `msg_prepare r v e`, `msg_timeout_qc r v w e`, `msg_tc_lock s v w e`; Chorus
  `msg_vote_pos_sig r j m`). Writes are only `:= true` (or `old || …`). A correct
  validator reads other validators' messages **only in positive position**; a
  message on the network is one it *may* have received. Delivery is not
  tracked in the model; timing premises over runs say when a consuming step is
  owed. Soundness argument (ChorusDesign §3.2): any async execution with
  per-recipient delivery sets `R_i` is simulated by taking the pool as `⋃ R_i`;
  since reads are positive and nothing forces a read, async-reachable ⊆
  monotone-reachable, so safety transfers.
- **Point-to-point messages** carry a recipient index (Chorus `msg_chunk s i j m`,
  sender first, recipient second); a correct validator reads one only at its own
  recipient index. This is what keeps selective-revelation attacks expressible.
- **Where a rule reads absence ("among the votes I received, none …"), the model
  adds receipt rows in local state**: Chorus `receive_vote_pos/neg` record
  `local_vote_rcv_pos i r j m` (first entry per sender per proposer), and
  `fb_sign_neg` reads those rows negatively (own local state, rule R1). FallbackReceipt
  models one receiver entirely through such rows (`carried_*`, `accepted`).
- **Certificates.** Transferable certificates are ghost relations over the
  signature rows (`∃ q, nset.supermajority q ∧ ∀ r, nset.member r q → msg_…`).
  In Mvba, certificates are additionally **formed by an explicit step in local
  state and sent under the former's name** (`adopt_prepqc` writes
  `local_prepqc i v (ent x)` and `msg_prepqc i v (ent x)`; `form_own_commitqc`,
  `form_own_tc_lock/nolock`), with the quorum `q` as an action parameter and a
  local "not already" record. This keeps `∃`-quorum ghosts out of consumers'
  guards and gives every fair action a self-disabling guard (needed for weak
  fairness over quorum sorts).
- **Validator-local state** is monotone and view-indexed in Mvba (`entered i v`,
  `voted i v`, `accepted i v x`, `local_prepqc i w e`, `timed_out i v`,
  `commit_sent i v`, `proposed_in l v`, `decided i x`, `tc_formed i v`,
  `decided_qc i v e`, `timer_expired i v`). "Current view" is the ghost
  `in_view i v := entered i v ∧ ∀ V, entered i V → vord.le V v`; "v > lastVoted"
  is `∀ W, voted i W → vord.lt W v`. Mutable current-view fields were avoided
  because they would pull strong fairness into liveness.
- **Time in safety models** is at most a phase marker: Chorus `enum Phase` +
  environment actions `advance_to_*`; Mvba `timer_expired i v` set by the
  validator's own `expire_timer` (one tick, no arithmetic). Views use
  `instantiate vord : TotalOrderWithMinimum view` (`vord.zero`, `vord.next`,
  `vord.lt`, no arithmetic reaches the solver).

### 2.2 Byzantine validators and authentication

- Fault pattern: `nset.is_byz : node → Bool` from `ByzNodeSet` (Chorus, Mvba,
  FallbackReceipt), or `fm.byz` from `FaultModel` (glue, Conductor). Correct
  actions carry `require ¬ is_byz i` on the actor; Byzantine actions are
  `byz_*` with `require is_byz r`.
- **Signatures are not a class.** Unforgeability is modelled by absence: a row
  with a correct signer is only written by that signer's correct action; a
  Byzantine action writes only rows at its own sender index. Domain separation
  is "one relation per message type". Certificates cannot be forged: Byzantine
  aggregation actions (`byz_form_prepqc`, `byz_form_commitqc`, `byz_form_tc_*`)
  require the `2f+1` underlying signature rows, and write the certificate under
  the Byzantine node's own name. A Byzantine timeout may carry only an existing
  certificate (`byz_timeout_qc` requires `msg_prepqc s w e`).
- **Equivocation**: Byzantine nodes may write many rows (any `Pre-Prepare`,
  `Prepare`, `Commit`, `Timeout`). "At most one per sender" is expressed (a) for
  correct senders by own-local guards (`¬ proposed_in l v`, `∀ W, voted i W → W < v`,
  `¬ commit_sent i v`) and then proven as invariants (`honest_preprepare_unique`,
  `accepted_unique`, `local_prepqc_unique`); (b) at receivers by fired-once
  receipt rows ("the first entry per sender"); (c) for conditional properties
  as an explicit anti-monotone ghost hypothesis (Chorus `no_equivocation`).
- Byzantine reads are unconstrained (stronger adversary than the paper's).
  Byzantine actions are unfair (F-byz: no fairness premise on `byz_*` labels).

### 2.3 `docs/Locality.md` — the rules, verbatim

State kinds (Locality §2): **Local** (owner index first, `local_*` plus a named
list), **Network** (`msg_*`, sender at fixed position, recipient for p2p),
**Environment** (global time: Chorus `phase`, Conductor `now`), **Sub-protocol**
(abstract state of an `instantiate`d contract, read/changed only through contract
operations), **Auxiliary** (`aux_*`; written by any action, read by none).

§4.1, correct validator `x` reads only (verbatim table rows):

| Rule | Read | Check |
|---|---|---|
| **R1** | its own local rows, in either polarity | syntactic |
| **R2** | network rows in positive position; a point-to-point row only at recipient `x` | syntactic (polarity of the occurrence, ghosts unfolded) |
| **R3** | network rows at sender `x`, in either polarity: what it has sent is its own state | syntactic |
| **R4** | environment state (global time) | syntactic |
| **R5** | configuration and its parameters; the fault predicate only at `x` (the actor guard `¬ is_byz x`) | syntactic |
| **R6** | the sub-protocol's operations at index `x` (`mvba.decided mvba_st x v`, `mvba.certifies mvba_st x c e`): an interface operation a guard reads takes the actor's index, unless it is global time (R4) or a pure function of its arguments (R5) | syntactic; *semantic step*, per instance: that the instance defines the operation at `x` from what `x` holds (§5) |

and writes only:

| Rule | Write | Check |
|---|---|---|
| **W1** | its own local rows | syntactic |
| **W2** | network rows at sender `x`, only by `:= true` (or a disjunction with the old value) | syntactic |
| **W3** | the sub-protocol state, only as `st := next` after `require <c>.<input> st x … next` | syntactic; *semantic step*: that an input changes no other validator's part, which is the contract's frame fields |

§4.2, Byzantine validator `x` (prohibitions, verbatim):

| Rule | Prohibition | Check |
|---|---|---|
| **B1** | it writes no correct validator's local state and no environment state; it writes network rows only at sender `x`, and only by `:= true` | syntactic |
| **B2** | it forges no signature: a row carrying a correct validator's signature is sent only by that validator, a certificate is formed only from signatures on the network, and a proposer-signed root only exists if its proposer signed it (`msg_proposer_signed`) | syntactic: the guard reads the signature's network row positively |
| **B3** | it changes the sub-protocol state only through the contract, whose own Byzantine behaviour is the implementing model's | syntactic |
| **B4** | it sends no message that every correct receiver would reject: the check a correct receiver applies is stated as a guard on the Byzantine sender | syntactic; listed below, each one a gap |

(The B4 table is empty: no model puts receiver checks on Byzantine senders.)
§4.3: the environment touches only environment state; a sub-protocol step
writes only sub-protocol state. §5 (composition): every contract operation an
action uses is an input at the actor's index (W3), an output/record/check at
the actor's index (R6), or a pure function (R5); contract *fields* (properties)
never appear in guards. §6: a certificate is formed in local state from
positively read signatures and travels as a message under its sender's name.
§7: conformance table per model; Chorus is checked action by action in
`docs/guide/audit/Chorus.tsv`. **Veil does not enforce any of this**; it is
meta-assumption item 1 and a planned checker.

### 2.4 Quorum classes, verbatim

`ByzNodeSet` comes from **Veil** (`Veil/Frontend/Std.lean` in the fork at the
pinned rev `862b4e2`):

```lean
class ByzNodeSet (node : Type) /- (is_byz : outParam (node → Bool)) -/ (nset : outParam Type) where
  is_byz : node → Bool
  member (a : node) (s : nset) : Bool
  is_empty (s : nset) : Prop

  greater_than_third (s : nset) : Prop  -- f + 1 nodes
  supermajority (s : nset) : Prop       -- 2f + 1 nodes

  supermajorities_intersect_in_honest :
    ∀ (s1 s2 : nset), supermajority s1 → supermajority s2 →
      ∃ (a : node), member a s1 ∧ member a s2 ∧ ¬ is_byz a
  greater_than_third_one_honest :
    ∀ (s : nset), greater_than_third s → ∃ (a : node), member a s ∧ ¬ is_byz a
  supermajority_greater_than_third :
    ∀ (s : nset), supermajority s → greater_than_third s
  greater_than_third_nonempty :
    ∀ (s : nset), greater_than_third s → ¬ is_empty s
```

Veil also provides `ByzNSet n := { fs : List (Fin n) // fs.Pairwise (· < ·) }`,
`byzNodeSetFin n f (hf : n = 3*f+1) is_byz hbyz` (threshold `2f+1`), and
`insByzNodeSetFinSimple` (first `f` nodes Byzantine) used by `#model_check`.

`ByzNodeSetCounting` (`Cadence/QuorumCounting.lean`, whole class, verbatim):

```lean
namespace Cadence

class ByzNodeSetCounting (node nset : Type) (B : ByzNodeSet node nset) : Prop where
  /-- A supermajority contains an `f+1`-subset of honest members:
  `(2f+1) − f = f+1`. -/
  honest_third_in_supermajority :
    ∀ (s : nset), B.supermajority s →
      ∃ (t : nset), B.greater_than_third t ∧
        ∀ (a : node), B.member a t → B.member a s ∧ ¬ B.is_byz a
  /-- A supermajority and an `f+1`-set share a member, possibly a Byzantine
  one: `(2f+1) + (f+1) − (3f+1) = 1`. -/
  supermajority_meets_third :
    ∀ (s1 s2 : nset), B.supermajority s1 → B.greater_than_third s2 →
      ∃ (a : node), B.member a s1 ∧ B.member a s2
  /-- Two supermajorities share an `f+1`-subset: `2(2f+1) − (3f+1) = f+1`.
  This strengthens `ByzNodeSet.supermajorities_intersect_in_honest`, which
  exposes a single honest member of the intersection. -/
  supermajorities_share_third :
    ∀ (s1 s2 : nset), B.supermajority s1 → B.supermajority s2 →
      ∃ (t : nset), B.greater_than_third t ∧
        ∀ (a : node), B.member a t → B.member a s1 ∧ B.member a s2

end Cadence
```

Chorus consumes it as `instantiate cnt : Cadence.ByzNodeSetCounting node nodeset nset`.
Mvba does not (it uses only `ByzNodeSet`).

`Cadence/ByzQuorum.lean` (389 lines; imports `Veil.Frontend.Std`,
`Cadence.QuorumCounting`, Mathlib `Fintype.Card`, `Tactic.Push`, `Tactic.Tauto`) provides:

- `byzNodeSetFinGen n f (hf : 3*f+1 ≤ n) is_byz hbyz` — a Cadence-local
  `ByzNodeSet (Fin n) (ByzNSet n)` with the **n-scaled** threshold
  `supermajority s := n ≤ |s| + f` (= `2f+1` at `n = 3f+1`), valid for every
  `n ≥ 3f+1` (Veil's instance is tight-only), plus decidability instances.
- Two **liveness-only** classes kept out of `ByzNodeSet` so safety never acquires
  them: `ByzNodeSetEnum node nset B` (`members : nset → List node`,
  `mem_members`), with `ByzNodeSetEnum.ofFintype`; and
  `ByzNodeSetHonestQuorum node nset B` (a constructive `honestQuorum`, its
  `supermajority`, all members correct).
- Instances/witnesses: `byzNodeSetFinGen_counting` and `byzNodeSetFin_counting`
  (`ByzNodeSetCounting` proven for both families), `byzNodeSetFinGen_enum`,
  `byzNodeSetFinGen_honest`; list lemmas `ByzNSet.length_add_le_inter`,
  `meet_of_length`, `share_third_of_length`, `honest_third_of_supermajority`;
  `example`s at `n = 4, 5, 6` (non-tight sizes), an enum witness at n=4 and an
  honest-quorum witness at n=5 with node 0 Byzantine.

`Cadence/ViewOrder.lean` (88 lines) adds `ViewOrderEnum view vord` (`succ`,
`next_succ`, `below : view → List view`, `mem_below`) and the `Nat` witnesses
`natViewOrder`, `natViewOrderEnum` (as `def`s, not global instances).

---

## 3. Contracts and composition

### 3.1 The shape (`Cadence/Interfaces.lean`, 1491 lines)

Shared skeleton (verbatim):

```lean
class TransitionSystemSafety (state : Type) where
  init : state → Prop
  step : state → state → Prop
  trans : state → state → Prop
  reachable : state → Prop
  step_trans : ∀ st st', step st st' → trans st st'
  reachable_init : ∀ st, init st → reachable st
  reachable_trans : ∀ st st', reachable st → trans st st' → reachable st'
```

(doc comments elided; `step` = internal transitions, `trans` = internal ∪ the
consumer's inputs, `reachable` is an over-approximation closed under both.)
Also `Run state init trans` (`at'`, `starts`, `steps`) and
`TimedRun state time init trans extends Run` (`clk`, `clock_mono`,
`clock_unbounded`, `gst`) with `TimedRun.byTime` and
`TimedRun.byGstBound r t d P` ("by `u + d` for the least `u ≥ t, gst`", no
`max` needed). Conventions: `byz` is a class **parameter** (one fault notion
across contracts; `FaultModel` packages it for Veil); inputs are relations
`state → party → … → state → Prop` (consumer drives them by choosing a
post-state); outputs are monotone observables; frame axioms say internal steps
don't fabricate inputs; step-level fields take `reachable st` (so providers can
discharge them from `step_property` cells).

### 3.2 `MetaBlock`, `MVBASafety`, `MVBATemporal`, `MVBA` — verbatim

```lean
/-- The certificate that holds a positive entry of a meta-block: a `FastQC`
(`2f+1` fast votes) or a `FallbackQC` (`f+1` fallback entries)
(Supplement, Section 1.1 (`subsec:mvba-datatypes`)). -/
inductive CertKind where
  | fastQC
  | fallbackQC
  deriving DecidableEq, Inhabited

/-- **A meta-block representation**, the value the system instantiates the
MVBA at: for each proposer, its entry — a root (positive) or `none`
(negative) — and, for a positive entry, the kind of certificate that holds
it. The representation leaves out the certificate kinds of negative entries
and the `FBCert`: no rule of either document reads them, and whether they
verify is part of `Valid` ([PaperAlignment.md](../docs/PaperAlignment.md)
§8.1 (a)). -/
abbrev MetaBlock (node merkle_root : Type) := node → Option (merkle_root × CertKind)

/-- `entries(B)`: the meta-block's entry vector, its certificates dropped. -/
def MetaBlock.entries {node merkle_root : Type} (b : MetaBlock node merkle_root) :
    node → Option merkle_root :=
  fun j => (b j).map Prod.fst

/-- The state-level fragment of Module 3 (`mod:mvba`).

**Why the class takes a quorum family.** A certified meta-block's entries
are available: a supermajority signed its commit certificate, and each
correct member of that supermajority held its share before signing
(`certified_available`). Saying "a supermajority" needs the system's quorum
family, so the class takes it as the parameter `B`; it is used for nothing
else, and `byz` stays the class's notion of a correct party. -/
class MVBASafety (party value entryvec message state pset : Type)
    (B : ByzNodeSet party pset) (byz : party → Prop)
    extends TransitionSystemSafety state where
  /-- The publicly verifiable validity predicate. -/
  Valid : value → Prop
  /-- `entries(B)`: the entry vector of a representation. -/
  entries : value → entryvec

  /-- Input `propose(v)` by party `p`. That `v` is `Valid` is the caller's
      obligation; it is an antecedent of `MVBATemporal.termination`, the rely
      side of the contract, and not a field here. -/
  propose : state → party → value → state → Prop
  /-- Input `abandon()` at party `p`. -/
  abandon : state → party → state → Prop
  /-- Giving the `propose(v)` input is a transition of the module. -/
  propose_trans : ∀ st p v st', propose st p v st' → trans st st'
  /-- Giving the `abandon()` input is a transition of the module. -/
  abandon_trans : ∀ st p st', abandon st p st' → trans st st'

  /-- Output `decide(v)`: `p` has decided the representation `v`. -/
  decided : state → party → value → Prop
  /-- Input record: `p` has proposed `v`. -/
  proposed : state → party → value → Prop
  /-- Input record: `p` has abandoned. -/
  abandoned : state → party → Prop
  /-- `p` has sent protocol message `m`. -/
  sent : state → party → message → Prop

  /-- `decided` only ever becomes true. -/
  decided_mono : ∀ st st' p v, trans st st' → decided st p v → decided st' p v
  /-- `proposed` only ever becomes true. -/
  proposed_mono : ∀ st st' p v, trans st st' → proposed st p v → proposed st' p v
  /-- `abandoned` only ever becomes true. -/
  abandoned_mono : ∀ st st' p, trans st st' → abandoned st p → abandoned st' p
  /-- `sent` only ever becomes true. -/
  sent_mono : ∀ st st' p m, trans st st' → sent st p m → sent st' p m
  /-- `propose(v)` by `p` records that `p` has proposed `v`. -/
  propose_effect : ∀ st p v st', propose st p v st' → proposed st' p v
  /-- `abandon()` at `p` records that `p` has abandoned. -/
  abandon_effect : ∀ st p st', abandon st p st' → abandoned st' p
  /-- Internal steps leave a correct party's proposals unchanged. -/
  proposed_step_frame : ∀ st st' p v, step st st' → ¬ byz p →
    (proposed st' p v ↔ proposed st p v)
  /-- Internal steps leave a correct party's abandonment unchanged. -/
  abandoned_step_frame : ∀ st st' p, step st st' → ¬ byz p →
    (abandoned st' p ↔ abandoned st p)
  /-- No party has decided initially. -/
  init_decided : ∀ st p v, init st → ¬ decided st p v
  /-- No party has proposed initially. -/
  init_proposed : ∀ st p v, init st → ¬ proposed st p v
  /-- No party has abandoned initially. -/
  init_abandoned : ∀ st p, init st → ¬ abandoned st p

  /-- **Quiescence** — no protocol message before proposing or after
      abandoning. First-order in one-step form, and proven by `Mvba`
      (`sent_new_tr`), so it sits in the fragment. -/
  quiescence : ∀ st st' p m, trans st st' → ¬ byz p →
    sent st' p m → ¬ sent st p m →
      (∃ v, proposed st' p v) ∧ ¬ abandoned st p

  /-- **Agreement** — "if correct validators decide `x` and `x′`, then
      `entries(x) = entries(x′)`" (Module 3 (`mod:mvba`); Supplement,
      Section 1.2 (`subsec:mvba-protocol`), "Agreement and Integrity over
      entries"). -/
  agreement : ∀ st, reachable st → ∀ p q v v',
    ¬ byz p → ¬ byz q → decided st p v → decided st q v' → entries v = entries v'
  /-- **Integrity** — "all decision outputs of a correct validator carry the
      same entry vector" (Supplement, Section 1.2 (`subsec:mvba-protocol`),
      "Agreement and Integrity over entries"). Redelivery with that entry
      vector is permitted, so this is not "at most one representation"
      ([PaperAlignment.md](../docs/PaperAlignment.md) §5.4, P1). -/
  integrity : ∀ st, reachable st → ∀ p v v',
    ¬ byz p → decided st p v → decided st p v' → entries v = entries v'
  /-- **External validity** — a decided value is valid. -/
  external_validity : ∀ st, reachable st → ∀ p v,
    ¬ byz p → decided st p v → Valid v

  /-- `AvailReady_p(v)`: `p` holds its assigned availability share under
      every positive `FallbackQC` entry of `v` (Supplement, Section 1.2
      (`subsec:mvba-protocol`), "Commit availability condition"). -/
  availReady : state → party → value → Prop
  /-- Input: the composing dissemination layer reports `AvailReady_p(v)`. … -/
  markAvail : state → party → value → state → Prop
  /-- Reporting availability is a transition of the module. -/
  markAvail_trans : ∀ st p v st', markAvail st p v st' → trans st st'
  /-- The report for `p` and `v` makes `AvailReady_p(v)` hold. -/
  markAvail_effect : ∀ st p v st', markAvail st p v st' → availReady st' p v
  /-- The report is about `p` and `v` only. -/
  availReady_markAvail_frame : ∀ st p v st' q w, markAvail st p v st' →
    availReady st' q w → availReady st q w ∨ (q = p ∧ w = v)
  /-- No party is `AvailReady` for any value initially. -/
  init_availReady : ∀ st p v, init st → ¬ availReady st p v
  /-- `availReady` changes only by its input: every internal step and every
      other input leaves it as it is. -/
  availReady_step_frame : ∀ st st' p v, step st st' →
    (availReady st' p v ↔ availReady st p v)
  /-- `propose(v)` leaves `availReady` unchanged. -/
  availReady_propose_frame : ∀ st q w st' p v, propose st q w st' →
    (availReady st' p v ↔ availReady st p v)
  /-- `abandon()` leaves `availReady` unchanged. -/
  availReady_abandon_frame : ∀ st q st' p v, abandon st q st' →
    (availReady st' p v ↔ availReady st p v)

  /-- Party `p`'s check that `c` is a valid commitment proof for the entry
      vector `e` at `st`: … The check is made at the checker's index, as every
      operation a consumer's guard reads is ([Locality.md](../docs/Locality.md) R6). -/
  certifies : state → party → message → entryvec → Prop
  /-- Output: the certificate `c` that `p`'s decision outputs, the `CommitQC`
      of `decide(x, CommitQC)` … An output at `p`'s index: the composing layer broadcasts it. -/
  decidedCert : state → party → message → Prop
  /-- **Decide exposes its certificate** — a correct party's decision
      outputs a certificate. -/
  decided_certified : ∀ st, reachable st → ∀ p v, ¬ byz p → decided st p v →
    ∃ c, decidedCert st p c
  /-- **The output certificate commits the decision** — … -/
  decidedCert_certifies : ∀ st, reachable st → ∀ p c, ¬ byz p →
    decidedCert st p c → ∃ v, decided st p v ∧ certifies st p c (entries v)
  /-- Input: the caller hands party `p` a transferred certificate `c`. -/
  accept : state → party → message → state → Prop
  /-- Accepting a transferred certificate is a transition of the module. -/
  accept_trans : ∀ st p c st', accept st p c st' → trans st st'
  /-- Accepting a certificate leaves `availReady` unchanged. -/
  availReady_accept_frame : ∀ st q c st' p v, accept st q c st' →
    (availReady st' p v ↔ availReady st p v)
  /-- Accepting a certificate that passes the accepting party's check for
      `e` decides a representation of `e` (`Recover(e)`). -/
  accept_effect : ∀ st p c st' e, accept st p c st' → certifies st p c e →
    ∃ v, entries v = e ∧ decided st' p v
  /-- **A transferred valid certificate is accepted** — in the rely form: … -/
  accept_enabled : ∀ st p c e, reachable st → ¬ byz p → certifies st p c e →
    (∃ v', proposed st p v') → ¬ abandoned st p → (∀ v', ¬ decided st p v') →
    ∃ st', accept st p c st'

  /-- **A valid certificate stays valid** — … -/
  certified_mono : ∀ st st' p c e, trans st st' → certifies st p c e → certifies st' p c e
  /-- **One certified entry vector** — two certificates that pass two
      parties' checks certify the same entries. -/
  certified_unique : ∀ st, reachable st → ∀ p p' c c' e e',
    certifies st p c e → certifies st p' c' e' → e = e'
  /-- **A certified entry vector is the decided one** — … -/
  certified_decided : ∀ st, reachable st → ∀ q c e p v,
    certifies st q c e → ¬ byz p → decided st p v → entries v = e
  /-- **A certified entry vector has a valid representation**, … -/
  certified_valid : ∀ st, reachable st → ∀ q c e,
    certifies st q c e → ∃ v, entries v = e ∧ Valid v
  /-- **A certified entry vector is available** — … -/
  certified_available : ∀ st, reachable st → ∀ r c e, certifies st r c e →
    ∃ q, B.supermajority q ∧ ∀ p, B.member p q = true → ¬ byz p →
      ∃ v, entries v = e ∧ Valid v ∧ availReady st p v

attribute [veil_smt_ignore] MVBASafety.decided_certified MVBASafety.decidedCert_certifies
  MVBASafety.accept_effect MVBASafety.accept_enabled MVBASafety.certified_valid
  MVBASafety.certified_available

/-- The temporal level of Module 3 (`mod:mvba`), over a safety instance `S`.
With the inputs, their observables, the frames and Quiescence all in the
fragment — `Mvba` proves every one of them — this level is exactly the
admissible-run model, `ℓ` and Termination. -/
class MVBATemporal (party value entryvec message state pset time : Type)
    [TotalOrder time] [Add time] (B : ByzNodeSet party pset) (byz : party → Prop)
    [S : MVBASafety party value entryvec message state pset B byz] where
  /-- The executions under which the temporal guarantees hold, defined by the
      implementation (see the file header). -/
  Admissible : TimedRun state time S.init S.trans → Prop
  /-- Admissibility is not vacuous: every initial state starts some admissible
      run. -/
  admissible_exists : ∀ st, S.init st →
    ∃ r : TimedRun state time S.init S.trans, Admissible r ∧ r.at' 0 = st

  /-- The termination latency `ℓ_MVBA` (Supplement, Theorem 2
      (`thm:termination`)). -/
  ℓ : time
  /-- **ℓ_MVBA-Termination** — if all correct parties propose valid values
      by `t` and no correct party abandons before `max(t, GST) + ℓ`, every
      correct party decides by `max(t, GST) + ℓ`. The three antecedents are
      the caller's side of the contract: when to propose, what (`Valid`
      inputs, Supplement, Section 1.2 (`subsec:mvba-protocol`)'s precondition), and not to abandon. -/
  termination : ∀ r : TimedRun state time S.init S.trans, Admissible r →
    ∀ t, (∀ p, ¬ byz p → r.byTime t (fun st => ∃ v, S.proposed st p v)) →
    (∀ p, ¬ byz p → ∀ n v, S.proposed (r.at' n) p v → S.Valid v) →
    (∀ p, ¬ byz p → ∀ n, S.abandoned (r.at' n) p →
      ∃ u, TotalOrder.le t u ∧ TotalOrder.le r.gst u ∧
        (∀ u', TotalOrder.le t u' → TotalOrder.le r.gst u' → TotalOrder.le u u') ∧
        ¬ TotalOrder.le (r.clk n) (u + ℓ)) →
    ∀ q, ¬ byz q → r.byGstBound t ℓ (fun st => ∃ v, S.decided st q v)

/-- Module 3 (`mod:mvba`) in full. -/
class MVBA (party value entryvec message state pset time : Type) [TotalOrder time] [Add time]
    (B : ByzNodeSet party pset) (byz : party → Prop) extends
    MVBASafety party value entryvec message state pset B byz,
    MVBATemporal party value entryvec message state pset time B byz
```

(A few long doc comments abbreviated with "…"; field statements are exact.)
Placement rule: a field is in `XSafety` only if first-order and proven by every
implementation; temporal/quantitative fields go to `XTemporal`. The
`veil_smt_ignore` attribute exists because each withheld field has an `∃` in its
conclusion and no consumer safety cell reads it.

### 3.3 How `Chorus.lean` consumes it

Sorts and instance (verbatim):

```lean
type mstate
type mvalue
type mentries
type mmsg

instantiate nset : ByzNodeSet node nodeset
instantiate cnt : Cadence.ByzNodeSetCounting node nodeset nset
open ByzNodeSet

instantiate mvba : MVBASafety node mvalue mentries mmsg mstate nodeset nset
  (fun i => nset.is_byz i = true)

/-- Entry `j` of `e` is the positive entry ⟨s, j, m⟩ … -/
immutable relation mval_pos (e : mentries) (j : node) (m : merkle_root)
immutable relation mval_neg (e : mentries) (j : node)
/-- positive entry `j` of `v` is certified by a FallbackQC … -/
immutable relation mval_fb (v : mvalue) (j : node)

immutable individual mvba_init_state : mstate
individual mvba_st : mstate
relation aux_mvba_decided_pos (j : node) (m : merkle_root)
relation aux_mvba_decided_neg (j : node)

assumption [mvba_init] mvba.init mvba_init_state
assumption [mval_pos_functional]
  ∀ (E : mentries) (J : node) (M1 M2 : merkle_root),
    mval_pos E J M1 → mval_pos E J M2 → M1 = M2
assumption [mval_pos_neg_excl]
  ∀ (E : mentries) (J : node) (M : merkle_root), ¬ (mval_pos E J M ∧ mval_neg E J)
```

The abstract MVBA state is one mutable `individual`; an `assumption` can only
mention immutables, so it is seeded from `mvba_init_state`. The entry vector is
opaque and read through immutable projections (`mval_pos`/`mval_neg`), whose two
assumptions are discharged by computation at the instantiation.

Handlers (verbatim):

```lean
action mvba_step (mvba_next : mstate) {
  require mvba.step mvba_st mvba_next
  mvba_st := mvba_next
}

action mvba_propose (i : node) (v : mvalue) (mvba_next : mstate) {
  require ¬ is_byz i
  require participating i
  require ¬ abandoned i
  require (fbcert ∧ (phase = post_fb_arm ∨ phase = post_mvba_arm)) ∨
    (complete_fast_metablock i ∧ phase = post_mvba_arm)
  require ∀ J M, mval_pos (mvba.entries v) J M →
    is_proposer J ∧
      ((¬ mval_fb v J ∧ vote_quorum_pos J M) ∨ (mval_fb v J ∧ fb_quorum_pos J M ∧ fbcert))
  require ∀ J, mval_neg (mvba.entries v) J →
    is_proposer J ∧ (vote_quorum_neg J ∨ ((fb_quorum_neg J ∨ equiv_evidence J) ∧ fbcert))
  require ∀ J, is_proposer J → (∃ M, mval_pos (mvba.entries v) J M) ∨ mval_neg (mvba.entries v) J
  require mvba.propose mvba_st i v mvba_next
  mvba_st := mvba_next
}

action send_mvba_cert (i : node) (c : mmsg) {
  require ¬ is_byz i
  require participating i
  require ¬ abandoned i
  require mvba.decidedCert mvba_st i c
  require ¬ local_mvba_cert_sent i
  msg_mvba_cert i c := true
  local_mvba_cert_sent i := true
}

action accept_mvba_commitqc (i : node) (s : node) (c : mmsg) (mvba_next : mstate) {
  require ¬ is_byz i
  require ¬ local_mvba_qc_accepted i
  require msg_mvba_cert s c
  require mvba.accept mvba_st i c mvba_next
  mvba_st := mvba_next
  local_mvba_qc_accepted i := true
}

action mvba_avail_ready (i : node) (v : mvalue) (mvba_next : mstate) {
  require ¬ is_byz i
  require ∀ J M, mval_pos (mvba.entries v) J M → mval_fb v J → chunk_received i J M
  require ¬ local_avail_marked i v
  require mvba.markAvail mvba_st i v mvba_next
  mvba_st := mvba_next
  local_avail_marked i v := true
}

action on_mvba_decide_pos (i : node) (j : node) (m : merkle_root) (v : mvalue) {
  require ¬ is_byz i
  require is_proposer j
  require mvba.decided mvba_st i v
  require mval_pos (mvba.entries v) j m
  -- The bridge: the certificate `v` names for the entry verifies against the network.
  require (¬ mval_fb v j ∧ vote_quorum_pos j m) ∨ (mval_fb v j ∧ fb_quorum_pos j m ∧ fbcert)
  require ¬ local_mvba_recorded i j
  aux_mvba_decided_pos j m := true
  local_mvba_recorded i j := true
}

action mvba_terminate (i : node) (v : mvalue) {
  require ¬ is_byz i
  require ¬ local_mvba_complete i
  require mvba.decided mvba_st i v
  require ∀ J, is_proposer J → local_mvba_recorded i J
  local_mvba_complete i := true
}
```

plus Chorus's `abandon (i) (mvba_next)` input, which forwards
`require mvba.abandon mvba_st i mvba_next`. Pattern: **inputs** are
`require mvba.<input> mvba_st i … mvba_next; mvba_st := mvba_next` at the actor's
index; **outputs** are read positively at the actor's index
(`mvba.decided mvba_st i v`, `mvba.decidedCert`); the MVBA's internal progress is
the oracle `mvba_step`. Per-entry decision handlers keep every update a
`:= true`. **The one stated bridge**: handlers re-check the certificate the
representation names against Chorus's own network relations, because `Valid` is
a class parameter fixed before Chorus's state exists and cannot mention it.
What the class buys (verbatim invariants):

```lean
invariant [mvba_reachable] mvba.reachable mvba_st

invariant [mvba_decided_pos_tied]
  ∀ (J : node) (M : merkle_root),
    aux_mvba_decided_pos J M →
    (∃ I V, ¬ is_byz I ∧ mvba.decided mvba_st I V ∧ mval_pos (mvba.entries V) J M) ∨
    (∃ I C E, mvba.certifies mvba_st I C E ∧ mval_pos E J M)

invariant [mvba_decided_pos_unique]
  ∀ (J : node) (M1 M2 : merkle_root),
    aux_mvba_decided_pos J M1 ∧ aux_mvba_decided_pos J M2 → M1 = M2
```

`mvba_decided_pos_unique` is proven from `mvba.agreement` at `mvba_reachable`
through the tie invariant — no handler asserts agreement itself.

Same pattern elsewhere: the glue (`Cadence/Cadence.lean`) holds
`individual os : ostate` and `function sc_state (s : slot) : scstate` (one
abstract slot-consensus state per slot) under `instantiate orch :
OrchestratorSafety …` and `instantiate sc : SlotConsensusSafety …`; the
Conductor holds `function acs_state (w : window) : acsstate` under
`instantiate acs : ACSSafety …`.

### 3.4 `Mvba/Compose.lean` — building `Mvba.mvbaSafety` (629 lines)

- `#gen_composition Mvba` (in `Mvba/Certify.lean`) gives `Mvba.invariants_of_reachable`
  and `Mvba.reachable_<property>` for every safety/invariant, plus
  `reachable_<name>_step` for step properties. These discharge `agreement`,
  `integrity`, `external_validity`, the certificate-level fields
  (`reachable_commitqc_agree`, `reachable_decided_backed`,
  `reachable_decided_qc_sent`, `reachable_commitqc_valid`, …).
- **By hand**: an `inductive Msg view value evec` (the contract's `message`
  type: one constructor per message/certificate row); observables as
  `noncomputable abbrev`s reading the field representation at the canonical
  `Classical` decidability instances (local macro `afr%`), e.g. `Decided`,
  `Proposed`, `Abandoned`, `AvailReady`, `Sent` (by cases on `Msg`),
  `Certifies` (a `commitqc w e` that some `s` sent), `DecidedCert` (= `decided_qc`),
  `Accept` (= the model's `decide` transition with some sender and representation);
  `Label.isInput` (four input labels: `propose`, `abandon`, `decide`,
  `become_avail_ready`); `step := ∃ l, ¬ Label.isInput l ∧ tr th st l st'`.
- Two-state facts are proven uniformly over all actions with two local macros
  (verbatim):

```lean
local macro "mvba_tr" h:ident : tactic =>
  `(tactic| (simp only [Mvba.relationalTransitionSystem, Mvba.Next, Mvba.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

local macro "mvba_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [Decided, Proposed, Abandoned, AvailReady, Sent,
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at *)

theorem decided_mono_tr
    (htr : (Mvba.relationalTransitionSystem node nodeset value evec view).tr th st l st')
    (i : node) (e : value) (h : Decided st i e) : Decided st' i e := by
  cases l <;> mvba_tr htr <;> (repeat (obtain ⟨_, htr⟩ := htr)) <;>
    mvba_field_simp <;> first | exact h | (right; exact h)
```

  Similar: `proposed_mono_tr`, `sent_mono_tr` (cases on message × label,
  `maxHeartbeats 8000000`), frames, effects, `sent_new_tr` (one-step
  Quiescence), `accept_effect_tr`, `accept_enabled_tr`, `init_not_*` (via
  `Mvba.initializer.ext.tr`). Since the fork bump, M13-generated lemmas
  (`Mvba.decided.mono`, `Mvba.<action>.frame_<f>`) are the preferred first
  source; Mvba's file predates/keeps the hand route for message-indexed facts.
- The instance (signature verbatim):

```lean
@[implicit_reducible]
noncomputable def mvbaSafety :
    MVBASafety node value evec (Msg view value evec) (Mvba.State (Mvba.FieldAbstractType node nodeset value evec view))
      nodeset nset (fun i => nset.is_byz i = true) where
  Valid e := th.valid e = true
  entries := th.ent
  init st := (Mvba.relationalTransitionSystem node nodeset value evec view).assumptions th ∧
    (Mvba.relationalTransitionSystem node nodeset value evec view).init th st
  step st st' := ∃ l, ¬ Label.isInput l ∧
    (Mvba.relationalTransitionSystem node nodeset value evec view).tr th st l st'
  trans st st' := (Mvba.relationalTransitionSystem node nodeset value evec view).next th st st'
  reachable st := (Mvba.relationalTransitionSystem node nodeset value evec view).reachable th st
  …
  agreement _ hr i j e e' hi hj hdi hdj := reachable_agreement hr i j e e' hi hj hdi hdj
  …
```

- Join and `rfl` pin: `mvba_of_temporal th h := { mvbaSafety th, h with }` and
  `mvba_of_temporal_toSafety : (mvba_of_temporal th h).toMVBASafety = mvbaSafety th := rfl`.
  File rules: no `open Veil` in files writing a contract instance; `open Classical`;
  stay in the generated instance regime (no `DecidableEq` binders).

### 3.5 `System.lean` — the end theorem with no contract hypothesis (287 lines)

`chorusInstance thS thM hbyz := SlotConsensusSafety.castByz … (Chorus.slotConsensusSafety (mvba := Mvba.mvbaSafety thM) thS)`
fills Chorus's class constraint with the proven MVBA instance at
`mvalue := MetaBlock node merkle_root`, `mentries := node → Option merkle_root`,
`mstate := Mvba.State (…)`, `mmsg := Mvba.Msg view …`. `systemRTS` is the
glue's `relationalTransitionSystem` at `Conductor.orchestratorSafety thC` and
`chorusInstance`. `Cadence.system_positional_log_safety` then instantiates the
glue's `positional_log_safety`. Remaining hypotheses: `ACSSafety` (assumed
module), the three theories `thC thS thM`, and `hbyz : ∀ i, nset.is_byz i = true ↔ fm.byz i`
(no transport needed between Chorus and Mvba: both use `nset.is_byz`).
`mvbaTheory valid leader := ⟨MetaBlock.entries, valid, leader⟩`;
`chorusTheory` fixes `mval_pos e j m := decide (e j = some m)`,
`mval_neg e j := decide (e j = none ∧ is_proposer j = true)`,
`mval_fb v j := decide ((v j).map Prod.snd = some CertKind.fallbackQC)`;
`chorusTheory_assumptions` shows Chorus's three assumptions reduce to
`(Mvba.mvbaSafety thM).init mvba_init_state`. (A recorded Finding: `mval_neg`
must include `is_proposer j`, otherwise no vector is proposable.)

### 3.6 The sort split in `Mvba.lean` (verbatim)

```lean
type node
type nodeset
/-- A meta-block representation: the entry vector together with the
certificate kind of each positive entry (the header, "The value type"),
opaque here. -/
type value
/-- An entry vector `entries(x)`, opaque here. -/
type evec
type view

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
instantiate vord : TotalOrderWithMinimum view

/-- `entries(x)`: the entry vector of a representation … The MVBA votes and decides over it. -/
immutable function ent : value → evec

/-- The external validity predicate `Valid` … — uninterpreted. -/
immutable relation valid (e : value)

/-- `Leader(slot, v)`: a deterministic public function (functional by
`leader_functional`). -/
immutable relation leader (v : view) (l : node)
```

Why: the supplement "votes and decides over `entries(B)`"; two valid
meta-blocks may carry different certificates for one entry vector. So
everything carrying a meta-block uses `value` (input, `Pre-Prepare`, accepted
`x_v`, decision, `avail_ready`, `valid`), and every vote/certificate/lock uses
`evec` (`msg_prepare r v e`, `msg_commit`, `msg_timeout_qc r v w e`,
`local_prepqc`, `msg_tc_lock`). `Recover(e)` is modelled as choosing any valid
`x` with `ent x = e` in the same step (`leader_repropose` requires
`msg_tc_lock l pv w (ent x)` and `valid x`; `decide` requires
`msg_commitqc s v (ent x)` and `valid x`). Consequently two correct validators
may decide different representations of one vector (a `sat trace` exhibits it),
so `agreement` is stated over `ent`. Lock persistence is not inductive; the clump
carries the Paxos-EPR-style strengthening `prepqc_blocks_lower_commits` with the
ghost `blocked n v e` (`left_view n v ∨ ∃ e', e' ≠ e ∧ local_prepqc n v e'`).

---

## 4. Primitives

`Cadence/Primitives.lean` (215 lines; imports `Veil`, `Mathlib.Data.Finset.Card`).
**None of these classes is instantiated by any Veil model** — Chorus models the
primitives' observable effects as first-order relations; the classes are
documentation and targets for a concrete implementation. Only `ThresholdIBE`
plays a role in a claim (hiding's crypto half is an assumption). Verbatim
signatures:

```lean
class HashFunction (msg : Type) (hash : Type) where
  hash : msg → hash
  collision_resistant : ∀ m m', hash m = hash m' → m = m'

class SignatureScheme (node : Type) (msg : Type) (signature : Type) where
  Sign : node → msg → signature
  Verify : node → msg → signature → Bool
  signer : signature → node
  sound (n : node) (m : msg) (σ : signature) :
    Sign n m = σ → Verify n m σ = true
  unforgeable (n n' : node) (m : msg) (σ : signature) :
    Sign n m = σ → Verify n' m σ = true → n' = n
  sound_signer (n : node) (m : msg) (σ : signature) :
    Sign n m = σ → signer σ = n
  unforgeable_signer (n : node) (m : msg) (σ : signature) :
    Verify n m σ = true → signer σ = n

class ThresholdIBE
    (node pk sk id message ciphertext share : Type) where
  Enc : pk → id → message → ciphertext
  KeyShare : id → sk → share
  VerifyShare : pk → id → node → share → Bool
  Dec : pk → ciphertext → id → List share → Option message
  mpk : Finset node → Nat → pk
  msk : Finset node → Nat → node → sk
  decrypt_sound : … -- ≥ t valid shares recover m
  decrypt_secret :
    ∀ (validators : Finset node) (t : Nat) (i : id)
      (c : ciphertext) (m : message) (shares : List share),
      Dec (mpk validators t) c i shares = some m →
        ∃ (S : Finset node), S ⊆ validators ∧ S.card ≥ t ∧
          ∀ p ∈ S, KeyShare i (msk validators t p) ∈ shares

class ErasureCoding (n f : Nat) (cipher : Type) (fragment : Type) where
  Encode : cipher → Fin n → fragment
  Decode : Finset (Fin n × fragment) → Option cipher
  decode_sound :
    ∀ (c : cipher) (D : Finset (Fin n × fragment)),
      (D.image Prod.fst).card ≥ f + 1 →
      (∀ x ∈ D, Encode c x.1 = x.2) → Decode D = some c
  encode_inj :
    ∀ (c c' : cipher), Encode c = Encode c' → c = c'

class MerkleTree (leaf : Type) (root : Type) (proof : Type) where
  MerkleRoot : List leaf → root
  MerkleProof : List leaf → Nat → proof
  VerifyMerkle : root → Nat → leaf → proof → Bool
  sound :
    ∀ (leaves : List leaf) (i : Nat) (h : i < leaves.length),
      VerifyMerkle (MerkleRoot leaves) i leaves[i]
        (MerkleProof leaves i) = true
  binding :
    ∀ (r : root) (i : Nat) (d d' : leaf) (π π' : proof),
      VerifyMerkle r i d π = true →
      VerifyMerkle r i d' π' = true →
      d = d'
```

(The hash is modelled as exact injectivity — "sound under a computationally
bounded adversary" per the file. A post-quantum project will want to revisit
the wording, not the shape.)

**How Chorus models data**: `merkle_root` is an opaque sort; there are no chunk
contents or indices.
- `msg_proposer_signed j m` — proposer's signature on the root (headers are
  global, so `equiv_evidence j := ∃ m1 m2, m1 ≠ m2 ∧ msg_proposer_signed j m1 ∧ msg_proposer_signed j m2`).
- `msg_chunk s i j m` — p2p chunk from `s` to `i` under `j`'s root (proposer's
  send in `propose`, re-dissemination in `fb_sign_pos`); `chunk_received i j m := ∃ s, msg_chunk s i j m`.
- `msg_vote_chunk r j m` — the sender-indexed chunk carried in `r`'s broadcast vote.
- "Valid encoding" (decode `f+1`, re-encode, compare) is the immutable verdict
  `well_encoded m`: honest `propose` and `fb_sign_pos` require it;
  `fb_sign_neg` admits the re-encode-failure case. Erasure arithmetic is not
  modelled: decodability is the ghost `chunk_quorum j m := ∃ q, nset.greater_than_third q ∧ ∀ r, nset.member r q → msg_vote_chunk r j m`.
- Vote validity at receivers: `vote_entry_valid r j` (positive entry needs
  `msg_vote_chunk r j m ∧ msg_proposer_signed j m`) and
  `vote_valid r := msg_vote_cast r ∧ msg_decrypt_share r ∧ ∀ j, is_proposer j → vote_entry_valid r j`.
- DA results: invariant `vote_pos_quorum_implies_decodable`, and
  `Chorus.local_committed_pos_implies_decodable` (every correct positive commit
  has `f+1` chunk broadcasts). Availability is fed into the MVBA via
  `mvba_avail_ready` (guard: own chunk received under every FallbackQC entry).
- Proposal inclusion: `safety [proposal_inclusion]` and
  `[proposal_inclusion_no_neg]` under the ghost premise
  `all_honest_recorded j m := ¬ is_byz j ∧ is_proposer j ∧ (∀ i, ¬ is_byz i → local_entry_pos i j m) ∧ well_encoded m`
  (the protocol consequence of the timing premise, taken as hypothesis).
  Other safety names: `agreement_pos`, `agreement_pos_neg`, `integrity_pos`,
  `integrity_pos_neg`, `hiding_until_deadline` (`slot_key_released → phase ≠ pre_deadline`),
  `speculative_agreement_pos`, `speculative_agreement_pos_neg` (under
  `no_equivocation → no_invalid_encoding →`).

---

## 5. Liveness and timed claims

All plain Lean over runs of the generated `RelationalTransitionSystem`; no VC.

**`Cadence/Fairness.lean`** (813 lines; imports `Veil`, `Cadence.Interfaces`,
Mathlib `Nat.Nth`, `Nat.Init`). Key definitions (verbatim):

```lean
structure LRun (sys : RelationalTransitionSystem ρ σ lbl) (th : ρ) where
  at' : Nat → σ
  lbl : Nat → lbl
  holds : sys.assumptions th
  starts : sys.init th (at' 0)
  steps : ∀ n, sys.tr th (at' n) (lbl n) (at' (n + 1))

def Enabled (sys : RelationalTransitionSystem ρ σ lbl) (th : ρ) (st : σ) (l : lbl) : Prop :=
  ∃ st', sys.tr th st l st'

def WeaklyFair (r : LRun sys th) (l : lbl) : Prop :=
  ∀ N, (∀ n, N ≤ n → Enabled sys th (r.at' n) l) → ∃ n, N ≤ n ∧ r.lbl n = l

def LeadsTo (r : LRun sys th) (P Q : σ → Prop) : Prop :=
  ∀ n, P (r.at' n) → ∃ m, n ≤ m ∧ Q (r.at' m)
```

Plus `LRun.reachable` (every state reachable ⇒ all invariants available),
`toRun`, `mono` (per-step monotonicity ⇒ ever after), `Eventually`, `Always`,
`EnabledMove`/`WeaklyFairMove` (only as a bridge: each model proves every fair
action self-disables, e.g. `Mvba.enabledMove_of_enabled`, hence
`fJustice_iff_move`), `StronglyFair` (unused), `WeaklyFairWhen` (fairness
conditional on a state predicate), `WeaklyFairFamily`, and the
**`Component`/`Projection`** machinery (`idx`, `cover`, `proj_*`,
`Projection.run`, `WeaklyFairIn`) that projects a composed run onto a
sub-protocol's run (used to apply `Mvba.termination` to Chorus's MVBA steps).

**`Cadence/Timed.lean`** (725 lines; imports `Cadence.Fairness`, Mathlib
`Order.MinMax`):

```lean
structure TLRun (sys : RelationalTransitionSystem ρ σ lbl) (th : ρ)
    (time : Type) [LinearOrder time] extends LRun sys th where
  clk : Nat → time
  clk_mono : ∀ n, clk n ≤ clk (n + 1)
  clk_unbounded : ∀ t, ∃ n, t ≤ clk n
  gst : time

def ref (N : Nat) : time := max (r.clk N) r.gst

def FiresWithin [Add time] (N : Nat) (D : time) (l : lbl) : Prop :=
  ∃ n, N ≤ n ∧ r.lbl n = l ∧ r.clk (n + 1) ≤ r.ref N + D

def BoundedFair [Add time] (r : TLRun sys th time) (D : time) (l : lbl) : Prop :=
  ∀ N, (∀ n, N ≤ n → r.clk n ≤ r.ref N + D → Enabled sys th (r.at' n) l) →
    r.FiresWithin N D l
```

GST/Δ are expressed as **bounded weak fairness measured from `ref N = max(clk N, gst)`**:
"after GST, every step a correct validator can take is taken within `D`".
Also `WithinFrom`, `BufferedFair`/`BufferedFairFamily` (gate + `δ`),
`TLRun.toTimedRun` (to the contracts' `TimedRun`), `byGstBound_iff`, the timed
projection (`timed`, `BoundedFairIn`), and `totalOrderOfLinearOrder` (scoped
bridge `Cadence.Timed`). Message delivery is not a separate relation: a
network-hop step's bounded fairness (`Δ`) is conditioned on the message being
from a correct sender (`Delivers`, `Receiving`, `BoundedFairWhile`).

**MVBA premises** (`Mvba/Liveness.lean`, untimed): `FJustice` (weak fairness of
every honest non-timer non-input label, only for messages `Owed` by correct
senders), `FRelay` (caller hands a correct decider's certificate on),
`AViewSync` (timer ordering constraints: timers below an honest-led view `W`
fire; `W`'s timer waits for a correct decision), `FAvail`, `AllPropose`,
`NoEarlyAbandon`. Statement (verbatim):

```lean
def TerminationClaim (th : Theory node nodeset value evec view) : Prop :=
  ∀ r : MvbaRun th,
    FJustice r → AViewSync r → FAvail r →
    AllPropose r → NoEarlyAbandon r → FRelay r →
      Terminates r

theorem termination [Fintype node]
    (hqe : Cadence.ByzNodeSetHonestQuorum node nodeset nset)
    (vfin : Cadence.ViewOrderEnum view vord) :
    TerminationClaim th
```

with `Terminates r := ∀ i, ¬ nset.is_byz i = true → ∃ (n : Nat) (E : value), (r.at' n).decided i E = true`.
Claims are `Prop`-valued `def`s stated separately from proofs so premises are
fixed and citable; proof-only needs (finiteness, honest quorum, view
enumeration) are theorem hypotheses, not claim premises.

**Timed** (`Mvba/Schedule.lean`): `structure Schedule view time` with fields
`Δ δ ρ Δsync : time`, `τ : view → time`, `τmax`, `vL : view` (ramp start),
`k : Nat` (leader rotation window) and hypotheses `Δ_pos`, `δ_nonneg`,
`ρ_nonneg`, `Δsync_nonneg`, `τ_nonneg`, `τ_le_max` (S-cap), `τ_ramp` (S-ramp:
`∀ v, vord.le vL v → Lcert Δ δ Δsync < τ v`). `burn := τmax + 2•δ + 2•Δ`;
(verbatim)

```lean
def ℓ (sch : Schedule view time) (vfin : ViewOrderEnum view vord) : time :=
  (sch.Δ + sch.ρ) + 2 • sch.ρ + ((vfin.below sch.vL).length + sch.k) • sch.burn
    + Lcert sch.Δ sch.δ sch.Δsync + (sch.Δ + sch.ρ)
```

Run premises: `BoundedJustice sch r` (structure with clauses `local_` (δ),
`first` (Δ for network hops), `forwarded`, `timeouts` (Δ+ρ), `certificates`
(Δ+ρ)), `TimerPunctual` (T1 not early / T2 not late), `AvailWithin` (Δsync),
`Relayed` (Δ+ρ). `Sync sch r := BoundedJustice sch r ∧ TimerPunctual sch r ∧ AvailWithin sch r ∧ Relayed sch r`.
`LeaderRotation vfin k th` (A-leader-rotation-k). `Admissible sch th tr := ∃ r : TMvbaRun th time, (same states, clocks, gst) ∧ Sync sch r`.
Statement (verbatim):

```lean
def BoundedTerminationClaim (sch : Schedule view time) (vfin : ViewOrderEnum view vord)
    (th : Theory node nodeset value evec view) : Prop :=
  LeaderRotation vfin sch.k th →
  ∀ r : TMvbaRun th time, Sync sch r →
    ∀ t : time,
      (∀ p, ¬ nset.is_byz p = true →
        ∃ (n : Nat) (E : value), r.clk n ≤ t ∧ (r.at' n).input p E = true) →
      (∀ p, ¬ nset.is_byz p = true → ∀ n, (r.at' n).abandoned p = true →
        ¬ r.clk n ≤ max t r.gst + sch.ℓ vfin) →
      ∀ q, ¬ nset.is_byz q = true →
        ∃ (n : Nat) (E : value), r.clk n ≤ max t r.gst + sch.ℓ vfin ∧
          (r.at' n).decided q E = true

theorem bounded_termination (enum : ByzNodeSetEnum node nodeset nset)
    (hqe : ByzNodeSetHonestQuorum node nodeset nset)
    (sch : Schedule view time) (vfin : ViewOrderEnum view vord) :
    BoundedTerminationClaim sch vfin th
```

(time: `LinearOrder`, `AddCommMonoid`, `IsOrderedCancelAddMonoid`.)
`Mvba.aViewSync_of_sync` shows (A-viewsync) is a consequence of the timed
premises. `Mvba/Temporal.lean` packages `Mvba.timed_termination`,
`Mvba.admissible_exists` (a witness run from every initial state) into
`Mvba.mvbaTemporal th hqe sch vfin hrot : MVBATemporal … (S := mvbaSafety th)`
(built with `MVBATemporal.mk (S := …)` because a `where` instance cannot find
`S` by search) and `Mvba.mvbaFull := mvba_of_temporal th (mvbaTemporal …)`.

**Premise inventory** (`docs/Premises.md`, 1246 lines): §0 is the composed
system's whole premise list as a table (premise/tag → where it sits in the
statement → section), §0.1 the claims, §0.2 instance/configuration, §0.3 the run
(`SysSync := GlueRows ∧ OrchAdmissible ∧ SlotAdmissible`), §0.4 caller conditions
that are theorems (not premises), §0.5 the composed witness. Each premise entry
has five lines: **Role**, **Plausible**, **Satisfiable** (obvious or witness
theorem), **Used in** (proof step), **Paper**. §1–§9 cover per-claim premises,
setting hypotheses, untimed scheduling, timed premises, the Chorus–MVBA seam
(`ValidBridge`), caller conditions, independence (every premise used), what is
not a premise, and the Conductor. Tags like (F-justice), (A-viewsync),
(A-leader-rotation-k) appear verbatim in sources so `grep -rn '(A-' Cadence/`
enumerates consumers.

**Sizes (lines)**: `Mvba/Liveness.lean` 2784, `Mvba/Rank.lean` 734,
`Mvba/Progress.lean` 233, `Mvba/Schedule.lean` 678, `Mvba/Bound.lean` 1104,
`Mvba/BoundedTermination.lean` 1887, `Mvba/Temporal.lean` 427,
`Mvba/Witness.lean` 650 — roughly 8.5k lines for the MVBA liveness leg.
Chorus: `Chorus/Liveness.lean` 1487, `Chorus/Termination.lean` 3660,
`Chorus/Schedule.lean` 926, `Chorus/Timeline.lean` 1212,
`Chorus/TimedTermination.lean` 1463, `Chorus/Temporal.lean` 1409,
`Chorus/Totality.lean` 495, `Chorus/Witness.lean` 1261 (~12k). Composed:
`Composed/*` ≈ 2.4k plus `Composed/Witness*` ≈ 3.3k. Generic: `Fairness.lean`
813, `Timed.lean` 725, `PartProjection.lean` 425.

**Non-vacuity witness pattern** (`Mvba/Witness.lean`): one concrete model meets
every premise of both MVBA theorems: `Fin 4` with `byzNodeSetFinGen 4 1`,
validator 3 Byzantine and silent; `value = evec = Unit`, all valid; validator 0
leads every view (`k = 1`); views and time `ℕ`; `Schedule.fixedNat ℕ 1`
(`Δ = 1, δ = Δsync = 0, ρ = 1`, timeout 5, `ℓ = 24` by `rfl`). The run: a
25-step prefix (all correct validators decide in view 0 at clock 0), then an
idle stutter (`become_avail_ready 0 ()`) advancing the clock. Each state is a
**closed formula of the index** (`st n`), so transitions are linear arithmetic
closed by `omega`; the clock moves only at "quiet" indices where no fair label
is enabled, so bounded fairness holds vacuously. Results are existential
theorems listing every type, instance and premise:
`Mvba.timedTermination_premises_satisfiable`,
`Mvba.termination_premises_satisfiable`, each axiom-pinned. Witnesses prove
premises only, never conclusions (the composed witness then applies each
proven claim as a sanity check).

---

## 6. Audit surface

**`Cadence.lean`** (1163 lines, the library root): imports every end-result
module; a long `/-! -/` doc lists each end result (name, file, plain statement,
hypotheses), then "What this module does not import", then "The trust base,
re-derived": ~105 `#guard_msgs in #print axioms X` pins (214 `#guard_msgs`/
`#print` lines). Representative row and its pin (verbatim):

```lean
* **`Mvba.termination`** ([Mvba/Liveness.lean](Cadence/Mvba/Liveness.lean)) — **the same
  statement, untimed**: every correct validator eventually decides. Its
  premises are fair scheduling for correct senders, the supplement's caller
  conditions (all correct validators propose, none is abandoned before
  deciding, and a correct validator's decided certificate is handed on,
  (F-relay)), (F-avail), and (A-viewsync): … Hypotheses: finitely many
  validators, `ByzNodeSetHonestQuorum`, `ViewOrderEnum`. …

/--
info: 'Mvba.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.termination
```

Each pin also appears at the result's own site. The doc explicitly says what
pins do not establish (statement fidelity, premise soundness → Premises.md and
Architecture §4).

**`scripts/TrustSurface.lean`** (425 lines; `import Cadence`; run by
`scripts/docs.sh` via `scripts/scratch.sh`, output `trust-boundary.html`):
computes from the compiled environment (1) every end result's axiom footprint —
the list is parsed from `Cadence.lean`'s `#print axioms` lines, with a fixed
`headlineResults` list that must also be pinned there; (2) that the development
declares no axiom; (3) which contract classes (`SlotConsensusSafety/Temporal`,
`OrchestratorSafety/Temporal`, `MVBASafety/Temporal`, `ACSSafety/Temporal`) have
no instance, excluding `witnessModules` (`IdealAcs`, the three `Witness`
modules, which are consistency witnesses not implementations); (4) a stated list
of what no machine checks.

**The guide** (`docs/guide/`, Verso `Manual` genre, built by `scripts/guide.sh`
behind `-Kenv=dev`; chapter list is read from the files and build-checked):
1. "How the verification is built" (Approach) — modules, contracts, composition; no Lean.
2. "Claims, premises, witnesses" (Claims) — end claims in plain words.
3. "Reading a model: Chorus" (ReadingModel).
4. "What a model asks you to accept" (ModelIdioms) — locality idioms + Chorus audit table (`docs/guide/audit/Chorus.tsv`).
5. "Reviewing the contracts" (Contracts) — field by field.
6. "The components" (Components) — one section per model.
7. "How the proofs are checked" (Checking) — what is trusted, how to re-check.
8. "Open issues and further work" (OpenIssues).
Appendix: "Terms and codes" (Glossary). Support modules render pins
(`Pin.lean`), contract fields (`ContractFields.lean`), premise coverage
(`PremiseCover.lean`), audit tables, paper citations (`Cite.lean`).

**Architecture §4, the meta-assumption inventory** (the audit checklist):
1. Locality rules (hand-checked, not enforced by Veil).
2. Liveness premises (named defs, one page Premises.md; (F-byz) is the absence
   of a premise; MVBA termination is a theorem, not a premise).
3. Primitive contracts as axioms: `ThresholdIBE` and the assumed `ACS`
   (ideal model `Cadence.IdealAcs` shows consistency); the MVBA is *not* on the
   list (proven); the one stated bridge in Chorus's handlers; `ByzNodeSet`/
   `ByzNodeSetCounting` are not gaps (proven for concrete families); signatures
   are not a class (domain separation assumed).
4. Temporal/quantitative obligations as contract fields — all three temporal
   instances proven from named hypotheses; models untimed, bounds over timed runs.
5. Scope: single slot, no epochs/rotation, erasure arithmetic and payload bytes abstracted.
6. Composition seams: trace-level refinement out of scope; `hbyz` fault-pattern
   transport; `Admissible` is implementation-defined data (`admissible_exists`).
7. Trusted tooling: Lean kernel, Veil VC generation, the model checker, cvc5
   `sat` verdicts on `sat trace` only.

**Mutation test** (`Cadence/Mvba/NoLock.lean`, 1118 lines): a separate
`veil module MvbaNoLock` = Mvba with the `Pre-Prepare` lock check weakened to "a
`TC_{s,v-1}` was sent", restricted (bulk steps that are sequences of mutant
steps, fixed scheduler/adversary via immutable `participant`/`byz_plan`, dropped
actions) so every run is a mutant run. `#model_check interpreted` at `n = 4`,
`f = 1`, `Fin 2` values/views, `(sequential := true)` (parallel search reports a
core-count-dependent witness), wrapped in `#guard_msgs` that pins the entire
`❌ Violation: safety_failure (violates: agreement)` message with theory and
trace. A green build **requires** the violation.

**`#veil_status` pin format** (verbatim):

```lean
/-- info: #veil_status Mvba: 1649/1649 real; axioms: propext, Classical.choice, Quot.sound -/
#guard_msgs in
#veil_status Mvba
```

Count formula (checked against all three pins): `labels × (safety + invariants)
+ actions × step_properties + labels` (one does-not-throw cell per label), where
labels = actions + initializer.

Other audit machinery worth copying: `docs/paper-labels.tsv` (generated by
`scripts/paper-labels.sh` from a tectonic build of the paper) and
`scripts/paper-cites.sh` (fails on a cited label not in the map or a wrong
rendered reference); `scripts/site-links.sh check` (every relative Markdown link
resolves); `scripts/doc-style.sh`.

---

## 7. Reusable files

| Path | Lines | Imports | Provides | Cadence-specificity |
|---|---|---|---|---|
| `Cadence/QuorumCounting.lean` | 54 | `Veil.Frontend.Std` | `ByzNodeSetCounting` (3 counting facts) | none; verbatim (rename namespace). |
| `Cadence/ByzQuorum.lean` | 389 | `Veil.Frontend.Std`, `Cadence.QuorumCounting`, Mathlib `Data.Fintype.Card`, `Tactic.Push`, `Tactic.Tauto` | `byzNodeSetFinGen` (n ≥ 3f+1), `ByzNodeSetEnum`, `ByzNodeSetHonestQuorum`, counting instances, witnesses | none (doc mentions Mvba actions); verbatim. |
| `Cadence/ViewOrder.lean` | 88 | `Veil` | `ViewOrderEnum`, `natViewOrder`, `natViewOrderEnum` | none; verbatim. |
| `Cadence/Tooling.lean` | 90 | `Veil` | `#check_invariant`, `#check_vc` | none; verbatim. |
| `Cadence/ProofPrelude.lean` | 82 | `Veil` | `veil_proof_options`, `veil_large_clump_budgets` | prose cites Chorus measurements; code verbatim. |
| `Cadence/Fairness.lean` | 813 | `Veil`, `Mathlib.Data.Nat.Nth`, `Cadence.Interfaces`, `Mathlib.Data.Nat.Init` | `LRun`, `Enabled`, `WeaklyFair*`, `LeadsTo`, `Component`/`Projection` | generic; depends on `Interfaces` only for `Run` — split `Run`/`TimedRun` into a small base file. |
| `Cadence/Timed.lean` | 725 | `Cadence.Fairness`, `Mathlib.Order.MinMax` | `TLRun`, `ref`, `BoundedFair`, `BufferedFair`, timed projection, `toTimedRun` | generic; verbatim. |
| `Cadence/PartProjection.lean` | 425 | `Cadence.Timed` | stutter lift for parts that stop stepping; `partRun`; ACS/SC-specific corollaries at the end | mostly generic; drop/replace the contract-specific corollaries (`acs_termination_in`, `sc_termination_in`). |
| `Cadence/Primitives.lean` | 215 | `Veil`, `Mathlib.Data.Finset.Card` | hash, signature, TIBE, erasure coding, Merkle classes | crypto shape reusable; PQ project should restate assumptions (hash injectivity "computational" wording; TIBE likely replaced). |
| `Cadence/Interfaces.lean` | 1491 | `Veil` | skeleton (`TransitionSystemSafety`, `Run`, `TimedRun`, `FaultModel`) + four contracts | skeleton (first ~225 lines) reusable verbatim; `MVBASafety` is the template for a Coda contract. |
| `scripts/revalidate.sh` | 203 | — | memory-capped full build, RSS log, staged mode | generic (header measurements are Cadence's). |
| `scripts/scratch.sh` | 36 | — | run a scratch file with solver plugins | generic; verbatim (error message names `Cadence.Chorus`). |
| `scripts/container.sh` | 411 | — | podman/docker verify/check/shell, image build | image names `cadence-*`. |
| `scripts/docs.sh` | 492 | — | Verso literate site + link resolution + trust page | project paths. |
| `scripts/guide.sh` | 97 | — | builds the Verso guide | project paths. |
| `scripts/site-links.sh` | 143 | — | relative-link checker | generic. |
| `scripts/paper-labels.sh`, `scripts/paper-cites.sh` | 137, 195 | — | label map + citation check | generic given a paper checkout. |
| `scripts/doc-style.sh` | 103 | — | style lint | generic. |
| `scripts/TrustSurface.lean` | 425 | `Cadence` | derived trust-boundary HTML | lists contract classes/headline results/witness modules by name. |
| `scripts/time-chorus-proofs.sh`, monitor scripts | small | — | per-file timing; conformance monitor harness | Chorus-specific. |
| `.github/workflows/verify.yml` | 308 | — | pull verified image, re-verify (`JOBS=2`), docs/link checks | image names. |
| `.github/workflows/publish-images.yml` | 429 | — | GHCR multi-arch image publishing | image names. |
| `.github/workflows/docs.yml` | 184 | — | render + publish site to Pages | project paths. |
| `Containerfile` | 266 | — | stages `toolchain → deps → dev / build → verified → verified-cache` (`ubuntu:24.04`, LLVM 18, `LEAN_TOOLCHAIN` arg, `BATCH=6` for build) | generic shape. |
| `literate.toml` | 129 | — | Verso literate config (excludes proof families, Monitor, Tooling) | module names. |
| `.gitignore` | 22 | — | `.lake/`, `/papers/`, `/.veilcache-seed/*` (keep `.keep`), `.vscode/`, `.DS_Store`, `site/` | generic. |
| `lakefile.lean` | 83 | — | `require veil`, `require mathlib @ v4.32.0`, dev-only verso + `CadenceGuide` lib, `lean_lib Cadence` (globs) | template. |
| `.claude/skills/cadence-verification/SKILL.md` | 288 | — | family layout, commands, fast loop, manual cells, adding invariants, traps | rewrite names; §1–§5 transfer almost verbatim. |
| `spikes/*.lean` | 42–476 | — | minimal reproductions (state-explicit contracts, non-first-order field failure, two-level split, MVBA consumer, MetaBlock consumer, part projection) | excellent templates for a Coda consumer spike (`spikes/09_mvba_consumer_ok.lean`, `13_metablock_consumer_ok.lean`, `03_nonfirstorder_field_breaks_smt.lean`). |

Doc drift to avoid copying: `lakefile.lean`'s comment says "41 + 10 + 28
per-action proof files"; the tree has 57 + 10 + 30 (56 + 9 + 29 actions, each
plus `Init`). ProofPrelude says CI uses `BATCH=1` (now `JOBS=2`). CLAUDE.md says
the composed witness has 56-step clock plateaus; Premises.md §0.5 says 61.

**Pins.** Toolchain `leanprover/lean4:v4.32.0`. `lake-manifest.json`:

| package | url | rev | inputRev |
|---|---|---|---|
| veil | https://github.com/larskuhtz/veil | `862b4e2591858e7fa2676d6c3392bf9f233a2e54` | `port/integration` |
| mathlib | https://github.com/leanprover-community/mathlib4 | `81a5d257c8e410db227a6665ed08f64fea08e997` | `v4.32.0` |
| verso (dev only) | https://github.com/leanprover/verso | `e09d21a5f7f66c9fc985b73197708298569bf583` | `v4.32.0` |
| Loom | https://github.com/verse-lab/loom.git | `27c03ba87b118cc71398349597c3fd2a1ac4b6fb` | `v4.32.0-for-veil` |
| smt (lean-smt) | https://github.com/verse-lab/lean-smt.git | `922af463373ce3f74d7b1aee36c6391f867aaaa2` | `v4.32.0-veil-no-mathlib` |
| cvc5 (lean-cvc5) | https://github.com/abdoo8080/lean-cvc5.git | `a3ffc29af30f97e41e32356f21296d0a3e0f7c04` | `a3ffc29` |
| auto (lean-auto) | https://github.com/leanprover-community/lean-auto.git | `1175ff6b958ad9513fe4830f9fca11ebe59eb78d` | `1175ff6` |
| batteries | https://github.com/leanprover-community/batteries | `023ce7d62a0531e22a5331e20b587817a80d49ff` | `main` |
| aesop | https://github.com/leanprover-community/aesop | `a7dbf0c63b694e47f425f3dcddbc0e178bb432d3` | `master` |
| Qq | https://github.com/leanprover-community/quote4 | `38d591e778f100aec9762bb582f9c7f55f50e9dc` | `master` |
| proofwidgets | https://github.com/leanprover-community/ProofWidgets4 | `6e311e2a844da9b2cc3971187df2fe0066947b93` | `main` |
| importGraph | https://github.com/leanprover-community/import-graph | `7e9612bf0b9ee66db3cb5b9988a35afc706f5a12` | `main` |
| LeanSearchClient | https://github.com/leanprover-community/LeanSearchClient | `c5d5b8fe6e5158def25cd28eb94e4141ad97c843` | `main` |
| plausible | https://github.com/leanprover-community/plausible | `e12c1910fe855cbfc38803cd4e55543906d5fa62` | `main` |
| Cli | https://github.com/leanprover/lean4-cli | `88679d088c9720c27ebdf2ba4dafe17341747f94` | `v4.32.0` |
| illuminate | https://github.com/leanprover/illuminate | `b3debfe6b629192033ef87257e1c60201881646f` | `main` |
| MD4Lean | https://github.com/acmepjz/md4lean | `31907cc18f48a95384f99cee5582c00fb39e0f67` | `main` |
| subverso | https://github.com/leanprover/subverso | `0076a9e8a3670d83c54c93414b2b26d3a8aba08d` | `main` |

The Veil fork capabilities this repo depends on (docs/Dependencies.md): VC
registry + cross-file commands, `#gen_composition`, `#gen_proof_files`,
`#veil_status`, `modelCheckScaffolding` switch, cheap rungs + frame bridge,
kernel-replay proof cache, seed retries + slowest-VC report, verifier scaling
fixes, `#gen_theorems`, `trSimp`, derived `Inhabited` state, generated step
lemmas (`veil.gen.stepLemmas`), `veil_smt_ignore` with the first-order field
check, `foldBoolAtoms`. Note: the pinned rev `862b4e2` is not on the local
`~/c/veil/veil-fork` `main`; it exists in `~/c/veil/veil-fork-x7`.

---

## 8. Scale facts

Per model (Architecture §2 table; VC counts from the pins; manual cells from the
proof files):

| Model | Actions | safety + invariants + step props | VC cells | Manual cells | Discharge / build |
|---|---|---|---|---|---|
| Chorus (`Chorus.lean`, 3130 lines) | 56 | 9 + 100 + 1 | **6326** (`#veil_status Chorus`) | 64 manual + 1 fold-off solver cell (65 `#prove_vc` lines) | family; model-only build "minutes" (~90 s per the skill), heads the critical path; model peak RSS 11.7 GB cold; one proof file ≈ 16 s warm (`Vote`), 23–45 s cold alone; `Vote` peaks 9.2 GB |
| Mvba (`Mvba.lean`, 1519 lines) | 29 | 3 + 50 + 1 | **1649** (`#veil_status Mvba`) | 9 manual (11 `#prove_vc` lines) | family |
| FallbackReceipt (518 lines) | 9 | 1 + 20 + 0 | **220** | 0 | family; + `#model_check` n=4 (23 975 states) |
| Conductor (952 lines) | 6 | 5 + 20 + 3 | 200 | — | in-file sweep + `#gen_theorems`; ~1 min cold |
| Cadence glue (799 lines) | 7 | 4 + 22 + 0 | 216 | — | in-file sweep + `#gen_theorems`; ~1 min cold |

Whole suite (`scripts/revalidate.sh` header, 14 cores / 36 GB, all project
oleans deleted, 2026-09-29): `JOBS=8` warm **7m10s** (peak 19.2 GB), `JOBS=8`
cold **10m49s** (peak 25.5 GB; slowest cell 88 s of 180 s); `JOBS=12` no
better (critical path = Chorus model then its proof files); staged `BATCH=6`
warm 13m16s. CI (4-core/16 GB arm64, 13 GB container, cold, no cache,
re-solving Chorus + its proof files): `JOBS=2` ≈ 60–61 min (slowest cell
≈ 49 s), `BATCH=1` ≈ 63–67 min. A cold proof file peaks 2–4 GB (≈5 GB worst),
which is why the family exists: holding all Chorus proofs in one process does
not fit in 32 GB. Warm re-validation is almost entirely kernel replay
(≈79 ms/cell folded); serialization is free; the lever is proof-term size.
Precompiling modules was measured to be a dead end.

Pain thresholds observed: at Chorus's ~100-conjunct clump the default
instance budgets fail (silently as a warning) and must be raised; growing the
clump has tipped previously green cells into e-matching divergence (needing
manual cells); 56 actions make the model-checker label enumeration infeasible;
the n=4 MVBA mutant is too wide for exhaustive search without restriction; CI's
cold runner is 3–8× slower than a workstation, so 180 s budgets are sized for it.
An Mvba-sized model (≈30 actions, ≈50 invariants, ≈1650 cells, ~10 manual
cells) is comfortably manageable; Chorus-sized (≈6300 cells) works only with
the file-family, cheap rung, fold and cache machinery.
