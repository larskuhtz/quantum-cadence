# S7 report: `QuantumCadence/System.lean`

Quantum Chorus at the Coda instance. Working note, not audit surface.

## Status

[QuantumCadence/System.lean](../../QuantumCadence/System.lean) builds green
with no warnings and no `sorry`. Build command:
`VOLUME=qc-lake-s7 CPUS=4 JOBS=4 MEMORY=32g scripts/container.sh build QuantumCadence.System`.
Only `System.lean` is built; the QChorus and Coda families are replayed, not
re-solved. Every end theorem, `assumptions_iff`, `vectorsExist` and `fbAcceptsInputs`
is followed by a `#guard_msgs` / `#print axioms` pin at `[propext, Classical.choice, Quot.sound]`.
`scripts/paper-cites.sh QuantumCadence/System.lean`: 19 citations, 0 problems.
The scratch files in `spikes/s7/` are deleted. Nothing is committed or staged.

## Shape

* **Sorts** (abbrevs, with doc comments): `Val root := Option root`
  (`none` is `⊥`), `VoteVec := proposer → Option root`,
  `PathVec := proposer → Bool × Option root`, `Block := proposer → Option root`
  (finalized meta-blocks), `inductive Entry root | allsafe | val (v : Option root)`,
  `FbBlock := proposer → Entry root`, `FbState :=` Coda's `ModelState` at
  these sorts, `State :=` the QChorus state at these sorts. Helpers: `strip`
  (`allsafe ↦ none`, `val v ↦ v`), `good goodRoot` (`none ↦ true`,
  `some r ↦ goodRoot r`), `checked goodRoot v := if good goodRoot v then v else none`.
* **Configuration** `Config node nodeset proposer root time view`: `pnode`,
  `goodRoot`, `t_dead`, `t_path`, `t_adopt`, `leader`. `nodeset` is a phantom
  parameter, so that `Reachable c st` and `Run c` infer every sort from `c`.
  `codaTheory c` (`allsafe := Entry.allsafe`, `ent := application`,
  `leader`), `qtheory c` (everything dictated by the sorts fixed;
  `fb_init := codaStart`).
* **The composed system** `rts c` (abbrev):
  `QChorus.relationalTransitionSystem` with `fb := fbOf c :=
  Coda.fallbackConsensusSafety (codaTheory c)`. `Reachable c st :=
  (rts c).reachable (qtheory c) st`. `Run c := LRun (rts c) (qtheory c)`.
* **Time**: `[LinearOrder time]` with the scoped bridge of
  [Timed.lean](../../QuantumCadence/Timed.lean), so statements use `≤`, as
  the run sections of `QChorus/Schedule.lean` do.

## What is proven

Configuration (section `Config`):

| Name | Statement |
|---|---|
| `codaStart_init` | `codaStart` (every row empty) is an initial state of Coda at `codaTheory c` |
| `fb_init_iff` | `(fbOf c).init codaStart ↔ LeaderSchedule c.leader` |
| `assumptions_iff` | the eight QChorus assumptions at `qtheory c` `↔ c.Valid` |
| `exists_initial` | every configuration has an initial state of `rts c` |
| `reachable_of_initial` | `c.Valid →` initial `→ Reachable c st` |
| `Reachable.valid` | `Reachable c st → c.Valid` |
| `vectorsExist` | `QChorus.VectorsExist` at `qtheory c`, by computation |
| `fbAcceptsInputs` | `QChorus.FbAcceptsInputs` at `fbOf c`, from `Coda.input_enabled`, `Coda.stop_enabled'` |

End theorems (section `Theorems`), each for `hr : Reachable c st` and
nothing else besides the paper statement's own antecedent:

| Name | Statement |
|---|---|
| `agreement` | Lemma 1: correct `i`, `i'` finalize `x`, `x'` ⟹ `x = x'` |
| `finalize_once` | a correct validator finalizes at most one meta-block |
| `speculation` | Lemma 2, contrapositive: `NoConflictingVotes st` ⟹ a correct speculation equals every correct finalization |
| `noConflictingVotes_iff` | `NoConflictingVotes st` (held votes of one validator are equal) is equivalent to the model's premise (they agree at every proposer) |
| `evidence_sound` | two held votes of one correct validator are equal; two held chunks of one correct proposer carry one root |
| `inclusion_if_recorded` | Lemma 3 after its first paragraph: correct proposer `p` sent root `v`, every correct sent vote has `v` at `p` ⟹ every correct finalization has `v` at `p` |
| `finalized_available` | correct `i` finalized `x` with `x p = some v` ⟹ `c.goodRoot v` and some correct `j` holds, from every member of a more-than-a-third set `q`, a vote `e` with `e p = some v`. No `aux_avail`. |
| `gadget_backed` | Claim 1, state form: correct `i` finalized `x` ⟹ `FastBacked c st x ∨ FallbackBacked st x`. `FastBacked`: for every `p` a `v` with `x p = checked c.goodRoot v` and a supermajority whose correct members all hold a fast entry for `v` at `p`. `FallbackBacked`: some correct `j` has `Coda.Decided (fbPart st) j y` with `x p = strip (y p)` for all `p`. No `aux_fin_*`. |
| `gadget_run` | Claim 1, run form: in every `r : Run c`, correct `i` finalized `x` at index `n` ⟹ some `k < n` and correct `j` with `r.lbl k = .fast_finalize j x` or `r.lbl k = .fallback_finalize j y x` |
| `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk` | Lemma 6, the counts |

Support for the run form (section `History`, generic in the sorts, about
100 lines): `fast_finalize_aux`, `fallback_finalize_aux` (each action requires
its actor correct and adds exactly its `x`), `aux_fin_fast_step`,
`aux_fin_fb_step` (every other action leaves the row alone, by the generated
`QChorus.<action>.frame_aux_fin_*` lemmas), `aux_fin_fast_history`,
`aux_fin_fb_history` (induction over an `LRun`, base case from the generated
`QChorus.aux_fin_*.init`). The model check the brief asked for holds: the two
actions are the only writers of their rows and both require `¬ is_byz i`.

Non-vacuity (section `Witness`): `witnessConfig` at `node = proposer = Fin 4`,
`nodeset = ByzNSet 4`, quorums `byzNodeSetFinGen 4 1` with validator `3`
Byzantine, `root = Unit` (good), `time = ℕ` with `D, D+Δ, D+2Δ = 0, 1, 2`,
`view = ℕ` with `natViewOrder`, leader `0` in every view but view 1.
`witnessConfig_valid : witnessConfig.Valid` and `witness_reachable : ∃ st,
Reachable witnessConfig st`. The initial state is constructed, not assumed.

## Hypotheses left in the end theorems

Only `Reachable c st` (resp. `r : Run c`, whose `holds` field is the same
assumption). Veil's `reachable` carries the model's `assumptions` in its
base case, so the configuration hypotheses are inside it; `assumptions_iff`
says they are exactly `Config.Valid`:

* `pnode_injective` — "each of which disseminates one proposal": distinct
  proposers are distinct validators. Genuine; the model assumes it.
* `dead_le_path`, `path_le_adopt` — `D ≤ D + Δ ≤ D + 2Δ`. Genuine (the
  model does no arithmetic, so it cannot derive it).
* `leaders : LeaderSchedule c.leader` — Coda's three assumptions on its
  leader relation. Genuine: they constrain a free part of the configuration.
  They reach QChorus through `fb_init_ok`, because the contract's `init` at
  Coda is `assumptions ∧ init`.

Discharged by computation: `fent_ext`, `ent_ext`, `ofVal_inj`,
`ofVal_ne_allsafe`, `good_bot` (QChorus) and `ent_ext` (Coda).
`fb_init_ok` is discharged by fixing `fb_init := codaStart`.

Type-class requirements, not protocol hypotheses: `Inhabited` on `node`,
`nodeset`, `proposer`, `time`, `view` (Veil's generated systems require it;
`root` needs none), `ByzNodeSet`, `ByzNodeSetCounting` (proven at the
concrete families in `ByzQuorum.lean`), `LinearOrder time`,
`TotalOrderWithMinimum view`.

## Deviations from the brief

* **`fb_init` is not a configuration parameter.** Coda's initializer empties
  every row, so its initial state is unique; `qtheory` fixes it to
  `codaStart` and `codaStart_init` proves it initial. The hypothesis
  `fb_init_ok` becomes the leader schedule. One hypothesis fewer, and the
  initial Coda state needs no existence argument in the witness.
* **No explicit hypothesis arguments in the end theorems.** Because Veil's
  `reachable` already requires `assumptions`, the end theorems take
  `Reachable c st` only; the hypotheses are named in `Config.Valid`, with
  `assumptions_iff`, `reachable_of_initial` and `Reachable.valid` linking
  them. Adding `(hc : c.Valid)` to every theorem would be redundant.
* `Config` carries `nodeset` as a phantom parameter (readability: `Run c`
  and `Reachable c st` need no `(nodeset := …)`).
* `evidence_sound` is one theorem with two conjuncts, as in the model.
* The run form uses `LRun` (no clock), the plainest run type. It is about
  100 lines of support, well inside the budget.

## Findings

1. **The fault predicate needs no transport.** QChorus's `instantiate fb`
   and `Coda.fallbackConsensusSafety` are both stated at
   `fun n => nset.is_byz n` (elaborated `fun n => ByzNodeSet.is_byz n = true`)
   of the same instance; `fbOf c` is passed as QChorus's `fb` argument as
   it stands. No `castByz` is needed.
2. **Instance-implicit `fb` must be passed by name.** Every use of a
   generated QChorus lemma at the instance passes `(fb := fbOf c)`;
   unification alone does not supply an instance-implicit argument. Same for
   `QChorus.VectorsExist` / `FbAcceptsInputs` (stated with named arguments)
   and the `History` lemmas.
3. **Design §2 / §4.2 name System results this stage did not build**:
   `System.fb_input_enabled`, `System.halt_enabled` (the composed system's
   `fb_input` and `halt` are enabled exactly where their guards hold), and
   "the composed run's premises imply Coda's `Admissible` for the Coda part".
   Neither was in the brief. `fbAcceptsInputs` is the ingredient of the
   first two.
4. `System.lean` imports `QuantumCadence.Coda.Liveness.Basic` (for
   `Coda.input_enabled`, `Coda.stop_enabled'`), which sits in a directory
   other agents are working in. A signature change there breaks
   `fbAcceptsInputs`.
5. No model, contract or design defect surfaced. `strips_to` and `chk_is`
   become `x p = strip (y p)` and `x p = checked goodRoot v` at the
   instance, and the model's "agree at every proposer" premise of
   `speculation` is plain equality of vote vectors
   (`noConflictingVotes_iff`).

## For the index page (`QuantumCadence.lean`)

Import: `import QuantumCadence.System`.

A section after the Coda safety table, for example:

```markdown
### Quantum Chorus running Coda — no contract hypothesis

[QuantumCadence/System.lean](../../QuantumCadence/System.lean) plugs Coda into
Quantum Chorus. Each result holds in every reachable state of the composed
system (`System.Reachable c st`), at every configuration `c` meeting
`System.Config.Valid`: distinct proposers are distinct validators,
`D ≤ D+Δ ≤ D+2Δ`, and Coda's leader schedule (`System.assumptions_iff`).
No contract hypothesis and no auxiliary row appears in any statement.

| Paper | Result | Statement |
|---|---|---|
| Lemma 1 (`lem:qv:agreement`) | `System.agreement` | no two correct validators finalize different meta-blocks |
| Section 4.1 (`sec:qv:description`), "finalizes at most once" | `System.finalize_once` | a correct validator finalizes at most one meta-block |
| Lemma 2 (`lem:qv:speculation`) | `System.speculation` | if no two votes held by correct validators and attributed to one validator differ, a correct speculation equals every correct finalization |
| Lemma 3 (`lem:qv:censorship`), after its first paragraph | `System.inclusion_if_recorded` | a correct proposer's root that every correct vote names is in every correct finalization |
| Claim 1 (`clm:qv:gadget`) | `System.gadget_backed`, `System.gadget_run` | a correct finalization is backed on the fast path (a supermajority's correct members hold the fast entries) or strips a correct Coda decision; in every execution it follows a `fast_finalize` or `fallback_finalize` step of a correct validator |
| Section 4.1 (`sec:qv:availability`) | `System.finalized_available` | a root in a correct finalization passes the check, and a correct validator holds `f+1` votes naming it |
| Section 4.1 (`sec:qv:description`), "transferable proof of its misbehavior" | `System.evidence_sound` | evidence never accuses a correct validator |
| Lemma 6 (`lem:qv:complexity`), the counts | `System.one_vote`, `System.one_pathvote`, `System.one_finalized_msg`, `System.one_chunk` | at most one of each message per correct sender |
| — | `System.witness_reachable` | a configuration meeting `Config.Valid` (4 validators, one Byzantine) has a reachable state |
| — | `System.vectorsExist`, `System.fbAcceptsInputs` | two conditions of the timed claims, discharged at the instance |
```

and the pins, one per row, in the index's usual form:

```lean
/--
info: 'System.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.agreement
```

for `System.agreement`, `finalize_once`, `speculation`, `evidence_sound`,
`inclusion_if_recorded`, `finalized_available`, `gadget_backed`,
`gadget_run`, `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk`,
`witness_reachable`, `vectorsExist`, `fbAcceptsInputs`, `assumptions_iff`
(all pinned in `System.lean` as well).

## Open

* `System.fb_input_enabled`, `System.halt_enabled` (finding 3).
* The composed timed claims: the composed run's premises imply
  `FbAdmissible` / Coda's `Admissible` for the Coda part (Design §4.2), and
  the claims of [QChorus/Claims.lean](../../QuantumCadence/QChorus/Claims.lean)
  at the instance, with their own non-vacuity witness. The witness here
  covers only the configuration and an initial state.
* Status.md's S7 row and the index rows above (not edited here, per the
  brief).
