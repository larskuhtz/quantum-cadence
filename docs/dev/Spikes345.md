# Tool spikes 3, 4, 5 (Design §9)

Date: 2026-12-04. Veil at the pinned rev `862b4e2` (container image
`ghcr.io/larskuhtz/cadence-dev:latest`). Every file sets
`veil.smt.trust false` (every ✅ is reconstructed and kernel-checked),
`veil.cache.proofs false` (all times are cold solves) and
`veil.smt.timeout 180` before `#gen_spec`. Each spike file holds one Veil
module and runs as a scratch file.

Commands (from the repository root):

    VOLUME=qc-lake-s345 CPUS=4 JOBS=4 scripts/container.sh build QuantumCadence.Smoke   # once, 12 s
    VOLUME=qc-lake-s345 CPUS=4 JOBS=4 scripts/container.sh scratch spikes/<file>.lean

"Wall" below is the whole `container.sh scratch` call: container start,
elaboration and every solve. Cells run in parallel on 4 CPUs.

## Summary of runs

| File | Expect | ✅ | ❌ | 💥 | ⏱/❓ | Wall |
|---|---|---|---|---|---|---|
| [03_contract_consumer.lean](../../spikes/03_contract_consumer.lean) | green | 26 (25 cells + trace) | 0 | 0 | 0 | 7 s |
| [03_contract_consumer_negative.lean](../../spikes/03_contract_consumer_negative.lean) | 3 modules, each fails | 66 | 4 | 0 | 0 | 14 s |
| [04_opaque_vectors.lean](../../spikes/04_opaque_vectors.lean) | green | 36 (35 cells + trace) | 0 | 0 | 0 | 11 s |
| [04_opaque_vectors_noext_negative.lean](../../spikes/04_opaque_vectors_noext_negative.lean) | fails | 34 | 1 | 0 | 0 | 7 s |
| [04_opaque_vectors_third_negative.lean](../../spikes/04_opaque_vectors_third_negative.lean) | fails | 34 | 1 | 0 | 0 | 7 s |
| [04_chk_ghost_function_crash.lean](../../spikes/04_chk_ghost_function_crash.lean) | rejected formulation | 27 | 0 | 8 | 0 | 8 s |
| [04_chk_lean_def_crash.lean](../../spikes/04_chk_lean_def_crash.lean) | rejected formulation | 27 | 0 | 8 | 0 | 7 s |
| [04_nested_guard_timeout.lean](../../spikes/04_nested_guard_timeout.lean) | rejected formulation | 19 | 0 | 1 | 1 | 341 s |
| [05_crash_reset.lean](../../spikes/05_crash_reset.lean) | green | 50 (49 cells + trace) | 0 | 0 | 0 | 8 s |
| [05_crash_reset_novote2once_negative.lean](../../spikes/05_crash_reset_novote2once_negative.lean) | fails | 41 | 1 | 0 | 0 | 6 s |
| [05_crash_reset_volatile_once_negative.lean](../../spikes/05_crash_reset_volatile_once_negative.lean) | fails | 48 | 1 | 0 | 0 | 8 s |
| [05_crash_reset_rcvform_negative.lean](../../spikes/05_crash_reset_rcvform_negative.lean) | fails | 48 | 1 | 0 | 0 | 6 s |
| [05_crash_reset_decided_volatile.lean](../../spikes/05_crash_reset_decided_volatile.lean) | green (see §3) | 49 | 0 | 0 | 0 | 7 s |

Negative controls are separate files (not `#guard_msgs` pins): a pinned
counterexample would tie the file to the solver's choice of model. The
expected outcome is stated in each file's header and in the table above. No
run printed a warning.

## 1. Spike 3: the contract consumer

The file defines `ToyTSSafety` (a copy of Cadence's `TransitionSystemSafety`)
and `ToyFallbackSafety party proposer entry mb state byz` with every field
of the brief: data `ent`, `allsafe`; `input`, `stop` with their `_trans`
fields; records `hasInput`, `stopped`, `decided`; monotonicity, effects,
`hasInput_step_frame`, the three `init_` fields; `agreement`; `unanimity` in
the prefix form of Design §4.1; `obligation`. Module `Spike3` holds
`fb_st : fbstate`, `instantiate fb : ToyFallbackSafety node proposer entry
mb fbstate (fun n => nset.is_byz n)`, and has the actions `fb_step nxt`,
`adopt_input i a`, `fallback_finalize i y x`, `halt i`. `safety [agreement]`
(finalized blocks) and `safety [inclusion]` (if every correct input has
`v ≠ allsafe` at `j`, every finalized block has `v` at `j`; stated through
`fb.hasInput` directly).

**(a) Is the class accepted?** Yes, with no change. Neither `unanimity` (a
universal in the antecedent) nor `obligation` (an `∃` in the conclusion) is
rejected as non-first-order, and nothing needed `veil_smt_ignore`. The fault
predicate can be the module's `ByzNodeSet`: the argument
`(fun n => nset.is_byz n)` elaborates to `fun n => ByzNodeSet.is_byz n =
true`, and the solver handles it.

**(b) Do the VCs close, and at what cost?** All 25 cells ✅ with
reconstruction, slowest 0.7 s (`fallback_finalize × agreement` and
`× inclusion`), whole file 7 s. `#gen_theorems`, `#gen_composition` and a
`sat trace` (input, fallback step, finalization) work; `reachable_inclusion`
depends on `[propext, Classical.choice, Quot.sound]` only. Invariants
needed: `[fb_reachable] fb.reachable fb_st` and
`[finalized_decided]` (a finalized block is the stripped form of a current
`fb.decided` output; it survives `fb_step` by `decided_mono`), plus the
assumptions `fb.init fb_init`, `dflt ≠ fb.allsafe` and extensionality of
`fb.ent`. **Reachability of the contract state is not automatic**: without
`[fb_reachable]` (module `Spike3NoReach` of the negative file)
`fallback_finalize × agreement` and `× inclusion` are ❌ — the class
properties are only stated at `reachable st`. Cadence does the same:
`invariant [orch_reachable] orch.reachable os` and `[sc_reachable]` in
`Cadence/Cadence.lean`.

**(c) Successor states.** The successor can be chosen in the body:

    action adopt_input (i : node) (a : mb) {
      require ¬ is_byz i
      require ¬ local_input i
      let nxt :| fb.input fb_st i a nxt
      local_input i := true
      fb_st := nxt
    }

The label is `Spike3.Label.adopt_input : node → mb → Label …` (no `next`),
and `halt i` is likewise `node → Label`. Semantics: `let x :| p` is
`VeilM.pickSuchThat`, with `wp = ∀ t, p t → post` (an assume: if the
contract admits no successor, the action is not enabled; it does not
throw — `doesNotThrow` is ✅). The generated transition is
`guards ∧ ∃ x, fb.input fb_st i a x ∧ s' = s[fb_st := x, local_input i := true]`.
`sat trace` handles it, the step lemmas for the other fields are still
generated (`Spike3.adopt_input.frame_local_finalized`,
`Spike3.local_input.mono`, `Spike3.local_finalized.mono`; `fb_st` gets
none, as in the parameter form), and the plain-Lean fact the composition
layer needs is a five-line proof, `Spike3.adopt_input_moves_by_input`: a
transition labelled `adopt_input i a` moves `fb_st` by `fb.input`. Its proof
is `simp only [relationalTransitionSystem, Next, NextAct, trSimp]`, an
`obtain`, and Cadence's field-representation simp set (the
`conductor_field_simp` lemma list). Cadence always uses the parameter form
(`action on_propose (i) (s) (p) (sc_next : scstate) { … require sc.propose
(sc_state s) i p sc_next; sc_state s := sc_next }`, likewise `orch_step`,
`on_finalize`, Chorus's `mvba_propose`/`abandon`). The spike's `fb_step`
uses the parameter form, so both forms are shown working in one module at
the same cost.

**(d) Negative controls** (separate file, three modules, 14 s):
`Spike3NoObl` (class without `obligation`): `fallback_finalize × inclusion`
❌, counterexample with the decided block's entry at `j` different from the
unanimous `v`; `Spike3NoUna` (class without `unanimity`): the same cell ❌,
with the decided entry `allsafe`, so the finalized entry is `dflt`;
`Spike3NoReach` (no `[fb_reachable]`): `fallback_finalize × agreement` and
`× inclusion` ❌. Every other cell ✅. So the inclusion property uses both
fields and is not vacuous.

**Recommendation.** State `FallbackConsensusSafety` exactly as Design §4.1
has it: the unanimity and obligation fields are accepted as written and the
solver uses both. In Quantum Chorus choose the successor in the body
(`let nxt :| fb.input fb_st i a nxt` / `fb.stop`), so `adopt_input i a` and
`halt i x` carry no state parameter, and keep `fb_step nxt` in parameter
form (an internal step has no other label content; either form works).
Declare `invariant [fb_reachable] fb.reachable fb_st` and pass the fault
predicate as `(fun n => nset.is_byz n)`. `System.lean` will need the
extraction lemma per input action; the spike's proof is the template.

## 2. Spike 4: opaque vectors, a Bool projection, `chk`

Model: sorts `proposer`, `val` (`immutable individual bot`), `pvec` with
`pfast : pvec → proposer → Bool` and `pval`, `mb` with `ent`, `immutable
relation good` with `good bot`; `msg_pathvote s F`, `rcv_pathvote i s F`
(one per sender), `local_finalized i x`; `safety [agreement]`; assumption
`[ent_ext]`.

**First finding: the direct nested guard does not close, with or without
`chk`.** With `fast_finalize` guarded by `∀ P, ∃ v q, supermajority q ∧ (∀ S,
member S q → ∃ F, rcv_pathvote i S F ∧ pfast F P = true ∧ pval F P = v) ∧
ent x P = chk v` and the same formula as a `fin_fast` invariant,
`fast_finalize × agreement` is not discharged: with `chk` inline as `if`
the WP and TR routes both time out at 180 s; with no `chk` at all
(`ent x P = v`, file [04_nested_guard_timeout.lean](../../spikes/04_nested_guard_timeout.lean))
WP times out at 180.3 s and TR stops after 156 s with 💥 `failed to
synthesize Nonempty proposer`. Every other cell is ✅ in under 1 s. The cost
is the nesting, not `chk` — the subject of spike 1. To isolate the `chk`
question the model records the threshold per proposer in an assembly row:
`assemble_fast i p v` requires a supermajority of held path votes fast for
`v` at `p` and sets `local_fast i p v`; `fast_finalize i x` requires
`∀ P, ∃ v, local_fast i P v ∧ ent x P = chk v`. Invariants: `rcv_sent`,
`msg_once`, `fast_backed` (an assembled value is backed by sent path votes
of a supermajority's correct members), `fast_unique` (correct validators
assemble the same value at a proposer), `fin_fast`. With that shape every
`chk` spelling that translates is green.

**`chk` spellings** (assembly-row model, each in its own module, 35 cells;
the variant files were generated by changing the `chk` line and are not
kept, except the two that fail):

| Spelling | foldBoolAtoms on | off |
|---|---|---|
| inline `ent x P = (if good v then v else bot)` | 35 ✅, 7 s | 35 ✅, 7 s |
| `immutable function chk : val → val` + `assumption [chk_good] ∀ V, good V → chk V = V` and `[chk_bad] ∀ V, ¬ good V → chk V = bot` | 35 ✅, 6 s | 35 ✅, 8 s |
| inline `(good v ∧ ent x P = v) ∨ (¬ good v ∧ ent x P = bot)` | 35 ✅, 7 s | 35 ✅, 7 s |
| `ghost relation chk_is (v w : val) := w = (if good v then v else bot)`, guard `chk_is v (ent x P)` | 35 ✅, 7 s | 35 ✅, 7 s |
| `theory ghost function chk (v : val) : val := if good v then v else bot` | 27 ✅ 8 💥 | 27 ✅ 8 💥 |
| Lean `def chkDef (good : val → Bool) (bot v : val) := if good v then v else bot`, guard `ent x P = chkDef good bot v` | 27 ✅ 8 💥 | 27 ✅ 8 💥 |

The 💥 is `cannot translate fun a₁ => decide (f a₁), SMT-LIB does not
support lambdas`: the Bool relation `good` ends up as a function argument
(`fun a => decide (good a)`), which the SMT translation cannot express. It
hits every cell whose hypotheses carry the definition — 8 cells, including
`recv_pathvote × rcv_sent` and `pathvote × msg_once`, which never mention
`chk`. In all green variants the slowest cell is `assemble_fast ×
fast_unique` (0.9–1.4 s; 4.1 s in the final file's run), then
`fast_finalize × agreement` (0.5 s).

**Bool projection.** `pfast F P = true`, bare `pfast F P`, `pfast F P ≠
false` and `¬ pfast F P = false` all give 35 ✅ (with the `immutable
function chk` variant, fold on). With `veil.smt.foldBoolAtoms` off, every
translating variant is also green at the same wall time; at this size the
fold makes no measurable difference, and the default (on) is safe. No
spelling is required.

**Negative controls.** Without `[ent_ext]`: `fast_finalize × agreement` ❌.
With `greater_than_third` in place of `supermajority` (guard and
`fast_backed`): `assemble_fast × fast_unique` ❌ (counterexample: two
correct validators, two one-member "thirds", different values).

**Recommendation.** Write `chk` as a ghost relation over the result,
`ghost relation chk_is (v w : val) := w = (if good v then v else bot)`, and
guards as `chk_is v (ent x P)` — it is the paper's definition verbatim,
named once, adds no assumption, and is as cheap as the alternatives. The
`immutable function chk` with two assumptions is an acceptable second
choice (it adds two axioms that `System.lean` must discharge). Never define
it as a `ghost function` or a Lean `def` that takes a Bool relation as an
argument. The same rule applies to the stripped fallback output
(`stripped y x` as a ghost relation, as spike 3 does). For `pfast` any
spelling works; use `pfast F P = true`, which is what the fold targets.
Keep `foldBoolAtoms` on. Record per-proposer thresholds in assembly rows
or follow spike 1's outcome; do not put the `∀ P ∃ q ∀ S ∃ F` nest into a
guard that agreement depends on.

## 3. Spike 5: crash as a bulk reset

Model: `msg_vote1`, `msg_vote2` (sender first), `rcv_vote1 i s x`,
`rcv_vote2 i s x` (volatile; one held per sender), `local_decided i x`
(persistent). `vote2 i x` needs a supermajority of held `Vote1(x)` and
`∀ X, ¬ msg_vote2 i X`; `decide i x` needs a supermajority of held
`Vote2(x)`; `crash i` is

    action crash (i : node) {
      rcv_vote1 i S X := false
      rcv_vote2 i S X := false
    }

**Accepted and cheap.** The bulk reset (point index `i`, universal `S X`)
elaborates with no warning. All 49 cells ✅; the 7 `crash` cells do not
appear among the 10 slowest (all under 0.3 s); slowest cell in the file
0.5 s (`decide × agreement`). A `sat trace` reaches a decision through
`vote1, recv_vote1, vote2, recv_vote2, crash, recv_vote2, decide` — a
message is received again after the crash. `reachable_agreement` depends
on the three standard axioms only.

**Invariants and their form.** `rcv1_sent`/`rcv2_sent` ("held from a
correct sender ⟹ sent") are preserved by `crash` trivially, as expected.
`vote2_once` reads only `msg_*`. The decision invariant must be stated over
sent rows: `[decided_backed] local_decided i x → ∃ q, supermajority q ∧ ∀ S,
member S q ∧ ¬ is_byz S → msg_vote2 S x` (likewise `[vote2_backed]` over
`msg_vote1`). Stated over the decider's held rows (`… ∀ S, member S q →
rcv_vote2 i S x`), `crash × decided_backed` is ❌
([05_crash_reset_rcvform_negative.lean](../../spikes/05_crash_reset_rcvform_negative.lean)).
That is the one invariant that had to be restated because of the crash.

**Step lemmas.** No error. Generated: `msg_vote1.mono`, `msg_vote2.mono`,
`local_decided.mono`, `crash.frame_msg_vote2`, `crash.frame_local_decided`,
`decide.frame_rcv_vote1`, the per-action `recv_vote1.mono_rcv_vote1`, and
`rcv_vote1.init`. Not generated (silently): `rcv_vote1.mono`,
`rcv_vote2.mono`, `crash.frame_rcv_vote1` — the `false` write in `crash`
disqualifies the whole-system `.mono`, as Veil's `StepLemmas.lean`
documents.

**Negative controls.** Without the once-guard of `vote2` (and without the
then-false `vote2_once` invariant): `decide × agreement` ❌. With the
once-guard reading a volatile flag `local_voted2 i` that `crash` resets
(an own vote not persisted): `vote2 × vote2_once` ❌. The brief's other
suggestion — `crash` also resets `local_decided i` and `decide` may fire
again — stays green (49 ✅,
[05_crash_reset_decided_volatile.lean](../../spikes/05_crash_reset_decided_volatile.lean)):
every decision is backed by persistent `msg_vote2` rows, so a re-decision
can only repeat the value. It is not a negative control and is kept as a
check of that argument.

**Recommendation.** Model Coda's `crash i` as one action with a bulk reset
per volatile row (`rcv_* i S … := false` for every received and
acceptance row) and no guard. State every invariant that must survive a
crash over `msg_*` and persistent `local_*` rows; use the `rcv_*` rows
only in the "held from a correct sender ⟹ sent" invariants and in guards.
Every once-guard on an own send must read the `msg_*` row (or a persistent
`local_*` row), never a volatile one. Composition proofs must not expect
`.mono` lemmas for `rcv_*` rows; use the per-action `mono_`/`frame_`
lemmas, which are still generated for the actions that do not reset.

## 4. Pitfalls met

* `supermajority q` after `open ByzNodeSet` fails ("Application type
  mismatch … expected to have type Type"); write `nset.supermajority q` and
  `nset.member S q`. `is_byz s` works bare.
* A capitalised action parameter used as an assignment index
  (`msg_pathvote i F := true` with parameter `F`) warns "capitalized index
  `F` resolves to parameter `F`; this is a point update". Name action
  parameters in lower case (`f : pvec`); keep capitals for universal
  indices.
* A doc comment in front of `sat trace` is an error ("it documents a
  declaration, and this command declares nothing"); use `--`.
* A Bool relation passed as a function argument (ghost function, Lean
  `def`) gives 💥 in every cell carrying it, including unrelated cells.
* One observation not followed up: a single scratch file with four spike-4
  modules (one of them the ghost-function variant) gave 💥 with the same
  lambda message in three modules (including the module with no `chk`),
  and no result for the fourth; each module run alone behaved as
  reported above. Keep one Veil module per file when comparing variants.
* A cell that times out on the WP route can come back from the TR route as
  💥 (`failed to synthesize Nonempty proposer`) rather than ⏱; count 💥 as
  "not discharged".
