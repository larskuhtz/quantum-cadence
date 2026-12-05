# Quantum Chorus (S6): report of the stage

Working note, not part of the audit surface. It records what the stage
that wrote the Quantum Chorus model produced, how it was checked, and what
it found. Design: [Design.md](../Design.md) §5. Invariant blueprint:
[QChorusInvariants.md](QChorusInvariants.md).

## 1. Files

| File | Lines | Content |
|---|---|---|
| [QChorus.lean](../../QuantumCadence/QChorus.lean) | 1135 | the model: 26 actions, 9 assumptions, 11 `safety`, 55 `invariant`, 6 traces |
| [QChorus/Proofs/](../../QuantumCadence/QChorus/Proofs) | 26 + `Init.lean`, 1724 in all | one `#prove_action` per action; 30 manual cells in 12 of them |
| [QChorus/Certify.lean](../../QuantumCadence/QChorus/Certify.lean) | 59 | `#gen_composition QChorus`, the axiom pin of `QChorus.invariants_of_reachable`, the `#veil_status QChorus` pin |
| [QChorus/NoCorroboration.lean](../../QuantumCadence/QChorus/NoCorroboration.lean) | 742 | the mutation test |
| [spikes/qchorus/mkmutant.py](../../spikes/qchorus/mkmutant.py) and two `.inc` files | | the generator of the mutant from the model (kept: rerun it after a model change) |

`QChorus/Claims.lean`, `QChorus/Schedule.lean` and `QChorus/Liveness/`
appeared during the stage; they are another stage's (the timed layer) and
were not touched. They import the model, so this stage's model edits
rebuild them.

The root module [QuantumCadence.lean](../../QuantumCadence.lean) was not
edited (by the brief): it needs `import QuantumCadence.QChorus.Certify` and
`import QuantumCadence.QChorus.NoCorroboration`.

## 2. Build

```
VOLUME=qc-lake-qch CPUS=6 JOBS=6 scripts/container.sh build QuantumCadence.QChorus.Certify
VOLUME=qc-lake-qch CPUS=6 JOBS=6 scripts/container.sh build QuantumCadence.QChorus.NoCorroboration
```

`#veil_status QChorus: 1782/1782 real; axioms: propext, Classical.choice,
Quot.sound`, pinned in Certify.lean: 66 properties (11 safety, 55
invariants) over 27 transitions (26 actions and the initializer). Every
module sets `veil.smt.trust false`. The family was solved cold once (cache
deleted) after the last manual-cell change: 0 ❌, 0 💥, 0 ⏱, no warning.
The last build (the traces added, the family re-checked against the cache,
every hit kernel-checked): 0 ❌, 0 💥, 0 ⏱, 136 ♻ lines, no warning; the
`#veil_status` pin held; six "Satisfying trace found" in the model, one in
the mutant (121 s). The model alone, traces included, builds in 218 s.
After that build all 30 manual cells were elaborated once more with
`veil.cache.proofs false` (a scratch file importing the model): every one
proved, each in at most 1.1 s, so no script is hidden behind the cache.

`scripts/locality.py QuantumCadence/QChorus.lean`: 26 actions, 0 findings.
`scripts/paper-cites.sh` exits 0.

## 3. Properties

Safety (Design §5.4, statements unchanged):

* `agreement`: two correct finalizations are equal (Lemma 1 (`lem:qv:agreement`)).
* `finalize_once`: a correct validator finalizes at most one meta-block.
* `gadget_backed`: every correct finalization rests on a fast or a fallback
  finalization of a correct validator (Claim 1 (`clm:qv:gadget`)).
* `speculation`: contrapositive of Lemma 2 (`lem:qv:speculation`): with no
  two conflicting held votes from one validator, every correct speculation
  equals every correct finalization.
* `evidence_sound`: no correct validator or proposer is ever accused.
* `finalized_available`: a finalized root passes the check and has
  `aux_avail` (a correct validator holds `f+1` votes naming it).
* `inclusion_if_recorded`: Lemma 3 (`lem:qv:censorship`), state part.
* `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk`: Lemma 6
  (`lem:qv:complexity`), one message per kind.

Invariants, one line each (groups as in the model):

* `fb_reachable`: the fallback state is reachable in its own system (the
  only contract fact carried; no field is restated).
* Held ⇒ sent, one per sender: `rcv_vote_backed`, `rcv_pathvote_backed`,
  `rcv_finalized_backed`, `rcv_chunk_backed`; `rcv_vote_unique`,
  `rcv_pathvote_unique`, `rcv_chunk_unique`; `chunk_sent` (a sent chunk is
  from a correct proposer, one good non-`⊥` root to all).
* `finalized_msg_backed`: a correct `Finalized` reports a finalization.
* `vote_chunks`: a correct vote's roots are held chunks.
* `entry_unique`: one entry per proposer, fast or fallback.
* `pathvote_entries`: a correct path vote carries its sender's entries.
* `efast_backed`: a fast entry rests on a supermajority of held votes for it.
* `efast_agree`: correct fast entries for one proposer agree.
* `snap_held`, `snap_super`: a fallback entry's snapshot (`aux_seen`) is held
  votes and covers a supermajority.
* `snap_root`, `snap_bot`: the fallback rule's two branches, over the snapshot.
* `accfast_held`, `accfb_held`: accepted entries are entries of held path votes.
* `accfast_corrob`: an accepted fast entry has `f+1` corroborating held votes.
* `clean_unique`, `clean_super`, `clean_accepted`, `clean_agree`: the clean
  set is recorded once, is a supermajority of accepted entries, and its fast
  entries agree.
* `adopted_unique`, `adopted_clean`: one adoption per proposer, from a clean set.
* `adopted_fast`, `adopted_fb_root`, `adopted_fb_bot`: the adoption rule's
  three cases.
* `input_adopted`: a correct input to the fallback consensus is the adoption.
* `fastq_aux`, `fastq_backed`, `fastq_agree`: a fast-path threshold is
  recorded, rests on a supermajority's correct fast entries, and is unique.
* `fin_fast`, `fin_fb`: what a fast and a fallback finalization rest on
  (blueprint (FQ), (FB)).
* `fastq_adopt`, `fastq_input`, `fastq_fin_fb`: a fast-path threshold fixes
  every correct adoption, every correct input and every fallback finalization.
* `fin_fast_input`: a fast finalization fixes every correct input (blueprint (M)).
* `avail_held`, `fastq_avail`, `accfast_avail`, `efb_avail`, `adopted_avail`,
  `input_avail`: availability along the path to a finalization.
* `incl_efast`, `incl_efb`, `incl_adopt`, `incl_input`: under Lemma 3's
  premise, every correct entry, adoption and input names the root.
* `spec_entries`, `spec_efb`, `spec_adopt`: Lemma 2's chain under its
  no-evidence premise.

## 4. Proofs

30 manual cells, each a `#prove_vc QChorus <action> <property> by …`
preceded by a note on its argument:

| Action | Cells |
|---|---|
| `adopt_fast` | `fastq_adopt`, `incl_adopt`, `spec_adopt` |
| `adopt_fb_root` | `adopted_fb_bot`ᵖ, `fastq_adopt`, `incl_adopt` |
| `adopt_fb_bot` | `adopted_fb_bot`ᵖ, `fastq_adopt`, `incl_adopt` |
| `entry_fast` | `spec_efb`, `spec_adopt` |
| `entry_fb_root` | `incl_efb`ᵖ, `snap_super`ᵖ, `snap_bot` |
| `entry_fb_bot` | `incl_efb`ᵖ, `snap_super`ᵖ, `snap_bot` |
| `note_fast` | `avail_held`ᵖ, `fastq_adopt`, `fastq_input`, `fastq_fin_fb` |
| `fast_finalize` | `agreement`, `inclusion_if_recorded` |
| `fallback_finalize` | `agreement`, `inclusion_if_recorded`, `speculation`, `fastq_fin_fb` |
| `speculate` | `speculation` |
| `propose` | `inclusion_if_recorded` |
| `accept_fast` | `accfast_corrob`ᵖ |

Why. The cells marked ᵖ are projections: the solver closes them from the
few named invariants (`veil_inv_have …; clear hinv; veil_fol; veil_solve`)
but not against the whole clump within the budget (`accept_fast
accfast_corrob` took 178.7 s of 180 s before it was written). The others
are plain-Lean proofs (0.2–1.1 s each, cold) of the cells whose argument is
a chain of quorum-counting steps (`supermajorities_share_third`,
`supermajority_meets_third`, `honest_third_in_supermajority`) through
three or more invariants and the contract's `strong_unanimity`,
`obligation` and `agreement`; the solver timed out on them, or on a
neighbour sharing the argument. `snap_bot` is written out because the bulk
snapshot update is slow for the solver.

Slow, not divergent: no run ever produced a ❌; the cells that failed did so
by ⏱ only, and each is either written now or passed in every later run.
Slowest solver cells (6 jobs, budget 180 s):

| Cell | Time |
|---|---|
| `entry_fb_root snap_root` | 55.3 s |
| `fast_finalize speculation` | 51.5 s |
| `fix_clean adopted_fb_bot` | 49.7 s |
| `entry_fb_bot spec_efb` | 23.4 s |
| `accept_fast clean_agree` | 23.2 s |

The top three are under a third of the budget here; at CI's 3–8× they reach
150–440 s, so they are the first to watch in CI's "Slowest discharge
attempts" and the first to write by hand.

## 5. Non-vacuity and the mutation test

Traces in QChorus.lean, all satisfiable (`sat` verdicts are not
kernel-checked; non-vacuity only):

* `initial_state`: the assumptions are satisfiable.
* `speculation_reachable` (7 steps): a correct speculation.
* `fast_reachable` (9): a fast finalization.
* `fallback_reachable` (13): acceptance, clean set, adoption, input, a
  deciding `fb_step`, a fallback finalization.
* `echo_reachable` (12): a second correct validator finalizes by echo.
* `halt_reachable` (11): a correct halt after finalization.

Mutation test, [NoCorroboration.lean](../../QuantumCadence/QChorus/NoCorroboration.lean):
`accept_fast` without the `f+1` corroboration of Algorithm 1, line 18
(`ln:qv:accept`). The pinned 13-step trace `adoption_excludes_proposer`
reaches a correct adoption, for a correct proposer, of a value other than
its root although every correct vote names the root: the state `incl_adopt`
excludes, Lemma 3's step that corroboration carries. A Byzantine fast entry
enters a clean set beside a correct fallback entry and decides the
adoption. The build requires the violation (an unsatisfiable `sat trace` is
an error).

Three more steps (`fb_input`, `fb_step`, `fallback_finalize`) give the
violation of `inclusion_if_recorded` itself, and a variant with a second
speculating validator violates `speculation`. Neither is pinned: runs of
about 15 steps exceed the trace pipeline's fixed `simp` step budget
(100000), which no option raises. To fit 13 steps the mutant drops the
proof invariants, all `aux_*` records and the two safety properties stated
over them (`gadget_backed`, `finalized_available`). `agreement` survives
the mutation (the header gives the reason).

## 6. Deviations and findings

* **`recv_chunk` guard `v ≠ bot`** (coordinator's review, a gap of Design
  §5.3): added. The optional invariant `rcv_chunk I P V → V ≠ bot` was not
  needed.
* **Invariants beyond the blueprint**: `aux_fastq` replaces the blueprint's
  `aux_pv_fast`/`aux_pv_fb` (a fast-path threshold seen by a correct
  validator, recorded at `note_fast`); `fastq_input` and `fastq_fin_fb`
  split the mixed agreement case; `spec_efb`, `spec_adopt` state Lemma 2's
  chain; the `incl_*` rows carry `good V ∧ V ≠ bot` in their premise (both
  follow from the safety's `msg_chunk P R V` by `chunk_sent`, so
  `inclusion_if_recorded` is unchanged).
* **Assumption `fb_init_ok`** (`fb.init fb_init`), beyond the brief's list:
  the base case of `fb_reachable`.
* **Traces need a hand-declared `QChorus.ActionTag_EnumClass`.** `sat
  trace` requires the class, which `#gen_spec` emits only with
  `veil.gen.modelCheckScaffolding`, and that scaffolding blows up on 26
  actions. It is declared before `veil module QChorus`, in the shape Veil
  generates, so that `scripts/locality.py` (which reads only Veil commands
  inside the module) still passes. A Veil-fork item: emit the class without
  the rest of the scaffolding.
* **Wider places**: none beyond Design §8. The model's clean set is any
  supermajority of accepted entries, recorded once, and ties in Step 3 take
  any root with `f+1` carriers (both §8 rows). The initial time is
  arbitrary (`now := *`), which only adds runs.
* **Paper proofs**: every paper argument the blueprint names went through;
  no design or blueprint statement was found false.

## 7. Open

* Enabledness of the `let n :| fb.input …` and `fb.stop …` picks (the
  coordinator's, timed layer).
* The root module's imports (above).
* The three slowest cells on CI hardware (§4).
* The full `inclusion_if_recorded` and `speculation` violations of the
  mutant are shown by argument, not pinned (§5).
* During the stage, plain `lake build`s by another agent in the
  `qc-lake-dev` volume kept rebuilding the QChorus files there.
