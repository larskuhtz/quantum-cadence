# Quantum Chorus: Lemmas 4, 5 (first part) and 8 (stage report)

Working note, not part of the audit surface. The stage: the timed claims of
Quantum Chorus that go through the fallback consensus's contract, proven
against their statements in
[QuantumCadence/QChorus/Claims.lean](../../QuantumCadence/QChorus/Claims.lean)
and premises in
[QuantumCadence/QChorus/Schedule.lean](../../QuantumCadence/QChorus/Schedule.lean)
(both unchanged), following the paper's proofs in Appendix A (`app:slot`).
No Veil command, no new VC, no model change, no edit to an existing file.

Files (all new):

| File | Imports | Content |
|---|---|---|
| [Liveness/Pipeline.lean](../../QuantumCadence/QChorus/Liveness/Pipeline.lean) | `QChorus.Certify`, `Liveness.Basic` | state facts read off the certificate, `adoption_split`, `inputGiven_hasInput`; one run-level stage per step of Steps 2–6; the two deliveries; `reach_deadline`; transfer to the fallback's part of the run |
| [Termination.lean](../../QuantumCadence/QChorus/Termination.lean) | `QChorus.Halting`, `Liveness.Pipeline` | `QChorus.termination`, `QChorus.eventual_halting`, `QChorus.halting` |
| [AccountabilityF.lean](../../QuantumCadence/QChorus/AccountabilityF.lean) | `QChorus.Halting`, `Liveness.Pipeline`, two Mathlib modules (`abel`, `nsmul_le_nsmul_left`) | `QChorus.accountability_f` |

## 1. What is proven

Every theorem is pinned by `#guard_msgs in #print axioms` at
`[propext, Classical.choice, Quot.sound]`. Context of all four, as in
[Halting.lean](../../QuantumCadence/QChorus/Halting.lean): `Inhabited` on the
eleven sorts, `nset : ByzNodeSet`, `cnt : ByzNodeSetCounting`,
`[LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]`,
`fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)`,
`open Classical`, no `DecidableEq` binder. No hypothesis beyond the claim's.

* `QChorus.termination (th) (Δ) (T) : TerminationClaim th Δ T` — Lemma 4 (`lem:qv:termination`).
* `QChorus.eventual_halting (th) (Δ) (T) : EventualHaltingClaim th Δ T` — Lemma 5 (`lem:qv:eventualhalting`), first part.
* `QChorus.halting (th) (Δ) (T) : HaltingClaim th Δ T` — both parts (`⟨eventual_halting, halting_by⟩`).
* `QChorus.accountability_f (th) (Δ) (T) : AccountabilityFClaim th Δ T` — Lemma 8 (`lem:qv:acc-f`).

`T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ`
throughout. Of `T`, `termination` uses the field `termination`,
`accountability_f` the field `unanimous_fast`; nothing else of `T`.

### The proofs

**Lemma 4.** If some correct validator halts at some index, Claim 2
(`finalize_after_halt`) with `H` that index's clock and `S` the target's
participation time. Otherwise no correct validator ever halts. From an index
at which every correct validator participates (`assemble_eventually`) and
whose clock is past GST and the three deadlines, the stages of `Pipeline`
run in order, each at `t :=` the clock of its starting index: votes,
votes held from every correct validator, entries, path votes, path votes
held, acceptance, clean sets, adoption, inputs. Then `FbAdmissible` (its
antecedent: the target's own input) gives a projection `p`;
`T.termination (partRun p)` gets "every correct party inputs" from
`inputGiven_hasInput` + `part_hasInput_of`, and "no correct party ever stops"
from `stopped_halted` + no halting + `part_not_stopped_of`; the decision comes
back by `part_decided`, and `finalized_of_decided` finalizes.

**Lemma 5, first part.** `termination` for every correct validator,
`assemble_eventually` to one index `N`, `halting_by` at `T₀ := clk N`.

**Lemma 8.** By contradiction with the conclusion, show the target finalized
by `D + 4Δ`.
1. *No proposer* (`isEmpty_or_nonempty proposer`): `fast_finalize` needs no
   threshold, so `LEager.establish` finalizes the target by `D − Δ`.
2. *A correct validator halted by `D + 3Δ`*: Claim 2 with `S = D − Δ`,
   `H = D + 3Δ`; `max(D−Δ, D+3Δ, GST) + Δ = D + 4Δ`.
3. *Otherwise* (`NoHaltBy r (D + 3Δ)`), the timeline, each stage at its
   deadline via `reach_deadline` ((S-clock), both halves; (S-config)): all
   participate by `D − Δ`; all vote at `D`; all correct votes held by
   `D + Δ`; entries and path votes at `D + Δ`; all correct path votes held by
   `D + 2Δ`; acceptance, clean sets, adoption, input at `D + 2Δ`.
4. *Same adoption*: for correct `j, k` with adoptions `U ≠ U'` for `p`,
   `adoption_split` yields a supermajority of fallback path votes held by `j`
   or `k`, a vote equivocation, or "no correct fast entry for `p`"; in the
   last case every correct path vote (held by `j` from the timeline) is a
   fallback entry at `p` (`pathvote_entries`), with the correct quorum as the
   supermajority. Each case contradicts the assumption.
5. *Same input*: every correct input is `ofVal` of the adoptions
   (`hasInput_adopted`), so all equal the target's input `x` (`ent_ext`).
6. `T.unanimous_fast (partRun p)` at `t = D + 2Δ` (`t ≥ GST` from
   (S-timely)); its three caller conditions are §3 below. Decided-or-stopped
   by `t + 2Δ = D + 4Δ`: stopped gives halted gives finalized; decided gives
   `finalized_of_decided` by `D + 4Δ`.

### The library ([Liveness/Pipeline.lean](../../QuantumCadence/QChorus/Liveness/Pipeline.lean), namespace `QChorus.Liveness`)

*State facts*, from the certificate's `reachable_*`: `holdsVote_eq`
(`rcv_vote_backed` + `one_vote`), `holdsPathVote_sent`, `sentPathVote_entry`,
`sentPathVote_fast`, `efast_corroborated` (a correct fast entry is
corroborated by `f+1` held votes for every correct validator holding every
correct vote: `efast_backed`, `honest_third_in_supermajority`),
`acceptedFast_agree` (`accfast_held`, `pathvote_entries`, `efast_agree`),
**`adoption_split`** (the "same adoption" core of Lemma 8: `adopted_clean`,
`clean_super`, `clean_accepted`, `accfb_held`, `adopted_fast`,
`accfast_corrob`, `efast_backed`, `supermajority_meets_third`), `ent_ext_of`
(the model's assumption `ent_ext`). New plain induction:
`inputGiven_hasInput` (a correct validator whose input row is set has an
input record in the fallback consensus; the converse of `hasInput_adopted`).

*Stages*, each `∃ m, n ≤ m ∧ r.clk m ≤ t ∧ <effect at every correct
validator>` from `LEager r`, `clk n ≤ t`, `GST ≤ t`, `NoHaltBy r t`, every
correct validator participating at `n`, and the stage's inputs at `n`:
`votes_by` (`D ≤ clk n`), `entries_by` (`D + Δ ≤ clk n`, every correct vote
held, `CorrectQuorumExists`), `pathvotes_by`, `accepted_by` (every correct
vote and path vote held), `clean_by` (`CorrectQuorumExists`), `adopted_by`
(`D + 2Δ ≤ clk n`), `inputs_by` (`FbAcceptsInputs`), and
`finalized_of_decided` (no `NoHaltBy`: a halted validator has finalized).
Each is one `LEager.establish` on the effect at all correct validators and
all proposers at once.

*Deliveries*: `votes_held_by`, `pathvotes_held_by` (by `ref n + Δ`, from
`NDelivery.votes_all`/`pathvotes_all` and `assemble`). *Clock*:
`reach_deadline`, `now_ge`. *Assembly*: `assemble_eventually`. *Part
transfer*: `part_hasInput_of`, `part_not_stopped_of`, `part_decided`.

## 2. Premises and configuration hypotheses actually used

| Hypothesis of the claim | `termination` | `eventual_halting` | `accountability_f` |
|---|---|---|---|
| `0 < Δ` | yes (`NoMaxOrder`; `0 ≤ Δ` for windows) | yes | yes |
| `Finite node` | yes (assembly, deliveries, Claim 2) | yes | yes |
| `Finite proposer` | **no** | **no** | **no** |
| `CorrectQuorumExists` | yes (entries, clean set) | yes (+ `halting_by`) | yes (+ case "no correct fast entry") |
| `VectorsExist` | yes | yes | yes |
| `FbAcceptsInputs` | input half only | both halves (stop half via `halting_by`) | input half only |
| `SConfig` | — | — | yes (both halves) |
| (S-timely) `STimely` | — | — | yes |
| (N-delivery) `NDelivery` | votes, path votes, `Finalized` (Claim 2) | + `halting_by` | votes, path votes, `Finalized` (Claim 2) |
| (L-eager) `LEager` | yes | yes | yes |
| (S-clock) `SClock` | `clock_is_now` only | `clock_is_now` only | both fields |
| `FbAdmissible` | yes | yes | yes |
| `AllParticipate` | yes | yes | — |

(N-delivery) for chunks is used by none of the three.

## 3. The contract's caller conditions, checked

* `termination`: *every correct party inputs* — the stages give `InputGiven`
  at every correct validator, `inputGiven_hasInput` the record, transferred
  by `partRun_eventually_iff`. *No correct party stops, at any index* — in the
  branch where no correct validator ever halts, `stopped_halted` excludes a
  stop, transferred by `partRun_forall_iff`. The branch with a halt does not
  use the field.
* `unanimous_fast` at `t = D + 2Δ`: *`t ≥ GST`* — `GST ≤ D − Δ ≤ D + 2Δ`
  (S-timely). *Every correct party has input `x` by `t`* — at the index of
  `inputs_by`, clock `≤ D + 2Δ`, with `x` the common input (§1, steps 4–5),
  by `partRun_byTime_iff`. *No correct party has input anything at a time
  before `t`* — `no_input_before` (a correct input implies `now ≥ t_adopt`,
  `t_adopt = D + 2Δ` by (S-config)); it needs a proposer, hence the split on
  `Nonempty proposer`. *None stopped by `t + Δ = D + 3Δ`* — `NoHaltBy r (D+3Δ)`
  with `stopped_halted`. All read on the part's run through `partRun_at'`,
  `partRun_clk`.
* `FbAdmissible`'s antecedent (a correct validator has input): the claim's
  target validator, at the index of `inputs_by`.

## 4. Findings

**F1 — `Finite proposer` is not used by any of the three proofs.** Every
stage over proposers (entries, acceptance, clean sets, adoption) establishes
its effect for all validators and all proposers in one `LEager.establish`:
at a state with no correct rule enabled, no correct validator lacks an entry,
an acceptance, a clean set or an adoption for any proposer. The hypothesis
matters for satisfiability, not for the proof: with infinitely many proposers,
in a run meeting the claims' other premises, the entry stage needs infinitely
many rule steps at one instant after GST, each forming one entry, so the clock
can never advance again while (L-eager) holds, against the unbounded clock;
such claims hold vacuously (argued, not machine-checked). It belongs to the non-vacuity witness, not to the
proofs. The same holds of Design §7.1's justification ("with infinitely many,
a view change has infinitely many echo steps at one instant and (L-eager)
cannot be met"): that is a statement about satisfiability.

**F2 — Lemma 4 and Lemma 5 (first part) use only the first half of
(S-clock).** `SClock.clock_is_now` is needed (without it `now` need never
reach `D`, and a Byzantine proposer that sends no chunk blocks the vote
forever); `SClock.stops_at_deadlines` is not, since no stage in Lemma 4 has
to happen at a deadline. Lemma 8 uses both.

**F3 — Lemmas 4 and 8 use only the input half of `FbAcceptsInputs`.** The
stop half (`halt` enabled) enters only through `halting_by`, i.e. in
`eventual_halting`.

**F4 — no claim is false, and no extra hypothesis is needed.** Every caller
condition of `termination` and `unanimous_fast` is established from the
claims' premises (§3).

**F5 — one fact proven as a plain induction**: `inputGiven_hasInput`. Every
other state fact is a declared property of the model, taken from the
certificate.

## 5. What is open

* The index page [QuantumCadence.lean](../../QuantumCadence.lean) does not
  yet pin the four new results, and [Premises.md](../Premises.md) §6 still
  reads "not proven yet" for Lemmas 4, 5 (first part) and 8; §2 of this
  report is the row content. Not edited here (other agents work on those
  files).
* F1–F3 suggest removing `Finite proposer` from the three claims (or moving
  it to the witness), and noting that Lemma 4 uses half of (S-clock); a
  claim change is Design §7.1 and Status.md first.
* `Liveness/Timely.lean` (another agent's, Lemma 7) was being written when
  Lemma 8 was reached and is not used. `Pipeline.lean` has its own timed
  stages (`votes_by`, `votes_held_by`, `entries_by`, `pathvotes_by`,
  `pathvotes_held_by`, `reach_deadline`); the two files overlap and can be
  consolidated once both are settled.
* Non-vacuity witnesses for these claims are not written.

## 6. Build

```
VOLUME=qc-lake-qy CPUS=4 JOBS=4 MEMORY=32g scripts/container.sh build \
  QuantumCadence.QChorus.AccountabilityF QuantumCadence.QChorus.Termination \
  QuantumCadence.QChorus.Liveness.Pipeline
```

Result: `Build completed successfully (1730 jobs).` No warning, error or
`sorry` from the three files; every `#guard_msgs` pin passes; no
`QChorus/Proofs/*` re-solve (the certificate is replayed).
`scripts/paper-cites.sh` on the three files: 27 citations, 0 problems.
