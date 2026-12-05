# Quantum Chorus liveness, first leg: the run-level library (stage report)

Working note, not part of the audit surface. The stage: `QChorus.eager_fires_once`,
a run-level lemma library for Quantum Chorus, and the claims that need only the
model, in plain Lean over the generated transition system and its runs,
against the timing model
[QuantumCadence/QChorus/Schedule.lean](../../QuantumCadence/QChorus/Schedule.lean)
and the claims
[QuantumCadence/QChorus/Claims.lean](../../QuantumCadence/QChorus/Claims.lean)
(both unchanged). No Veil command, no new VC, no model change.

Files (all new):

| File | Lines | Imports | Content |
|---|---|---|---|
| [Liveness/Steps.lean](../../QuantumCadence/QChorus/Liveness/Steps.lean) | 670 | `QChorus.Claims` only | `eager_fires_once`; readable rows; one step's effect on each row; the six F6 facts and four more, by induction on `reachable` |
| [Liveness/Enabled.lean](../../QuantumCadence/QChorus/Liveness/Enabled.lean) | 659 | `Liveness.Steps` | enabledness `iff` for every rule and reception; enabledness from `VectorsExist` / `FbAcceptsInputs` |
| [Liveness/Basic.lean](../../QuantumCadence/QChorus/Liveness/Basic.lean) | 660 | `Liveness.Enabled` | the run level: stability, the clock, (L-eager), (N-delivery), (S-clock) |
| [Liveness/Halting.lean](../../QuantumCadence/QChorus/Liveness/Halting.lean) | 266 | `Liveness.Basic` | Claim 2, the second part of Lemma 5, the halting bound |

None of them imports `QChorus/Proofs/*` or `QChorus/Certify.lean` (the import
chain is `Halting → Basic → Enabled → Steps → Claims → Schedule → QChorus`,
`PartProjection`): the model's invariants the claims use go in as explicit
hypotheses (`SafetyFacts`), and every F6 fact is a plain induction.

## 1. Theorems proven

All pinned at `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in
#print axioms` at the end of their files. Section variables (as in
`Schedule.lean`/`Claims.lean`): `Inhabited` on the eleven sorts,
`nset : ByzNodeSet`, `cnt : ByzNodeSetCounting`,
`fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)`,
`open Classical`, no `DecidableEq` binder; `[time_ord : TotalOrder time]` for the
transition-level files, `[LinearOrder time]` (through the `Timed` bridge) for
the run-level ones.

**`QChorus.eager_fires_once : EagerFiresOnceClaim`** — no further hypothesis.
`EagerFiresOnceClaim := ∀ th st st' l, IsRule l → (QSys).tr th st l st' → ¬ Enabled QSys th st' l`.
Proof: case on the label, evaluate both transition bodies, find the second
guard false on the first effect. Holds at every state, reachable or not.

**The halting claims** (in `QChorus.Liveness`; context
`[LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]`):

* `finalize_after_halt_of [NoMaxOrder time] {Δ : time} (hsf : SafetyFacts th) : FinalizeAfterHaltClaim th Δ` — Claim 2 (`clm:qv:halting`).
* `halting_by_of [NoMaxOrder time] {Δ : time} (hsf : SafetyFacts th) : HaltingByClaim th Δ` — Lemma 5 (`lem:qv:eventualhalting`), second part.
* `halting_bound_of [NoMaxOrder time] {Δ : time} (hsf : SafetyFacts th) : HaltingBoundClaim th Δ` — Section 4.1 (`sec:qv:description`), "On halting": the two above in sequence (`max(T',GST)+Δ = max(T,H,GST)+2Δ`).

`SafetyFacts th` is a `structure … : Prop` of three reachable-state facts, each
a declared property of [QChorus.lean](../../QuantumCadence/QChorus.lean) that
the certificate proves (a later stage discharges it from there):

```lean
rcv_finalized_backed : ∀ st, (QSys).reachable th st → ∀ i s x, Correct i → Correct s →
  HoldsFinalized st i s x → SentFinalized st s x
one_finalized_msg : ∀ st, (QSys).reachable th st → ∀ s x x', Correct s →
  SentFinalized st s x → SentFinalized st s x' → x = x'
agreement : ∀ st, (QSys).reachable th st → ∀ i i' x x', Correct i → Correct i' →
  FinalizedAs st i x → FinalizedAs st i' x' → x = x'
```

`finalize_after_halt_of` uses only the first two; `halting_by_of` uses all
three. `[NoMaxOrder time]` is **the clearly marked local hypothesis of
finding 1** (§2), not a premise of the claims. Nothing else beyond the
claims' own hypotheses: `0 ≤ Δ` is derived from a delivery window
(`DeliveryStep.delta_nonneg`), not assumed.

**The F6 facts** (`docs/dev/QChorusScheduleReport.md` F6), each
`(hr : (QSys).reachable th st) → …`, by induction on `reachable` with a
one-step lemma `<name>_tr`, at `[time_ord : TotalOrder time]`:

| Theorem | Statement after `hr` |
|---|---|
| `halted_finalized` | `∀ i, Correct i → Halted st i → HasFinalized st i` |
| `finalized_sent` | `∀ i x, Correct i → FinalizedAs st i x → SentFinalized st i x` |
| `finalized_participating` | `∀ i x, Correct i → FinalizedAs st i x → Participating st i` |
| `proposer_chunks` | `∀ p, Correct (th.pnode p) → Participating st (th.pnode p) → ∃ v, v ≠ th.bot ∧ th.good v = true ∧ ∀ R, SentChunk st p R v` |
| `stopped_halted` | `∀ i, Correct i → fb.stopped st.fb_st i → Halted st i` |
| `adopted_after` | `∀ i p v, Correct i → Adopted st i p v → time_ord.le th.t_adopt (Now st)` |

and further reachable facts the claims need:

| Theorem | Statement after `hr` |
|---|---|
| `halted_quorum` | `∀ i, Correct i → Halted st i → ∃ x q, nset.supermajority q ∧ ∀ S, nset.member S q = true → HoldsFinalized st i S x` |
| `sentChunk_good` | `∀ p r v, SentChunk st p r v → Correct (th.pnode p) ∧ th.good v = true ∧ v ≠ th.bot` |
| `fb_reachable` | `fb.reachable st.fb_st` |
| `hasInput_adopted` | `∀ i a, Correct i → fb.hasInput st.fb_st i a → InputGiven st i ∧ ∀ P, ∃ U, Adopted st i P U ∧ fb.ent a P = th.ofVal U` (the model's `input_adopted`, re-proven) |
| `inputGiven_adopted` | `∀ i, Correct i → InputGiven st i → ∀ P, ∃ U, Adopted st i P U` |
| `input_after [Nonempty proposer]` | `Correct i → fb.hasInput st.fb_st i a → time_ord.le th.t_adopt (Now st)` |

`proposer_chunks` uses the configuration assumption that `pnode` is injective
(read off `(QSys).assumptions`, which every reachable state carries:
`assumptions_of_reachable`, `pnode_inj_of`). `stopped_halted`,
`hasInput_adopted` and `fb_reachable` use only the contract's `init_*`,
`*_frame`, `reachable_init`/`reachable_trans` fields.

## 2. Findings

**Finding 1 — (L-eager) forces nothing when time has a greatest element; every
liveness claim is false there as stated.** `LEager` constrains a step only if
it advances the clock (`clk n < clk (n+1) → …`), and (L-finite) only asks the
clock to reach every time. If `time` has a top, a run may reach it and stay:
`tick` requires `now ≤ t` only, so `tick top` repeats forever; no later step
advances the clock, so (L-eager) asks nothing and no rule need ever fire.

*Witness* (stated, not built in Lean): `time := PUnit` (one instant; a
`LinearOrder`, `AddCommMonoid`, `IsOrderedCancelAddMonoid`), `Δ = 0`,
`GST = 0`; four validators `a, b, c, d` (`f = 1`, `d` may be any of them
correct), one proposer. `a, b, c` participate, finalize on the fast path, and
broadcast `⟨Finalized, x⟩`; every validator, `d` included, receives all three;
`a` halts (it holds a supermajority, three of four). `d` participates but never
takes `echo_finalize`, which is enabled from the moment it holds `f+1 = 2`
`Finalized` messages. Then the run takes `tick` forever. Every premise of
`FinalizeAfterHaltClaim` holds: `Finite node`; (N-delivery), since every sent
message is held from the step where it is received, and every window is the
one instant; (L-eager), vacuously, since no step advances the clock; `a`
correct and `HaltedBy r a 0`; `d` correct and `ParticipatesBy r d 0`. The
conclusion `FinalizedBy r d (max (max 0 0) 0 + 0)` fails: `d` never finalizes.
The same stall defeats Lemma 4, both parts of Lemma 5, the halting bound and
Lemmas 7 and 8 (each needs some rule to fire).

*Handling:* every lemma that turns (L-eager) into progress takes
`[NoMaxOrder time]`, marked in each docstring and file header. It holds at
every time domain the paper means and follows from `0 < Δ` in an ordered
cancellative monoid (`noMaxOrder_of_pos`). *Recommendation:* add
`NoMaxOrder time`, or `0 < Δ`, to the claims as a configuration condition
(Schedule/Claims are not this stage's to edit). Note `Coda.unanimous_fast`
already takes `0 < Δ`.

**Remark 2 — "no correct input before `D + 2Δ`" needs a proposer.** With
`proposer` empty, `fb_input` adopts nothing and its guard does not read the
clock, so `input_after`/`no_input_before` take `[Nonempty proposer]`. Witness:
no proposer, a correct validator takes `fb_input i a` at `now = 0 < t_adopt`.
It costs Lemma 8 nothing: with no proposer, `fast_finalize` (`∀ P, …`
vacuous) is enabled as soon as a correct validator is active, so every
correct validator finalizes by its participation time and Lemma 8's antecedent
fails. Lemma 8's proof should split on `Nonempty proposer`.

**Remark 3 — enabledness of `fallback_finalize` rests on the contract's
`obligation`.** Its guard needs every entry of the decided meta-block to be
`allsafe` or `ofVal` of something; `fallback_finalize_enabled_of` gets this
from `fb.obligation` (a decided value is some correct validator's input) and
`hasInput_adopted`. Proven, not assumed; recorded because a fallback consensus
without `obligation` would leave the fallback path stuck.

No other gap: every enabledness I expected holds in the form the paper uses
(§3), and each claim proven needs only the safety facts listed.

## 3. The library, by purpose

**Readable rows** (`Steps.lean`, `QChorus.Liveness`): `EntryFast`, `EntryFb`,
`FastQuorum`, `AcceptedFast`, `AcceptedFb`, `CleanSet`, `Adopted`,
`InputGiven`, alongside `Schedule.lean`'s (`Participating`, `Halted`,
`FinalizedAs`, `Holds*`, `Sent*`, …); `Active st i := Correct i ∧
Participating st i ∧ ¬ Halted st i` (`Enabled.lean`).

**One step** (`Steps.lean`): `now_le_of_tr`, `fb_eq_or_trans` (the
fallback's state stays or moves by a contract transition),
`fb_decided_of_tr`, `fb_hasInput_of_tr`, `fb_stopped_of_tr` (monotone across a
step), the first-setting lemmas `halted_new` + `halt_guard`, `inputGiven_new`
+ `fb_input_guard`, and the `_tr` step of every reachable fact.

**Monotonicity along a run** (`Basic.lean`): the generic `stable_of_step`
(a step-preserved predicate holds from `n` on), then one lemma per row,
`h : n ≤ m → Row (r.at' n) … → Row (r.at' m) …`: `participating_mono`,
`halted_mono`, `finalizedAs_mono`, `hasFinalized_mono`, `specFinalized_mono`,
`holds{Chunk,Vote,PathVote,Finalized}_mono`,
`sent{Chunk,Vote,PathVote,Finalized}_mono`, `entryFast_mono`, `entryFb_mono`,
`fastQuorum_mono`, `accepted{Fast,Fb}_mono`, `cleanSet_mono`, `adopted_mono`,
`inputGiven_mono`, `fbDecided_mono`, `fbHasInput_mono`, `fbStopped_mono`,
`now_mono`; "by a time": `ParticipatesBy.mono`, `HaltedBy.mono`,
`FinalizedBy.mono`, `HaltedBy.finalizedBy` (uses `halted_finalized`).

**Enabledness** (`Enabled.lean`), one `iff` per action, guard by guard in the
paper's words: `enabled_recv_{chunk,vote,pathvote,finalized}_iff`,
`enabled_vote_iff`, `enabled_entry_fast_iff`, `enabled_entry_fb_root_iff`,
`enabled_entry_fb_bot_iff`, `enabled_pathvote_iff`, `enabled_speculate_iff`,
`enabled_note_fast_iff`, `enabled_fast_finalize_iff`,
`enabled_accept_{fast,fb}_iff`, `enabled_fix_clean_iff`,
`enabled_adopt_{fast,fb_root,fb_bot}_iff`, `enabled_fb_input_iff`,
`enabled_fallback_finalize_iff`, `enabled_echo_finalize_iff`,
`enabled_halt_iff`. The two that read the fallback consensus with
`FbAcceptsInputs` and `reachable`: `fb_input_enabled_iff_of`,
`halt_enabled_iff_of`. Enabledness from the configuration (`VectorsExist`):
`vote_enabled_of`, `pathvote_enabled_of`, `speculate_enabled_of`,
`fast_finalize_enabled_of`, `fallback_finalize_enabled_of` (+ `reachable`,
Remark 3), `fb_input_enabled_of` (+ `FbAcceptsInputs`, `reachable`).

**The clock** (`Basic.lean`): `exists_clk_gt [NoMaxOrder]`,
`exists_last_le [NoMaxOrder]` (`clk n ≤ t → ∃ m ≥ n, clk m ≤ t ∧ t < clk (m+1)`),
`noMaxOrder_of_pos`.

**What (L-eager) gives** (`Basic.lean`; call as `LEager.establish hE …`,
dot notation does not resolve through the `def`): `RuleEnabled th st` (some
rule of a correct validator is enabled) and `RuleEnabled.intro`;
`LEager.clk_succ_eq`; `LEager.quiescent [NoMaxOrder]` (before the clock
passes `t ≥ GST`, a state with no correct rule enabled); `LEager.establish
[NoMaxOrder]` (if until `E` holds some rule is enabled, `E` holds by `t`);
`LEager.establish_of_stable [NoMaxOrder]` (the usual form: a step-preserved
enabling condition `C` at index `n`, and `C ∧ ¬E → RuleEnabled` at reachable
states, give `E` by `t`). `assemble [Finite α]`: finitely many stable facts,
each established by `t`, hold together at one index by `t`.

**What (N-delivery) gives** (`Basic.lean`): `DeliveryStep.delta_nonneg`,
`.clk_le`, `.gst_le`; per message, for a correct sender that has sent at `N`
and a correct recipient participating at `N`, a delivery index at which the
recipient holds a message of that type from the sender or has halted:
`NDelivery.vote_delivered`, `.pathvote_delivered`, `.finalized_delivered`,
`.chunk_delivered` (extra disjunct `t_dead < now`: the chunk receipt is
closed after `D`); and for a finite set `Q` of correct senders at one state,
one index `k ≥ N` with `clk k ≤ ref N + Δ` and `Halted ∨ ∀ s ∈ Q, holds`:
`NDelivery.finalized_all`, `.votes_all`, `.pathvotes_all` (`[Finite node]`,
`0 ≤ Δ`).

**(S-clock)**: `no_input_before [Nonempty proposer] (hS : SClock r)
(clk n < t_adopt) : ¬ fb.hasInput (fbPart (r.at' n)) i a` for correct `i`.

**The halting gadget** (`Halting.lean`): `SafetyFacts`,
`SafetyFacts.holds_eq` (the `Finalized` message held from a correct sender is
the one it broadcast), `clk_max_le`, and the three claims.

## 4. Proof plans for the remaining claims

All of them need `[NoMaxOrder time]` (finding 1) except Lemma 3. "Claim 2"
below is `finalize_after_halt_of`. A run-level invariant `I` is used at
`r.at' n` through `r.reachable n`; the model invariants named are to be added
to `SafetyFacts`-like hypothesis structures, as the halting leg does.

**Lemma 3 (`lem:qv:censorship`), `ProposalInclusionClaim`.** No (L-eager), so
no `NoMaxOrder`. (S-timely) gives every correct validator participating by
`s = D − Δ ≥ GST`; `proposer_chunks` gives each correct proposer's chunks under
one root `v ≠ ⊥` to every validator. (L-instant) `chunk_before_vote` puts each
correct validator's chunk receipt before its vote at `D` (with
`enabled_recv_chunk_iff` and (S-clock) for `now ≤ D` at the delivery); the
vote guard (`enabled_vote_iff`: before `D` only with every chunk held, else the
held chunks) then makes every correct vote positive for `v` at `p`; then
`vote_chunks`, `rcv_chunk_backed`, `rcv_chunk_unique`, `chunk_sent`, and
`inclusion_if_recorded` give the entry `v` in every finalized meta-block.
*Missing:* a run lemma "a vote a correct validator casts at or after its
chunk receipt names the held root" (the `_tr` step of the vote guard against
`holdsChunk_mono`); the rest is in the library.

**Lemma 4 (`lem:qv:termination`), `TerminationClaim`.** Case split on whether
a correct validator ever halts. If one does, Claim 2 (its premises are a
subset). Otherwise no correct validator stops (`stopped_halted`), and each
step below is `LEager.establish_of_stable` at `t := max(clk n, GST)` for a
suitable `n`, with the effect stable by the `_mono` lemmas:
(1) every correct validator votes (`vote_enabled_of`; (S-clock) to reach
`D`); (2) the votes of the correct quorum (`CorrectQuorumExists`) reach every
correct validator (`NDelivery.votes_all`); (3) every correct validator forms
an entry for every proposer — `entry_fast` if a supermajority of held votes
agree, else `entry_fb_root`/`entry_fb_bot` by the case on `good` (a pure
case split over the three `iff`s, after `t_path`); (4) it path-votes
(`pathvote_enabled_of`), and (5) the correct path votes reach everyone
(`NDelivery.pathvotes_all`); (6) for each correct member `S` of the correct
quorum, `accept_fast` or `accept_fb` fires for `S`'s entry (corroboration of a
correct fast entry: `efast_backed` + `honest_third_in_supermajority` + the
votes held from (2)); (7) `fix_clean` with `q :=` the correct quorum, the
agreement guard from `rcv_pathvote_backed`, `one_pathvote`,
`pathvote_entries`, `efast_agree`; (8) after `t_adopt`, one of the three
adoption rules is enabled — a pure case split over
`enabled_adopt_{fast,fb_root,fb_bot}_iff` (no invariant); (9) `fb_input`
(`fb_input_enabled_of`). Then `FbAdmissible` gives a projection `p` with
`T.Admissible (partRun p)`; transfer "every correct inputs" and "none stops"
with `partRun_eventually_iff`/`partRun_forall_iff`/`partRun_at'`
([PartProjection.lean](../../QuantumCadence/PartProjection.lean)), apply
`T.termination`, transfer `decided` back, and finish with
`fallback_finalize_enabled_of` + `LEager.establish_of_stable`.
*Missing:* only the per-step glue lemmas (an `entry_enabled_of`,
`accept_enabled_of`, `fix_clean_enabled_of`, `adopt_enabled_of` in the shape
of `fallback_finalize_enabled_of`); no new invariant beyond those named.

**Lemma 5 (`lem:qv:eventualhalting`), first part, `EventualHaltingClaim`.**
Termination gives each correct `i` an index `n_i` with `HasFinalized`;
`Finite node` gives `T₀ := ` the largest `clk n_i` (as in `assemble`); then
`halting_by_of` at `T₀`. *Missing:* nothing beyond Lemma 4. (`HaltingClaim`
is then the pair.)

**The halting bound.** Done: `halting_bound_of`.

**Lemma 7 (`lem:qv:acc-half`), `AccountabilityHalfClaim`.** Suppose correct
`i` has not finalized by `D + 2Δ`. If a correct validator halts by `D + Δ`,
Claim 2 gives `i` finalized by `max(D − Δ, D + Δ, GST) + Δ ≤ D + 2Δ`:
contradiction. Otherwise: every correct validator votes at `D`
(`vote_enabled_of`, `establish` at `t = D`); the votes reach every correct
validator by `D + Δ` (`votes_all`), and (L-instant) `vote_before_entry` puts
them before the fallback entries formed at `D + Δ` ((S-config)). If every
correct validator has only fast entries, its path vote is all-fast; path votes
reach everyone by `D + 2Δ` (`pathvotes_all`), `note_fast` and `fast_finalize`
fire by `D + 2Δ` (`fast_finalize_enabled_of`): contradiction. So some correct
`j` formed a fallback entry for some `p` with a supermajority of votes held
(`snap_held`, `snap_super`, the `aux_seen` snapshot) and no supermajority
agreeing; the counting at `QuorumCounts f` with `FewFaults f` (at most `f/2`
Byzantine) then gives two conflicting chunks of `p` held by correct validators,
or a chunk of `p` and `f/2 + 1` negative votes, from `vote_chunks`,
`rcv_vote_backed`, `one_vote`, `rcv_chunk_backed`, `rcv_chunk_unique`, and the
chunk delivery by `D` (`NDelivery.chunk_delivered`, L-instant
`chunk_before_vote`). *Missing:* the counting lemma itself (a statement about
`QuorumCounts`, independent of runs), and a "fast path by `D + 2Δ`" lemma
(all correct entries fast ⇒ all correct finalize by `D + 2Δ`), which Lemma 8
also wants.

**Lemma 8 (`lem:qv:acc-f`), `AccountabilityFClaim`.** Split on
`Nonempty proposer` (Remark 2). Suppose correct `i` has not finalized by
`D + 4Δ`. If a correct validator halts by `D + 3Δ`, Claim 2 gives `i`
finalized by `D + 4Δ`: contradiction; so none halts, hence none stops, by
`D + 3Δ` (`stopped_halted`). Assume neither disjunct (no correct validator
holds `2f+1` fallback path votes for any `p`; no vote equivocation across
correct validators). Then all correct validators adopt the same values:
entries, clean sets and adoptions agree (`entry_unique`, `snap_*`,
`clean_super`, `clean_accepted`, `clean_agree`, `accfast_corrob`,
`adopted_fast`, `adopted_fb_root`, `adopted_fb_bot`, `adopted_unique`, with
`supermajority_meets_third`); every correct validator inputs the same `x` by
`D + 2Δ` (steps (4)–(9) of Lemma 4, timed: `pathvotes_all`, `establish` at
`D + 2Δ`) and none before it (`no_input_before`, (S-clock)). Transfer the
three antecedents of `T.unanimous_fast` at `t := D + 2Δ ≥ GST` through
`partRun_byTime_iff`, `partRun_clk`, `partRun_at'`; it gives decided-or-stopped
by `D + 4Δ`; stopped implies halted implies finalized (`stopped_halted`,
`halted_finalized`); decided gives `fallback_finalize` enabled, and
`LEager.establish` at `D + 4Δ` finalizes: contradiction. *Missing:* the
"same adoption under no equivocation and no fallback quorum" lemma (the core
of the paper's proof, over the invariants named), and a run lemma "every
correct validator inputs exactly at `t`" assembling `establish` with
`no_input_before`.

## 5. Build

Module targets only, in the container, own volume:

```
VOLUME=qc-lake-t2 CPUS=4 JOBS=4 scripts/container.sh build QuantumCadence.QChorus.Liveness.Basic QuantumCadence.QChorus.Liveness.Halting
```

The building run (after the last edit to the four files):

```
✔ [1644/1647] Built QuantumCadence.QChorus.Liveness.Steps (29s)
✔ [1645/1647] Built QuantumCadence.QChorus.Liveness.Enabled (4.4s)
✔ [1646/1647] Built QuantumCadence.QChorus.Liveness.Basic (2.1s)
✔ [1647/1647] Built QuantumCadence.QChorus.Liveness.Halting (1.5s)
Build completed successfully (1647 jobs).
```

No warning, error or `sorry` from the four files; every `#guard_msgs` axiom
pin passes. A re-run of the same command afterwards: exit 0, `Build completed
successfully (1647 jobs).`, the four modules up to date, the only output the
model's replayed `info:` lines (VC registry, satisfying traces).
`scripts/paper-cites.sh QuantumCadence/QChorus/Liveness/*.lean`: 44
citations in 4 files, 0 problems.
