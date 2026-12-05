# Audit: the Quantum Chorus model against the paper

Independent fidelity audit of [QChorus.lean](../../QuantumCadence/QChorus.lean)
(with [Interfaces.lean](../../QuantumCadence/Interfaces.lean),
[QChorus/Schedule.lean](../../QuantumCadence/QChorus/Schedule.lean),
[QChorus/Claims.lean](../../QuantumCadence/QChorus/Claims.lean), the first part
of [System.lean](../../QuantumCadence/System.lean) and the statements of
[System/Timed.lean](../../QuantumCadence/System/Timed.lean)) against Section 3
(`sec:model`), Section 4 (`sec:protocol`), Algorithm 1 (`alg:qv1`) and
Appendix A (`app:slot`) of the paper target. No proof was checked; the
question throughout is whether what is modelled is the paper's protocol and
whether what is assumed is what the paper assumes. The repository's own
fidelity claims (Design §5, §8) were treated as claims to test, not as
evidence. `docs/Locality.md` does not exist; the locality rules were read in
Design §3.2 and checked by hand against every action.

Algorithm 1 line numbers are the rendered ones of
[paper-labels.tsv](../paper-labels.tsv) (the `\State` lines counted from 1:
Algorithm 1, line 15 (`ln:qv:allornothing`), Algorithm 1, line 36
(`ln:qv:disseminate`), …, Algorithm 1, line 76 (`ln:qv:halt`)); a line with no label is cited by number only.

**Bottom line.** I found no guard that excludes a behaviour of a correct
validator that Algorithm 1 allows, no effect missing, and no safety
statement weaker than the paper's lemma except the one already declared
(the signature count of Lemma 6). The undeclared items are a few places
where the model is wider than the pseudocode (all harmless), the strength of
the fallback contract relative to Step 6 (stronger in form; I argue
equivalent in substance), and several documentation inaccuracies. The two
substantive premises an auditor has to accept beyond the paper's text are
the declared ones: (L-instant), and the Coda seam `System.CodaAdmissible`,
whose joint satisfiability with the other premises *while Coda runs* is not
witnessed.

## 1. Line-by-line table

Verdicts: **faithful**; **wider** (the model admits more behaviours);
**NARROWER** (the model excludes a paper behaviour; none found);
**differs** (neither, e.g. an abstraction); **n/a** (no behaviour).

| Algorithm 1 line(s) / step sentence | Model | Verdict | Note |
|---|---|---|---|
| 1–2 (Notation: positive `⟨j, r⟩`, negative `⟨j, ⊥⟩` entries) | `val`, `bot`, `vvec`/`vent` | faithful | negative entry is `vent e p = bot`; a chunk is never under `⊥` (`recv_chunk` requires `v ≠ bot`) |
| 3 (local variables are persistent memory) | no `crash` action in QChorus (Design §3.4) | faithful | every row of Algorithm 1 is persistent, so a crash is a pause; the only non-persistent choice (which clean set is "first") is covered by `fix_clean` taking any clean set |
| 4 (`chunk_i[j]`) | `rcv_chunk i p v` | faithful | at most one per proposer (`∀ w, ¬ rcv_chunk i p w` in `recv_chunk`) |
| 5 (`entry_i[j]`) | `local_efast`, `local_efb` | faithful | |
| 6 (`adopted_i[j]`) | `local_adopted` | faithful | |
| 7 (`finalized_i`) | `local_finalized` | faithful | |
| 8 (messages sent, halt status, once-only steps) | `msg_*`, `local_halted`, `local_input`, `local_clean`, `local_spec`, `local_fastq` | faithful | |
| 9 (received `Finalized`, at most one per validator) | `rcv_finalized`, `recv_finalized` guard `∀ X, ¬ rcv_finalized i s X` | faithful | |
| 10 (`votes_i`) | `rcv_vote` | faithful | |
| 11 (`pathVotes_i`) | `rcv_pathvote` | faithful | |
| 12–13 (persist all received messages; halting does not abandon broadcasts) | `rcv_*` never cleared; `msg_*` never cleared, also by `halt` | differs (harmless) | the paper persists *every* received message, the model keeps one per sender (line 17). Messages beyond the first are read by no rule; for the accountability evidence this makes the model's evidence a subset of the paper's, so the Lean claims are stronger (§3, C4) |
| 14 (Chunk validity: proposer's signature, Merkle proof at position `i`) | `recv_chunk` guard `is_byz (pnode p) ∨ msg_chunk p i v` | faithful | only `pnode p` can produce a chunk of `p`; the Merkle-proof check is the abstraction of [Encoding.lean](../../QuantumCadence/Encoding.lean) (§2.2) |
| Algorithm 1, line 15 (`ln:qv:allornothing`) (Vote validity) | `recv_vote` guard `is_byz s ∨ msg_vote s e` | wider (declared) | a Byzantine vote may name any value, also one with no chunk under it (Design §8, "Votes of Byzantine validators"); `vvec` is total, so "an entry for every proposer" is structural |
| 16 (PathVote validity) | `recv_pathvote` guard `is_byz s ∨ msg_pathvote s f` | faithful | |
| 17 (at most one Vote / PathVote per sender) | `∀ E, ¬ rcv_vote i s E`, `∀ F, ¬ rcv_pathvote i s F` | faithful | the paper keeps the first, the model any one; since arrival order is free, the same set of behaviours |
| Algorithm 1, line 18 (`ln:qv:accept`) (acceptance) | `accept_fast` (f+1 held votes naming `v` at `p`, `v` may be `bot`), `accept_fb` | wider (declared) | acceptance is a separate step after receipt (Design §8, "Per-proposer steps") |
| Algorithm 1, lines 19–20 and Algorithm 1, line 21 (`ln:qv:clean`) (`clean(j)`: first set of 2f+1 accepted entries, fast entries agree) | `fix_clean` | wider | any clean set, recorded once (declared, Design §8 "First clean set"); **a clean set may have more than 2f+1 members** (undeclared, C1) |
| 22–23 (`adopt`: fast `⊥` → `⊥`) | `adopt_fast` with `u = bot` (`good bot`) | faithful | |
| Algorithm 1, lines 24–25, 27 and Algorithm 1, line 26 (`ln:qv:adoptcheck`) (fast root → decode/re-encode) | `adopt_fast` guard `(good u ∧ v = u) ∨ (¬ good u ∧ v = bot)` | faithful | the chunks are the f+1 corroborating votes (`accept_fast` needs them); `good` is a per-root verdict (§2.2) |
| 28 (f+1 fallback entries for one root → root) | `adopt_fb_root` | faithful (wider with C1) | with a clean set of exactly 2f+1 at most one root has f+1 entries; with a larger one the model may pick either (C1) |
| Algorithm 1, line 29 (`ln:qv:adoptbot`) (else `⊥`) | `adopt_fb_bot` | faithful | |
| 30–31 (upon starting; proposer?) | `participate` (non-proposer), `propose` (proposer) | faithful | the start time is external (Conductor), governed by (S-timely) / `AllParticipate` |
| 32–35 (encode, Merkle tree, sign header, loop) | `propose` guard `good v ∧ v ≠ bot` | differs (declared) | proposal content not modelled; any good root (Design §8, "`propose`"). A configuration with no good root makes `propose` disabled for every proposer (D4) |
| Algorithm 1, line 36 (`ln:qv:disseminate`) (send each `p_r` its chunk) | `propose` effect `msg_chunk p R v := true` for all `R` | faithful | one root to everybody, atomically with starting |
| Algorithm 1, line 37 (`ln:qv:chunk`) (valid chunk, `chunk_i[j] = none`, time not passed `D`) | `recv_chunk` guards `∀ w, ¬ rcv_chunk i p w`, `now ≤ t_dead`, participating, not halted | faithful | "not passed" is `≤`; "keeps no message before participating" (Section 4.1 (`sec:qv:description`), Conventions) is the participating guard |
| 38 (`chunk_i[j] ← …`) | `rcv_chunk i p v := true` | faithful | |
| 39 (upon `D`, or a chunk from every proposer; runs once) | `vote` guards `t_dead ≤ now ∨ ∀ P, ∃ w, rcv_chunk i P w`, `∀ E, ¬ msg_vote i E` | faithful | early voting included |
| 40–43 (entry per proposer, positive iff chunk held) | `vote` guard on `e` | faithful | |
| 44–45 (attach chunks without headers; one signature) | — | differs (abstraction) | message format not modelled; positive entry of a correct vote is backed by a held chunk (invariant `vote_chunks`) |
| Algorithm 1, line 46 (`ln:qv:vote`) (broadcast Vote) | `msg_vote i e := true` | faithful | |
| 47 (path-vote trigger: `D+Δ` ∧ ≥2f+1 votes, or every proposer has 2f+1 matching; runs once) | `entry_fb_*` require `t_path ≤ now` and votes from a supermajority; `entry_fast` requires only its own quorum; `pathvote` requires an entry per proposer | wider | `pathvote` is enabled exactly under the trigger (verified: an `entry_fb_*` needs the first disjunct, all-fast needs the second). A fast entry may be computed (and under (L-eager) is forced) before the trigger; same value (C3) |
| 48 (for each proposer) | one entry step per proposer | wider (declared) | entries of different proposers may read different vote sets (Design §8) |
| Algorithm 1, line 49 (`ln:qv:fastroot`) | `entry_fast` with `v ≠ bot` | faithful | |
| Algorithm 1, line 50 (`ln:qv:fastbot`) | `entry_fast` with `v = bot` | faithful | the two cases are exclusive (one vote per sender) |
| Algorithm 1, lines 52–53 and Algorithm 1, line 51 (`ln:qv:decode`) (f+1 positive for some root, decode, match → fallback root) | `entry_fb_root` (no supermajority names any value; `v ≠ bot`, `good v`, f+1 name `v`) | faithful | |
| 54 (mismatch → fallback `⊥`) | `entry_fb_bot`, second disjunct (a root with f+1 that fails the check) | faithful | ties: either the good or the bad root may be "chosen" (declared, Design §8 "Ties in Step 3") |
| 55 (no root with f+1 → fallback `⊥`) | `entry_fb_bot`, first disjunct | faithful | |
| 56–57 (`F`, one signature) | — | differs (abstraction) | |
| Algorithm 1, line 58 (`ln:qv:pathvote`) (broadcast PathVote) | `pathvote` | faithful | |
| 59 (all fast ∧ `¬ finalized_i`) | `speculate` guards `∃ F, msg_pathvote i F ∧ ∀ P, pfast F P = true …`, `∀ X, ¬ local_finalized i X`, `∀ X, ¬ local_spec i X` | wider | separate step; `¬ finalized` is evaluated at the speculation step, not at the path vote (declared, Design §8 "`speculate`"; see C2 for what the row does not say) |
| Algorithm 1, line 61 and Algorithm 1, line 60 (`ln:qv:speccheck`) (re-encode, `⊥` if differs) | checked value in `speculate` guard | faithful | |
| Algorithm 1, line 62 (`ln:qv:speculate`) | `local_spec i x := true` | faithful | |
| 63 (fast-path condition: 2f+1 path votes fast for `v_j` for every `j`, f+1 positive votes for roots) | `note_fast` per proposer, `fast_finalize` requires `local_fastq` for every `P` | wider (declared) | each recorded threshold is stable once true (one path vote and one vote per sender), so the per-proposer split loses nothing |
| Algorithm 1, line 64 (`ln:qv:fastcheck`) (check) | checked value in `fast_finalize` guard | faithful | |
| Algorithm 1, line 65 (`ln:qv:fastdecide`) (finalize, broadcast `Finalized`, unless finalized) | `fast_finalize` | faithful | "unless" is the guard `∀ X, ¬ local_finalized i X`; equivalent |
| 66 (upon `D+2Δ` ∧ every `clean(j) ≠ none`; runs once) | `adopt_*` guard `t_adopt ≤ now`, `fb_input` requires an adoption per proposer | wider (declared) | adoption per proposer as soon as its clean set exists; values depend only on the fixed clean set |
| Algorithm 1, line 67 and Algorithm 1, line 68 (`ln:qv:adopt`) | `adopt_fast`, `adopt_fb_root`, `adopt_fb_bot` | faithful | the three actions partition the rule of lines 22–29 |
| Algorithm 1, line 69 and Algorithm 1, line 70 (`ln:qv:input`) (input `a`, starting the primitive, one handler) | `fb_input` (successor chosen through the contract's `fb.input`) | faithful | enabled only where the contract's `input` has a successor: `FbAcceptsInputs` (§3, B3) |
| 71 (upon output `x`) | `fb_step` (decides), `fallback_finalize` guard `fb.decided fb_st i y` | wider (declared) | output and finalization split (Design §8 "Fallback output") |
| 72 (`ALLSAFE` → `⊥`) | `fallback_finalize` guard (strips to) | faithful | every decided entry is `ofVal v` or `allsafe` by obligation, so the strip always exists |
| Algorithm 1, line 73 (`ln:qv:fallbackdecide`) (finalize, broadcast, unless finalized) | `fallback_finalize` | faithful | |
| Algorithm 1, line 74 (`ln:qv:echo`) (f+1 `Finalized x`) | `echo_finalize` | faithful | |
| 75 (finalize, broadcast, unless finalized) | `echo_finalize` effect, guard `∀ X, ¬ local_finalized i X` | faithful | |
| Algorithm 1, line 76 (`ln:qv:halt`) (2f+1 `Finalized x`) | `halt` | faithful | |
| 77 (finalize/broadcast unless finalized; halt) | `halt` effect (conditional finalize, `local_halted`, `fb.stop`) | faithful | halting stops the fallback part ("A validator that has halted handles no more messages of the slot, including those of the fallback consensus", Section 4.1 (`sec:qv:description`), On halting); broadcasts stay (`msg_*` untouched) |
| Section 4.1, Conventions: "Every rule fires as soon as its condition holds" | not in the untimed model; (L-eager) in the timed claims | wider (declared) | |
| Section 4.1, Conventions: "Time guards remain enabled after their deadline" | guards are `≤` comparisons with `now` | faithful | |
| Section 4.1, Conventions: never abandons a broadcast | `msg_*` only ever set | faithful | |
| Section 4.1, Conventions: keeps no message before participating | every `recv_*` requires `local_participating i` | faithful | |
| Section 4.1, Conventions: "f+1 messages" means from f+1 different validators | quorum sets over senders, one held message per sender | faithful | sets are "at least", see C1 |
| Step 2: early voting | `vote` second disjunct | faithful | |
| Step 3: no wait for `D+Δ` when all entries fast | `entry_fast` has no time guard | faithful | |
| Step 3: speculation iff every entry fast and not finalized, after the check | `speculate` | faithful (wider timing, C2) | |
| Finalizing on the fast path: check; "finalizes at most once"; keeps running after finalizing | `fast_finalize`; safety `finalize_once`; no handler but the finalizing ones requires "not finalized" | faithful | `fb_input` does not require "not finalized" (verified) |
| Step 4: acceptance; clean set; "first one it obtains" | `accept_*`, `fix_clean` | faithful / wider | as lines 18–21 |
| Step 5: adoption rule, fast root not taken on faith | `adopt_*` | faithful | |
| Step 6: input, output, `ALLSAFE` → `⊥`, one handler each | `fb_input`, `fallback_finalize` | faithful / wider (declared split) | |
| On halting: three rules of the gadget | `fast_finalize`/`fallback_finalize`/`echo_finalize`/`halt` set `msg_finalized` with `local_finalized`; `echo_finalize`; `halt` | faithful | |
| On halting: halted validator keeps its broadcasts alive and stops the fallback | `halt` | faithful | |

## 2. Adversary and encoding

### 2.1 What Byzantine validators can do (verified by reading)

* **Byzantine proposer.** `recv_chunk` admits any `v ≠ bot` from a Byzantine
  `pnode p`, independently per recipient: equivocating roots, roots that fail
  the check, withholding (nothing forces a Byzantine chunk). Same as the
  paper.
* **Byzantine voters.** Any vote vector, independently per recipient
  (equivocation), at any time; positive entries for any value (wider than
  the paper, which requires an attached chunk with a valid Merkle proof;
  declared). Any path vote (fast or fallback, any value), any `Finalized x`.
* **Forging a correct validator's message is impossible**: every receive
  action requires `msg_<type> s …` for a correct `s`, and a chunk of `p`
  requires `msg_chunk p i v` unless `pnode p` is Byzantine, so a Byzantine
  validator cannot produce a correct proposer's chunk (it could only relay
  one, which line 37 rejects because it does not come *from* the proposer).
* **Inside the fallback consensus** Byzantine behaviour is whatever `fb.step`
  allows; Quantum Chorus assumes only the contract.
* Nothing found that the paper's adversary can do and the model's cannot.

### 2.2 The `good` verdict

The model fixes one verdict `good v` per value. In the paper every check
(lines 51–53, 25–26, 60, 64) decodes from f+1 chunks attached to votes from
f+1 *different* validators, each validated at its sender's position (lines
14–15), or from a validator's own chunk at position `i`. With a binding
Merkle commitment (collision resistance idealised as exact binding, Section 3
(`sec:model`), Cryptography) and an erasure code whose f+1 codeword symbols
at distinct positions decode, the check passes iff the root commits to a
codeword. [Encoding.lean](../../QuantumCadence/Encoding.lean) proves exactly
this (`check_succeeds_iff_good`, `check_independent`) from those two classes,
with `good r := ∃ P, root (encode P) = r`; I read its statements and agree
that they formalise the paper's sentence ("a valid encoding decodes to the
same proposal from any f+1 of its symbols, and an invalid one never
re-encodes to the root"), including the implicit distinct-positions
hypothesis, which Algorithm 1 provides. So two correct validators cannot
disagree on a root's verdict in the paper (under binding), and they cannot in
the model; the abstraction is sound in both directions. The only residue is
the standard symbolic idealisation of the hash function, which the paper's
own arguments make too. `good bot` is a modelling convenience (checked value
of `⊥` is `⊥`), not a claim about the paper.

## 3. Findings, most severe first

### A — the model excludes a paper behaviour, or a statement is weaker than the lemma

**No undeclared finding.** Every guard of every action was compared with the
pseudocode and the step descriptions (table above); none excludes a
behaviour of a correct validator. The one statement weaker than its lemma is
declared:

**A1 (declared). Lemma 6 is covered only in part.** Paper, Lemma 6
(`lem:qv:complexity`): "every message that a correct validator sends in
dissemination (Chunk) or in voting (Vote and PathVote) carries exactly one
signature. Moreover, a correct validator initiates at most one broadcast of a
Vote, at most one of a PathVote, and at most one of a Finalized message, and,
if it is a proposer, initiates at most one Chunk send to each validator".
Model: `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk` state
that a correct validator's sent messages of each kind have *one content*
(`msg_vote S E ∧ msg_vote S E' → E = E'`). The signature count is not
formalised (Design §5.4 and Status.md say so). The broadcast count is
formalised only as content uniqueness: `msg_*` is a set, so "initiates at
most one broadcast" of the same content twice is not expressible; it holds
by the once-only guards of the actions (`∀ E, ¬ msg_vote i E` etc.,
`EagerFiresOnceClaim`), not by a stated property. Impact: none on any other
theorem. Confidence: high.

### B — a premise assumes more than the paper

**B1 (declared). (L-instant) formalises no sentence of the paper.** Paper,
Section 3 (`sec:model`): a message "is received by every correct recipient
during `[max(τ, GST), max(τ, GST) + Δ]`" — a closed interval, with no order
between a delivery at an instant and a rule that time reaching that instant
triggers. Model: `LInstant` requires, for a correct chunk (vote), a delivery
step of (N-delivery) that precedes every `vote` step (every
`IsFallbackEntryOf` step) of the recipient at a time `≥ max(τ, GST) + Δ`.
Assessment:
* *Necessary.* I reconstructed the failure without it for Lemma 3: if one
  correct validator's chunk of a correct proposer arrives at exactly `D`
  after its vote, f Byzantine plus that one negative vote give f+1 negative
  votes, so Byzantine fast-`⊥` entries are accepted, a clean set of f
  fast-`⊥` plus f+1 correct fallback-`v` entries adopts `⊥`, other correct
  validators adopt `v`, and strong unanimity no longer protects the
  proposer. So the paper's Lemma 3 proof ("the delay bound … delivers the
  chunk during `[D − Δ, D]`, and the validator records it") silently needs
  the order (agreeing with finding P1).
* *Minimal.* Because the delivery step lies in the window and indices are
  ordered with clocks, the premise adds content only when the delivery and
  the rule happen at the same clock reading, at the window's end. In a
  timely slot this is exactly the instants `D` (chunks) and `D + Δ` (votes).
  Outside timely slots the vote part can also order deliveries against a
  fallback entry triggered by the 2f+1-th vote arriving after `D + Δ` (a
  message-triggered rule, which P1's proposed convention would not cover);
  this is harmless because only the two timely-slot lemmas take the premise.
* *Not derivable* from the paper's text: it would need either the
  convention proposed in P1 or a half-open delay interval. Plausible as an
  implementation convention (process the inbox before time-triggered
  handlers).
* Lemma 8 does not need it in the model (inputs at `D + 2Δ` happen at that
  clock under (L-eager) regardless of same-instant order), consistent with
  `AccountabilityFClaim` not listing it.

Impact: makes Lemma 3 and Lemma 7 conditional on an assumption the paper
does not state. Confidence: high.

**B2 (declared, open). The seam to Coda is a premise of the composed results,
and its joint satisfiability with Coda running is not witnessed.**
`System.termination`, `System.eventual_halting` and `System.accountability_f`
assume `System.CodaAdmissible`: once a correct validator has input, *some
labelling* of the Coda part of the run satisfies `Coda.Admissible` (Coda's
delivery, eagerness, no crash after GST, punctual timers, leader rotation).
This is Section 3 applied to Coda's messages plus Section 5's timer and
leader assumptions, but it is stated on a projection of the composed run and
not derived from premises on the composed run (Premises.md §3 says so). The
only witness of the Quantum Chorus premises
(`QChorus.Witness.premises_satisfiable`) is a fault-free run on the fast path
with one proposer in which Coda never receives an input, so the seam holds
vacuously there. That the premises of these three results can hold together
when Coda actually runs (and with Byzantine validators present) rests on
reading. Impact: possible vacuity of the three composed results through the
fallback; no effect on safety. Confidence that it is open: high (stated in
Premises.md §0 and §3); I did not find a reason it should fail.

**B3. The fallback contract asks somewhat more than Step 6, in form.**
Paper, Step 6 of Section 4.1 (`sec:qv:description`): agreement; termination
("If every correct validator inputs, every correct validator eventually
outputs", required "only when no correct validator stops"); strong unanimity
("If all correct validators that input a meta-block input the same value for
proposer `p_j` … no correct validator outputs `ALLSAFE` for `p_j`");
obligation ("some correct validator input `v`").
`FallbackConsensusSafety` / `FallbackConsensusTemporal`:
* `strong_unanimity` and `obligation` are stated at every reachable state
  over the inputs made *so far*. Both are stronger than the
  whole-execution wording (Design §4.1 says so for strong unanimity; for
  obligation only the field's doc comment, "The input has been made by the
  state of the decision", says it). In substance I believe they are
  equivalent for any fallback that accepts inputs and stops freely (which
  `FbAcceptsInputs` asks): a prefix violating the state form extends to a
  full execution violating the paper's form by letting the remaining correct
  validators input the common value (strong unanimity) or stop (obligation).
  This is my inference, not a checked theorem.
* `FallbackConsensusTemporal` bundles `unanimous_fast` (the two-delay
  decision of the leaderless view) with `termination`. The generic
  `TerminationClaim` and `EventualHaltingClaim` take a full temporal
  instance `T`, so as stated they apply only to fallbacks that also meet
  `unanimous_fast`, which Step 6 does not ask and their proofs do not use.
  At the composed system it is discharged by Coda. Impact: the generic
  Lemma 4/5 are narrower in scope than the paper's ("any primitive with the
  four properties"); none on the composed results.
* `FbAcceptsInputs` (a correct party that has not stopped and has no input
  can input any meta-block; one that has not stopped can stop) is not among
  the four properties; it is implicit in the paper ("The primitive takes as
  input, from each validator, a meta-block") and proven for Coda. Needed so
  that `fb_input` and `halt` are not narrower than the paper.
* Nothing else: the frame/monotonicity fields formalise "an input is given by
  the consumer", and the four properties hold with any set of parties
  stopped, matching "hold even if some correct validators stop taking part".

Confidence: high on what the classes say; medium on the equivalence argument.

**B4 (harmless). Technical restrictions on runs.** `SClock.stops_at_deadlines`
forbids a step from jumping over `D`, `D + Δ`, `D + 2Δ`, and `NDelivery`
(existence of a step with clock in each delivery window) implicitly forbids
jumps over a delivery window after GST. Both exclude only discretisation
artefacts of a step-indexed run; the paper's continuous time has a state at
every instant. Confidence: high.

### C — wider than the paper and not declared in Design §8

**C1. Clean sets with more than 2f+1 members.** Paper, Algorithm 1, line 21
(`ln:qv:clean`): "the first set `S` … of `2f + 1` accepted entries"; Step 4:
"a set of `2f+1` accepted second-round entries". Model: `fix_clean` requires
`nset.supermajority q`, which is "at least 2f+1" (`QuorumCounts.supermajority_iff`;
`byzNodeSetFinGen` is `n ≤ |q| + f`). With a larger fallback-only clean set two
roots can each have f+1 fallback entries, and `adopt_fb_root` may adopt
either; with exactly 2f+1 at most one root can. Why harmless: every adoption
from a larger clean set is the adoption from some 2f+1 subset (take the
subset containing the f+1 entries of the adopted root, or a fast entry, or
any subset when adopting `⊥`), so the model's adoptions are among the
paper's; safety is proven for the wider set. Not in Design §8. Confidence:
high.

**C2. Speculation can be pre-empted at the same instant.** Paper, Algorithm 1,
line 59: the condition `¬ finalized_i` is evaluated inside the path-vote
handler, atomically with the broadcast. Model: `speculate` is its own rule
action; under (L-eager) it fires at the same clock but other steps of the
same validator may come first, e.g. `fast_finalize` or `echo_finalize`, after
which `speculate` is disabled for ever. So a run meeting every premise may
lack a speculation that the paper's atomic handler makes. Design §8 declares
the split ("the model's speculations are a subset of the paper's with the
same content; the step is a rule action under (L-eager)") but not this
consequence. Why harmless: no claim says a speculation happens; Lemma 2 is
about speculations that do happen, and every paper speculation is reproduced
by the model run that fires `speculate` right after `pathvote`. Confidence:
high.

**C3. Fast entries before the trigger, forced by (L-eager).** Paper,
Algorithm 1, line 47: entries are formed only when the trigger holds. Model:
`entry_fast` has no time guard and is a rule action, so it is *forced* as soon
as a supermajority of held votes names a value for `p`, even when the early
trigger fails for other proposers and `D + Δ` has not come. Design §5.3
("The trigger of Step 3") argues it correctly — the entry computed at the
trigger would be the same — and §8 declares different vote sets per
proposer, but the §8 table does not list the early computation itself.
Harmless. Confidence: high.

**C4. (Narrower in what is kept, harmless.)** Algorithm 1, line 13 persists
*all* received messages; the model's `rcv_*` keep the first per sender
(line 17) and nothing else. No rule reads the others. For the accountability
claims and the hypothesis of `speculation` this makes the model's evidence a
subset of what the paper's validators "collectively hold", so those Lean
statements are stronger than the paper's, not weaker. Not declared, and
worth one row in §8 since §8 claims "no place is narrower". Confidence:
high.

### D — documentation inaccuracies

* **D1.** Design §5.1: "Extensionality of both projections and the
  existence of the meta-blocks the handlers build are `assumption`s on the
  immutable projections." The model declares only extensionality
  (`fent_ext`, `ent_ext`); existence is the claim hypothesis
  `QChorus.VectorsExist`, not first-order and not a model `assumption`
  (as `VectorsExist`'s own doc comment says).
* **D2.** `QChorus.VectorsExist` doc comment: "A finding: Design §7.1 does
  not list it." Stale: Design §7.1's configuration table lists it.
* **D3.** `QChorus.FbAcceptsInputs` doc comment: "The contract class does
  not have these fields yet; this is their statement over the instance, used
  as a hypothesis until they are fields." Design §4.2 records the opposite as
  a decision ("It is a hypothesis of the claims and not a field of the timed
  level because …"). One of the two should change.
* **D4.** Design §8, "No place is narrower": true of the guards, with one
  configuration-level caveat. `propose` requires `good v ∧ v ≠ bot`, and
  nothing requires such a value to exist (`System.Config.goodRoot` is any
  function). At a configuration with no good root no correct proposer can
  ever participate, so (S-timely) and `AllParticipate` are unsatisfiable and
  the timed claims vacuous there. Such a configuration matches no paper
  execution (a correct proposer's root is good by construction), so this is
  harmless, but the claim deserves the qualifier.
* **D5.** Design §4.1 calls only strong unanimity "stronger" than the paper;
  obligation's state form is equally a strengthening (B3).
* **D6.** QChorus.lean header: "every place where the model admits more
  behaviours than the pseudocode is a row of Design §8" — not quite (C1,
  C3; C2's consequence).
* **D7.** The doc comments of `one_vote`, `one_pathvote`,
  `one_finalized_msg` say "broadcasts at most one"; the statements say "at
  most one content" (A1).
* **D8 (observation about the paper, not the repository).** Section 3 says
  "validators have synchronized clocks"; Section 5.1 says Coda's proofs
  "allow arbitrary drift of the local clocks before GST". The QChorus model
  takes Section 3 literally (one global `now`, `SClock.clock_is_now`, also
  before GST). Under a drift reading a pre-GST validator could vote *early*
  in global time, which the model excludes; under the paper's stated
  assumption it is excluded too. No effect on the timely-slot results; for
  Lemma 4 in non-timely slots the model follows the paper's Section 3.

## 4. Checked and found faithful

* **Safety statements** (`QChorus.lean`, restated in `System.lean` without
  auxiliary rows):
  * `agreement` / `System.agreement`: meta-block equality for correct
    validators, at every reachable state — at least Lemma 1
    (`lem:qv:agreement`) (equal meta-blocks give equal blocks).
  * `speculation` / `System.speculation`: hypothesis `NoConflictingVotes st`
    — any two votes held by correct validators and attributed to one
    validator are equal (equivalently, agree at every proposer). This is
    exactly the paper's evidence (Appendix A, proof of Lemma 2: "a validator
    that signed two different Vote messages", built from votes held by
    correct validators), evaluated at the same state as the conclusion, and
    restricted to held rows (C4), so the contrapositive is at least as strong
    as Lemma 2 (`lem:qv:speculation`). `evidence_sound` shows such evidence
    never names a correct validator, matching "misbehavior of at least one
    faulty validator".
  * `inclusion_if_recorded`: the state part of Lemma 3 (`lem:qv:censorship`)
    with the antecedent the timed proof establishes; not rarely true (it is
    what every timely slot gives).
  * `finalized_available` / `System.finalized_available`: `good` root and a
    correct holder of f+1 votes naming it (with their chunks, by the
    abstraction) — "some correct validator holds the corresponding
    proposal" (Section 4.1 (`sec:qv:availability`)), for every finalization
    path including the gadget.
  * `gadget_backed`, `System.gadget_run`: Claim 1 (`clm:qv:gadget`),
    including "by time `t`" (an earlier step).
  * `finalize_once`: "finalizes at most once".
* **Timed premises** against Section 3 sentence by sentence:
  * `NDelivery`: the delay bound "for every time `τ`", for all four message
    kinds, alive from the send on (Algorithm 1 never abandons). **The escape
    clause is not exploitable**: for a correct sender, the receive action is
    disabled exactly when the recipient is not participating, has halted,
    already holds that sender's (unique) message, or (chunk) time has passed
    `D` — each a case where the paper's validator does not keep the message.
    All four conditions are monotone, so a recipient that participates is
    owed every later window. Verified by reading every `recv_*` guard.
  * `LEager`: "every rule fires as soon as its condition holds" plus "local
    computation is instantaneous" plus "continuously online from GST"; before
    GST only "the clock does not pass GST while a rule is enabled", which is
    what crashed-until-GST validators allow. **`IsRule` is the right list**:
    the eighteen handlers of Algorithm 1 that fire on a condition; no
    reception, no `tick`, no `participate`/`propose` (external start), no
    `fb_step` (the fallback's own steps, governed by `FbAdmissible`).
    `fb_input`, `fallback_finalize` and `halt` are handlers of Algorithm 1
    (lines 66–70, 71–73, 76–77), so their eagerness is the paper's.
  * `SClock`: one clock equal to `now`, matching "synchronized clocks" (D8).
  * `STimely`: exactly the paper's definition of a timely slot (starting
    time `D − Δ ≥ GST`, every correct validator participating by then); for
    a proposer, participating means having disseminated, as in "upon
    starting".
  * `SConfig`, `VectorsExist`, `CorrectQuorumExists`, `0 < Δ`, `Finite node`,
    `QuorumCounts f`, `FewFaults f`: facts of the paper's setting.
* **Timed claims** against the lemmas (antecedent, bound, conclusion):
  `ProposalInclusionClaim` (Lemma 3; adds that the chunks went to every
  validator under one non-`⊥` root), `FinalizeAfterHaltClaim` (Claim 2
  (`clm:qv:halting`), "halts at `H`" generalised to "halted by `H`"),
  `TerminationClaim` (Lemma 4 (`lem:qv:termination`)),
  `EventualHaltingClaim` and `HaltingByClaim` (Lemma 5
  (`lem:qv:eventualhalting`), bound `max(T, GST) + Δ`), `HaltingBoundClaim`
  ("On halting", bound `max(T, H, GST) + 2Δ`), `AccountabilityHalfClaim`
  (Lemma 7 (`lem:qv:acc-half`): bound `D + 2Δ`, `⌊f/2⌋ + 1` as `f / 2 + 1`,
  evidence `ConflictingChunks` / `ChunkHeld` / `NegativeVotesHeld`),
  `AccountabilityFClaim` (Lemma 8 (`lem:qv:acc-f`): bound `D + 4Δ`,
  `FallbackPathVotesHeld` / `VoteEquivocation`). The evidence definitions
  match the paper: a held row attributed to `s` is a message signed by `s`;
  "collectively hold" is "held by some correct validator, possibly different
  ones, at some point" (rows are never erased); "from different validators"
  is a set of senders (`Finset` card or quorum set); "two correct
  validators together hold" allows them to coincide, which is harmless (one
  validator holds one vote per sender). Nothing the paper's lemma gives is
  missing from a Lean conclusion. The System restatements in
  `System/Timed.lean` are the generic claims at Coda with the configuration
  hypotheses discharged.
* **Locality** (Design §3.2) by hand: every handler reads only its own rows,
  its own sends, `now`, configuration and the fallback at its own index; the
  only reads of others are the receive guards; no action reads an `aux_*`
  row.

## 5. Not checked

* No proof, invariant or proof file (by design of this audit), and not
  whether the claims' theorems prove exactly the claims (I only saw that
  each theorem's type is the claim).
* Coda's model, Coda's premises (`Coda.Admissible`) and the stutter-lift
  projection of [PartProjection.lean](../../QuantumCadence/PartProjection.lean)
  through which `FbAdmissible` / `CodaAdmissible` are stated; only how the
  Quantum Chorus side uses them.
* Whether `Coda.fallbackConsensusSafety` instantiates the contract
  faithfully to Section 5.
* The negative witnesses for (L-instant) in
  [DesignReview1.md](DesignReview1.md); I
  reconstructed the Lemma 3 counter-run independently instead.
* `scripts/locality.py` (I checked the locality rules by reading the
  actions, not by running the script).
