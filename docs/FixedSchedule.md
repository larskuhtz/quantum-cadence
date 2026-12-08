# Quantum Cadence on a fixed schedule — the protocol change and the formalization plan

**Status: implemented and proven on the branch `fixed-schedule`.** Every
claim of §3 is a theorem, with its premises named; the index page
([QuantumCadence.lean](../QuantumCadence.lean)) lists each with its
statement and its axiom pin, and [Status.md](Status.md) has what is open.
§9 lists the stages that built it. The branch `fixed-schedule` carries a change
to the protocol of the paper: the schedule of slot deadlines is fixed from
genesis, the orchestration that Section 6 (`sec:conductor`) outlines (windows,
a signature-free ACS, a cumulative `FinalizedUpTo` message) is replaced by a
gate with one parameter, and a slot whose deadline passes before a validator
has opened it is *declined*. `master` keeps the paper's protocol, which is
one slot of Quantum Chorus over Coda ([Design.md](Design.md) §0).

This document is the authority on the rules of the change, on the claims
and on the arguments for them, and the Lean models state each rule in its
exact form. [Design.md](Design.md) records how the models state them (its
§0, §2–§5, §7 and §8 on the fixed schedule). A rule or a claim is changed
here first, then in Design.md and in the code.

The change is "proposal A" for the original Cadence, which has a
formalization of its own in the Cadence verification project. This document
follows that one's structure and refers to it for comparison. It stands on
its own: the two protocols differ where it matters (no certificates, a
halting gadget, unreliable channels, a fallback consensus without a
latency constant), and §4 argues every claim for Quantum Cadence.

Every bound here counts message delays. Local computation is instantaneous,
as in the paper (Section 3 (`sec:model`)); §8 says what that leaves out.

## 1. In short

**The paper.** One slot is specified and analysed: Quantum Chorus
(Algorithm 1 (`alg:qv1`)) with Coda (Algorithm 2 (`alg:fallback`)) as its
fallback consensus. For the protocol that schedules the slots, Section 6
(`sec:conductor`) gives an outline: it expects to keep the Conductor of
Cadence, with its windows of slots, to replace the Conductor's agreement by a
signature-free ACS (one reliable broadcast and one binary agreement per
validator, in every window), to complete a slot when the validator *halts*
in it, and to bring a validator that is behind up to date with a cumulative
`FinalizedUpTo` message over a chain of finalized meta-blocks. The paper
"outlines these changes but does not specify them in full or analyze them".
It expects, and does not prove, that the number of open slots stays bounded,
that correct validators open each slot within a constant time of one another
after GST, and that for a constant grace period `G` every slot whose starting
time is at least `GST + G` is timely.

**The change.** Three rules stand in for the windows, the ACS and
`FinalizedUpTo`.

1. **The gate.** A validator opens slot `s` at its starting time, or later,
   once it has completed every slot up to `s − B`. A slot is completed when
   the validator has halted in it. This is the whole orchestrator.
2. **Declining.** A validator that has not opened `s` when its deadline
   passes *declines* `s`: it broadcasts the ordinary `Vote` with the entry
   `⊥` for every proposer. From then on it takes part in `s` as far as an
   empty outcome and the halting gadget need: it counts votes, sends a path
   vote only if every entry is fast for `⊥`, finalizes the empty meta-block
   on the fast path, and finalizes and halts through the halting gadget with
   whatever meta-block the gadget shows. It has no fallback step. It joins
   the rest of the slot's protocol when its gate reaches `s`.
3. **Range messages.** The decline votes of consecutive slots are sent under
   one signature, and so are their all-fast-`⊥` path votes and their empty
   `Finalized` messages. A range message is an encoding of the per-slot
   messages; it decides nothing by itself.

**What it gives.** No agreement beside the per-slot consensus, so the part
the paper leaves open is not needed. No slot is skipped, so a log has no
gaps. At most `B` slots are open at a validator at any time, and only an open
slot can reach the fallback path, so a validator runs Coda in at most `B`
slots at a time. Every slot is finalized, and halted in, within a constant
of its deadline once the network is synchronous, whatever the length of a
stall. The paper's expected grace period becomes a theorem with a constant
(§3, Recovery). The constant contains a latency constant of the fallback
consensus, which the paper does not state and Coda has to be shown to have
(§6).

## 2. The change, rule by rule

Notation. `τ` is the spacing of the schedule. `start(s)` is the starting
time of slot `s`, `D_s = start(s) + Δ` its deadline, and
`T_s = max(GST, D_s)`. A validator *participates* in a slot once it has
opened it; it is *active* in a slot if it participates in it or has
declined it; it is *only declined* if it has declined and does not
participate. "Halted" is the paper's: the halting rule of Algorithm 1,
line 76 (`ln:qv:halt`), has fired.

### 2.1 The gate

One parameter, `B ≥ 1`. A correct validator opens slot `s` at the first time
at which all three hold:

* the time is at least `start(s)`;
* it has opened every smaller slot;
* it has completed every slot `s'` with `s' + B ≤ s`.

A validator has *completed* `s` when it has opened `s` and has halted in
it; the glue (§2.3) passes the halt on. A validator can halt in a slot it
has not opened (§2.2). Because the gate's second condition asks that every
smaller slot is opened, the third condition holds exactly when the validator
has halted in every slot up to `s − B`: "completed" may be read as "halted"
in the rule. The gate model keeps "opened" in the guard of completing, so
that an uncompleted opened slot is an unhalted instance the validator
participates in, which is what Boundedness counts.

There are no windows, no ACS and no `FinalizedUpTo`.

In Lean: a Veil model `Gate` with the rows `local_opened i s` and
`local_completed i s`, the actions `tick t`, `open_slot i s` (the three
conditions as guards, `s' + B ≤ s` as an immutable relation `behind s' s`
with no assumption about it) and `complete_slot i s` (requires
`local_opened i s`), and the contract `OrchestratorSafety` it meets. It is
the gate model of the Cadence formalization, which assumes only a contract
of the slot consensus and carries over.

### 2.2 Declining a slot (Quantum Chorus gains an input)

Quantum Chorus has the inputs "start participating" (`participate`, and
`propose` for a proposer). It gains `decline`.

`decline` is an input for a correct validator that does not participate, has
not halted and has sent no vote, at or after the deadline. It broadcasts the
`Vote` whose entry is `⊥` for every proposer, the vote the paper's Step 2
has a validator cast that holds no chunk (Algorithm 1, line 46
(`ln:qv:vote`)). The validator holds no chunk: a validator keeps no message
of the slot that arrives before it is active, and it records a chunk only
while it participates (Algorithm 1, line 37 (`ln:qv:chunk`), whose guard the
model already has).

In the model: a new row `local_declined i`, and

```
action decline (i : node) (e : vvec) {
  require ¬ is_byz i
  require ¬ local_participating i
  require ¬ local_halted i
  require ∀ E, ¬ msg_vote i E
  require time_ord.le t_dead now
  require ∀ P, vent e P = bot
  local_declined i := true
  msg_vote i e := true
}
```

`decline` is neither a rule action nor a reception (Design §7.1): its
caller decides when it happens, as for `participate`, and the premise that
governs it is the glue's (§5).

**The guards after the change.** Every handler requires `¬ is_byz i` and
`¬ local_halted i`, as now. The table gives what replaces the conjunct
`local_participating i`. "Active" is
`local_participating i ∨ local_declined i`.

| Action | Guard on participation | Why |
|---|---|---|
| `recv_vote`, `recv_pathvote`, `recv_finalized` | active | A declined validator counts votes, path votes and `Finalized` messages. The paper's convention "a validator keeps no message of the slot that arrives before it starts participating" (Section 4.1 (`sec:qv:description`)) reads "before it participates or declines". |
| `entry_fast i p v` | participating, or declined and `v = bot` | Algorithm 1, line 50 (`ln:qv:fastbot`). A fast entry for a root (Algorithm 1, line 49 (`ln:qv:fastroot`)) is a step toward a non-empty outcome and needs participation. |
| `pathvote i f` | participating, or declined and every entry of `f` is fast for `bot` | The path vote of the empty outcome. Given the row above the restriction follows (a validator that never participated has only fast entries for `⊥`, property `nonpart_empty_only`); it is written in the guard so that the action reads as the rule. |
| `note_fast i p v` | participating, or declined and `v = bot` | The fast-path threshold for `⊥` needs no vote (Algorithm 1, line 64 (`ln:qv:fastcheck`)). For a root it needs `f+1` positive votes and the decode check, which is local work on a proposal; that needs participation. |
| `fast_finalize i x` | participating, or declined and `fent x P = bot` for every `P` | Finalizing the empty meta-block on the fast path. As for `pathvote`, the restriction follows and is written out. |
| `echo_finalize i x`, `halt i x` | active, for every `x` | A validator that is behind must be able to finalize and halt with any outcome (§4.2). The gadget counts matching `Finalized` messages and has no fallback step. `halt` gives the fallback consensus the input `stop`, which the contract accepts from a party that has not input. |
| `recv_chunk`, `vote`, `entry_fb_root`, `entry_fb_bot`, `speculate`, `accept_fast`, `accept_fb`, `fix_clean`, `adopt_fast`, `adopt_fb_root`, `adopt_fb_bot`, `fb_input`, `fallback_finalize` | participating, as now | Recording a proposal, the vote by the paper's rule, every fallback entry, acceptance, clean sets, adoption, the input to the fallback consensus and its output. `speculate` stays with them: a speculative finalization is an output to whoever uses the slot, and a slot that is not opened has no such user. |
| `participate`, `propose` | unchanged | Both stay enabled after a decline and after a halt while declined. A validator that participates after declining continues from the state it is in, with its vote cast: `vote` is disabled for it (`∀ E, ¬ msg_vote i E`). |

Three consequences of the table that are not obvious.

* **A declined validator may be stuck, by design.** If some proposer has
  `2f+1` positive votes, or no value has `2f+1`, a validator that is only
  declined forms no entry for that proposer and sends no path vote. It waits
  until the `Finalized` messages reach it or its gate reaches the slot.
  §4.5 gives the reason; §4.3 shows that the wait is bounded.
* **A proposer that declined still opens through `propose`.** The model's
  `participate` is for a validator that is no proposer, so a proposer starts
  participating only through `propose`, also when it opens the slot after
  its deadline. The chunks it then sends are recorded by nobody
  (`recv_chunk` requires `now ≤ t_dead`), and its own vote is the `⊥` vote
  it cast when it declined.
* **A decline and an opening at the instant of the deadline.** A validator
  can decline at `now = t_dead`, participate at the same instant and then
  record a chunk, since `recv_chunk` allows `now ≤ t_dead`. It then holds a
  chunk of a proposer for which its vote is `⊥`. No property is affected:
  the invariant `vote_chunks` reads the other direction, and the statements
  that reason from "holds a chunk" to "voted for it" (Lemma 3
  (`lem:qv:censorship`), Lemma 7 (`lem:qv:acc-half`)) are for timely slots,
  in which every correct validator participates by `D − Δ` and, for
  `0 < Δ`, none can decline: a decline needs `now ≥ D` and no
  participation, and `D − Δ < D`. At `Δ = 0` a correct validator of a
  timely slot can decline at `D` and participate at `D`, and its `⊥` vote
  for a correct proposer can then leave that proposer's root out of the
  finalized meta-block (two correct votes for the root, the decline vote
  and a Byzantine `⊥` vote, with `n = 4`: a Byzantine fast entry for `⊥` is
  corroborated by `f+1` votes, enters a clean set, and a correct validator
  adopts and inputs `⊥`). So Lemma 3 takes `0 < Δ`, as every other timed
  claim does (stage C2, [dev/DeclineReport.md](dev/DeclineReport.md)).

**What reads differently in the paper's statements.**

* A negative entry no longer always attests "nothing arrived on time"
  (Section 4.1 (`sec:qv:description`), Step 2). The `⊥` entries of a
  validator that declined attest that it had not opened the slot at the
  deadline. The accountability lemmas count negative votes as evidence only
  in timely slots, where no correct validator declines (for `0 < Δ`).
* Termination (Lemma 4 (`lem:qv:termination`)) and Halting (Lemma 5
  (`lem:qv:eventualhalting`)) keep their premise: every correct validator
  starts participating. Declining does not replace it (§4.3, the mixed
  case).
* The halting bound of Section 4.1 (`sec:qv:description`), "On halting",
  and Claim 2 (`clm:qv:halting`) hold with "starts participating" read as
  "is active" (§3, Halting totality).

### 2.3 The glue

The paper has no algorithm for the glue between the orchestrator and the
slot instances. Its rules here, for a correct validator and a slot `s` with
instance `S[s]`:

* **On `open(s)`**: call `S[s].participate()`, or `S[s].propose(P)` if the
  validator is a proposer of `s`.
* **When `D_s` passes and `s` is not opened**: call `S[s].decline()`. A
  decline does not wait for the gate.
* **When `S[s]` has finalized a meta-block**, opened or not: append it to
  the log, once the meta-blocks of all smaller slots are appended. A log is
  the list of the finalized meta-blocks of slots `1, 2, 3, …`, with no gap.
* **When `S[s]` has halted and `s` is opened**: call `orch.complete(s)`. For
  an instance that halted while only declined the two coincide: at the
  moment the gate opens the slot, the instance is participated in and the
  slot is completed, and the instance, being halted, does nothing more.

There is no `abandon`: halting ends a validator's part in the instance, and
its broadcasts stay alive. When a slot's broadcasts may end is open in the
paper (Section 4.1 (`sec:qv:description`), "In this version, these
broadcasts never end") and stays open here (§8).

In Lean: a Veil model `Glue` over the two contracts `OrchestratorSafety`
and `SlotConsensusSafety`, with one instance state per slot, the actions
`orch_step`, `sc_step s`, `on_open i s`, `on_propose i s p`,
`on_deadline i s`, `on_halt i s` and `append i s x`, and the row
`local_appended i s x`.

### 2.4 Range messages

`RangeVote(a, b)` stands for the decline votes of the slots `a ≤ s < b`:
for each of them the `Vote` with every entry `⊥`. `RangePathVote(a, b)`
stands for their path votes with every entry fast for `⊥`, and
`RangeFinalized(a, b)` for their `Finalized` messages of the empty
meta-block. A receiver treats a range message as the per-slot messages it
stands for and counts it as its sender's message of that type for every slot
in the range. Since no validator proves a quorum to another, there is
nothing else to give a range form: each validator counts for itself.

**What a range message signs, and where it counts.** Every per-slot message
and every tuple a validator signs contains the slot number (Section 4.1
(`sec:qv:description`), Conventions). A range message is signed over its own
type tag and the range, `⟨range-vote, a, b⟩`, with tags distinct from every
per-slot type's. It counts for slot `x` only when `a ≤ x < b`. At most one
`Vote` per sender and slot is kept (Algorithm 1, line 15
(`ln:qv:allornothing`), and the Rules): if a range and a per-slot vote of
one sender cover the same slot, the receiver keeps the first it took in. A
correct sender never produces that case, since it sends one vote per slot.
As evidence of misbehaviour a range vote is a signed set of negative
entries, one per proposer and slot in the range.

**A "yes" travels per slot.** A positive entry names a root and its vote
carries a chunk; it needs the slot to be open. There is no range form of a
vote with a positive entry, of a path vote with a fallback entry, or of a
`Finalized` message of a non-empty meta-block.

A validator extends its range as deadlines pass; a range may repeat slots an
earlier range covered, and a `⊥` vote said twice is one vote.

**In the model a range is the per-slot messages it stands for.** The models
have the per-slot rows only. What stands behind the encoding is a batching
lemma over timed relations: a receiver holds a correct sender's per-slot
message no earlier than it is sent and within `Δ` of the later of that time
and GST, whether it came alone or in a range, and extending a range as
deadlines pass is such an encoding. The retransmission of ranges (how often
a range replaces its predecessor, and that a superseded range's slots stay
covered) is below the model (§8).

### 2.5 Slots and blocks

A *block* is a slot whose finalized meta-block has an entry that is not `⊥`.
Blocks are numbered consecutively; a ledger and execution see blocks only.
Slot numbers keep everything that has to be evaluated before the prefix is
final: deadlines and the gate, the proposers of a slot, Coda's leader
rotation.

In the model a block is a log entry `x` with `fent x p ≠ bot` for some `p`,
a validator's blocks are its log filtered to them, and a block's number is
its position in that list. A finalized root passes the decode check and some
correct validator holds the proposal (`finalized_available`), so every block
has a proposal behind each of its roots; whether a validator has obtained it
is the retrieval mechanism's, outside the protocol (Section 4.1
(`sec:qv:availability`)).

## 3. The claims

`ℓ_fb` is the latency constant of the fallback consensus (§6).
`ℓ_Q = 4Δ + ℓ_fb` is the halting latency of Quantum Chorus once every
correct validator participates, `d_tot = 3Δ` its halting totality in the
form the gate uses, and `Λ = 2Δ + d_tot + ℓ_Q = 9Δ + ℓ_fb`. The one
parameter assumption is `Δ + Λ ≤ B·τ`. The constants are those of the
sketches of §4; the theorem that proves a claim is the authority on its
constant, and a stage that derives a different one reports it.

"The paper" in the table is what the paper states or, for the rows of the
orchestrator, what Section 6 (`sec:conductor`) expects without proof.

| Property | The paper | This protocol |
|---|---|---|
| Safety of logs | not stated (one slot) | two correct logs agree position by position, and a log has no gap |
| Agreement, Speculation, data availability, complexity (Lemma 1 (`lem:qv:agreement`), Lemma 2 (`lem:qv:speculation`), Lemma 6 (`lem:qv:complexity`)) | hold for every slot | the same, unchanged statements, for the model with `decline` |
| Finalizations through the gadget (Claim 1 (`clm:qv:gadget`)) | backed by a fast or fallback finalization | the same |
| Quiescence | not addressed | new: a correct validator that is not active has sent nothing and holds nothing; one that does not participate has no fallback step and has sent only messages of the empty outcome and `Finalized` messages |
| Termination (Lemma 4 (`lem:qv:termination`)) | every correct validator participates ⟹ all finalize | the same premise and statement; in addition Empty termination, and under the glue's rules every slot by `T_s + Λ`, whoever participates |
| Halting (Lemma 5 (`lem:qv:eventualhalting`); Section 4.1 (`sec:qv:description`), "On halting") | all participate by `T`, one halts at `H` ⟹ all halt by `max(T, H, GST) + 2Δ` | the same with "is active by `T`" (stronger: a weaker premise) |
| Finalizing after a halt (Claim 2 (`clm:qv:halting`)) | a validator participating from `S` finalizes by `max(S, H, GST) + Δ` | the same with "active from `S`" |
| Bounded halting | none: "finalizing has no such constant bound" | all participate by `t` ⟹ all halt by `max(t, GST, D) + ℓ_Q` |
| Proposal inclusion (Lemma 3 (`lem:qv:censorship`)), accountability (Lemma 7 (`lem:qv:acc-half`), Lemma 8 (`lem:qv:acc-f`)) | for timely slots | the same; Lemma 3 gains the hypothesis `0 < Δ` that every other timed claim has (§2.2: at `Δ = 0` a correct validator of a timely slot can decline); with it no correct validator declines in a timely slot |
| Coda (Appendix B (`app:coda`)) | agreement, strong unanimity, obligation, termination by `τ(V*) + 5Δ` | unchanged; in addition a decision within `ℓ_fb` of the last input after GST (§6) |
| Open slots | expected bounded | at most `B` opened and uncompleted slots; a correct validator has given the fallback consensus an input in at most `B` slots it has not halted in |
| Totality of the orchestrator | expected: "open each slot within a constant time of one another after GST" | openings of a slot are within `d_tot` of one another after GST; no slot is skipped |
| Liveness | not stated | every slot `s` has its meta-block in every correct log, and every correct validator has halted in it, by `T_s + Λ` |
| Recovery | expected: a grace period `G` after which every slot is timely | every slot with `start(s) ≥ GST + Λ` is opened by every correct validator at `start(s)`, so it is timely; `G = Λ` |
| Censorship resistance | not stated for the composed protocol | every slot with `start(s) ≥ GST + Λ` and a correct proposer has that proposer's root in every correct log by `T_s + Λ` |
| Blocks | not stated | two correct validators' block lists agree position by position; a block has the same number at both |
| Assumed beside the two models | the ACS, the Conductor, `FinalizedUpTo` (outlined) | none |

**Weaker and stronger.** No statement of the paper about one slot is
weakened. Its lemmas keep their statements; three of them gain a reading
("active" for "participating") that makes the premise weaker and the lemma
stronger. What a caller could rely on in the paper's protocol and cannot
rely on here is one sentence of Step 2, that a correct validator's negative
entry means its chunk did not arrive by the deadline: here it can also mean
that the validator was behind (§2.2). The consequence at the level of the
composed protocol is the one the proposal for Cadence has: a proposal needs
`2f+1` validators that have opened the slot on time to be finalized on the
fast path, and with fewer the slot goes to the fallback path or ends empty.
The system-level properties are not weaker for it, because Recovery makes
every slot from `GST + Λ` on timely, and in a timely slot nobody declines
(`0 < Δ`, §2.2):
Proposal inclusion and the accountability lemmas apply to those slots as
the paper states them.

The timing premise of every timed claim of the per-slot model asks more in
one respect and less in another (§5): the steps of the empty outcome and of
the gadget are owed, within their bounds, by a validator that has only
declined too; and a validator that has only declined is owed fewer messages
than a participant.

**What the constants leave out.** After a stall of `K` slots a validator
opens and completes each of them: `K` local steps at one instant of the
model's clock. With range messages the work for the slots that end empty is
per range. `Λ` counts message delays; the local work of catching up grows
with the backlog, and for a slot that ended non-empty it includes
retrieving the proposals (§8).

**`B` is bounded from below.** `B ≥ (Δ + Λ)/τ`: the bound on open slots
cannot be made smaller without giving up opening on time. `Λ` contains
`ℓ_fb`, which grows with the leader-rotation window of Coda (§6).

### 3.1 The statements, with their premises

Premises are named in §5. "Configuration" stands for the hypotheses of
Design §7.1 that the corresponding claim of `master` already takes
(`0 < Δ`, finitely many validators, a supermajority of correct validators,
`VectorsExist`, `FbAcceptsInputs`, (S-config)).

**State properties of Quantum Chorus** (Veil `safety`, every reachable
state, every fallback consensus meeting `FallbackConsensusSafety`; no
premise):

* the properties of Design §5.4, unchanged;
* `silent_unless_active` — a correct validator that is not active has sent
  no `Vote`, `PathVote` or `Finalized` message, holds no message of the
  slot and has finalized nothing;
* `nonpart_no_fallback` — a correct validator that does not participate
  holds no chunk, has no fallback entry, has accepted no entry, has no clean
  set, has adopted nothing, has not speculated, and has given the fallback
  consensus no input;
* `declined_vote_empty` — the vote of a correct validator that declined has
  the entry `⊥` for every proposer;
* `nonpart_empty_only` — every fast entry and every fast-path threshold of
  a correct validator that does not participate is for `⊥`, and its path
  vote, if it sent one, is fast for `⊥` at every proposer;
* `nonpart_finalized` — a meta-block finalized by a correct validator that
  does not participate is the empty one, or the validator holds `Finalized`
  messages for it from `f+1` validators;
* `exclusion_if_unvoted` — if no vote sent by a correct validator names a
  root for proposer `p`, every meta-block finalized by a correct validator
  has `⊥` at `p`. With `declined_vote_empty`: a slot in which every correct
  validator's vote is its decline vote finalizes only the empty meta-block.
  It is the counterpart for `⊥` of `inclusion_if_recorded`;
* `halted_holds_quorum` — a correct validator that has halted holds
  `Finalized` messages for the meta-block it finalized from `2f+1`
  validators (§7).

**System safety** (the glue at the gate, Quantum Chorus and Coda; every
reachable state; no premise and no contract hypothesis):

* `system_positional_log_safety` — the logs of two correct validators agree
  at every position both have;
* `system_log_gapless` — a correct validator's log has an entry for slot
  `s` only if it has one for every smaller slot;
* `bounded_concurrency_state` — the gate's invariant read through the glue:
  a correct validator has opened no slot `s` unless it has halted in every
  slot up to `s − B`.

**Timed claims of Quantum Chorus** (plain Lean over timed runs of the model
with `decline`; premises (N-delivery) in the form of §5, (L-eager),
configuration):

* `finalize_after_halt` (Claim 2 (`clm:qv:halting`)) — if a correct
  validator has halted by `H`, every correct validator that is active by `S`
  has finalized by `max(S, H, GST) + Δ`.
* `halting_totality` — if a correct validator has halted by `H` and every
  correct validator is active by `S`, every correct validator has halted by
  `max(S, H, GST) + 2Δ`.
* `empty_termination` — if every correct validator has declined by `t` and
  none participates before `max(t, GST) + 2Δ`, every correct validator has
  finalized the empty meta-block by `max(t, GST) + 2Δ` and has halted by
  `max(t, GST) + 3Δ`. That the meta-block is empty is `exclusion_if_unvoted`
  and needs no timing.
* `bounded_halting` — in addition (S-clock) and that the fallback part of
  the run is admissible for the bound of §6: if every correct validator
  participates by `t`, every correct validator has halted by
  `max(t, GST, D) + ℓ_Q`, with `ℓ_Q = 4Δ + ℓ_fb`.
* `slot_halting`, the form the gate's rely needs — under the caller
  conditions *synchronized participation at tolerance `d`* (once a correct
  validator participates at `u`, every correct validator participates by
  `max(u, GST) + d`): if every correct validator is active by `t`, every
  correct validator has halted by `max(t, GST, D) + 2Δ + d + ℓ_Q`.
* Both bounded claims take `0 ≤ ℓ_fb`, and `slot_halting` also `0 ≤ d`:
  sign conditions on constants, like `0 < Δ`, not premises about runs. The
  claims are generic in the time domain, which may have negative elements
  (`ℤ`), and without them they are false: a fallback consensus whose
  bounded-admissible runs are none meets `BoundedDecision` at every `ℓ`, a
  run that ends on the fast path halts no earlier than `D`, and for
  `ℓ < −4Δ` the bound lies before `D`; a very negative `d` puts the bound of
  slot halting before GST. Both hold where the claims are used: Coda's
  `ℓ_fb = (9k + 5)Δ`, and `d = d_tot = 3Δ` (stage C4,
  [dev/DeclineReport.md](dev/DeclineReport.md), finding F-C4-1).
* `slot_totality`, the form the gate's rely needs — in addition (S-clock),
  and under the caller conditions *no start before `D − Δ`* and *punctual
  activity* (every correct validator is active by `max(GST, D)`): if a
  correct validator has halted at time `t`, every correct validator has
  halted by `max(t, GST) + 3Δ`. (S-clock) is what lets "a decline happens
  at `D` or later", the guard of `decline`, be read on the run's clock.

The termination, halting and accountability claims of Design §5.5 keep
their statements over the changed model.

**Timed claims of the gate**, in rely form (plain Lean over timed runs of
the gate model at `slot := ℕ`; premise: the gate opens a slot as soon as its
condition holds, from GST):

* Boundedness at `B` (a state property);
* Totality — if the caller's completions are total at tolerance `d`
  ((R-tot): for a slot whose openings are synchronized within `d`, the
  completions are synchronized within `d`), the openings of every slot are
  synchronized within `d`, and a slot some correct validator opens is opened
  by all;
* Completion — under (R-tot) and (R-fin) (for a slot `s` whose openings are
  synchronized within `d`, a correct validator that has opened `s` at time
  `u` has completed it by `max(u, T_s + Λ)`), every correct validator has
  opened and completed `s` by `T_s + Λ`;
* Recovery — under (R-tot), (R-fin) and `Δ + Λ ≤ B·τ`, every slot with
  `start(s) ≥ GST + Λ` is opened by every correct validator at `start(s)`.

The gate's runs meet (O-eager) and the gate's (S-clock): the run's clock is
the gate's `now`, and it stops at every slot's starting time. The claims
that need it take, as conditions on the configuration and the constants,
`1 ≤ B`, `0 ≤ d`, `0 ≤ Λ` (Completion also `0 ≤ Δ`, Recovery also `0 ≤ τ`),
starting times that do not decrease, a run that begins no later than
`start(1)`, and a time domain without a last instant (`NoMaxOrder`): without
a later time (O-eager) forces nothing ([dev/GateReport.md](dev/GateReport.md)
§2).

**Composed claims** (the gate, the glue, one Quantum Chorus instance per
slot over Coda; premises: §5, all of them; (R-tot) and (R-fin) are
discharged inside the composition from `slot_totality` and `slot_halting`
at `d = d_tot = 3Δ`):

* `Composed.boundedConcurrency` — at every time a correct validator
  participates in at most `B` instances in which it has not halted, and has
  given the fallback consensus an input in no other instance it has not
  halted in;
* `Composed.totality` — the openings of every slot by correct validators
  are within `d_tot` of one another after GST, and every correct validator
  opens every slot `s` by `T_s + Λ`, so no slot is skipped: the gate's
  Totality and Completion with (R-tot) and (R-fin) discharged; no use of
  the parameter assumption;
* `Composed.liveness` — every slot `s` has its meta-block in every correct
  log, and every correct validator has halted in it, by `T_s + Λ`; no use of
  the parameter assumption;
* `Composed.recovery` — under `Δ + Λ ≤ B·τ`, every slot with
  `start(s) ≥ GST + Λ` is timely in the sense of Section 3 (`sec:model`);
* `Composed.censorship` — under `Δ + Λ ≤ B·τ` and (L-instant) on timely
  slots (a correct proposer proposes when it opens `s`: a theorem, §5.2):
  for every slot with
  `start(s) ≥ GST + Λ` and every correct proposer `p` of it, every correct
  log has `p`'s root at `p` in the entry of `s` by `T_s + Λ`;
* blocks — `system_positional_block_safety`, `block_number_agree`, and
  `Composed.block_censorship`: under the premises of `Composed.censorship`,
  such a slot is a block in every correct log by `T_s + Λ`. There is no
  liveness claim for blocks: a slot every correct validator declines is
  empty by design.

## 4. Why the claims should hold

Sketches. Each becomes a theorem in §9, or the plan has failed at that
stage. Each was read against the rules of §2 for an execution that breaks
it; what that reading found is in the text.

### 4.1 Safety with withheld steps

*The reduction.* Map every execution to one of the paper's Quantum Chorus
by replacing each `decline` of validator `i` by "`i` starts participating"
followed by `i`'s vote. At that moment `i` holds no chunk (it has never
participated, and recording a chunk needs participation), time is at least
`D`, and `i` has sent no vote, so the paper's Step 2 has `i` cast exactly
the vote with every entry `⊥`. Every step open to a validator that has only
declined is a step of a participating validator with the same guard on what
it holds: a fast entry for `⊥`, the path vote, the threshold for `⊥`, the
fast finalization, the two rules of the gadget. So the image is an execution
of the paper's protocol in which some correct validators, after voting, take
only some of the steps their rules enable. The paper's safety arguments are
about what is sent and held and never use that an enabled rule has fired:
the untimed model of `master` forces no step (Design §8, "Eagerness"). So
Agreement, Claim 1 (`clm:qv:gadget`), Speculation, data availability and the
counts of Lemma 6 (`lem:qv:complexity`) carry over. For the model no
simulation proof is needed: no invariant of
[QChorus.lean](../QuantumCadence/QChorus.lean) mentions
`local_participating`, every relaxed guard keeps its conjuncts on held
messages, and `decline` writes the rows `vote` writes with the
right-hand side `vote` has for a validator without chunks. The solver
re-checks every cell.

*The fallback consensus.* A validator that has only declined gives the
fallback consensus no input, and if it halts it gives the input `stop`
before any input. The contract's safety properties hold in every reachable
state "even if some correct validators stop taking part in the primitive,
possibly before inputting" (Step 6 of Section 4.1 (`sec:qv:description`);
Design §4.1), and Coda's `stop` does not require a start. Strong unanimity
and obligation are over the inputs made so far, so the validators that have
not opened the slot do not enter them.

*Where to look for a break, and what is there.* (a) A fast finalization of
the empty meta-block by declined validators against a root decided through
Coda by participants. The fast finalization rests on `2f+1` path votes fast
for `⊥` at `p`; every clean set intersects them in a correct validator whose
fast `⊥` entry is corroborated, so every participant adopts `⊥` for `p`
(the model's `fastq_adopt`), and by obligation Coda decides `⊥` or `ALLSAFE`
at `p`. This is the paper's agreement argument; declining adds no case. (b)
A declined validator that finalizes a non-empty meta-block through the
gadget. `f+1` matching `Finalized` messages contain a correct validator's,
which reports its own finalization; `gadget_backed` covers it whoever the
receiver is. (c) Two votes of one correct validator. `decline` requires that
no vote is sent and `vote` likewise, so `one_vote` holds. (d) A decline, an
opening and a chunk at one instant: §2.2, no property affected.

### 4.2 A validator that is behind finalizes any outcome

A validator that was cut off while the others finalized has declined the
slots it missed. In Cadence such a validator opens each slot when its gate
reaches it and finalizes on the spot from a transferable certificate.
Quantum Cadence has no certificate, and the paper's halting bound counts
from the time the last correct validator *participates*. If a declined
validator could finalize only the empty outcome, it would have to open every
slot it missed to halt in it, at most `B` at a time with `2Δ` for each
batch, and Liveness and Recovery would have no constant.

So `echo_finalize` and `halt` are open to an active validator for every
meta-block. The argument of Claim 2 (`clm:qv:halting`) then applies word for
word with "active" for "participating": a correct validator that halts at
`H` holds `2f+1` matching `Finalized` messages, `f+1` of them from correct
validators, which never abandon them; a correct validator that is active
from `S` holds those `f+1` by `max(S, H, GST) + Δ` and finalizes through the
echo rule; then all `2f+1` correct validators have broadcast `Finalized`,
and each holds `2f+1` by `max(S, H, GST) + 2Δ` and halts. Nothing in it uses
a vote, a path vote or the fallback consensus. This is what gives the gate
its totality without `FinalizedUpTo`: punctual declining (§5) makes every
correct validator active in `s` by `T_s`.

The requirement relaxes one rule of the proposal for Cadence, that an
outcome with a positive entry needs participation. It is relaxed for
finalizing through the gadget and not for voting, for path votes or for any
fallback step, so the bound of `B` and §4.5 are unaffected: both concern
fallback steps only.

*The form the gate uses.* If a correct validator `i` has halted at time
`t`, it was active. If it participated, it opened the slot no earlier than
`D − Δ`, so `D ≤ t + Δ`; if it only declined, `D ≤ t`. Every correct
validator is active by `max(GST, D) ≤ max(t, GST) + Δ`, and halts by
`max(t, GST) + 3Δ`. The run that needs the third `Δ`: `i` and `f` other
correct validators open `s` on time, the Byzantine validators cooperate, the
slot finalizes on the fast path and `i` halts before `D`; the remaining `f`
correct validators have not opened `s` and cannot decline it before `D`. So
`d_tot = 3Δ` in the form "from any halt", and `2Δ` from the later of the
halt and `T_s`.

### 4.3 Every slot is halted in by `T_s + Λ`

Fix a slot `s`; assume the claim and synchronized openings for smaller
slots. Write `T = T_s`.

*Openings are synchronized within `d_tot`.* If a correct validator opens `s`
at time `u`, it has completed every slot `s'` up to `s − B`. By §4.2 every
correct validator halts in each of them by `max(u, GST) + d_tot`; it has
opened each of them by then by induction; so it has completed them and
opens `s`. This is the gate's Totality with (R-tot) discharged.

*Bounded halting once all participate.* Let every correct validator
participate by `t` and write `P = max(t, GST, D)`. If a correct validator
halts by `P + 2Δ + ℓ_fb`, §4.2 gives every halt by `P + 4Δ + ℓ_fb`.
Otherwise no correct validator stops its part in the fallback consensus by
then, and the paper's timeline of Lemma 4 (`lem:qv:termination`) runs from
`P`: every correct validator has voted by `P` (at `D`, or when it declined,
or at once when it participates after `D`), holds every correct vote by
`P + Δ` and sends its path vote (after `D + Δ` every proposer has a fast or
a fallback entry once `2f+1` votes are held), holds every correct path vote
by `P + 2Δ`, accepts their entries (a correct fast entry is corroborated by
`f+1` correct votes, which have arrived), obtains a clean set (the correct
validators' entries form one), adopts (`D + 2Δ ≤ P + 2Δ`) and gives its
input. The fallback consensus decides at every correct validator by
`P + 2Δ + ℓ_fb` (§6); each finalizes and broadcasts `Finalized`; each holds
`2f+1` of them by `P + 3Δ + ℓ_fb` and halts. So `ℓ_Q = 4Δ + ℓ_fb`.

*Case B: no correct validator participates in `s` before `T + 2Δ`.* Every
correct validator has declined `s` by `T` (punctual declining). The `2f+1`
decline votes are held by every correct validator by `T + Δ`. All are `⊥`
at every proposer, so each forms a fast entry for `⊥` for every proposer
and sends its path vote. The path votes are held by `T + 2Δ`; each
validator sees the threshold for `⊥` at every proposer and finalizes the
empty meta-block; the `Finalized` messages are held by `T + 3Δ` and each
halts. Byzantine votes cannot prevent this: the fast entry for `⊥` needs
some `2f+1` votes naming `⊥`, and the correct ones are that many. A validator
that opens the slot at `T + 2Δ` or later changes nothing: every step used is
open to a participant as well.

*Case A: some correct validator participates in `s` at a time
`u < T + 2Δ`.* It opened `s` then, so every correct validator opens `s`, and
participates, by `max(u, GST) + d_tot ≤ T + 2Δ + d_tot`, and by bounded
halting all halt by `T + 2Δ + d_tot + ℓ_Q = T + Λ`.

*The mixed case is real.* Case A cannot be argued away. A participant that
at `D + Δ` holds `2f` correct `⊥` votes and one Byzantine positive vote has
votes from `2f+1` validators and no value named by `2f+1` of them; its rule
fires (L-eager) and it forms a fallback entry. Its path vote carries a
fallback entry, so with the Byzantine validators silent no proposer reaches
`2f+1` fast path votes, and the validators that have only declined can do
nothing more: the slot waits for them to open it. One correct participant is
enough for this, and it can come to give Coda an input alone: the path votes
of the declined validators, fast for `⊥`, are acceptable entries of a clean
set. The slot then ends through Coda once the gate has brought everybody in.

### 4.4 Recovery, Liveness, Censorship resistance

A slot is completed once it is halted in and opened. By induction every
correct validator opens and completes `s` by `T_s + Λ`: opening `s` waits
for its starting time, for the opening of every smaller slot and for the
completion of every slot up to `s − B`, each of which has happened by the
bound of its own slot, and the bound grows with the slot number. The
parameter assumption is not used.

*Recovery.* Every correct validator opens every slot `s` by
`max(start(s), GST + Λ)`, by induction: a slot up to `s − B` is completed by
`max(GST, D_{s−B}) + Λ`, and `D_{s−B} + Λ ≤ start(s)` by `Δ + Λ ≤ B·τ`. So if
`GST + Λ ≤ start(s)`, slot `s` is opened at its starting time by every
correct validator, which with `start(s) ≥ GST` is the paper's definition of a
timely slot (Section 3 (`sec:model`)).

*Liveness.* A meta-block is appended once every smaller slot's is, and the
bound grows with `s`.

*Censorship resistance.* A timely slot satisfies the premise (S-timely) of
Lemma 3 (`lem:qv:censorship`), which then gives the root of every correct
proposer in the finalized meta-block.

### 4.5 The attack the rules are shaped against

Suppose a slot in the backlog had the full protocol at a validator that only
declined it. A Byzantine validator can cast a positive vote for an old slot
at any time. Before GST the adversary delays one correct `⊥` vote. The
receiver then holds `2f` votes for `⊥` and one positive vote, which is what
it would hold if one correct validator had opened the slot on time, and under
the paper's rule it forms a fallback entry at `D + Δ`, accepts, adopts and
starts Coda. It would do so for every slot of the backlog, and the backlog
would turn into as many Coda instances.

Under §2.2 the receiver has no fallback entry for a slot it has not opened,
and it does not need one. Either the missing `⊥` vote arrives and its path
vote is fast for `⊥` everywhere, or a correct validator did open the slot,
in which case the slots up to `s − B` are halted in and the receiver's own
gate reaches `s` within `d_tot` after GST.

What the rules give is a bound on concurrency at all times and a constant
after GST. They do not bound the total before GST: while the adversary
schedules the network it can bring every slot it lets finish onto the
fallback path, at most `B` at a time, by withholding one correct `⊥` vote
from each opener and supplying one Byzantine positive vote. From `GST + Δ` an
opener holds every correct `⊥` vote, so a slot no correct validator opened in
time finalizes empty on the fast path.

The rules do not make a laggard cheaper than it has to be either. A
validator that was cut off while the others finalized non-empty slots halts
in them through the gadget and then has to retrieve their proposals.

### 4.6 Bounded concurrency

When `s` is opened, every slot up to `s − B` is completed, so at most `B`
opened slots are uncompleted, and an uncompleted opened slot is one the
validator has not halted in. `fb_input` needs participation
(`nonpart_no_fallback`), which the glue starts on `open(s)` only, and a
halted validator has stopped its part in the fallback consensus. So the
slots in which a correct validator runs Coda are among its at most `B`
opened, unhalted ones. The number of slots it has declined is not bounded;
what a declined slot can do is.

## 5. The premises

A premise is a property of runs that the protocol's environment guarantees,
stated in the paper's vocabulary; a caller condition is an antecedent of a
claim in rely form, discharged where the caller is composed in. None is
here because a proof was found to need it; (T-bounded) is the exception and
is marked as a finding.

### 5.1 Premises of `master` that are restated

**(N-delivery), for Quantum Chorus.** On `master` a message is owed to a
recipient whose receive action for it is enabled. With the guards of §2.2
that is an active recipient. The premise is restated in a weaker form:

> for every time `τ`, a message of a correct sender, and a correct
> recipient, there is a state of the run whose time lies in
> `[max(τ, GST), max(τ, GST) + Δ]` at which the recipient holds the message,
> or its receive action for it is disabled, or **the recipient does not
> participate and the message is a `Vote` with a positive entry or a
> `PathVote` with an entry that is not fast for `⊥`**.

So a validator that has only declined is owed the votes with every entry
`⊥`, the path votes with every entry fast for `⊥`, and every `Finalized`
message; a participant is owed everything, counted from every time `τ` and
therefore again from the time it starts participating.

*Why the weaker form.* The paper's validator keeps no message that arrives
before it participates and relies on retransmission; bounded memory is a
stated goal. A validator that has only declined reads, in its allowed steps,
nothing but the messages of the empty outcome and `Finalized` messages. An
implementation may therefore drop positive votes and other path votes for a
declined slot and take them in again once it opens the slot. The weaker
premise holds of that implementation and of one that keeps everything; the
enabledness form holds only of the second. No claim of §3 needs more: Empty
termination uses decline votes and all-fast-`⊥` path votes, the gadget uses
`Finalized` messages, and every other step is a participant's. The model
stays wider than both implementations: its receive actions accept any vote
while declined (§8).

**(L-eager), for Quantum Chorus.** Unchanged in statement. The rule actions
are the enumeration of Design §7.1, and `decline` is not among them.
Because "enabled" now holds of `entry_fast`, `pathvote`, `note_fast`,
`fast_finalize`, `echo_finalize` and `halt` for a validator that has only
declined, the premise asks those steps of it too.

**(S-timely), (S-clock), (S-config), (L-instant), (L-finite)**: unchanged.

### 5.2 New premises and caller conditions

| Tag | Statement | Kind, and where it comes from |
|---|---|---|
| (G-eager) | While a handler of the glue is enabled at a correct validator (`on_open`, `on_propose`, `on_deadline`, `on_halt`, `append`), time does not pass beyond `max(now, GST)`. | Premise on runs of the composed system. "Every rule fires as soon as its condition holds"; "Local computation is instantaneous" (Section 4.1 (`sec:qv:description`), Section 3 (`sec:model`)). The same form as (L-eager), over the glue's enumerated labels. |
| (G-decline), punctual declining | For every slot `s` and correct validator: by `max(GST, D_s)` it has opened `s` or declined it. | Premise on runs of the composed system, assumed and stated by its effect. It is what (G-eager) for `on_deadline` and synchronized clocks give in the protocol, but it is not derived from them: `on_deadline` is enabled only once the instance's own clock has reached `D_s` (`deadline_passed`), and the instance's (S-clock) is asked only of a slot a correct validator is already active in, so for an untouched slot nothing in the other premises makes its clock follow the run's. The per-slot claims take it as the caller condition "active by `T_s`". A decline is never before `D_s`: the guard of `decline`. |
| (O-eager), punctual opening | While `open_slot i s` is enabled at a correct validator, time does not pass beyond `max(now, GST)`. | Premise on runs of the gate. Same source as (G-eager). |
| Synchronized participation at tolerance `d` | Once a correct validator participates in the slot at `u`, every correct validator participates by `max(u, GST) + d`. | Caller condition of `slot_halting`. Discharged in the composition from the gate's Totality at `d = d_tot`. |
| No start before `D − Δ` | A correct validator that participates at time `u` has `D ≤ u + Δ`. | Caller condition of `slot_totality`. Discharged from the gate's first condition and `D_s = start(s) + Δ`. |
| Per-slot admissibility | For every slot a correct validator is active in: the instance is stepped infinitely often, the run of its instance meets (N-delivery), (L-eager), (S-clock), (S-config), and its fallback part is admissible for the bound of §6. | Premise on runs of the composed system: the premises of Design §7.1, for each instance. "Active in", not "participates in": a declined instance takes steps. The scheduling condition (`Composed.SlotScheduled`) is a condition on the scheduler, not on the protocol: an instance's run is read at its own steps and is infinite, a `tick` to the run's clock is always enabled, and idle ticks meet it. |
| Proposing at the opening | A correct proposer of `s` calls `propose` when it opens `s`. | Part of the glue's rule `on_open`, and a theorem, not a premise: (G-eager) forces the glue's `on_propose`, which is enabled once the configuration has a root that passes the check (`RootAvailable`, a condition on the configuration like `VectorsExist`). Liveness needs it too: a correct proposer participates only through `propose`, and one that has opened a slot cannot decline it (finding F-X2-1, [dev/ComposedReport.md](dev/ComposedReport.md) §4). |
| (T-bounded) | A view timer of a correct validator that entered its view before GST has expired by `GST + 5Δ`. | Premise on runs of Coda, for the latency constant only. **A finding** (§6). |
| (L-rotation) at a fixed `k` | Every `k` consecutive views contain one with a correct leader, for the `k` that `ℓ_fb` is stated with. | (L-rotation) of Design §7.1 with its window named; round-robin among `n` validators of which at most `f` are Byzantine gives `k = f+1` (Design §7.1 names the looser `k = n`). |

Configuration of the composed claims: `n = 3f+1`; starting times `τ` apart
(`0 ≤ τ`; at `τ = 0` no run meets (G-decline), so the claims are vacuous
there), `D_s = start(s) + Δ`; the run begins no later than `start(1)`; the gate `B`
slots wide; a proposer assignment per slot; for Recovery and Censorship
resistance `Δ + Λ ≤ B·τ`.

Synchronized declining, a caller condition of the Cadence formalization, has
no counterpart: `slot_totality` uses punctual activity by the clock, which
(G-decline) gives directly.

## 6. The fallback-latency constant

**What exists.** `FallbackConsensusTemporal`
([Interfaces.lean](../QuantumCadence/Interfaces.lean)) has `termination`
(eventual) and `unanimous_fast`. Coda's own theorem `Coda.termination`
([Coda/Termination.lean](../QuantumCadence/Coda/Termination.lean), Design
§7.2) bounds the decision by `τ(V*) + 5Δ`, where `V*` is the first view above
view 1 that no correct validator enters before `T₀` and whose leader is
correct, under "no correct validator ever stops". Neither is a constant: how
long after `T₀` the view `V*` is entered depends on the run.

**What the composed claims need.** A bound from the time of the last input,
with the condition on stopping restricted to the interval the bound covers:
in Quantum Chorus validators do stop (they halt), and §4.3 uses the bound
only in the case in which nobody has halted yet.

**The fields.** `FallbackConsensusTemporal` gains three fields and one
law. The statement is a definition of its own, so that a consumer can take
it as a hypothesis before the class has the field (§9, C4 and K):

```
/-- Bounded decision: in a run admissible for the bound, if every correct
party has input by `t ≥ GST` and none has stopped by `t + ℓ`, every correct
party has decided by `t + ℓ`. -/
def FallbackConsensusSafety.BoundedDecision
    (S : FallbackConsensusSafety party proposer entry mb state byz)
    (Adm : TimedRun state time S.init S.trans → Prop) (ℓ : time) : Prop :=
  ∀ r, Adm r → ∀ t, TotalOrder.le r.gst t →
    (∀ p, ¬ byz p → r.byTime t (fun st => ∃ x, S.hasInput st p x)) →
    (∀ p, ¬ byz p → ∀ n, TotalOrder.le (r.clk n) (t + ℓ) → ¬ S.stopped (r.at' n) p) →
    ∀ p, ¬ byz p → r.byTime (t + ℓ) (fun st => ∃ y, S.decided st p y)

class FallbackConsensusTemporal … where
  Admissible : …            -- as now
  termination : …           -- as now
  unanimous_fast : …        -- as now
  /-- The latency constant `ℓ_fb`. -/
  ℓ : time
  /-- The runs under which the bound is promised. -/
  BoundedAdmissible : TimedRun state time S.init S.trans → Prop
  boundedAdmissible_admissible : ∀ r, BoundedAdmissible r → Admissible r
  bounded_decision : S.BoundedDecision BoundedAdmissible ℓ
```

This follows the rules for contracts: the fields are temporal and are in the
temporal class; no existing field changes, so nothing is weakened; the
instance for Coda is built from a theorem, and the join stays
`{ safetyInstance, temporalInstance with }`. A second admissibility
predicate is needed, and not a stronger `Admissible`, because the bound
takes two things Coda's termination does not: a rotation window that is
named, since the constant contains it, and (T-bounded). Strengthening
`Admissible` would weaken `termination` and `unanimous_fast` for every
consumer.

**The finding: Coda has no latency constant under (T-punctual) as it
stands.** (T-punctual) asks of a view entered before GST only that its timer
expires at some time (Design §7.1). A run that meets every premise of
`Coda.termination`: every correct validator has started and entered a view
`V` with a Byzantine leader before GST; the leader proposes nothing; the
timers of `V`, started before GST, expire at an arbitrarily late time. No
correct validator sends a `Vote2` or passes the view-change gate (Algorithm
2, line 47 (`ln:rule_view_change_gate`)) before its timer expires, so
nothing happens until then. The decision comes, as the theorem says, and
arbitrarily late after GST.

The premise that closes it:

> **(T-bounded).** If a correct validator enters a view at a time before
> GST, the timer of that view has expired by `GST + 5Δ`.

It follows from "drift-free clocks after GST" (Section 5.1
(`sec:coda:description`)) if a timer that is running at GST shows a
non-negative elapsed time then, which the paper does not say and Design §7.1
does not assume. It is a premise about the environment's clocks in the
paper's vocabulary. Because a proof needs it, it is recorded as a finding
about the paper before it is used: the paper's expectation of a constant
grace period (Section 3 (`sec:model`), Section 6 (`sec:conductor`)) rests on
it. Composed claims that do not need a constant, the eventual forms, do not
take it.

**What Coda has to prove, and from what.** With every correct validator
started by `T₀ ≥ GST`, no stop by `T₀ + ℓ`, and `M` the greatest view a
correct validator has entered by `T₀`:

1. *The view in progress ends by `T₀ + 9Δ`.* The `f+1` correct echoes of
   view `M − 1` behind the first entry into `M` are alive, so by Claim 15
   (`clm:coda:prompt_entry`)'s argument every correct validator is in `M` by
   `T₀ + 2Δ`. Its timer of `M` has expired by `T₀ + 7Δ`: by `GST + 5Δ` if it
   entered before GST, by (T-bounded), and `5Δ` after the entry otherwise.
   So every correct validator has sent its `Vote2` of `M` by then, holds and
   has accepted all of them by `T₀ + 8Δ`, echoes, and enters `M + 1` by
   `T₀ + 9Δ`. This is Steps 1 to 3 of the proof of Claim 13
   (`clm:coda:all_enter`) with times.
2. *Every later view lasts at most `9Δ`:* `τ(V+1) ≤ τ(V) + 9Δ` for
   `τ(V) ≥ T₀`, by the same steps with (T-punctual).
3. *`V*` is among `M, …, M + k`,* by (L-rotation) at `k`. So
   `τ(V*) ≤ T₀ + 9k·Δ`, and by Lemma 12 (`lem:coda:termination`)'s Steps 1
   to 3 every correct validator decides by `τ(V*) + 5Δ`.

That gives `ℓ_fb = (9k + 5)·Δ`; the theorem fixes the number. The existing
library has what the third step and the last `5Δ` use (`exists_vstar`,
`prompt_entry`, `view_floor`, `good_view_decides`) and has the view change
only in eventual form (`all_enter`, through the `Stuck` lemmas of
[Coda/Liveness/ViewChange.lean](../QuantumCadence/Coda/Liveness/ViewChange.lean)).
New work: the timed view change of steps 1 and 2, and the hypothesis "no
correct validator ever stops" restricted to a horizon throughout the lemmas
used. The second is a change to the hypotheses of the liveness library
(each lemma that takes `hnostop` for every index takes it for the indices up
to a time), not a new argument; an alternative, cutting a run at the horizon
and continuing it admissibly without stops, needs a run-extension lemma the
library does not have. The derivation is plausible and is the largest single
item of the plan.

**If the constant is not available** (the owner rejects (T-bounded), or
stage K fails): the per-slot and composed claims are stated over the
hypothesis `BoundedDecision` for the fallback consensus, undischarged for
Coda. What the auditor loses: one more named assumption to believe, about
the fallback consensus as a whole and not about the environment, in every
claim with a constant (Bounded halting, Liveness by `T_s + Λ`, Recovery,
Censorship resistance). What stays unconditional: system safety, bounded
concurrency, Halting totality, Empty termination, and the eventual form of
Liveness for slots in which every correct validator comes to participate,
from `Coda.termination`.

## 7. The chain certificate

The paper's `FinalizedUpTo` message names a point of "a single chain that
lists the finalized meta-blocks in slot order", with a hash over the chain;
`f+1` such messages let a validator fetch the chain and finalize, `2f+1` let
it halt. A chain certificate that a third party can check is not specified.

**What the formalization says.** Nothing is modelled beyond the per-slot
`Finalized` messages. The chain is a validator's log (§2.3): the finalized
meta-blocks in slot order, with no gap; its blocks are the non-empty
entries. Three statements carry what a certificate is for:

* `halted_holds_quorum` (§3.1): a correct validator that has halted in a
  slot holds `Finalized` messages for its meta-block from `2f+1` validators.
  Each is signed (Design §3.3: a receipt row attributed to `s` is a message
  signed by `s`). This local collection is the light-weight certificate: one
  per slot, `2f+1` signatures, held by every correct validator that has
  completed the slot.
* `finalized_quorum_sound` (plain Lean over reachable states): if for a
  set of `2f+1` validators every correct member has sent `Finalized x`, then
  every meta-block a correct validator finalizes in the slot is `x`. So such
  a collection determines the slot's outcome whoever holds it. `f+1` are
  enough for this; `2f+1` are what a halted validator has.
* Cumulative and range forms are counted per slot: a message that stands for
  its sender's `Finalized` messages of several slots (the empty ones of a
  range, §2.4, or a prefix of the chain) is, in the model, those per-slot
  messages.

**What is left to an implementation.** That a cumulative message determines
one meta-block per covered slot: a hash over the chain binds it, by collision
resistance, which is not modelled. Fetching the chain and the proposals
behind its roots: the retrieval mechanism, outside the protocol. That a
collection of signatures convinces a party outside the validator set:
signature verification and the validator set of the slot, neither modelled.
How large a certificate is and how it is compressed. The formalization
claims none of these.

## 8. Where the model is wider than the protocol, and what is not modelled

Rows for Design §8, added by the stages named in §9.

| Place | Protocol (§2) | Model | Why it is sound |
|---|---|---|---|
| When a validator declines | at the deadline, if the slot is not opened | `decline` is enabled at any time from `D` on, for a validator that does not participate | more behaviours; the timed claims assume (G-decline) |
| What a declined validator takes in | the messages its allowed steps read | every `Vote`, `PathVote` and `Finalized` message | more behaviours; every step that reads a positive vote or a fallback entry requires participation, apart from the corroboration of a fast `⊥` entry, which reads `⊥` entries only; the timed claims owe a declined validator the messages of the empty outcome only (§5.1) |
| Opening a slot one has halted in | participate and complete in one step | `participate` and the glue's `on_halt` are two steps; the halted instance takes none in between | no handler is enabled for a halted validator |
| A decline and an opening at the instant `D` | one or the other | both, in either order allowed by the guards | §2.2 |
| A proposer that opens late | has nothing to propose | `propose` with any good root, after the deadline | its chunks are recorded by nobody |
| The gate's opening | at the first time the three conditions hold | `open_slot` is enabled from then on | the timed claims assume (O-eager) |
| Range messages | one signature for several slots | the per-slot messages | §2.4: an encoding; the batching lemma |

Not modelled:

* **Local work.** `K` slots of a backlog are opened and completed in `K`
  steps at one instant. The constants count message delays.
* **Memory for declined slots.** A validator's own decline votes cost one
  interval per range. What it must keep for a declined slot it has not
  halted in is what its allowed steps read: votes with every entry `⊥`,
  path votes fast for `⊥`, and `Finalized` messages, one per sender each.
  For a backlog that is itself unbounded this is unbounded unless senders'
  ranges are kept as intervals; a rule for that (how often a range may
  replace its predecessor under retransmission) is an implementation
  matter, and the batching lemma would have to be redone for it.
* **Retransmission.** The models have sent rows that stay and receive
  actions that can fire at any time (Design §3.3). The cadence of
  retransmitting a range, and that the slots of a superseded range stay
  covered, are below that.
* **When a slot's broadcasts end.** Open in the paper; the gate gives the
  natural point (every correct validator has completed the slot), and
  nothing here states or uses it.
* **Crash recovery of the new state.** A decline is a signed vote and is in
  persistent memory like any vote; the gate's rows and `local_declined` must
  be persistent too. The Quantum Chorus model has no crash action (Design
  §3.4), and the gate and the glue get none: every row of theirs is
  persistent.
* **Retrieval of proposals** for a slot a validator halted in without
  opening it: the paper's mechanism, outside the protocol.
* **Execution**, which sees blocks only.

## 9. The formalization plan

Each stage is one branch stacked on the one before it and one draft pull
request, keeps the whole build green and every pin exact
(`[propext, Classical.choice, Quot.sound]`), and keeps its own pins in its
own files. The index page, [Status.md](Status.md), [Design.md](Design.md),
[Premises.md](Premises.md), the README and the guide are changed in X4. CI
builds the guide and the model explorer on every pull request, so a stage
that changes or adds a model file runs `scripts/container.sh guide` and
makes the smallest change that keeps it building (a new action in
`scripts/explorer.py`, a new construct in `scripts/locality.py`); content
is X4's. Statements come before proofs: every claim and premise below is a
named `Prop`-valued definition with a doc comment, written first.

File names are under `QuantumCadence/`. Names that exist in the Cadence
formalization are kept where the content is the same.

### Track O — the gate (small model, light builds)

| Stage | Content, files, results | Done when |
|---|---|---|
| O1 | `SlotInterfaces.lean`: `OrchestratorSafety` (ported, over `byz : validator → Prop`; fields `complete`, `opened`, `completed`, `clock`, `start_time`, frames, `integrity_timing`, `monotonicity`, `no_skip`). `Gate.lean`: the model of §2.1, with rows named by Design §3.1 and the properties `opened_prefix_closed`, `opened_after_start`, `gate_completed`. `Gate/Proofs/*`, `Gate/Certify.lean`, `Gate/Compose.lean`: `Gate.orchestratorSafety` through `#gen_composition`. Kept out of [Interfaces.lean](../QuantumCadence/Interfaces.lean), which both model families import. | sweep green, `#veil_status Gate` pinned `n/n`, the locality check passes on `Gate.lean`, the instance's axioms pinned |
| O2 | `SlotInterfaces.lean`: `OpeningsSyncWithin`, `CompletionsSyncWithin`, `CallerTotality`, `CallerFinalization`, `OrchestratorTemporal`, `Orchestrator`. `Gate/Schedule.lean` (the premise (O-eager), labels enumerated), `Gate/Induction.lean`, `Gate/Boundedness.lean`, `Gate/EagerRun.lean`, `Gate/Temporal.lean`, `Gate/Witness.lean`. Results at `slot := ℕ`, generic in the tolerance `d` and in `Λ`: `Gate.boundedness`, `Gate.totality`, `Gate.completion`, `Gate.recovery`; `Gate.gateTemporal`, `Gate.gateFull` with its `_toSafety` `rfl` lemma; a run meeting the premises and both relies. | the four claims are theorems; the witness exists |

### Track C — Quantum Chorus (the proof family re-solves cold at C2)

| Stage | Content, files, results | Done when |
|---|---|---|
| C2 | [QChorus.lean](../QuantumCadence/QChorus.lean): the row `local_declined`, the action `decline`, the guards of §2.2, the action tag, the state properties of §3.1 with the invariants they need (for `exclusion_if_unvoted` the `⊥` counterparts of `incl_efast`, `incl_efb`, `incl_adopt`, `incl_input`), `sat trace`s for a decline followed by an empty fast finalization, for a halt while only declined with a non-empty meta-block, and for a decline followed by `participate` and a fallback entry. `QChorus/Proofs/Decline.lean`; the certificate's pin. [QChorus/Schedule.lean](../QuantumCadence/QChorus/Schedule.lean): `Declined`, `Active`, `ActiveBy`, the label functions; `decline` in neither `IsRule` nor `IsReception`; `eager_fires_once` re-proven. The liveness files, the witnesses, [System.lean](../QuantumCadence/System.lean) and its family follow the labels with their statements unchanged, under (N-delivery) as on `master`. `scripts/locality.py`, `scripts/explorer.py`. If `exclusion_if_unvoted` or `halted_holds_quorum` does not close within the budget, it moves to C3 as a plain-Lean theorem and the stage says so. | every cell green cold (`veil.cache.proofs false` once), pins updated, mutation tests still fail as pinned, every theorem of `master` keeps its statement |
| C3 | `QChorus/Schedule.lean`: (N-delivery) in the form of §5.1. [QChorus/Claims.lean](../QuantumCadence/QChorus/Claims.lean): `FinalizeAfterHaltClaim` and `HaltingBoundClaim` with `ActiveBy` (the latter is `halting_totality`), `EmptyTerminationClaim`, `SlotTotalityClaim`. Proofs in `QChorus/Liveness/Halting.lean` and a new `QChorus/Liveness/Empty.lean`; `QChorus.finalize_after_halt`, `QChorus.halting_totality`, `QChorus.empty_termination`, `QChorus.slot_totality`. Witnesses: a run in which every correct validator declines and the slot ends empty; a run in which a validator halts while only declined. | the theorems, their pins, the two witnesses; every claim of `master` re-proven under the weaker (N-delivery) |
| C4 | [Interfaces.lean](../QuantumCadence/Interfaces.lean): the definition `BoundedDecision` of §6 (no class field yet). `QChorus/Schedule.lean`: `FbBoundedAdmissible`. `QChorus/Claims.lean`: `BoundedHaltingClaim`, `SlotHaltingClaim`, over any fallback consensus with a hypothesis `BoundedDecision`. `QChorus/Liveness/Bounded.lean`: `QChorus.bounded_halting`, `QChorus.slot_halting`. A witness for each, with a validator that declines and then participates if it comes at reasonable cost. | the theorems with the constants they prove, reported against §3; the witnesses |
| K | Coda's constant. [Coda/Schedule.lean](../QuantumCadence/Coda/Schedule.lean): `TimerBounded` ((T-bounded)), `BoundedAdmissible k`, `BoundedDecisionClaim`. `Coda/Liveness/Timed.lean` (the timed view change: `view_ends_by`, `first_view_ends_by`, `vstar_by`), the horizon form of "no stop" in the lemmas used, `Coda/Latency.lean`: `Coda.bounded_decision`. Then the class fields of §6 in `Interfaces.lean`, Coda's instance in [Coda/Temporal.lean](../QuantumCadence/Coda/Temporal.lean) with `k` a parameter, the ideal fallback's instance ([IdealFallback.lean](../QuantumCadence/IdealFallback.lean)), and a witness: an admissible run with a view entered before GST in which the antecedents hold. The proof work needs only §6 and starts from this stage's branch point; the class fields go in on top of C4. | `Coda.bounded_decision` proven with its constant; the instance built from it; the finding recorded for X4; or the stage reports that the bound is not provable as stated |

### Track X — integration

| Stage | Content, files, results | Needs |
|---|---|---|
| X1 | `SlotInterfaces.lean`: `SlotConsensusSafety` (inputs `participate`, `propose`, `decline`; records `participating`, `declined`, `proposed`; outputs `finalized`, `halted`; `deadline_passed`; `tag`; frames; `agreement`, `finalize_once`; no `abandon`, no hiding fields). `QChorus/Compose.lean`: `QChorus.slotConsensusSafety` for every fallback consensus. `Glue.lean`, `Glue/Proofs/*`, `Glue/Certify.lean`: the model of §2.3 with `log_agreement`, `log_gapless`, `bounded_concurrency_interval`. `Composed/System.lean`: the glue at the gate, Quantum Chorus and Coda, with `system_positional_log_safety`, `system_log_gapless`, `bounded_concurrency_state`, no contract hypothesis. `scripts/locality.py`: the contract tables for the new classes. | O2, C2 |
| X2 | `SlotInterfaces.lean`: `SlotConsensusTemporal` with the constants and `slot_totality`, `slot_halting` as fields; Quantum Chorus's instance from C3, C4 and K. `Composed/Schedule.lean`: the premises of §5.2 as definitions. `Composed/Relies.lean`: `Composed.caller_totality`, `Composed.caller_finalization`. `Composed/Liveness.lean`: `Composed.liveness`, `Composed.recovery`. `Composed/Concurrency.lean`: `Composed.boundedConcurrency`. `Composed/Censorship.lean`: `Composed.censorship`. | C4, K, X1 |
| X3 | `Composed/Witness.lean` and `Composed/Witness/*`: one instance and one run of the composed system meeting every premise of X2 at once, `Composed.Witness.premises_satisfiable`. A regular run (every slot opened on time, GST at the start) is the exit criterion; a run with a stall before GST, in which correct validators decline, if it comes at reasonable cost, and otherwise recorded as open with what it needs. | X2 |
| X5 | `Batching.lean`: the batching lemma over timed relations, `Batching.batching`, `Batching.encodes_of_extending`. `Composed/Batching.lean`: `Composed.decline_window`, `Composed.decline_votes_delivered`. `Blocks.lean`: `IsBlock`, `blocks`, `system_positional_block_safety`, `block_number_agree`, and the run forms over two times. `Composed/Blocks.lean`: `Composed.block_censorship`. `QChorus/Certificate.lean`: `QChorus.finalized_quorum_sound` (§7). | X1 (the censorship part: X2) |
| X4 | The index page's rows and pins; Status (findings: (T-bounded), and whatever the stages report); Design §0, §2, §3.1, §4.2, §5.2 to §5.5, §7.1, §7.2, §8 folded in from this document; Premises; README; the guide's claims box, the chapters that quote the models, and "What is not proven, and what was found"; the explorer's `MODELS` table and `explorerPage` for `Gate.lean` and `Glue.lean`. | X3, X5 |

**Readings that are not the author's.** After O2 and C4, and after X5: a
separate session reads the theorem statements against §3 and tries to break
§4.1, §4.3 and §4.5 under the rules as the models state them. The
readings after C4 and after X3 and X4 are
[dev/ReadingAfterC4.md](dev/ReadingAfterC4.md) and
[dev/ReadingFinal.md](dev/ReadingFinal.md), each with what was done with
its points.

**Witnesses beyond the exit criteria.** Stages W1–W4 add runs that put the
new rules to work, each meeting every premise of the claims applied to it:
a composed run with a stall before GST in which correct validators decline
([dev/StallWitnessReport.md](dev/StallWitnessReport.md)); the mixed case
of §4.3 with Coda running, also with Coda's view entered before GST
([dev/MixedWitnessReport.md](dev/MixedWitnessReport.md)); declining over
time, the third `Δ` of §4.2 and a validator behind
([dev/TimedDeclineWitnessReport.md](dev/TimedDeclineWitnessReport.md));
a gate run with a blocking width and a laggard
([dev/GateWitnessReport.md](dev/GateWitnessReport.md)). Stages R1–R5 add
more: a composed run with a stall over the gate's full width, three
declined slots and the backlog opened at GST
([dev/BacklogWitnessReport.md](dev/BacklogWitnessReport.md)); a mixed slot
inside the composed system, with Coda receiving inputs and deciding
([dev/ComposedMixedWitnessReport.md](dev/ComposedMixedWitnessReport.md));
Coda alone with view changes and a Byzantine-led view
([dev/ViewChangeWitnessReport.md](dev/ViewChangeWitnessReport.md));
`NoEarlyStart` as a real condition, a Byzantine positive vote in a
declined slot, a late participant that receives a chunk, and the theorem
that in a timely slot nobody declines
([dev/ExtraWitnessReport.md](dev/ExtraWitnessReport.md)); a composed run
with a Byzantine validator whose messages are received and counted
([dev/ByzWitnessReport.md](dev/ByzWitnessReport.md)).

**What can run in parallel.** O1 and O2 beside C2 to C4: they touch disjoint
files until X1, with one exception, `scripts/locality.py`, where O1 and C2
each add a few lines. K's proof work beside everything: it touches only
Coda's files until it adds the class fields. X5's batching and certificate
parts beside X2. Each concurrent build has its own volume
([CLAUDE.md](../CLAUDE.md), "Build"); C2 re-solves the Quantum Chorus family
cold, and an edit to `Interfaces.lean` (C4, K) re-checks both families from
the proof cache.

**Where the risk is.** K (a timed view-change proof and a change of
hypotheses through Coda's liveness library, on a new premise). C2's cold
re-solve with five new properties and four new invariants. X2's
instantiation of one Quantum Chorus configuration per slot over one clock.

## 10. Choices taken as defaults, and open questions

Every stage has run: each default below is fixed in the models as stated,
and changing one now means changing the model and its proofs.

| | Choice | Fixed at |
|---|---|---|
| D1 | A slot is completed when it is opened and halted in; the gate model keeps "opened" in the guard of completing, which for the gate's rule is the same as "halted" (§2.1). | O1 |
| D2 | The guard table of §2.2. A declined validator's fast steps are for `⊥` only; the gadget is open to it for every meta-block; `speculate` needs participation; the restrictions on `pathvote` and `fast_finalize` are written in the guards although they follow. | C2 |
| D3 | (N-delivery) in the weaker form of §5.1; the model's receive actions accept every message while declined. | C3 |
| D4 | No `FinalizedUpTo` and no chain certificate in the model; totality for a validator that is behind is the halting gadget while active (§4.2, §7). | C2, X5 |
| D5 | `d_tot = 3Δ` in the form the ported gate uses ("from any completion"), and so `Λ = 9Δ + ℓ_fb`. A rely that counts from the later of the halt and `T_s` would give `2Δ` and `Λ = 8Δ + ℓ_fb` at the price of a gate proof that is no longer the ported one. | O2, X2 |
| D6 | `ℓ_fb` is a field of `FallbackConsensusTemporal` with its own admissibility, proven for Coda in stage K under (T-bounded) and (L-rotation) at a named `k` (§6). | C4, K |
| D7 | The glue appends on finalization and completes on halting; a proposer opens through `propose`; there is no `abandon` (§2.3). | X1 |
| D8 | A range message signs its type tag and the range and counts for a slot only inside the range (§2.4). The model is unaffected. | X5 |
| D9 | Blocks are defined on finalized entries (§2.5). | X5 |
| D10 | The fallback timeline of a validator that participates late is the paper's: the guards on `D + Δ` and `D + 2Δ` are relative to the deadline, so a late opener finds them passed. | C4 |

Open questions for the owner:

1. **(T-bounded).** Is "a view timer running at GST expires by `GST + 5Δ`" a
   premise the paper's model is meant to give? Without it Coda has no
   latency constant for an instance started before GST, and Liveness,
   Recovery and Censorship resistance have no constant (§6). It is also a
   finding about the paper's expected grace period.
2. **The constant's dependence on `k`.** `ℓ_fb = (9k + 5)·Δ` with `k = f+1`
   under round-robin, so `Λ` and the lower bound on `B` grow with `f`.
   Acceptable as the stated bound, or is a rotation assumption with a small
   `k` wanted for the headline?
3. **(N-delivery) weakened** (D3): is covering an implementation that drops
   positive votes for declined slots worth one more disjunct in a premise
   every auditor reads?
4. **Finalizing a non-empty slot without opening it** (§4.2) leaves a
   validator with roots whose proposals it has to retrieve. Is relying on the
   paper's retrieval mechanism for a backlog acceptable, or should the gate
   wait for the data?
5. **`d_tot`** (D5): `3Δ` with the ported gate proof, or the deadline-aware
   rely for `2Δ`?
6. **A composed run with a stall** (X3): the regular run shows the premises
   satisfiable; a run in which validators decline exercises the new rules at
   the level of the system and is expensive. Required, or recorded as open?
   *State:* both are built. The regular run is
   `Composed.Witness.premises_satisfiable`; the run with a stall is
   `Composed.Witness.Stall.premises_satisfiable`, in its smallest shape: GST
   2, the clock passes slot 0's start with its opening enabled, every
   correct validator declines slot 0 before GST and is opened by the gate
   afterwards ([dev/StallWitnessReport.md](dev/StallWitnessReport.md)). A
   stall over the gate's width is built as well,
   `Composed.Witness.Backlog.premises_satisfiable`: GST 36, the gate blocks
   slot 33 with `B = 33` unhalted slots, slots 33–35 are declined, and the
   backlog is opened and completed at GST
   ([dev/BacklogWitnessReport.md](dev/BacklogWitnessReport.md)).
   [Status.md](Status.md) has what the runs still do not exercise.
7. **The scope statement.** Answered in [Design.md](Design.md) §0: on this
   branch the formalization corresponds to the paper's one-slot protocol,
   with Algorithm 1 extended by `decline`, and to this document for
   everything above one slot; the gate replaces Section 6
   (`sec:conductor`)'s outline and is not it. For the owner to confirm.
8. **Negative votes as evidence** (§2.2): outside timely slots a correct
   validator's `⊥` vote no longer says that its chunk was late. Lemma 7
   (`lem:qv:acc-half`) is stated for timely slots; is any use of negative
   votes outside them planned?
9. **When a slot's broadcasts end** stays open, as in the paper (§8).
