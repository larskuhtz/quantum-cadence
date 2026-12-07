import QuantumCadence.QChorus.Schedule

/-! # QChorus.Claims — the timed claims of Quantum Chorus, stated

The timed lemmas of Section 4 (`sec:protocol`) as `Prop`-valued definitions,
apart from any proof ([Design.md](../../docs/Design.md) §5.5). Each states
what the paper's lemma says, over a timed run of the model
([QChorus.lean](../QChorus.lean)), with exactly the premises of
[Schedule.lean](Schedule.lean) that the paper's proof in Appendix A
(`app:slot`) uses, and nothing is asserted here: a claim becomes a result
when a theorem proves it.

| Claim | Paper |
|---|---|
| `ProposalInclusionClaim` | Lemma 3 (`lem:qv:censorship`) |
| `FinalizeAfterHaltClaim` | Claim 2 (`clm:qv:halting`), with "active" for "participating" |
| `TerminationClaim` | Lemma 4 (`lem:qv:termination`) |
| `HaltingClaim` (`EventualHaltingClaim`, `HaltingByClaim`) | Lemma 5 (`lem:qv:eventualhalting`) |
| `HaltingBoundClaim` | Section 4.1 (`sec:qv:description`), "On halting" |
| `HaltingTotalityClaim` | the same, with "active" for "participating" |
| `EmptyTerminationClaim` | none: [FixedSchedule.md](../../docs/FixedSchedule.md) §3.1, §4.3 |
| `SlotTotalityClaim` | none: [FixedSchedule.md](../../docs/FixedSchedule.md) §3.1, §4.2 |
| `BoundedHaltingClaim` | none: [FixedSchedule.md](../../docs/FixedSchedule.md) §3.1, §4.3 |
| `SlotHaltingClaim` | none: [FixedSchedule.md](../../docs/FixedSchedule.md) §3.1, §4.3 |
| `BoundedHaltingTemporalClaim`, `SlotHaltingTemporalClaim` | the same, over the contract's latency constant |
| `AccountabilityHalfClaim` | Lemma 7 (`lem:qv:acc-half`) |
| `AccountabilityFClaim` | Lemma 8 (`lem:qv:acc-f`) |
| `EagerFiresOnceClaim` | none: what (L-eager) needs of the model |

## How to read a claim

A claim is an implication. Its hypotheses come in three groups, in this
order: **conditions on the configuration** (`0 < Δ`; finitely many validators;
`CorrectQuorumExists`, `VectorsExist`, `FbAcceptsInputs`,
`SConfig`, and for Lemma 7 `QuorumCounts` and `FewFaults`), then **for every
timed run**, the **premises on the run** (`NDelivery`, `LEager`, `LInstant`,
`SClock`, `STimely`, `FbAdmissible`, `FbBoundedAdmissible`) and, for a claim
in rely form, the **caller conditions** (`NoEarlyStart`, `PunctualActivity`,
`SyncParticipationWithin`), then the lemma's own antecedent. The
conclusion is the lemma's. Each named condition is stated in [Schedule.lean](Schedule.lean),
except `QuorumCounts`, which is stated in
[QuorumCounts.lean](../QuorumCounts.lean). (L-finite) is in no list: every run satisfies it
(`QChorus.lFinite`).

`0 < Δ` — "the known `Δ`" is a positive bound on message delays — heads every
claim that turns (L-eager) into progress. (L-eager) says that time does not
pass while a rule is enabled, and a rule fires because time must pass
eventually; that needs a time without a last instant, which `0 < Δ` gives
(`t < t + Δ`). At a time domain with a greatest instant a run could rest
there forever with a rule enabled.

The claims are generic over the fallback consensus: any implementation of
`FallbackConsensusSafety`, and, where a claim uses its timed properties, any
`FallbackConsensusTemporal` instance `T` over it, at the same `Δ`. The
bounded claims take instead the hypothesis that the fallback consensus
decides within a constant (`FallbackConsensusSafety.BoundedDecision`). Lemma 8
(`lem:qv:acc-f`) speaks of Coda; its claim here uses only the contract's
`unanimous_fast`, which Coda is to meet. -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed

section Claims

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-! ## Evidence of misbehaviour

What the accountability lemmas promise that correct validators hold. A row
`rcv_* j s …` of a correct validator `j` attributed to `s` is a message
signed by `s` (Design §3.3); the rows are never erased, so "at some point of
the run" is "from then on". -/

variable {th : QTheory}

/-- Correct validators hold two chunks of proposer `p` under different roots:
"two `Chunk` messages signed by `p_j` that carry different roots" (Lemma 7
(`lem:qv:acc-half`), item (1)). -/
def ConflictingChunks (r : QRun th) (p : proposer) : Prop :=
  ∃ n j k v v', Correct j ∧ Correct k ∧
    HoldsChunk (r.at' n) j p v ∧ HoldsChunk (r.at' n) k p v' ∧ v ≠ v'

/-- A correct validator holds a chunk of proposer `p`: "a `Chunk` message
signed by `p_j`" (Lemma 7 (`lem:qv:acc-half`), item (2)). -/
def ChunkHeld (r : QRun th) (p : proposer) : Prop :=
  ∃ n j v, Correct j ∧ HoldsChunk (r.at' n) j p v

/-- At least `k` validators each have a `Vote` negative at proposer `p` held
by some correct validator: "at least `k` `Vote` messages, from different
validators, whose entry for `p_j` is negative" (Lemma 7
(`lem:qv:acc-half`), item (2), at `k = ⌊f/2⌋ + 1`). -/
def NegativeVotesHeld (r : QRun th) (p : proposer) (k : Nat) : Prop :=
  ∃ W : Finset node, k ≤ W.card ∧
    ∀ w ∈ W, ∃ n j e, Correct j ∧ HoldsVote (r.at' n) j w e ∧ th.vent e p = th.bot

/-- A correct validator holds path votes from a supermajority whose entries
for proposer `p` are fallback entries: "some correct validator holds `2f+1`
`PathVote` messages, from different validators, whose entry for `p_j` is a
fallback entry" (Lemma 8 (`lem:qv:acc-f`)). -/
def FallbackPathVotesHeld (r : QRun th) (p : proposer) : Prop :=
  ∃ n i q, Correct i ∧ nset.supermajority q ∧
    ∀ s, nset.member s q = true → ∃ F, HoldsPathVote (r.at' n) i s F ∧ th.pfast F p = false

/-- Two correct validators hold two votes of one validator whose entries for
proposer `p` differ: "two correct validators together hold two `Vote`
messages signed by the same validator whose entries for `p_j` differ" (Lemma
8 (`lem:qv:acc-f`)). The two validators may be the same. -/
def VoteEquivocation (r : QRun th) (p : proposer) : Prop :=
  ∃ n j j' w e e', Correct j ∧ Correct j' ∧
    HoldsVote (r.at' n) j w e ∧ HoldsVote (r.at' n) j' w e' ∧ th.vent e p ≠ th.vent e' p

/-! ## Proposal inclusion -/

/-- **Proposal inclusion** (Lemma 3 (`lem:qv:censorship`)) — "Quantum Chorus
satisfies proposal inclusion: if the slot is timely, the finalized block
contains the proposals of all correct proposers."

If the slot is timely, then every correct proposer `p` has sent its chunks,
to every validator, under one root `v` (a root, not `⊥`), and every
meta-block a correct validator finalizes has the entry `v` for `p`.

Premises: `0 < Δ`, without which a correct validator of a timely slot
could decline at `D` and vote `⊥` ([FixedSchedule.md](../../docs/FixedSchedule.md)
§2.2); (S-timely); (S-clock), for the guards `now ≤ D` of chunk reception
and `D ≤ now` of the vote and of `decline`; (L-instant), whose chunk delivery comes
before the vote cast at `D` (it carries the delivery step, so (N-delivery)
is not listed). The paper's proof: every correct validator holds the
proposer's chunk by `D` and so votes positive for its root; then every
fast entry, fallback entry and adoption for `p` is that root, and strong
unanimity and obligation carry it through the fallback consensus. -/
def ProposalInclusionClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → ∀ r : QRun th, STimely Δ r → SClock r → LInstant Δ r →
    ∀ p, Correct (th.pnode p) →
      ∃ v, v ≠ th.bot ∧ (∃ n, ∀ R, SentChunk (r.at' n) p R v) ∧
        ∀ n i x, Correct i → FinalizedAs (r.at' n) i x → th.fent x p = v

/-! ## Halting gadget, termination, halting -/

/-- **Finalization after a halt** (Claim 2 (`clm:qv:halting`)) — "If a
correct validator halts at time `H`, then every correct validator that
starts participating at time `S` finalizes by time `max(S, H, GST) + Δ`."

With finitely many validators: if a correct validator has halted by `H`,
then every correct validator that is active (participates or has declined)
by `S` has finalized by `max(S, H, GST) + Δ`. "Active" for the paper's
"participating" ([FixedSchedule.md](../../docs/FixedSchedule.md) §4.2): a
weaker antecedent, so a stronger claim; the paper's reading is the case of
a validator that participates (`ActiveBy` holds of it).

Premises: (N-delivery), for the `Finalized` messages of the at least `f+1`
correct validators among the `2f+1` the halting validator held; (L-eager),
for the echo rule (Algorithm 1, line 74 (`ln:qv:echo`)) once `f+1` of them
are held, which a validator that has declined takes too. Finitely many
validators, so that the `f+1` receptions are assembled at one step. -/
def FinalizeAfterHaltClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → Finite node →
  ∀ r : QRun th, NDelivery Δ r → LEager r →
    ∀ h H, Correct h → HaltedBy r h H →
      ∀ i S, Correct i → ActiveBy r i S → FinalizedBy r i (max (max S H) r.gst + Δ)

/-- **Termination** (Lemma 4 (`lem:qv:termination`)) — "Quantum Chorus
satisfies termination: if every correct validator starts participating in
the slot, every correct validator eventually finalizes a block for the slot."

With finitely many validators, the correct validators a
supermajority, the vectors the handlers build available, and a fallback
consensus that accepts its inputs and whose part of the run is admissible:
if every correct validator participates, every correct validator finalizes.

Premises: (N-delivery), (L-eager), (S-clock) (time reaches each deadline),
and `FbAdmissible`: if no correct validator halts, every correct validator
inputs its adopted meta-block and none stops, and the fallback consensus's
`termination` (a field of `T`) makes it output. If one halts, Claim 2
(`clm:qv:halting`). (S-timely) is not used: termination holds for every
slot in which every correct validator participates. -/
def TerminationClaim (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) →
  ∀ r : QRun th, NDelivery Δ r → LEager r → SClock r → FbAdmissible T r →
    AllParticipate r → ∀ i, Correct i → ∃ n, HasFinalized (r.at' n) i

/-- **Halting, first part** (Lemma 5 (`lem:qv:eventualhalting`)) — "If every
correct validator starts participating in the slot, every correct validator
eventually halts."

The premises of `TerminationClaim`, from which the paper's proof starts (all
finalize), and then those of `HaltingByClaim`. -/
def EventualHaltingClaim (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) →
  ∀ r : QRun th, NDelivery Δ r → LEager r → SClock r → FbAdmissible T r →
    AllParticipate r → ∀ i, Correct i → ∃ n, Halted (r.at' n) i

/-- **Halting, second part** (Lemma 5 (`lem:qv:eventualhalting`)) —
"Moreover, if every correct validator has finalized by time `T`, every
correct validator halts by time `max(T, GST) + Δ`."

Premises: (N-delivery), for the `Finalized` messages of the at least `2f+1`
correct validators (`CorrectQuorumExists`); (L-eager), for the halting rule
(Algorithm 1, line 76 (`ln:qv:halt`)); the fallback consensus accepts the
stop that halting gives it (`FbAcceptsInputs`), without which the halting
rule could be disabled. -/
def HaltingByClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → FbAcceptsInputs (fb := fb) →
  ∀ r : QRun th, NDelivery Δ r → LEager r →
    ∀ T₀, (∀ i, Correct i → FinalizedBy r i T₀) →
      ∀ i, Correct i → HaltedBy r i (max T₀ r.gst + Δ)

/-- **Halting** (Lemma 5 (`lem:qv:eventualhalting`)), both parts. -/
def HaltingClaim (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    Prop :=
  EventualHaltingClaim th Δ T ∧ HaltingByClaim th Δ

/-- **The halting bound** (Section 4.1 (`sec:qv:description`), "On
halting") — "if every correct validator starts participating by time `T`,
every correct validator halts by time `max(T, H, GST) + 2Δ`, since it
finalizes by time `max(T, H, GST) + Δ` and then halts within `Δ`", where `H`
is the time at which the first correct validator halts.

If a correct validator has halted by `H` and every correct validator
participates by `T`, every correct validator has halted by
`max(T, H, GST) + 2Δ`. The paper cites Lemma 5 (`lem:qv:eventualhalting`)
for it; the bound is Claim 2 (`clm:qv:halting`) followed by the second part
of Lemma 5 ([Status.md](../../docs/Status.md), finding P3). Premises: those
two claims'. -/
def HaltingBoundClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → FbAcceptsInputs (fb := fb) →
  ∀ r : QRun th, NDelivery Δ r → LEager r →
    ∀ h H, Correct h → HaltedBy r h H →
      ∀ T₀, (∀ i, Correct i → ParticipatesBy r i T₀) →
        ∀ i, Correct i → HaltedBy r i (max (max T₀ H) r.gst + 2 • Δ)

/-- **Halting totality** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3.1, `halting_totality`) — the halting bound with "active" for
"participating": if a correct validator has halted by `H` and every correct
validator is active (participates or has declined) by `T`, every correct
validator has halted by `max(T, H, GST) + 2Δ`. A weaker antecedent than
`HaltingBoundClaim`'s, which is its case of validators that participate.

The argument is the paper's (§4.2 of the specification): Claim 2
(`clm:qv:halting`) in its reading with "active" (`FinalizeAfterHaltClaim`),
then the second part of Lemma 5 (`lem:qv:eventualhalting`). Neither uses a
vote, a path vote or the fallback consensus. Premises: those two claims'. -/
def HaltingTotalityClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → FbAcceptsInputs (fb := fb) →
  ∀ r : QRun th, NDelivery Δ r → LEager r →
    ∀ h H, Correct h → HaltedBy r h H →
      ∀ T₀, (∀ i, Correct i → ActiveBy r i T₀) →
        ∀ i, Correct i → HaltedBy r i (max (max T₀ H) r.gst + 2 • Δ)

/-- **Empty termination** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3.1, `empty_termination`) — a slot that every correct validator declines,
and in which none participates for a while, ends empty on the fast path.

If every correct validator has declined by `t`, and no correct validator
participates before `max(t, GST) + 2Δ`, then every correct validator has
finalized the empty meta-block (`⊥` at every proposer) by
`max(t, GST) + 2Δ` and has halted by `max(t, GST) + 3Δ`.

The argument (§4.3 of the specification, case B): the decline votes of the
at least `2f+1` correct validators, `⊥` at every proposer, reach every
correct validator by `max(t, GST) + Δ`; each forms the fast entry for `⊥`
at every proposer and sends its path vote, fast for `⊥` everywhere; those
reach every correct validator by `max(t, GST) + 2Δ`, which sees the fast
path threshold for `⊥` and finalizes the empty meta-block; the `Finalized`
messages make every one halt within `Δ` more. A correct validator that halts
earlier brings the others along through the halting gadget. That the
meta-block is the empty one needs no timing: no correct vote names a root
(the model's `exclusion_if_unvoted` and `declined_vote_empty`).

Premises: (N-delivery), only for the messages a validator that has only
declined is owed (votes with every entry `⊥`, path votes fast for `⊥`
everywhere, `Finalized`); (L-eager), for the steps of the empty outcome and
of the gadget, which a validator that has declined takes. Finitely many
validators, a supermajority of correct ones (whose votes alone form the fast
entries), the vectors the handlers build, and a fallback consensus that
accepts the stop that halting gives it. -/
def EmptyTerminationClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) →
  ∀ r : QRun th, NDelivery Δ r → LEager r →
    ∀ t, (∀ i, Correct i → DeclinedBy r i t) →
      NoneParticipatesBefore r (max t r.gst + 2 • Δ) →
        ∀ i, Correct i →
          FinalizedEmptyBy r i (max t r.gst + 2 • Δ) ∧ HaltedBy r i (max t r.gst + 3 • Δ)

/-- **Slot totality** ([FixedSchedule.md](../../docs/FixedSchedule.md) §3.1,
`slot_totality`) — the form of halting totality that the protocol running
the slots relies on: counted from any halt.

Under the caller conditions that no correct validator participates before
the slot's starting time `D − Δ` (`NoEarlyStart`) and that every correct
validator is active by `max(GST, D)` (`PunctualActivity`): if a correct
validator has halted by `t`, every correct validator has halted by
`max(t, GST) + 3Δ`.

The argument (§4.2 of the specification): the validator that halted was
active by `t`; if it participated, then `D ≤ t + Δ` (`NoEarlyStart`); if it
only declined, then `D ≤ t`, since a decline happens at `D` or later. So
every correct validator is active by `max(GST, D) ≤ max(t, GST) + Δ`, and
`HaltingTotalityClaim` gives the bound. The third `Δ` is needed: a slot can
finalize and a correct validator halt before `D`, when the validators that
have not opened it cannot yet decline.

Premises: those of `HaltingTotalityClaim`, and (S-clock), whose clock is the
model's `now`, for "a decline happens at `D` or later" (the guard of
`decline` reads `now`). -/
def SlotTotalityClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → FbAcceptsInputs (fb := fb) →
  ∀ r : QRun th, NDelivery Δ r → LEager r → SClock r → NoEarlyStart Δ r → PunctualActivity r →
    ∀ h t, Correct h → HaltedBy r h t →
      ∀ i, Correct i → HaltedBy r i (max t r.gst + 3 • Δ)

/-! ## Bounded halting

Over any fallback consensus that decides within a constant `ℓ` (its `ℓ_fb`)
in the runs `Adm`: the claims take that as a hypothesis,
`fb.BoundedDecision Adm ℓ` ([Interfaces.lean](../Interfaces.lean)), and the
run's fallback part as admissible for it (`FbBoundedAdmissible Adm`). -/

/-- **Bounded halting** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3.1, `bounded_halting`) — once every correct validator participates, the
slot is halted in within a constant: `ℓ_Q = 4Δ + ℓ_fb`. The paper has none:
"finalizing has no such constant bound" (Section 4.1
(`sec:qv:description`), "On halting").

If every correct validator participates by `t`, every correct validator has
halted by `max(t, GST, D) + 4Δ + ℓ`.

The argument (§4.3 of the specification, "Bounded halting once all
participate"), with `P = max(t, GST, D)`: if a correct validator halts by
`P + 2Δ + ℓ`, halting totality brings every correct validator along within
`2Δ`. Otherwise none stops its part in the fallback consensus by then, and
the timeline of Lemma 4 (`lem:qv:termination`) runs from `P`: the votes by
`P`, held by `P + Δ`; the path votes by `P + Δ`, held by `P + 2Δ`; the
entries accepted, a clean set, the adoption (`D + 2Δ ≤ P + 2Δ`) and the input
by `P + 2Δ`. The fallback consensus decides by `P + 2Δ + ℓ`; every correct
validator finalizes then and halts within `Δ` more.

Premises: (N-delivery), (L-eager), (S-clock), and that the fallback part of
the run is admissible for the bound (`FbBoundedAdmissible Adm`); the
configuration of `TerminationClaim`, (S-config) (the deadlines `D + Δ` and
`D + 2Δ` are timed from `D`), and the fallback consensus's bounded decision
at `Adm` and `ℓ`, with `0 ≤ ℓ`: `ℓ` is a latency. Without `0 ≤ ℓ` the
statement is false at a time domain with negative elements: a fallback
consensus with no run in `Adm` meets the hypothesis at every `ℓ`, no correct
validator inputs to it in a run that ends on the fast path, and such a run
halts no earlier than `D`, which a negative enough `ℓ` puts the bound
before. -/
def BoundedHaltingClaim (th : QTheory) (Δ : time)
    (Adm : TimedRun fbstate time fb.init fb.trans → Prop) (ℓ : time) : Prop :=
  0 < Δ → 0 ≤ ℓ → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) → SConfig th Δ → fb.BoundedDecision Adm ℓ →
  ∀ r : QRun th, NDelivery Δ r → LEager r → SClock r → FbBoundedAdmissible Adm r →
    ∀ t, (∀ i, Correct i → ParticipatesBy r i t) →
      ∀ i, Correct i → HaltedBy r i (max (max t r.gst) th.t_dead + (4 • Δ + ℓ))

/-- **Slot halting** ([FixedSchedule.md](../../docs/FixedSchedule.md) §3.1,
`slot_halting`) — the form of bounded halting that the protocol running the
slots relies on: counted from the time every correct validator is active,
whoever participates.

Under the caller condition that participation is synchronized at tolerance
`d` (`SyncParticipationWithin d`: once a correct validator participates at
`u`, every correct validator participates by `max(u, GST) + d`): if every
correct validator is active (participates or has declined) by `t`, every
correct validator has halted by `max(t, GST, D) + 2Δ + d + ℓ_Q`, with
`ℓ_Q = 4Δ + ℓ`.

The argument (§4.3 of the specification, cases A and B), with
`T = max(t, GST)`: if no correct validator participates before `T + 2Δ`,
every correct validator has only declined by `t`, and Empty termination
halts every one by `T + 3Δ`. Otherwise one participates at some `u < T + 2Δ`,
every correct validator participates by `max(u, GST) + d ≤ T + 2Δ + d`, and
bounded halting does the rest. The mixed case, in which some correct
validators have declined and one participates, is the second: it waits for
the caller to bring everybody in.

Premises: those of `BoundedHaltingClaim` and of `EmptyTerminationClaim`, and
`0 ≤ d`: `d` is a tolerance. Without it the statement is false at a time
domain with negative elements: when every correct validator participates
long before GST, synchronized participation holds at a very negative `d`,
which puts the bound before GST, and a run may deliver no message before
GST. -/
def SlotHaltingClaim (th : QTheory) (Δ : time)
    (Adm : TimedRun fbstate time fb.init fb.trans → Prop) (ℓ d : time) : Prop :=
  0 < Δ → 0 ≤ ℓ → 0 ≤ d → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) → SConfig th Δ → fb.BoundedDecision Adm ℓ →
  ∀ r : QRun th, NDelivery Δ r → LEager r → SClock r → FbBoundedAdmissible Adm r →
    SyncParticipationWithin d r →
    ∀ t, (∀ i, Correct i → ActiveBy r i t) →
      ∀ i, Correct i →
        HaltedBy r i (max (max t r.gst) th.t_dead + 2 • Δ + d + (4 • Δ + ℓ))

/-- **Bounded halting, over the contract** — `BoundedHaltingClaim` for a
fallback consensus that meets the temporal level of the contract `T`
([Interfaces.lean](../Interfaces.lean)): its latency constant `T.ℓ`, its
runs admissible for the bound `T.BoundedAdmissible`, and its bounded
decision, a field of `T`, in place of the hypothesis. If every correct
validator participates by `t`, every correct validator has halted by
`max(t, GST, D) + 4Δ + ℓ_fb`. Premises: those of `BoundedHaltingClaim`,
with `0 ≤ ℓ_fb`. -/
def BoundedHaltingTemporalClaim (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    Prop :=
  0 < Δ → 0 ≤ T.ℓ → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) → SConfig th Δ →
  ∀ r : QRun th, NDelivery Δ r → LEager r → SClock r → FbBoundedAdmissible T.BoundedAdmissible r →
    ∀ t, (∀ i, Correct i → ParticipatesBy r i t) →
      ∀ i, Correct i → HaltedBy r i (max (max t r.gst) th.t_dead + (4 • Δ + T.ℓ))

/-- **Slot halting, over the contract** — `SlotHaltingClaim` for a fallback
consensus that meets the temporal level of the contract `T`, as
`BoundedHaltingTemporalClaim`: under synchronized participation at
tolerance `d`, if every correct validator is active by `t`, every correct
validator has halted by `max(t, GST, D) + 2Δ + d + 4Δ + ℓ_fb`. -/
def SlotHaltingTemporalClaim (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ)
    (d : time) : Prop :=
  0 < Δ → 0 ≤ T.ℓ → 0 ≤ d → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) → SConfig th Δ →
  ∀ r : QRun th, NDelivery Δ r → LEager r → SClock r → FbBoundedAdmissible T.BoundedAdmissible r →
    SyncParticipationWithin d r →
    ∀ t, (∀ i, Correct i → ActiveBy r i t) →
      ∀ i, Correct i →
        HaltedBy r i (max (max t r.gst) th.t_dead + 2 • Δ + d + (4 • Δ + T.ℓ))

/-! ## Accountability -/

/-- **Accountability under `⌊f/2⌋` faults** (Lemma 7 (`lem:qv:acc-half`)) —
"Suppose that the slot is timely and that at most `⌊f/2⌋` validators are
Byzantine. If some correct validator has not finalized by time `D + 2Δ`,
then there exists a proposer `p_j` such that the correct validators
collectively hold either (1) two `Chunk` messages signed by `p_j` that carry
different roots, or (2) a `Chunk` message signed by `p_j` together with at
least `⌊f/2⌋ + 1` `Vote` messages, from different validators, whose entry for
`p_j` is negative."

The counts are read at `n = 3f+1` validators with the quorum predicates
counts (`QuorumCounts nset f`, [QuorumCounts.lean](../QuorumCounts.lean)),
and "at most `⌊f/2⌋` Byzantine" is `FewFaults f`.

Premises: (S-timely), (S-config) (`D + Δ` is when fallback entries are
formed), (N-delivery), (L-eager) (the vote at `D`, the path vote by
`D + Δ`, the fast path by `D + 2Δ`), (S-clock), and (L-instant), whose vote
delivery comes before the fallback entry formed at `D + Δ`. If a correct
validator halts by `D + Δ`, Claim 2 (`clm:qv:halting`). The fallback
consensus is not involved. -/
def AccountabilityHalfClaim [Fintype node] (f : Nat) (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → QuorumCounts nset f → FewFaults (node := node) f →
  SConfig th Δ → VectorsExist th →
  ∀ r : QRun th, STimely Δ r → NDelivery Δ r → LEager r → LInstant Δ r → SClock r →
    (∃ i, Correct i ∧ ¬ FinalizedBy r i (th.t_dead + 2 • Δ)) →
    ∃ p, ConflictingChunks r p ∨ (ChunkHeld r p ∧ NegativeVotesHeld r p (f / 2 + 1))

/-- **Accountability under `f` faults** (Lemma 8 (`lem:qv:acc-f`)) —
"Suppose that Quantum Chorus runs with Coda as its fallback consensus and
that the slot is timely. If some correct validator has not finalized by time
`D + 4Δ`, then there exists a proposer `p_j` such that either some correct
validator holds `2f + 1` `PathVote` messages, from different validators,
whose entry for `p_j` is a fallback entry, or two correct validators together
hold two `Vote` messages signed by the same validator whose entries for
`p_j` differ."

Stated over the contract: for any fallback consensus `T` whose part of the
run is admissible, the proof uses only `T.unanimous_fast` (Design §4.2),
which is what it uses of Coda's leaderless view.

Premises: (S-timely), (S-config) (inputs at `D + 2Δ`, and none earlier),
(N-delivery), (L-eager), (S-clock), `FbAdmissible`, and that the fallback
consensus accepts the inputs (`FbAcceptsInputs`). If a correct validator
halts by `D + 3Δ`, Claim 2 (`clm:qv:halting`). -/
def AccountabilityFClaim (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    Prop :=
  0 < Δ → Finite node → CorrectQuorumExists (node := node) → VectorsExist th →
  FbAcceptsInputs (fb := fb) → SConfig th Δ →
  ∀ r : QRun th, STimely Δ r → NDelivery Δ r → LEager r → SClock r → FbAdmissible T r →
    (∃ i, Correct i ∧ ¬ FinalizedBy r i (th.t_dead + 4 • Δ)) →
    ∃ p, FallbackPathVotesHeld r p ∨ VoteEquivocation r p

end Claims

/-! ## What (L-eager) needs of the model -/

section Model

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [time_ord : TotalOrder time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

set_option hygiene false in
/-- A label of Quantum Chorus. -/
local notation "QLabel" => QChorus.Label node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- **Every rule action disables itself** (Design §5.3, "Fired once";
[CLAUDE.md](../../CLAUDE.md), "Every rule action disables itself"): after a
step of a rule action (`IsRule`), the same action, with the same
parameters, is not enabled. Each carries a guard that its own effect makes
false ("runs once" in Algorithm 1 (`alg:qv1`); "unless already finalized";
`halt` by the standing "not halted"). Without it (L-eager) would hold the
clock still forever after such a step, and no run could satisfy both
(L-eager) and (L-finite). A statement about the model's transitions, for
every state, reachable or not. -/
def EagerFiresOnceClaim : Prop :=
  ∀ (th : QTheory) (st st' : QState) (l : QLabel),
    IsRule l → (QSys).tr th st l st' → ¬ Enabled QSys th st' l

end Model

end QChorus
