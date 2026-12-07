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
| `FinalizeAfterHaltClaim` | Claim 2 (`clm:qv:halting`) |
| `TerminationClaim` | Lemma 4 (`lem:qv:termination`) |
| `HaltingClaim` (`EventualHaltingClaim`, `HaltingByClaim`) | Lemma 5 (`lem:qv:eventualhalting`) |
| `HaltingBoundClaim` | Section 4.1 (`sec:qv:description`), "On halting" |
| `AccountabilityHalfClaim` | Lemma 7 (`lem:qv:acc-half`) |
| `AccountabilityFClaim` | Lemma 8 (`lem:qv:acc-f`) |
| `EagerFiresOnceClaim` | none: what (L-eager) needs of the model |

## How to read a claim

A claim is an implication. Its hypotheses come in three groups, in this
order: **conditions on the configuration** (`0 < Δ`; finitely many validators;
`CorrectQuorumExists`, `VectorsExist`, `FbAcceptsInputs`,
`SConfig`, and for Lemma 7 `QuorumCounts` and `FewFaults`), then **for every
timed run**, the **premises on the run** (`NDelivery`, `LEager`, `LInstant`,
`SClock`, `STimely`, `FbAdmissible`), then the lemma's own antecedent. The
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
`FallbackConsensusTemporal` instance `T` over it, at the same `Δ`. Lemma 8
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
then every correct validator that participates by `S` has finalized by
`max(S, H, GST) + Δ`.

Premises: (N-delivery), for the `Finalized` messages of the at least `f+1`
correct validators among the `2f+1` the halting validator held; (L-eager),
for the echo rule (Algorithm 1, line 74 (`ln:qv:echo`)) once `f+1` of them
are held. Finitely many validators, so that the `f+1` receptions are
assembled at one step. -/
def FinalizeAfterHaltClaim (th : QTheory) (Δ : time) : Prop :=
  0 < Δ → Finite node →
  ∀ r : QRun th, NDelivery Δ r → LEager r →
    ∀ h H, Correct h → HaltedBy r h H →
      ∀ i S, Correct i → ParticipatesBy r i S → FinalizedBy r i (max (max S H) r.gst + Δ)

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
