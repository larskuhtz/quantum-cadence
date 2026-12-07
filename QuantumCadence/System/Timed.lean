import QuantumCadence.System
import QuantumCadence.QChorus.Inclusion
import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.Termination
import QuantumCadence.QChorus.AccountabilityHalf
import QuantumCadence.QChorus.AccountabilityF
import QuantumCadence.QChorus.ConcreteQuorum
import QuantumCadence.Coda.Temporal

/-! # System.Timed — the timed results of Quantum Chorus running Coda

The timed claims of Quantum Chorus ([Claims.lean](../QChorus/Claims.lean))
at the composed system of [System.lean](../System.lean): Quantum Chorus
whose fallback consensus is Coda (`fbOf c`), with Coda's timed level
`Coda.fallbackConsensusTemporal` ([Coda/Temporal.lean](../Coda/Temporal.lean))
wherever a claim uses the fallback consensus's timed properties. Each
theorem states the claim's body at this instance, written out in the
system's vocabulary (`⊥` is `none`, an entry of a meta-block or a vote is
its value at the proposer, `D` is `c.t_dead`), so that it reads on its own.

| Theorem | Paper |
|---|---|
| `System.proposal_inclusion` | Lemma 3 (`lem:qv:censorship`) |
| `System.finalize_after_halt` | Claim 2 (`clm:qv:halting`) |
| `System.termination` | Lemma 4 (`lem:qv:termination`) |
| `System.eventual_halting` | Lemma 5 (`lem:qv:eventualhalting`), first part |
| `System.halting_by` | Lemma 5 (`lem:qv:eventualhalting`), second part |
| `System.halting_bound` | Section 4.1 (`sec:qv:description`), "On halting" |
| `System.accountability_half` | Lemma 7 (`lem:qv:acc-half`) |
| `System.accountability_f` | Lemma 8 (`lem:qv:acc-f`) |

## What is discharged

The generic claims carry conditions on the fallback consensus and on the
configuration that hold at this instance; none of them is a hypothesis here.

* `VectorsExist`: `System.vectorsExist`, by computation (vectors are
  functions).
* `FbAcceptsInputs`: `System.fbAcceptsInputs`, from Coda.
* `CorrectQuorumExists`: from the class `ByzNodeSetHonestQuorum`, which the
  theorems take in its place, by `QChorus.correctQuorumExists_iff_honestQuorum`;
  it is the hypothesis Coda's timed level is stated with.
* `Coda.EntryVectorsAreMetaBlocks`: `System.entryVectorsAreMetaBlocks`, by
  computation (meta-blocks are functions).
* The timed level of the fallback consensus: `Coda.fallbackConsensusTemporal`
  at Coda's configuration `codaTheory c`, built from the two facts above and
  the theorems' own `0 < Δ` and `Coda.ViewsHaveSuccessors view`.

## What remains a premise

* The premises on runs of [Premises.md](../../docs/Premises.md) §1 that
  each claim lists: (N-delivery), (L-eager), (L-instant), (S-clock),
  (S-timely), and "every correct validator participates" where the lemma
  says so. They are what an auditor believes about the network and the
  clocks.
* For the three results that go through Coda's timed level (termination,
  eventual halting, accountability under `f` faults): `CodaAdmissible`,
  the seam of [Premises.md](../../docs/Premises.md) §3. It asks that Coda's
  part of the run meet Coda's own premises (`Coda.Admissible`) under some
  labelling of its steps by Coda's actions. It is not derived from premises
  on the composed run.
* The hypotheses on the configuration of
  [Premises.md](../../docs/Premises.md) §2 that the claims need and that
  are not discharged above: `0 < Δ`, finitely many validators (and, for
  Coda's timed level, proposers), a correct supermajority, the deadlines
  `D + Δ` and `D + 2Δ` (S-config), every view with a successor, and for
  Lemma 7 the counts.

Nothing here is a new proof: each theorem is the generic one
(`QChorus.proposal_inclusion`, …) at Coda's instance. -/

namespace System

open QuantumCadence
open scoped QuantumCadence.Timed
open QChorus (Correct FinalizedAs HasFinalized Halted SentChunk FewFaults fbPart
  fbComponent)
open Classical

section Timed

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset proposer root time view} {Δ : time}

/-! ### Notation

The premises on runs and the observables of the claims are definitions of
Quantum Chorus that are generic in the fallback consensus
([QChorus/Schedule.lean](../QChorus/Schedule.lean),
[QChorus/Claims.lean](../QChorus/Claims.lean)). In this file each name
below stands for that definition at Coda as the fallback consensus
(`fb := fbOf _`, at the configuration of the run it is applied to). The
notations supply that one argument and nothing else. -/

local notation "STimely" => QChorus.STimely (fb := fbOf _)
local notation "SClock" => QChorus.SClock (fb := fbOf _)
local notation "LInstant" => QChorus.LInstant (fb := fbOf _)
local notation "NDelivery" => QChorus.NDelivery (fb := fbOf _)
local notation "LEager" => QChorus.LEager (fb := fbOf _)
local notation "HaltedBy" => QChorus.HaltedBy (fb := fbOf _)
local notation "ParticipatesBy" => QChorus.ParticipatesBy (fb := fbOf _)
local notation "FinalizedBy" => QChorus.FinalizedBy (fb := fbOf _)
local notation "AllParticipate" => QChorus.AllParticipate (fb := fbOf _)
local notation "ConflictingChunks" => QChorus.ConflictingChunks (fb := fbOf _)
local notation "ChunkHeld" => QChorus.ChunkHeld (fb := fbOf _)
local notation "NegativeVotesHeld" => QChorus.NegativeVotesHeld (fb := fbOf _)
local notation "FallbackPathVotesHeld" => QChorus.FallbackPathVotesHeld (fb := fbOf _)
local notation "VoteEquivocation" => QChorus.VoteEquivocation (fb := fbOf _)

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  nset cnt [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time] vord in
/-- **Every entry vector is a meta-block of Coda** (`Coda.EntryVectorsAreMetaBlocks`),
by computation: a meta-block of the fallback consensus is a function from
proposers to entries, and its entry for `p` is its value at `p`. -/
theorem entryVectorsAreMetaBlocks (c : Config node nodeset proposer root time view) :
    Coda.EntryVectorsAreMetaBlocks (codaTheory c) :=
  fun g => ⟨g, fun _ => rfl⟩

/-- **A timed run of the composed system** at configuration `c`: a timed run
of Quantum Chorus (`QChorus.QRun`) running Coda as its fallback consensus.
At each index `n` it has a state `r.at' n`, the label `r.lbl n` of the
action that fired from it, and a clock reading `r.clk n`; the clock never
runs backwards and passes every time; the run has a global stabilisation
time `r.gst`. -/
abbrev TimedRun (c : Config node nodeset proposer root time view) :=
  QChorus.QRun (fb := fbOf c) (qtheory c)

/-- **Coda's part of the run is admissible** — the seam between Quantum
Chorus and Coda ([Premises.md](../../docs/Premises.md) §3).

Once some correct validator has input a meta-block to Coda (Coda's input
record `Coda.StartedWith`, read at the run's fallback part), the Coda part
of the run has a labelling by Coda's actions under which Coda's five
premises (`Coda.Admissible`: message delivery after GST, eager rules, no
crash after GST, punctual timers, leader rotation) hold. The Coda part is
the run's states read at the fallback component, with the run's clock and
GST, each step of the run counted as a step of Coda or as a stutter
(`liftRun`, `partRun`, [PartProjection.lean](../PartProjection.lean));
`Coda.TimedAdmissible` asks for the labelling. It asks nothing of a run in
which no correct validator inputs to Coda.

It is the generic premise `QChorus.FbAdmissible` at Coda's timed level,
unfolded one level (`codaAdmissible_iff`). -/
def CodaAdmissible (c : Config node nodeset proposer root time view) (Δ : time) (r : TimedRun c) :
    Prop :=
  (∃ n i a, Correct i ∧ Coda.StartedWith (fbPart (r.at' n)) i a) →
    ∃ p : (stutterComp (fbComponent (fb := fbOf c) (qtheory c))).Projection
        (liftRun (fbComponent (fb := fbOf c) (qtheory c)) r).toLRun,
      Coda.TimedAdmissible Δ (partRun p)

/-- `CodaAdmissible` is the premise `QChorus.FbAdmissible` of the generic
claims at Coda's timed level `Coda.fallbackConsensusTemporal`, at every
rotation window `k`, by definition. -/
theorem codaAdmissible_iff [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset] (hΔ : 0 < Δ)
    (hsucc : Coda.ViewsHaveSuccessors view) (k : Nat) (r : TimedRun c) :
    CodaAdmissible c Δ r ↔
      QChorus.FbAdmissible (fb := fbOf c)
        (Coda.fallbackConsensusTemporal (codaTheory c) hΔ (entryVectorsAreMetaBlocks c) hsucc k) r :=
  Iff.rfl

/-- **Proposal inclusion** (Lemma 3 (`lem:qv:censorship`)) — "Quantum Chorus
satisfies proposal inclusion: if the slot is timely, the finalized block
contains the proposals of all correct proposers."

In every timed run of the composed system in which the slot is timely, every
correct proposer `p` has sent its chunks, to every validator, under one root
`v` (not `⊥`), and every meta-block a correct validator finalizes has the
entry `v` for `p`.

Premises: `0 < Δ`, (S-timely), (S-clock), (L-instant). -/
theorem proposal_inclusion (hΔ : 0 < Δ) :
    ∀ r : TimedRun c, STimely Δ r → SClock r →
      LInstant Δ r →
      ∀ p, Correct (c.pnode p) →
        ∃ v : Option root, v ≠ none ∧ (∃ n, ∀ R, SentChunk (r.at' n) p R v) ∧
          ∀ n i (x : Block proposer root), Correct i → FinalizedAs (r.at' n) i x → x p = v :=
  QChorus.proposal_inclusion (fb := fbOf c) (qtheory c) Δ hΔ

/-- **Finalization after a halt** (Claim 2 (`clm:qv:halting`)) — "If a
correct validator halts at time `H`, then every correct validator that
starts participating at time `S` finalizes by time `max(S, H, GST) + Δ`."

In every timed run of the composed system: if a correct validator has halted
by `H`, then every correct validator that participates by `S` has finalized
by `max(S, H, GST) + Δ`.

Premises: `0 < Δ`; finitely many validators; (N-delivery), (L-eager). -/
theorem finalize_after_halt (hΔ : 0 < Δ) [Fintype node] :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      ∀ h H, Correct h → HaltedBy r h H →
        ∀ i S, Correct i → ParticipatesBy r i S →
          FinalizedBy r i (max (max S H) r.gst + Δ) :=
  fun r hN hE h H hh hH i S hi hS =>
    QChorus.finalize_after_halt (fb := fbOf c) (qtheory c) Δ hΔ inferInstance r hN hE h H hh hH
      i S hi (QChorus.ParticipatesBy.activeBy (fb := fbOf c) hS)

/-- **Termination** (Lemma 4 (`lem:qv:termination`)) — "Quantum Chorus
satisfies termination: if every correct validator starts participating in
the slot, every correct validator eventually finalizes a block for the slot."

In every timed run of the composed system in which Coda's part is
admissible: if every correct validator participates, every correct validator
finalizes.

Premises: `0 < Δ`; finitely many validators and proposers; a correct
supermajority; every view of Coda has a successor; (N-delivery), (L-eager),
(S-clock), `CodaAdmissible`, and every correct validator participates. -/
theorem termination (hΔ : 0 < Δ) [Fintype node] [ByzNodeSetHonestQuorum node nodeset nset]
    [Fintype proposer] (hsucc : Coda.ViewsHaveSuccessors view) :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      SClock r → CodaAdmissible c Δ r → AllParticipate r →
        ∀ i, Correct i → ∃ n, HasFinalized (r.at' n) i :=
  QChorus.termination (fb := fbOf c) (qtheory c) Δ
    -- the rotation window enters only the latency constant, which this result does not use
    (Coda.fallbackConsensusTemporal (codaTheory c) hΔ (entryVectorsAreMetaBlocks c) hsucc 0)
    hΔ inferInstance ((QChorus.correctQuorumExists_iff_honestQuorum nset).mpr ⟨inferInstance⟩)
    (vectorsExist c) (fbAcceptsInputs c)

/-- **Halting, first part** (Lemma 5 (`lem:qv:eventualhalting`)) — "If every
correct validator starts participating in the slot, every correct validator
eventually halts."

In every timed run of the composed system in which Coda's part is
admissible: if every correct validator participates, every correct validator
halts.

Premises: those of `System.termination`. -/
theorem eventual_halting (hΔ : 0 < Δ) [Fintype node] [ByzNodeSetHonestQuorum node nodeset nset]
    [Fintype proposer] (hsucc : Coda.ViewsHaveSuccessors view) :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      SClock r → CodaAdmissible c Δ r → AllParticipate r →
        ∀ i, Correct i → ∃ n, Halted (r.at' n) i :=
  QChorus.eventual_halting (fb := fbOf c) (qtheory c) Δ
    -- the rotation window enters only the latency constant, which this result does not use
    (Coda.fallbackConsensusTemporal (codaTheory c) hΔ (entryVectorsAreMetaBlocks c) hsucc 0)
    hΔ inferInstance ((QChorus.correctQuorumExists_iff_honestQuorum nset).mpr ⟨inferInstance⟩)
    (vectorsExist c) (fbAcceptsInputs c)

/-- **Halting, second part** (Lemma 5 (`lem:qv:eventualhalting`)) —
"Moreover, if every correct validator has finalized by time `T`, every
correct validator halts by time `max(T, GST) + Δ`."

In every timed run of the composed system: if every correct validator has
finalized by `T₀`, every correct validator has halted by `max(T₀, GST) + Δ`.

Premises: `0 < Δ`; finitely many validators; a correct supermajority;
(N-delivery), (L-eager). -/
theorem halting_by (hΔ : 0 < Δ) [Fintype node] [ByzNodeSetHonestQuorum node nodeset nset] :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      ∀ T₀, (∀ i, Correct i → FinalizedBy r i T₀) →
        ∀ i, Correct i → HaltedBy r i (max T₀ r.gst + Δ) :=
  QChorus.halting_by (fb := fbOf c) (qtheory c) Δ hΔ inferInstance
    ((QChorus.correctQuorumExists_iff_honestQuorum nset).mpr ⟨inferInstance⟩) (fbAcceptsInputs c)

/-- **The halting bound** (Section 4.1 (`sec:qv:description`), "On
halting") — "if every correct validator starts participating by time `T`,
every correct validator halts by time `max(T, H, GST) + 2Δ`, since it
finalizes by time `max(T, H, GST) + Δ` and then halts within `Δ`", where `H`
is the time at which the first correct validator halts.

In every timed run of the composed system: if a correct validator has halted
by `H` and every correct validator participates by `T₀`, every correct
validator has halted by `max(T₀, H, GST) + 2Δ`.

Premises: `0 < Δ`; finitely many validators; a correct supermajority;
(N-delivery), (L-eager). -/
theorem halting_bound (hΔ : 0 < Δ) [Fintype node] [ByzNodeSetHonestQuorum node nodeset nset] :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      ∀ h H, Correct h → HaltedBy r h H →
        ∀ T₀, (∀ i, Correct i → ParticipatesBy r i T₀) →
          ∀ i, Correct i → HaltedBy r i (max (max T₀ H) r.gst + 2 • Δ) :=
  QChorus.halting_bound (fb := fbOf c) (qtheory c) Δ hΔ inferInstance
    ((QChorus.correctQuorumExists_iff_honestQuorum nset).mpr ⟨inferInstance⟩) (fbAcceptsInputs c)

/-- **Accountability under `⌊f/2⌋` faults** (Lemma 7 (`lem:qv:acc-half`)) —
"Suppose that the slot is timely and that at most `⌊f/2⌋` validators are
Byzantine. If some correct validator has not finalized by time `D + 2Δ`,
then there exists a proposer `p_j` such that the correct validators
collectively hold either (1) two `Chunk` messages signed by `p_j` that carry
different roots, or (2) a `Chunk` message signed by `p_j` together with at
least `⌊f/2⌋ + 1` `Vote` messages, from different validators, whose entry for
`p_j` is negative."

At `n = 3f+1` validators with the quorum predicates as counts, at most `⌊f/2⌋`
of them Byzantine, and the deadlines `D + Δ`, `D + 2Δ`: in every timed run
of the composed system in which the slot is timely, if some correct
validator has not finalized by `D + 2Δ`, then for some proposer `p` correct
validators hold two chunks of `p` with different roots, or a chunk of `p`
and votes negative at `p` from `⌊f/2⌋ + 1` validators.

Premises: `0 < Δ`; `QuorumCounts f`, `FewFaults f`; (S-config), written
out; (S-timely), (N-delivery), (L-eager), (L-instant), (S-clock). -/
theorem accountability_half [Fintype node] (f : Nat) (hΔ : 0 < Δ)
    (hcounts : QuorumCounts nset f) (hfew : FewFaults (node := node) f)
    (hcfg : c.t_path = c.t_dead + Δ ∧ c.t_adopt = c.t_dead + 2 • Δ) :
    ∀ r : TimedRun c, STimely Δ r → NDelivery Δ r →
      LEager r → LInstant Δ r → SClock r →
      (∃ i, Correct i ∧ ¬ FinalizedBy r i (c.t_dead + 2 • Δ)) →
      ∃ p, ConflictingChunks r p ∨
        (ChunkHeld r p ∧ NegativeVotesHeld r p (f / 2 + 1)) :=
  QChorus.accountability_half (fb := fbOf c) f (qtheory c) Δ hΔ hcounts hfew hcfg (vectorsExist c)

/-- **Accountability under `f` faults** (Lemma 8 (`lem:qv:acc-f`)) —
"Suppose that Quantum Chorus runs with Coda as its fallback consensus and
that the slot is timely. If some correct validator has not finalized by time
`D + 4Δ`, then there exists a proposer `p_j` such that either some correct
validator holds `2f + 1` `PathVote` messages, from different validators,
whose entry for `p_j` is a fallback entry, or two correct validators together
hold two `Vote` messages signed by the same validator whose entries for
`p_j` differ."

With the deadlines `D + Δ`, `D + 2Δ`: in every timed run of the composed
system in which the slot is timely and Coda's part is admissible, if some
correct validator has not finalized by `D + 4Δ`, then for some proposer `p`
a correct validator holds path votes from a supermajority whose entries for
`p` are fallback entries, or two correct validators hold two votes of one
validator whose entries for `p` differ.

Premises: `0 < Δ`; finitely many validators and proposers; a correct
supermajority; (S-config), written out; every view of Coda has a successor;
(S-timely), (N-delivery), (L-eager), (S-clock), `CodaAdmissible`. -/
theorem accountability_f (hΔ : 0 < Δ) [Fintype node] [ByzNodeSetHonestQuorum node nodeset nset]
    (hcfg : c.t_path = c.t_dead + Δ ∧ c.t_adopt = c.t_dead + 2 • Δ)
    [Fintype proposer] (hsucc : Coda.ViewsHaveSuccessors view) :
    ∀ r : TimedRun c, STimely Δ r → NDelivery Δ r →
      LEager r → SClock r → CodaAdmissible c Δ r →
      (∃ i, Correct i ∧ ¬ FinalizedBy r i (c.t_dead + 4 • Δ)) →
      ∃ p, FallbackPathVotesHeld r p ∨ VoteEquivocation r p :=
  QChorus.accountability_f (fb := fbOf c) (qtheory c) Δ
    -- the rotation window enters only the latency constant, which this result does not use
    (Coda.fallbackConsensusTemporal (codaTheory c) hΔ (entryVectorsAreMetaBlocks c) hsucc 0)
    hΔ inferInstance ((QChorus.correctQuorumExists_iff_honestQuorum nset).mpr ⟨inferInstance⟩)
    (vectorsExist c) (fbAcceptsInputs c) hcfg

end Timed

end System

/-- info: 'System.entryVectorsAreMetaBlocks' does not depend on any axioms -/
#guard_msgs in
#print axioms System.entryVectorsAreMetaBlocks

/--
info: 'System.codaAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.codaAdmissible_iff

/--
info: 'System.proposal_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.proposal_inclusion

/--
info: 'System.finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.finalize_after_halt

/--
info: 'System.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.termination

/--
info: 'System.eventual_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.eventual_halting

/--
info: 'System.halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.halting_by

/--
info: 'System.halting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.halting_bound

/--
info: 'System.accountability_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.accountability_half

/--
info: 'System.accountability_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.accountability_f
