import QuantumCadence.System.Timed

/-! # System.PaperSetting — the end theorems at the paper's quorum system

The end theorems of the composed system ([System.lean](../System.lean),
section "The end theorems"; [Timed.lean](Timed.lean)) are stated for an
abstract quorum system: any `ByzNodeSet` with the counting facts of
`ByzNodeSetCounting`, and the timed ones also ask for a supermajority of
correct validators (`ByzNodeSetHonestQuorum`), finitely many validators and
views that have successors. This file restates every one of them at the
paper's own setting, where none of those class hypotheses is left.

**Nothing new is proven here.** Each theorem is the general one of the same
name in the namespace `System`, applied at the setting below; its proof is
that one application.

## The setting

* **Validators** are `Fin n`, with `3f+1 ≤ n` (`hf`).
* **Who is Byzantine** is an arbitrary decidable predicate `is_byz` on the
  validators, true of at most `f` of them (`hbyz`; `byz_bound_iff` says that
  its list form is exactly that cardinality bound).
* **Quorum sets** are the duplicate-free sorted lists of validators,
  `ByzNSet n`. The quorum system is `quorums`, the concrete family
  `byzNodeSetFinGen` of [ByzQuorum.lean](../ByzQuorum.lean): membership is
  list membership (`member_iff`), "`2f+1` validators" is a set of at least
  `n − f` (`supermajority_iff`), "`f+1` validators" a set of at least `f+1`
  (`greater_than_third_iff`), and `Correct i` is `¬ is_byz i`
  (`correct_iff`).
* **Coda's views** are `ℕ` with their usual order (`natViewOrder`,
  [ViewOrder.lean](../ViewOrder.lean)); every view has a successor
  (`viewsHaveSuccessors`).
* `proposer`, `root` and `time` stay generic, exactly as in the general
  theorems.

## What remains a hypothesis

* For the safety theorems: a reachable state (`Reachable c st`), or an
  execution (`Run c`), besides the antecedent of the paper's statement.
* For the timed theorems: the premises on the run that each lists (the
  premises of [Premises.md](../../docs/Premises.md) §1, and `CodaAdmissible`
  of §3 where the general theorem has it), `0 < Δ`, finitely many proposers
  where the general theorem asks for them, the deadlines `D + Δ` and `D + 2Δ`
  (S-config) where it asks for them, and for `accountability_half` the
  paper's counts: `n = 3f+1` with at most `⌊f/2⌋` Byzantine validators.
* `NeZero n`: Lean asks every sort for a default element, and `Fin n` has
  one only when `n ≠ 0`. It follows from `hf` (`neZero`), so it restricts
  nothing.

What the general theorems lose here: `ByzNodeSet` and `ByzNodeSetCounting`
(they are `quorums` and `counting`), `ByzNodeSetHonestQuorum`
(`byzNodeSetFinGen_honest`), `Fintype node` (`Fin n` is finite),
`Coda.ViewsHaveSuccessors` (`viewsHaveSuccessors`), and for
`accountability_half` the conditions `QuorumCounts` and `FewFaults`
(`quorumCounts_gen`, `QChorus.Concrete.fewFaults_gen_iff`,
[QuorumCounts.lean](../QuorumCounts.lean),
[ConcreteQuorum.lean](../QChorus/ConcreteQuorum.lean)). -/

-- No `open Veil`: the DSL's scoped keywords collide with contract field names.

namespace System.PaperSetting

open QuantumCadence
open scoped QuantumCadence.Timed
open QChorus (FinalizedAs SpecFinalized HoldsVote HoldsChunk SentVote SentPathVote
  SentFinalized SentChunk HasFinalized Halted)
open Classical

-- Coda's views are `ℕ`; `natViewOrder` is a `def`, so it is made the order here.
attribute [local instance] natViewOrder

/-- **Every view of `ℕ` has a successor** (`Coda.ViewsHaveSuccessors`): the
next number. -/
theorem viewsHaveSuccessors : Coda.ViewsHaveSuccessors ℕ :=
  Coda.viewsHaveSuccessors_of_enum (e := natViewOrderEnum)

variable (n f : ℕ) (hf : 3 * f + 1 ≤ n)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)

/-! ## The quorum system -/

/-- **The paper's quorum system**: validators `Fin n`, quorum sets the sorted
duplicate-free lists `ByzNSet n`, the Byzantine validators those `is_byz`
marks, a supermajority a set of at least `n − f` validators and a "greater
than a third" set one of at least `f+1`. It is the concrete family
`byzNodeSetFinGen` of [ByzQuorum.lean](../ByzQuorum.lean). -/
@[implicit_reducible]
def quorums : ByzNodeSet (Fin n) (ByzNSet n) :=
  byzNodeSetFinGen n f hf is_byz hbyz

/-- The counting facts of `ByzNodeSetCounting` hold at `quorums`
(`byzNodeSetFinGen_counting`). -/
theorem counting : ByzNodeSetCounting (Fin n) (ByzNSet n) (quorums n f hf is_byz hbyz) :=
  byzNodeSetFinGen_counting n f hf is_byz hbyz

/-! ### Notation

`Q` stands for the quorum system `quorums n f hf is_byz hbyz` of the section
variables, and `Cnt` for its counting facts `counting n f hf is_byz hbyz`. The
quorum system is passed explicitly, never left to instance search: at
`Fin (3 * f + 1)` Veil declares a global quorum system of its own. -/

set_option hygiene false in
/-- The quorum system of the setting. -/
local notation "Q" => quorums n f hf is_byz hbyz

set_option hygiene false in
/-- The counting facts at `Q`. -/
local notation "Cnt" => counting n f hf is_byz hbyz

/-- `i` is correct: `Q` does not mark it Byzantine (`QChorus.Correct`). -/
local notation "Correct" => QChorus.Correct (nset := Q)

/-- A quorum set is a member list: `a` is a member of `q` exactly when it is
in the list `q`. -/
theorem member_iff (a : Fin n) (q : ByzNSet n) : (Q).member a q = true ↔ a ∈ q.val :=
  decide_eq_true_iff

/-- A supermajority — "`2f+1` validators" — is a set of at least `n − f`
validators (`n ≤ |q| + f` keeps the subtraction out of the natural numbers);
at `n = 3f+1` that is at least `2f+1`. -/
theorem supermajority_iff (q : ByzNSet n) : (Q).supermajority q ↔ n ≤ q.val.length + f :=
  Iff.rfl

/-- A "greater than a third" set — "`f+1` validators" — is a set of at least
`f+1` validators. -/
theorem greater_than_third_iff (q : ByzNSet n) : (Q).greater_than_third q ↔ f + 1 ≤ q.val.length :=
  Iff.rfl

/-- A validator is correct exactly when `is_byz` does not mark it. -/
theorem correct_iff (i : Fin n) : Correct i ↔ ¬ is_byz i :=
  not_congr decide_eq_true_iff

/-- **What `hbyz` says**: the bound of the setting, stated over the list of
all validators because that is the form the quorum family takes, holds
exactly when `is_byz` marks at most `f` validators. -/
theorem byz_bound_iff :
    (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f ↔
      (Finset.univ.filter is_byz).card ≤ f := by
  rw [QChorus.Concrete.length_filter_ofFn]
  simp only [decide_eq_true_eq]

include hbyz in
/-- **At most `f` validators are Byzantine**: `hbyz`, read as the number of
validators `is_byz` marks. -/
theorem byz_card_le : (Finset.univ.filter is_byz).card ≤ f := by
  have h := hbyz
  rw [QChorus.Concrete.length_filter_ofFn] at h
  simpa only [decide_eq_true_eq] using h

include hf in
/-- `n ≠ 0`, from `3f+1 ≤ n`: the instance `NeZero n` the theorems below take
is always available. -/
theorem neZero : NeZero n := ⟨by omega⟩

variable [NeZero n]

/-! ## The safety theorems

The safety theorems of [System.lean](../System.lean), at `Q`. -/

section Safety

variable {proposer root time : Type} [Inhabited proposer] [Inhabited time] [LinearOrder time]
  {c : Config (Fin n) (ByzNSet n) proposer root time ℕ}
  {st : State (Fin n) (ByzNSet n) proposer root time ℕ}

/-- A reachable state of the composed system at `Q` (`System.Reachable`). -/
local notation "Reachable" => System.Reachable (nset := Q) (cnt := Cnt)

/-- An execution of the composed system at `Q` (`System.Run`). -/
local notation "Run" => System.Run (nset := Q) (cnt := Cnt)

/-- No evidence of misbehaviour, read at `Q` (`System.NoConflictingVotes`). -/
local notation "NoConflictingVotes" => System.NoConflictingVotes (nset := Q)

/-- Finalized on the fast path, at `Q` (`System.FastBacked`). -/
local notation "FastBacked" => System.FastBacked (nset := Q)

/-- Finalized on the fallback path, at `Q` (`System.FallbackBacked`). -/
local notation "FallbackBacked" => System.FallbackBacked (nset := Q)

/-- **Agreement** (Lemma 1 (`lem:qv:agreement`)): no two correct validators
finalize different meta-blocks. -/
theorem agreement (hr : Reachable c st) {i i' : Fin n} {x x' : Block proposer root}
    (hi : Correct i) (hi' : Correct i') (hx : FinalizedAs st i x) (hx' : FinalizedAs st i' x') :
    x = x' :=
  System.agreement (nset := Q) (cnt := Cnt) hr hi hi' hx hx'

/-- A correct validator finalizes at most one meta-block (Section 4.1
(`sec:qv:description`), "finalizes at most once"). -/
theorem finalize_once (hr : Reachable c st) {i : Fin n} {x x' : Block proposer root}
    (hi : Correct i) (hx : FinalizedAs st i x) (hx' : FinalizedAs st i x') : x = x' :=
  System.finalize_once (nset := Q) (cnt := Cnt) hr hi hx hx'

/-- **Speculation** (Lemma 2 (`lem:qv:speculation`)), in the model's
contrapositive form: if no two votes held by correct validators and
attributed to one validator differ, then a meta-block a correct validator
speculatively finalized is the meta-block every correct validator
finalizes. -/
theorem speculation (hr : Reachable c st) (hno : NoConflictingVotes st) {s i : Fin n}
    {x y : Block proposer root} (hs : Correct s) (hi : Correct i) (hx : SpecFinalized st s x)
    (hy : FinalizedAs st i y) : x = y :=
  System.speculation (nset := Q) (cnt := Cnt) hr hno hs hi hx hy

/-- **No correct validator is ever accused** ("transferable proof of its
misbehavior", Section 4.1 (`sec:qv:description`)): two votes held by correct
validators and attributed to one correct validator are equal, and two chunks
held by correct validators from one correct proposer carry one root. -/
theorem evidence_sound (hr : Reachable c st) :
    (∀ j k w (e e' : VoteVec proposer root), Correct j → Correct k → Correct w →
      HoldsVote st j w e → HoldsVote st k w e' → e = e') ∧
    (∀ j k p (v v' : Option root), Correct j → Correct k → Correct (c.pnode p) →
      HoldsChunk st j p v → HoldsChunk st k p v' → v = v') :=
  System.evidence_sound (nset := Q) (cnt := Cnt) hr

/-- **Proposal inclusion** (Lemma 3 (`lem:qv:censorship`), the part after its
first paragraph): if proposer `p` is correct and has sent its chunks under
the root `v`, and every vote a correct validator has sent names `v` for `p`,
then every meta-block a correct validator finalizes has `v` for `p`. -/
theorem inclusion_if_recorded (hr : Reachable c st) {p : proposer} {r : Fin n} {v : Option root}
    (hp : Correct (c.pnode p)) (hsent : SentChunk st p r v)
    (hvotes : ∀ s (e : VoteVec proposer root), Correct s → SentVote st s e → e p = v)
    {i : Fin n} {x : Block proposer root} (hi : Correct i) (hx : FinalizedAs st i x) : x p = v :=
  System.inclusion_if_recorded (nset := Q) (cnt := Cnt) hr hp hsent hvotes hi hx

/-- **Data availability** (Section 4.1 (`sec:qv:availability`)): if a correct
validator finalized a meta-block whose entry for `p` is the root `v`, then
`v` passes the decode/re-encode check, and some correct validator holds votes
naming `v` for `p` from a set `q` of at least `f+1` validators
(`greater_than_third_iff`, `member_iff`). -/
theorem finalized_available (hr : Reachable c st) {i : Fin n} {x : Block proposer root}
    {p : proposer} {v : root} (hi : Correct i) (hx : FinalizedAs st i x) (hxp : x p = some v) :
    c.goodRoot v = true ∧
      ∃ j q, Correct j ∧ (Q).greater_than_third q ∧
        ∀ s, (Q).member s q → ∃ e : VoteVec proposer root, HoldsVote st j s e ∧ e p = some v :=
  System.finalized_available (nset := Q) (cnt := Cnt) hr hi hx hxp

/-- A correct validator broadcasts at most one `Vote` (Lemma 6
(`lem:qv:complexity`), the counts). -/
theorem one_vote (hr : Reachable c st) {s : Fin n} {e e' : VoteVec proposer root} (hs : Correct s)
    (he : SentVote st s e) (he' : SentVote st s e') : e = e' :=
  System.one_vote (nset := Q) (cnt := Cnt) hr hs he he'

/-- A correct validator broadcasts at most one `PathVote` (Lemma 6
(`lem:qv:complexity`)). -/
theorem one_pathvote (hr : Reachable c st) {s : Fin n} {g g' : PathVec proposer root}
    (hs : Correct s) (hg : SentPathVote st s g) (hg' : SentPathVote st s g') : g = g' :=
  System.one_pathvote (nset := Q) (cnt := Cnt) hr hs hg hg'

/-- A correct validator broadcasts at most one `Finalized` message (Lemma 6
(`lem:qv:complexity`)). -/
theorem one_finalized_msg (hr : Reachable c st) {s : Fin n} {x x' : Block proposer root}
    (hs : Correct s) (hx : SentFinalized st s x) (hx' : SentFinalized st s x') : x = x' :=
  System.one_finalized_msg (nset := Q) (cnt := Cnt) hr hs hx hx'

/-- A correct proposer sends each validator at most one chunk (Lemma 6
(`lem:qv:complexity`)). -/
theorem one_chunk (hr : Reachable c st) {p : proposer} {r : Fin n} {v v' : Option root}
    (hp : Correct (c.pnode p)) (hv : SentChunk st p r v) (hv' : SentChunk st p r v') : v = v' :=
  System.one_chunk (nset := Q) (cnt := Cnt) hr hp hv hv'

/-- **Finalizations through the halting gadget, state form** (Claim 1
(`clm:qv:gadget`)): a meta-block a correct validator finalized is backed on
the fast path (`System.FastBacked`: for every proposer, a set of at least
`n − f` validators whose correct members hold the fast entry) or is what a
decision of Coda at a correct validator strips to
(`System.FallbackBacked`). -/
theorem gadget_backed (hr : Reachable c st) {i : Fin n} {x : Block proposer root}
    (hi : Correct i) (hx : FinalizedAs st i x) : FastBacked c st x ∨ FallbackBacked st x :=
  System.gadget_backed (nset := Q) (cnt := Cnt) hr hi hx

/-- **Finalizations through the halting gadget, run form** (Claim 1
(`clm:qv:gadget`)): in every execution of the composed system, if a correct
validator has finalized `x` at step `k`, then at some earlier step a correct
validator finalized `x` on the fast path (`fast_finalize`) or on the fallback
path (`fallback_finalize`). -/
theorem gadget_run (r : Run c) {k : ℕ} {i : Fin n} {x : Block proposer root}
    (hi : Correct i) (hx : FinalizedAs (r.at' k) i x) :
    ∃ m < k, ∃ j, Correct j ∧
      (r.lbl m = .fast_finalize j x ∨ ∃ y, r.lbl m = .fallback_finalize j y x) :=
  System.gadget_run (nset := Q) (cnt := Cnt) r hi hx

end Safety

/-! ## The timed theorems

The timed theorems of [Timed.lean](Timed.lean), at `Q`. The premises
on runs are those of [Premises.md](../../docs/Premises.md) §1 and §3. -/

section Timed

variable {proposer root time : Type} [Inhabited proposer] [Inhabited time]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  {c : Config (Fin n) (ByzNSet n) proposer root time ℕ} {Δ : time}

/-! ### Notation

As in [Timed.lean](Timed.lean), each name below stands for the definition of
the same name ([QChorus/Schedule.lean](../QChorus/Schedule.lean),
[QChorus/Claims.lean](../QChorus/Claims.lean), [Timed.lean](Timed.lean)) at
Coda as the fallback consensus (`fb := fbOf _`), here also at the quorum
system `Q`. The notations supply those arguments and nothing else. -/

/-- Coda as the fallback consensus, at `Q` (`System.fbOf`). -/
local notation "Fb" => fbOf (nset := Q) (cnt := Cnt) _

local notation "TimedRun" => System.TimedRun (nset := Q) (cnt := Cnt)
local notation "CodaAdmissible" => System.CodaAdmissible (nset := Q) (cnt := Cnt)
local notation "STimely" => QChorus.STimely (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "SClock" => QChorus.SClock (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "LInstant" => QChorus.LInstant (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "NDelivery" => QChorus.NDelivery (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "LEager" => QChorus.LEager (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "HaltedBy" => QChorus.HaltedBy (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "ParticipatesBy" => QChorus.ParticipatesBy (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "FinalizedBy" => QChorus.FinalizedBy (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "AllParticipate" => QChorus.AllParticipate (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "ConflictingChunks" => QChorus.ConflictingChunks (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "ChunkHeld" => QChorus.ChunkHeld (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "NegativeVotesHeld" => QChorus.NegativeVotesHeld (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "FallbackPathVotesHeld" =>
  QChorus.FallbackPathVotesHeld (nset := Q) (cnt := Cnt) (fb := Fb)
local notation "VoteEquivocation" => QChorus.VoteEquivocation (nset := Q) (cnt := Cnt) (fb := Fb)

/-- **Proposal inclusion** (Lemma 3 (`lem:qv:censorship`)): in every timed
run of the composed system in which the slot is timely, every correct
proposer `p` has sent its chunks, to every validator, under one root `v` (not
`⊥`), and every meta-block a correct validator finalizes has the entry `v`
for `p`.

Premises: `0 < Δ`, (S-timely), (S-clock), (L-instant). -/
theorem proposal_inclusion (hΔ : 0 < Δ) :
    ∀ r : TimedRun c, STimely Δ r → SClock r →
      LInstant Δ r →
      ∀ p, Correct (c.pnode p) →
        ∃ v : Option root, v ≠ none ∧ (∃ k, ∀ R, SentChunk (r.at' k) p R v) ∧
          ∀ k i (x : Block proposer root), Correct i → FinalizedAs (r.at' k) i x → x p = v :=
  System.proposal_inclusion (nset := Q) (cnt := Cnt) hΔ

/-- **Finalization after a halt** (Claim 2 (`clm:qv:halting`)): in every
timed run of the composed system, if a correct validator has halted by `H`,
then every correct validator that participates by `S` has finalized by
`max(S, H, GST) + Δ`.

Premises: `0 < Δ`; (N-delivery), (L-eager). -/
theorem finalize_after_halt (hΔ : 0 < Δ) :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      ∀ h H, Correct h → HaltedBy r h H →
        ∀ i S, Correct i → ParticipatesBy r i S →
          FinalizedBy r i (max (max S H) r.gst + Δ) :=
  System.finalize_after_halt (nset := Q) (cnt := Cnt) hΔ

/-- **Termination** (Lemma 4 (`lem:qv:termination`)): in every timed run of
the composed system in which Coda's part is admissible, if every correct
validator participates, every correct validator finalizes.

Premises: `0 < Δ`; finitely many proposers; (N-delivery), (L-eager),
(S-clock), `CodaAdmissible`, and every correct validator participates. -/
theorem termination (hΔ : 0 < Δ) [Fintype proposer] :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      SClock r → CodaAdmissible c Δ r → AllParticipate r →
        ∀ i, Correct i → ∃ k, HasFinalized (r.at' k) i :=
  haveI : ByzNodeSetHonestQuorum (Fin n) (ByzNSet n) Q := byzNodeSetFinGen_honest n f hf is_byz hbyz
  System.termination (nset := Q) (cnt := Cnt) hΔ viewsHaveSuccessors

/-- **Halting, first part** (Lemma 5 (`lem:qv:eventualhalting`)): in every
timed run of the composed system in which Coda's part is admissible, if every
correct validator participates, every correct validator halts.

Premises: those of `termination`. -/
theorem eventual_halting (hΔ : 0 < Δ) [Fintype proposer] :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      SClock r → CodaAdmissible c Δ r → AllParticipate r →
        ∀ i, Correct i → ∃ k, Halted (r.at' k) i :=
  haveI : ByzNodeSetHonestQuorum (Fin n) (ByzNSet n) Q := byzNodeSetFinGen_honest n f hf is_byz hbyz
  System.eventual_halting (nset := Q) (cnt := Cnt) hΔ viewsHaveSuccessors

/-- **Halting, second part** (Lemma 5 (`lem:qv:eventualhalting`)): in every
timed run of the composed system, if every correct validator has finalized by
`T₀`, every correct validator has halted by `max(T₀, GST) + Δ`.

Premises: `0 < Δ`; (N-delivery), (L-eager). -/
theorem halting_by (hΔ : 0 < Δ) :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      ∀ T₀, (∀ i, Correct i → FinalizedBy r i T₀) →
        ∀ i, Correct i → HaltedBy r i (max T₀ r.gst + Δ) :=
  haveI : ByzNodeSetHonestQuorum (Fin n) (ByzNSet n) Q := byzNodeSetFinGen_honest n f hf is_byz hbyz
  System.halting_by (nset := Q) (cnt := Cnt) hΔ

/-- **The halting bound** (Section 4.1 (`sec:qv:description`), "On
halting"): in every timed run of the composed system, if a correct validator
has halted by `H` and every correct validator participates by `T₀`, every
correct validator has halted by `max(T₀, H, GST) + 2Δ`.

Premises: `0 < Δ`; (N-delivery), (L-eager). -/
theorem halting_bound (hΔ : 0 < Δ) :
    ∀ r : TimedRun c, NDelivery Δ r → LEager r →
      ∀ h H, Correct h → HaltedBy r h H →
        ∀ T₀, (∀ i, Correct i → ParticipatesBy r i T₀) →
          ∀ i, Correct i → HaltedBy r i (max (max T₀ H) r.gst + 2 • Δ) :=
  haveI : ByzNodeSetHonestQuorum (Fin n) (ByzNSet n) Q := byzNodeSetFinGen_honest n f hf is_byz hbyz
  System.halting_bound (nset := Q) (cnt := Cnt) hΔ

/-- **Accountability under `⌊f/2⌋` faults** (Lemma 7 (`lem:qv:acc-half`)):
at `n = 3f+1` validators (`hn`), at most `⌊f/2⌋` of them Byzantine (`hhalf`:
`is_byz` marks at most `f / 2` validators, natural-number division), and the
deadlines `D + Δ`, `D + 2Δ`: in every timed run of the composed system in
which the slot is timely, if some correct validator has not finalized by
`D + 2Δ`, then for some proposer `p` correct validators hold two chunks of
`p` with different roots, or a chunk of `p` and votes negative at `p` from
`⌊f/2⌋ + 1` validators.

Premises: `0 < Δ`; (S-config), written out; (S-timely), (N-delivery),
(L-eager), (L-instant), (S-clock). -/
theorem accountability_half (hn : n = 3 * f + 1) (hhalf : (Finset.univ.filter is_byz).card ≤ f / 2)
    (hΔ : 0 < Δ) (hcfg : c.t_path = c.t_dead + Δ ∧ c.t_adopt = c.t_dead + 2 • Δ) :
    ∀ r : TimedRun c, STimely Δ r → NDelivery Δ r →
      LEager r → LInstant Δ r → SClock r →
      (∃ i, Correct i ∧ ¬ FinalizedBy r i (c.t_dead + 2 • Δ)) →
      ∃ p, ConflictingChunks r p ∨
        (ChunkHeld r p ∧ NegativeVotesHeld r p (f / 2 + 1)) := by
  subst hn
  exact System.accountability_half (nset := quorums _ f hf is_byz hbyz) (cnt := counting _ f hf is_byz hbyz)
    f hΔ (quorumCounts_gen f is_byz hbyz)
    ((QChorus.Concrete.fewFaults_gen_iff _ f hf is_byz hbyz f).mpr hhalf) hcfg

/-- **Accountability under `f` faults** (Lemma 8 (`lem:qv:acc-f`)): with the
deadlines `D + Δ`, `D + 2Δ`, in every timed run of the composed system in
which the slot is timely and Coda's part is admissible, if some correct
validator has not finalized by `D + 4Δ`, then for some proposer `p` a correct
validator holds path votes from a set of at least `n − f` validators whose
entries for `p` are fallback entries, or two correct validators hold two
votes of one validator whose entries for `p` differ.

Premises: `0 < Δ`; finitely many proposers; (S-config), written out;
(S-timely), (N-delivery), (L-eager), (S-clock), `CodaAdmissible`. -/
theorem accountability_f (hΔ : 0 < Δ) (hcfg : c.t_path = c.t_dead + Δ ∧ c.t_adopt = c.t_dead + 2 • Δ)
    [Fintype proposer] :
    ∀ r : TimedRun c, STimely Δ r → NDelivery Δ r →
      LEager r → SClock r → CodaAdmissible c Δ r →
      (∃ i, Correct i ∧ ¬ FinalizedBy r i (c.t_dead + 4 • Δ)) →
      ∃ p, FallbackPathVotesHeld r p ∨ VoteEquivocation r p :=
  haveI : ByzNodeSetHonestQuorum (Fin n) (ByzNSet n) Q := byzNodeSetFinGen_honest n f hf is_byz hbyz
  System.accountability_f (nset := Q) (cnt := Cnt) hΔ hcfg viewsHaveSuccessors

end Timed

end System.PaperSetting

/-! ## Axiom pins

Each theorem rests on Lean's standard axioms at most, and on no `sorry`. -/

/--
info: 'System.PaperSetting.viewsHaveSuccessors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.viewsHaveSuccessors

/--
info: 'System.PaperSetting.counting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.counting

/--
info: 'System.PaperSetting.member_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.member_iff

/--
info: 'System.PaperSetting.supermajority_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.supermajority_iff

/--
info: 'System.PaperSetting.greater_than_third_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.greater_than_third_iff

/--
info: 'System.PaperSetting.correct_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.correct_iff

/--
info: 'System.PaperSetting.byz_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.byz_bound_iff

/--
info: 'System.PaperSetting.byz_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.byz_card_le

/--
info: 'System.PaperSetting.neZero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.neZero

/--
info: 'System.PaperSetting.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.agreement

/--
info: 'System.PaperSetting.finalize_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.finalize_once

/--
info: 'System.PaperSetting.speculation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.speculation

/--
info: 'System.PaperSetting.evidence_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.evidence_sound

/--
info: 'System.PaperSetting.inclusion_if_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.inclusion_if_recorded

/--
info: 'System.PaperSetting.finalized_available' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.finalized_available

/--
info: 'System.PaperSetting.one_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_vote

/--
info: 'System.PaperSetting.one_pathvote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_pathvote

/--
info: 'System.PaperSetting.one_finalized_msg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_finalized_msg

/--
info: 'System.PaperSetting.one_chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.one_chunk

/--
info: 'System.PaperSetting.gadget_backed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.gadget_backed

/--
info: 'System.PaperSetting.gadget_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.gadget_run

/--
info: 'System.PaperSetting.proposal_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.proposal_inclusion

/--
info: 'System.PaperSetting.finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.finalize_after_halt

/--
info: 'System.PaperSetting.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.termination

/--
info: 'System.PaperSetting.eventual_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.eventual_halting

/--
info: 'System.PaperSetting.halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.halting_by

/--
info: 'System.PaperSetting.halting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.halting_bound

/--
info: 'System.PaperSetting.accountability_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.accountability_half

/--
info: 'System.PaperSetting.accountability_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms System.PaperSetting.accountability_f
