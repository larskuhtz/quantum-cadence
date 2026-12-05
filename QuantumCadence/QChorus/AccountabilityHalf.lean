import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.Liveness.Timely

/-! # QChorus.AccountabilityHalf — accountability under `⌊f/2⌋` faults

Lemma 7 (`lem:qv:acc-half`), `AccountabilityHalfClaim`
([Claims.lean](Claims.lean)), proven for every fallback consensus that meets
the safety level of the contract; the fallback consensus is not involved.

The proof follows the paper's. If a correct validator halts by `D + Δ`,
Claim 2 (`clm:qv:halting`, `QChorus.finalize_after_halt`) makes every
correct validator finalize by `D + 2Δ`. Otherwise the timeline of the
timely slot ([Liveness/Timely.lean](Liveness/Timely.lean)) runs: every
correct validator sends its path vote by `D + Δ`, and if all of them were
fast, every correct validator would finalize by `D + 2Δ` on the fast path
(`fast_path_by`). So some correct validator formed a fallback entry for some
proposer, holding then every correct vote (`timely_votes_before_entry`), and
no supermajority of its votes named one value; counting at `n = 3f+1` with
at most `⌊f/2⌋` Byzantine validators (`vote_count_evidence`) gives the
evidence. -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical
open Liveness

section AccountabilityHalf

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-! ## Counting -/

omit [Inhabited node] [Inhabited nodeset] cnt in
/-- **At least `n − ⌊f/2⌋` validators are correct**, at `n = 3f+1` with at most
`⌊f/2⌋` Byzantine ones. -/
theorem card_correct_ge [Fintype node] {f : Nat} (hQC : QuorumCounts (node := node) f)
    (hFF : FewFaults (node := node) f) :
    3 * f + 1 ≤ (Finset.univ.filter (fun a => ¬ nset.is_byz a = true)).card + f / 2 := by
  have h1 : (Finset.univ.filter (fun a => nset.is_byz a = true)).card +
      (Finset.univ.filter (fun a => ¬ nset.is_byz a = true)).card = (Finset.univ : Finset node).card :=
    Finset.card_filter_add_card_filter_not _
  rw [Finset.card_univ, hQC.card_nodes] at h1
  unfold FewFaults at hFF
  omega

omit [Inhabited node] [Inhabited nodeset] cnt in
/-- **The correct validators form a supermajority** at `n = 3f+1` with at most
`⌊f/2⌋` Byzantine validators: there are at least `2f+1` of them, and every
set of validators is a quorum set (`QuorumCounts`). -/
theorem correctQuorumExists_of_counts [Fintype node] {f : Nat}
    (hQC : QuorumCounts (node := node) f) (hFF : FewFaults (node := node) f) :
    CorrectQuorumExists (node := node) := by
  have hCc := card_correct_ge hQC hFF
  obtain ⟨q, hq⟩ := hQC.every_set (Finset.univ.filter (fun a => ¬ nset.is_byz a = true))
  refine ⟨q, (hQC.supermajority_iff q).mpr (by rw [hq]; omega), fun a ha => ?_⟩
  have : a ∈ members (node := node) q := by simp [members, ha]
  rw [hq] at this
  simpa using this

variable {th : QTheory}

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- **The counting step of Lemma 7 (`lem:qv:acc-half`).** At a reachable state,
let the correct validator `w` hold the vote of every correct validator, and
let no supermajority of the votes it holds name one value for proposer `p`
(the guard of a fallback entry, Algorithm 1, line 51 (`ln:qv:decode`)).
Then, at `n = 3f+1` with at most `⌊f/2⌋` Byzantine validators, correct
validators hold two chunks of `p` under different roots, or a correct
validator holds a chunk of `p` and `w` holds at least `⌊f/2⌋ + 1` votes,
from different validators, negative for `p`.

The paper's count: at most `2f` of the correct votes are negative for `p`,
so at least `n − ⌊f/2⌋ − 2f ≥ 1` are positive, and a correct validator that
votes positive holds the chunk (the model's `vote_chunks`). If two of them
name different roots, that is item (1). Otherwise at most `2f` are positive,
so at least `n − ⌊f/2⌋ − 2f ≥ ⌊f/2⌋ + 1` are negative: item (2). -/
theorem vote_count_evidence [Fintype node] {f : Nat} (hQC : QuorumCounts (node := node) f)
    (hFF : FewFaults (node := node) f) {st : QState} (hr : (QSys).reachable th st) {w : node}
    {p : proposer}
    (hguard : ¬ ∃ q x, nset.supermajority q ∧
      ∀ S, nset.member S q = true → ∃ E, HoldsVote st w S E ∧ th.vent E p = x)
    (hheld : ∀ s, Correct s → ∃ e, SentVote st s e ∧ HoldsVote st w s e) :
    (∃ j k v v', Correct j ∧ Correct k ∧ HoldsChunk st j p v ∧ HoldsChunk st k p v' ∧ v ≠ v') ∨
    ((∃ j v, Correct j ∧ HoldsChunk st j p v) ∧
      ∃ W : Finset node, f / 2 + 1 ≤ W.card ∧
        ∀ x ∈ W, ∃ e, HoldsVote st w x e ∧ th.vent e p = th.bot) := by
  -- the vote `w` holds from each correct validator, which that validator sent
  let ev : node → vvec := fun s => if h : Correct s then (hheld s h).choose else default
  have hev : ∀ s, Correct s → SentVote st s (ev s) ∧ HoldsVote st w s (ev s) := fun s hs => by
    simp only [ev, dif_pos hs]; exact (hheld s hs).choose_spec
  -- correct validators whose held votes all name one value are at most `2f`
  have hsmall : ∀ (A : Finset node) (x : val),
      (∀ a ∈ A, Correct a ∧ th.vent (ev a) p = x) → A.card ≤ 2 * f := by
    intro A x hA
    by_contra hlt
    obtain ⟨q, hq⟩ := hQC.every_set A
    refine hguard ⟨q, x, (hQC.supermajority_iff q).mpr (by rw [hq]; omega), fun S hS => ?_⟩
    have hSA : S ∈ A := by rw [← hq]; simp [members, hS]
    obtain ⟨hSc, hSx⟩ := hA S hSA
    exact ⟨ev S, (hev S hSc).2, hSx⟩
  let C := Finset.univ.filter (fun a => ¬ nset.is_byz a = true)
  have hCc : 3 * f + 1 ≤ C.card + f / 2 := card_correct_ge hQC hFF
  have hsplit : (C.filter (fun s => th.vent (ev s) p = th.bot)).card +
      (C.filter (fun s => ¬ th.vent (ev s) p = th.bot)).card = C.card :=
    Finset.card_filter_add_card_filter_not _
  have hmemN : ∀ a, a ∈ C.filter (fun s => th.vent (ev s) p = th.bot) ↔
      Correct a ∧ th.vent (ev a) p = th.bot := fun a => by simp [C]
  have hmemP : ∀ a, a ∈ C.filter (fun s => ¬ th.vent (ev s) p = th.bot) ↔
      Correct a ∧ th.vent (ev a) p ≠ th.bot := fun a => by simp [C]
  have hNeg := hsmall _ th.bot fun a ha => (hmemN a).mp ha
  have hPos0 : 0 < (C.filter (fun s => ¬ th.vent (ev s) p = th.bot)).card := by omega
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hPos0
  obtain ⟨hs₀c, hs₀b⟩ := (hmemP s₀).mp hs₀
  -- a correct validator that votes positive holds the chunk
  have hchunk : ∀ s, Correct s → th.vent (ev s) p ≠ th.bot →
      HoldsChunk st s p (th.vent (ev s) p) := fun s hs hne =>
    QChorus.reachable_vote_chunks hr s (ev s) p ⟨hs, (hev s hs).1, hne⟩
  by_cases hdiff : ∃ s, Correct s ∧ th.vent (ev s) p ≠ th.bot ∧
      th.vent (ev s) p ≠ th.vent (ev s₀) p
  · obtain ⟨s, hs, hne, hd⟩ := hdiff
    exact Or.inl ⟨s, s₀, _, _, hs, hs₀c, hchunk s hs hne, hchunk s₀ hs₀c hs₀b, hd⟩
  · have hsame : ∀ s, Correct s → th.vent (ev s) p ≠ th.bot →
        th.vent (ev s) p = th.vent (ev s₀) p := fun s hs hne =>
      Classical.byContradiction fun hd => hdiff ⟨s, hs, hne, hd⟩
    have hPos := hsmall _ (th.vent (ev s₀) p) fun a ha =>
      let ⟨hac, hab⟩ := (hmemP a).mp ha
      ⟨hac, hsame a hac hab⟩
    refine Or.inr ⟨⟨s₀, _, hs₀c, hchunk s₀ hs₀c hs₀b⟩,
      C.filter (fun s => th.vent (ev s) p = th.bot), by omega, fun x hx => ?_⟩
    obtain ⟨hxc, hxb⟩ := (hmemN x).mp hx
    exact ⟨ev x, (hev x hxc).2, hxb⟩

/-! ## Lemma 7 -/

/-- **Accountability under `⌊f/2⌋` faults** (Lemma 7 (`lem:qv:acc-half`)) —
"Suppose that the slot is timely and that at most `⌊f/2⌋` validators are
Byzantine. If some correct validator has not finalized by time `D + 2Δ`,
then there exists a proposer `p_j` such that the correct validators
collectively hold either (1) two `Chunk` messages signed by `p_j` that carry
different roots, or (2) a `Chunk` message signed by `p_j` together with at
least `⌊f/2⌋ + 1` `Vote` messages, from different validators, whose entry
for `p_j` is negative."

The paper's proof: if a correct validator halts by `D + Δ`, every correct
validator finalizes by `D + 2Δ` (Claim 2 (`clm:qv:halting`)). Otherwise
every correct validator broadcasts its path vote by `D + Δ`; were all their
entries fast, a correct validator that has not finalized would hold
matching fast entries from `n − t ≥ 2f + 1` of them and finalize by
`D + 2Δ`. So some correct validator issued a fallback entry for some `p_j`,
having received the votes of all correct validators, and its count of them
gives (1) or (2).

Premises used: `0 < Δ`, `QuorumCounts f`, `FewFaults f`, (S-config) (of it,
only `t_path = D + Δ`), `VectorsExist`; (S-timely), (N-delivery), (L-eager),
(L-instant) (of it, only its vote part), (S-clock). -/
theorem accountability_half [Fintype node] (f : Nat) (th : QTheory) (Δ : time) :
    AccountabilityHalfClaim f th Δ := by
  intro hpos hQC hFF hcfg hv r hT hN hE hI hS ⟨i, hi, hnf⟩
  have hcq := correctQuorumExists_of_counts hQC hFF
  obtain ⟨s, hsD, hgs, hpart⟩ := id hT
  have hsle : s ≤ th.t_dead := start_le_dead hpos.le hsD
  have hDle : th.t_dead ≤ th.t_dead + Δ := le_add_of_nonneg_right hpos.le
  have hgD : r.gst ≤ th.t_dead + Δ := le_trans hgs (le_trans hsle hDle)
  have h2 : th.t_dead + 2 • Δ = th.t_dead + Δ + Δ := by rw [two_nsmul, add_assoc]
  by_cases hnh : NoHaltBy r (th.t_dead + Δ)
  swap
  · -- a correct validator has halted by `D + Δ`: Claim 2
    obtain ⟨n, h, hh, hcn, hhalt⟩ : ∃ n h, Correct h ∧ r.clk n ≤ th.t_dead + Δ ∧
        Halted (r.at' n) h := by
      by_contra hc
      exact hnh fun n h hcn hh hhalt => hc ⟨n, h, hh, hcn, hhalt⟩
    have hfin := finalize_after_halt th Δ hpos inferInstance r hN hE h (th.t_dead + Δ) hh
      ⟨n, hcn, hhalt⟩ i s hi (hpart i hi)
    rw [max_eq_right (le_trans hsle hDle), max_eq_left hgD, ← h2] at hfin
    exact absurd hfin hnf
  -- every correct validator has sent its path vote by `D + Δ`
  obtain ⟨Np, hcNp, hNp⟩ := timely_pathvoted hpos hv hcq hcfg.1 hT hS hE hN hnh hi
  by_cases hfast : ∀ j, Correct j → ∀ F, SentPathVote (r.at' Np) j F → ∀ p, th.pfast F p = true
  · -- all fast: the fast path by `D + 2Δ`
    refine absurd (FinalizedBy.mono r (fast_path_by hpos hv hcq hN hE (N := Np)
      (fun s hs => let ⟨F, hF⟩ := (hNp s hs).2; ⟨F, hF, hfast s hs F hF⟩) hi (hNp i hi).1) ?_) hnf
    rw [h2]; gcongr
    exact r.ref_le hcNp hgD
  -- some correct validator formed a fallback entry, at a step `m`
  obtain ⟨j, hj, F, hF, p, hpF⟩ : ∃ j, Correct j ∧ ∃ F, SentPathVote (r.at' Np) j F ∧
      ∃ p, th.pfast F p = false := by
    by_contra hc
    exact hfast fun j hj F hF p => Classical.byContradiction fun hp =>
      hc ⟨j, hj, F, hF, p, by simpa using hp⟩
  have hefb : EntryFb (r.at' Np) j p (th.pval F p) := by
    rcases QChorus.reachable_pathvote_entries (r.reachable Np) j F p ⟨hj, hF⟩ with h | h
    · rw [h.1] at hpF; cases hpF
    · exact h.2
  obtain ⟨m, -, hlbl⟩ := entryFb_step r hefb
  -- at that step no supermajority of the votes `j` holds names one value for `p`
  have hguard : ¬ ∃ q x, nset.supermajority q ∧
      ∀ S, nset.member S q = true → ∃ E, HoldsVote (r.at' m) j S E ∧ th.vent E p = x := by
    have he := enabled_step r m
    rcases hlbl with hl | ⟨hl, -⟩ <;> rw [hl] at he
    · exact (enabled_entry_fb_root_iff.mp he).2.2.2.2.2.1
    · exact (enabled_entry_fb_bot_iff.mp he).2.2.2.2.2.1
  have hm : IsFallbackEntryOf j (r.lbl m) := by
    rcases hlbl with hl | ⟨hl, -⟩ <;> simp [hl, IsFallbackEntryOf]
  -- and `j` holds every correct vote
  have hheld := timely_votes_before_entry hpos hv hcfg.1 hT hS hE hI (hnh.mono hDle) hj hm
  rcases vote_count_evidence hQC hFF (r.reachable m) hguard hheld with
    ⟨j', k, v, v', hj', hk, h1, h1', hne⟩ | ⟨⟨j', v, hj', h1⟩, W, hW, hWv⟩
  · exact ⟨p, Or.inl ⟨m, j', k, v, v', hj', hk, h1, h1', hne⟩⟩
  · exact ⟨p, Or.inr ⟨⟨m, j', v, hj', h1⟩, W, hW, fun x hx =>
      let ⟨e, he, hb⟩ := hWv x hx; ⟨m, j, e, hj, he, hb⟩⟩⟩

end AccountabilityHalf

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.vote_count_evidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.vote_count_evidence

/--
info: 'QChorus.accountability_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.accountability_half
