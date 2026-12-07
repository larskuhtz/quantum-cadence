import QuantumCadence.QChorus.Liveness.Timely

/-! # QChorus.Inclusion — proposal inclusion

Lemma 3 (`lem:qv:censorship`), `ProposalInclusionClaim`
([Claims.lean](Claims.lean)), proven for every fallback consensus that meets
the safety level of the contract.

The paper's proof has two parts. The first is timed: in a timely slot every
correct validator holds a correct proposer's chunk when it votes, so every
vote a correct validator casts is positive for the proposer's root. That is
`timely_chunk_at_vote` ([Liveness/Timely.lean](Liveness/Timely.lean)), from
(S-timely), (S-clock) and (L-instant), and `correct_votes_name_root` below.
The second is a statement about reachable states: if every correct vote is
positive for the root, every meta-block a correct validator finalizes has
the root for that proposer. The model declares it as the safety property
`inclusion_if_recorded` ([QChorus.lean](../QChorus.lean)), which its
certificate ([Certify.lean](Certify.lean)) proves. -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical
open Liveness

section Inclusion

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

variable {th : QTheory}

/-- **Every vote a correct validator casts is positive for a correct
proposer's root**, in a timely slot: if the correct proposer `p` has sent
validator `R`'s chunk under the root `v`, every vote any correct validator
has sent has the entry `v` for `p`. The vote rule (Algorithm 1, line 46
(`ln:qv:vote`)) puts the root of the held chunk into the vote, the
validator holds a chunk of `p` when it votes (`timely_chunk_at_vote`), and
`p` sends one root to everybody (the model's `rcv_chunk_backed` and
`chunk_sent`). Premises: (S-timely), (S-clock), (L-instant). -/
theorem correct_votes_name_root {Δ : time} (hΔ : 0 < Δ) {r : QRun th} (hT : STimely Δ r) (hS : SClock r)
    (hI : LInstant Δ r) {p : proposer} (hp : Correct (th.pnode p)) {n₀ : Nat} {R : node} {v : val}
    (hsent : SentChunk (r.at' n₀) p R v) :
    ∀ n s e, Correct s → SentVote (r.at' n) s e → th.vent e p = v := by
  intro n s e hs he
  obtain ⟨m, -, hm | hm⟩ := vote_step_of_sent r he
  swap
  · -- a decline: impossible, since `s` participates by `D − Δ < D`
    exfalso
    obtain ⟨s0, hsD, -, hpart⟩ := hT
    obtain ⟨nj, hcj, hpj⟩ := hpart s hs
    have htr := r.steps m
    rw [hm] at htr
    obtain ⟨hnp, hD⟩ := decline_guard htr
    rcases le_or_gt nj m with h | h
    · exact hnp (participating_mono r h hpj)
    · have hDm : th.t_dead ≤ r.clk m := by rw [hS.clock_is_now m]; exact hD
      have hlt : s0 < th.t_dead := by rw [← hsD]; exact lt_add_of_pos_right _ hΔ
      exact absurd (le_trans hDm (le_trans (r.clk_le_of_le h.le) hcj)) (not_le.mpr hlt)
  -- the root of a chunk `s` holds from `p` at `m` is `v`
  have hroot : ∀ w, HoldsChunk (r.at' m) s p w → w = v := fun w hw => by
    have h1 : SentChunk (r.at' (max m n₀)) p s w := sentChunk_mono r (le_max_left _ _)
      (QChorus.reachable_rcv_chunk_backed (r.reachable m) s p w ⟨hs, hp, hw⟩)
    have h2 : SentChunk (r.at' (max m n₀)) p R v := sentChunk_mono r (le_max_right _ _) hsent
    exact (QChorus.reachable_chunk_sent (r.reachable (max m n₀)) p s R w v ⟨h1, h2⟩).2.2.2
  obtain ⟨w, hw⟩ := timely_chunk_at_vote hT hS hI hp hs hm
  have he' : Enabled QSys th (r.at' m) (.vote s e) := hm ▸ enabled_step r m
  obtain ⟨-, -, -, hent⟩ := enabled_vote_iff.mp he'
  rcases hent p with ⟨w', hw', hv'⟩ | ⟨hno, -⟩
  · rw [hv']; exact hroot w' hw'
  · exact absurd hw (hno w)

/-- **Proposal inclusion** (Lemma 3 (`lem:qv:censorship`)) — "Quantum Chorus
satisfies proposal inclusion: if the slot is timely, the finalized block
contains the proposals of all correct proposers."

In a timely slot, every correct proposer `p` has sent its chunks, to every
validator, under one root `v ≠ ⊥`, and every meta-block a correct validator
finalizes has the entry `v` for `p`. The paper's proof: every correct
validator receives `p`'s chunk by the deadline and so votes positive for
its root; then every fast entry, fallback entry, adoption and input for `p`
is that root, and strong unanimity and obligation carry it through the
fallback consensus (the model's `inclusion_if_recorded`).

Premises: those of the claim, (S-timely), (S-clock) (of it, only that the
clock is the model's `now`) and (L-instant) (of it, only its chunk part). -/
theorem proposal_inclusion (th : QTheory) (Δ : time) : ProposalInclusionClaim th Δ := by
  intro hΔ r hT hS hI p hp
  obtain ⟨s, -, -, hpart⟩ := id hT
  obtain ⟨n₀, -, hpp⟩ := hpart (th.pnode p) hp
  obtain ⟨v, hvb, -, hsent⟩ := proposer_chunks (r.reachable n₀) p hp hpp
  have hvotes := correct_votes_name_root hΔ hT hS hI hp (hsent default)
  refine ⟨v, hvb, ⟨n₀, hsent⟩, fun n i x hi hx => ?_⟩
  have hk := r.reachable (max n n₀)
  exact QChorus.reachable_inclusion_if_recorded hk p v
    ⟨hp, ⟨default, sentChunk_mono r (le_max_right _ _) (hsent default)⟩,
      fun S E ⟨hS', hE'⟩ => hvotes _ S E hS' hE'⟩
    i x ⟨hi, finalizedAs_mono r (le_max_left _ _) hx⟩

end Inclusion

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.correct_votes_name_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.correct_votes_name_root

/--
info: 'QChorus.proposal_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.proposal_inclusion
