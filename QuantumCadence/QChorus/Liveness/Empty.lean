import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.Liveness.Pipeline

/-! # QChorus.Liveness.Empty — a slot every correct validator declines ends empty

`QChorus.empty_termination` (`EmptyTerminationClaim`,
[Claims.lean](../Claims.lean)): if every correct validator has declined by
`t`, and no correct validator participates before `max(t, GST) + 2Δ`, every
correct validator has finalized the empty meta-block by `max(t, GST) + 2Δ`
and has halted by `max(t, GST) + 3Δ`. The argument is case B of
[FixedSchedule.md](../../../docs/FixedSchedule.md) §4.3; with `T = max(t, GST)`:

* **The meta-block is empty** whatever the timing (`finalized_empty`): every
  correct validator's vote is its decline vote, `⊥` at every proposer (the
  model's `one_vote`, `declined_voted` and `declined_vote_empty`), so the
  model's `exclusion_if_unvoted` makes every finalized meta-block `⊥` at
  every proposer.
* **If a correct validator halts by `T + Δ`**, Claim 2 (`clm:qv:halting`),
  read with "active" (`QChorus.finalize_after_halt`), makes every correct
  validator, active since it declined, finalize by `T + 2Δ`.
* **Otherwise**, the decline votes of the correct validators reach every
  correct validator by `T + Δ` (they are owed to a validator that has only
  declined: every entry is `⊥`); a supermajority of them is correct, so each
  validator, which does not participate yet, forms the fast entry for `⊥` at
  every proposer and sends its path vote, fast for `⊥` everywhere
  (`pathvotes_by_empty`). Those path votes reach every correct validator by
  `T + 2Δ` (owed for the same reason), which then sees the fast-path
  threshold for `⊥` at every proposer and finalizes on the fast path
  (`finalized_by_empty`). A validator that starts participating at `T + 2Δ`
  exactly may finalize as a participant; what it finalizes is still the
  empty meta-block.
* **Halting**: every correct validator has finalized by `T + 2Δ`, so the
  second part of Lemma 5 (`lem:qv:eventualhalting`, `QChorus.halting_by`)
  makes every one halt by `T + 3Δ`.

No step of the argument is a fallback step, and none reads a vote with a
positive entry or a path vote that is not fast for `⊥`: the argument uses
(N-delivery) only in its weaker form
([FixedSchedule.md](../../../docs/FixedSchedule.md) §5.1). -/

namespace QChorus

namespace Liveness

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical

section Empty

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

variable {th : QTheory}

/-! ## Facts about reachable states -/

section States

variable {st : QState}

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- A correct validator that does not participate has no fallback entry (the
model's `nonpart_no_fallback`). -/
theorem nonpart_no_efb (hr : (QSys).reachable th st) {i : node} (hi : Correct i)
    (hnp : ¬ Participating st i) (p : proposer) (v : val) : ¬ EntryFb st i p v :=
  (QChorus.reachable_nonpart_no_fallback hr i ⟨hi, hnp⟩).2.1 p v

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- Every fast entry, every fast-path threshold and the path vote of a
correct validator that does not participate are for `⊥` (the model's
`nonpart_empty_only`). -/
theorem nonpart_empty (hr : (QSys).reachable th st) {i : node} (hi : Correct i)
    (hnp : ¬ Participating st i) :
    (∀ p v, EntryFast st i p v → v = th.bot) ∧ (∀ p v, FastQuorum st i p v → v = th.bot) ∧
      (∀ f p, SentPathVote st i f → th.pfast f p = true ∧ th.pval f p = th.bot) :=
  QChorus.reachable_nonpart_empty_only hr i ⟨hi, hnp⟩

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- A correct validator that has declined has sent a vote, and every vote it
has sent is `⊥` at every proposer (the model's `declined_voted` and
`declined_vote_empty`). -/
theorem declined_vote (hr : (QSys).reachable th st) {i : node} (hi : Correct i)
    (hd : Declined st i) :
    (∃ e, SentVote st i e) ∧ ∀ e p, SentVote st i e → th.vent e p = th.bot :=
  ⟨QChorus.reachable_declined_voted hr i ⟨hi, hd⟩,
    fun e p he => QChorus.reachable_declined_vote_empty hr i e p ⟨hi, hd, he⟩⟩

end States

/-! ## Along a run -/

section Run

variable {r : QRun th}

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- Having declined stays. -/
theorem declined_mono {i : node} {n m : Nat} (h : n ≤ m) (hd : Declined (r.at' n) i) :
    Declined (r.at' m) i :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_declined.mono htr i) h hd

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- **Every correct vote is empty** once every correct validator has
declined at some point of the run: a correct validator's one vote is its
decline vote. -/
theorem vote_empty (hdecl : ∀ i, Correct i → ∃ n, Declined (r.at' n) i) {n : Nat} {s : node}
    {e : vvec} (hs : Correct s) (he : SentVote (r.at' n) s e) (p : proposer) :
    th.vent e p = th.bot := by
  obtain ⟨d, hd⟩ := hdecl s hs
  exact (declined_vote (r.reachable (max n d)) hs (declined_mono (le_max_right _ _) hd)).2 e p
    (sentVote_mono r (le_max_left _ _) he)

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- **Only the empty meta-block is finalized** once every correct validator
has declined at some point of the run (the model's `exclusion_if_unvoted`,
with `vote_empty`). -/
theorem finalized_empty (hdecl : ∀ i, Correct i → ∃ n, Declined (r.at' n) i) {n : Nat}
    {i : node} {x : fmb} (hi : Correct i) (hx : FinalizedAs (r.at' n) i x) (p : proposer) :
    th.fent x p = th.bot :=
  QChorus.reachable_exclusion_if_unvoted (r.reachable n) p
    (fun _ _ ⟨hs, he⟩ => vote_empty hdecl hs he p) i x ⟨hi, hx⟩

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- **The correct validators have declined together**: if each has declined
by `t`, and some validator is correct, then at one index whose clock is at
most `t` every correct validator has declined. -/
theorem declined_together [Finite node] {t : time} (hdecl : ∀ i, Correct i → DeclinedBy r i t)
    {j : node} (hj : Correct j) :
    ∃ N, r.clk N ≤ t ∧ ∀ i, Correct i → Declined (r.at' N) i := by
  obtain ⟨n0, hc0, -⟩ := hdecl j hj
  obtain ⟨N, -, hc, hall⟩ := assemble r (fun i st => Correct i → Declined st i)
    (fun i st l st' htr h hi => QChorus.local_declined.mono htr i (h hi)) hc0 (fun i => by
      by_cases hi : Correct i
      · obtain ⟨n, hc, hd⟩ := hdecl i hi
        exact ⟨max n0 n, le_max_left _ _, le_trans (clk_max_le r hc0 hc) (max_self _).le,
          fun _ => declined_mono (le_max_right _ _) hd⟩
      · exact ⟨n0, le_rfl, hc0, fun h => absurd h hi⟩)
  exact ⟨N, hc, hall⟩

variable {Δ : time}

/-- **The decline votes are held by `max(τ, GST) + Δ`**: from an index `N` at
which every correct validator has declined, every correct validator holds a
vote of every correct validator, or has halted, at one index with clock at
most `max(τ, GST) + Δ`. The votes are `⊥` at every proposer, so they are
owed to a validator that has only declined. -/
theorem decline_votes_held [Finite node] (hN : NDelivery Δ r) (hΔ : 0 ≤ Δ) {N : Nat}
    (hdN : ∀ i, Correct i → Declined (r.at' N) i) :
    ∃ k, N ≤ k ∧ r.clk k ≤ r.ref N + Δ ∧
      ∀ j, Correct j → Halted (r.at' k) j ∨ ∀ s, Correct s → ∃ E, HoldsVote (r.at' k) j s E := by
  have hN0 : r.clk N ≤ r.ref N + Δ := le_trans (r.clk_le_ref N) (le_add_of_nonneg_right hΔ)
  have hdecl : ∀ i, Correct i → ∃ n, Declined (r.at' n) i := fun i hi => ⟨N, hdN i hi⟩
  let e : node → vvec := fun s => if h : ∃ e, SentVote (r.at' N) s e then h.choose else default
  have hQ : ∀ s, Correct s → Correct s ∧ SentVote (r.at' N) s (e s) := fun s hs => by
    have hsent := (declined_vote (r.reachable N) hs (hdN s hs)).1
    exact ⟨hs, by simp only [e, dif_pos hsent]; exact hsent.choose_spec⟩
  exact assemble r
    (fun j st => Correct j → Halted st j ∨ ∀ s, Correct s → ∃ E, HoldsVote st j s E)
    (fun j st l st' htr h hj => (h hj).elim
      (fun hh => Or.inl (QChorus.local_halted.mono htr j hh))
      (fun h' => Or.inr fun s hs =>
        let ⟨E, hE⟩ := h' s hs; ⟨E, QChorus.rcv_vote.mono htr j s E hE⟩))
    hN0 (fun j => by
      by_cases hj : Correct j
      · obtain ⟨k, hnk, hck, hres⟩ := hN.votes_all_of_owed hj (Or.inr (hdN j hj)) hΔ
          (fun s => Correct s) e hQ (fun s hs => Or.inr fun p => vote_empty hdecl hs (hQ s hs).2 p)
        exact ⟨k, hnk, hck, fun _ => hres⟩
      · exact ⟨N, le_rfl, hN0, fun h => absurd h hj⟩)

variable [NoMaxOrder time]

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- **Every correct validator sends its path vote, fast for `⊥`
everywhere**, by `u`: from an index `k` at which every correct validator has
declined and holds a vote of every correct validator, as long as none has
halted or participates (by `u ≥ GST`). Each forms the fast entry for `⊥` at
every proposer, from the votes of a correct supermajority, which are `⊥`
there (`entry_fast`), and then sends the path vote of those entries
(`pathvote`); (L-eager) lets no time pass while one of them is enabled. -/
theorem pathvotes_by_empty (hE : LEager r) (hcq : CorrectQuorumExists (node := node))
    (hv : VectorsExist th) {k : Nat} {u : time} (hk : r.clk k ≤ u) (hg : r.gst ≤ u)
    (hnh : NoHaltBy r u) (hnp : ∀ m j, Correct j → r.clk m ≤ u → ¬ Participating (r.at' m) j)
    (hdk : ∀ j, Correct j → Declined (r.at' k) j)
    (hvotes : ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' k) j s E) :
    ∃ m, k ≤ m ∧ r.clk m ≤ u ∧ ∀ j, Correct j → ∃ f, SentPathVote (r.at' m) j f := by
  obtain ⟨q0, hq0, hq0c⟩ := hcq
  have hdecl : ∀ i, Correct i → ∃ n, Declined (r.at' n) i := fun i hi => ⟨k, hdk i hi⟩
  obtain ⟨f0, hf0⟩ := hv.pathvote_vectors (fun _ => true) (fun _ => th.bot)
  replace hf0 : ∀ P, th.pfast f0 P = true ∧ th.pval f0 P = th.bot := hf0
  refine LEager.establish hE (E := fun st => ∀ j, Correct j → ∃ f, SentPathVote st j f) hk hg
    (fun m hkm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  have hrm := r.reachable m
  have hnpj := hnp m j hjc hm
  have hdj := declined_mono hkm (hdk j hjc)
  have hnhj := hnh m j hm hjc
  have hnsent : ∀ F, ¬ SentPathVote (r.at' m) j F := fun F hF => hj ⟨F, hF⟩
  by_cases hent : ∀ p, ∃ v, EntryFast (r.at' m) j p v ∨ EntryFb (r.at' m) j p v
  · -- every entry is fast for `⊥`: the path vote `f0`
    refine RuleEnabled.intro (l := .pathvote j f0) hjc trivial rfl
      (enabled_pathvote_iff.mpr ⟨⟨hjc, Or.inr ⟨hdj, fun P => hf0 P⟩, hnhj⟩, hnsent, fun P => ?_⟩)
    obtain ⟨v, hv'⟩ := hent P
    rcases hv' with hfast | hfb
    · have hvb := (nonpart_empty hrm hjc hnpj).1 P v hfast
      refine Or.inl ⟨(hf0 P).1, ?_⟩
      rw [(hf0 P).2, ← hvb]; exact hfast
    · exact absurd hfb (nonpart_no_efb hrm hjc hnpj P v)
  · -- some proposer has no entry: the fast entry for `⊥`
    obtain ⟨p, hp⟩ := not_forall.mp hent
    have hnone : ∀ w, ¬ EntryFast (r.at' m) j p w ∧ ¬ EntryFb (r.at' m) j p w :=
      fun w => ⟨fun h => hp ⟨w, Or.inl h⟩, fun h => hp ⟨w, Or.inr h⟩⟩
    have hnpv : ∀ F, ¬ SentPathVote (r.at' m) j F := fun F hF => by
      rcases sentPathVote_entry hrm hjc hF p with ⟨-, h⟩ | ⟨-, h⟩
      · exact hp ⟨_, Or.inl h⟩
      · exact hp ⟨_, Or.inr h⟩
    refine RuleEnabled.intro (l := .entry_fast j p th.bot) hjc trivial rfl
      (enabled_entry_fast_iff.mpr ⟨⟨hjc, Or.inr ⟨hdj, rfl⟩, hnhj⟩, hnone, hnpv, q0, hq0,
        fun S hS => ?_⟩)
    obtain ⟨E, hE'⟩ := hvotes j hjc S (hq0c S hS)
    have hEm := holdsVote_mono r hkm hE'
    have hsent : SentVote (r.at' m) S E :=
      QChorus.reachable_rcv_vote_backed hrm j S E ⟨hjc, hq0c S hS, hEm⟩
    exact ⟨E, hEm, vote_empty hdecl (hq0c S hS) hsent p⟩

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- **Every correct validator finalizes**, by `u`: from an index `k` at which
every correct validator has declined, has sent a path vote fast for `⊥` at
every proposer, and holds a path vote of every correct validator or has
halted. A validator that has halted has finalized. Each other one sees the
fast-path threshold for `⊥` at every proposer, from the path votes of a
correct supermajority (`note_fast`), and then finalizes on the fast path
(`fast_finalize`): the empty meta-block if it does not participate, the
meta-block of its thresholds if it has started to. -/
theorem finalized_by_empty (hE : LEager r) (hcq : CorrectQuorumExists (node := node))
    (hv : VectorsExist th) {k : Nat} {u : time} (hk : r.clk k ≤ u) (hg : r.gst ≤ u)
    (hdk : ∀ j, Correct j → Declined (r.at' k) j)
    (hpv : ∀ s, Correct s → ∃ f, SentPathVote (r.at' k) s f ∧
      ∀ p, th.pfast f p = true ∧ th.pval f p = th.bot)
    (hheld : ∀ j, Correct j → Halted (r.at' k) j ∨
      ∀ s, Correct s → ∃ F, HoldsPathVote (r.at' k) j s F) :
    ∃ m, k ≤ m ∧ r.clk m ≤ u ∧ ∀ j, Correct j → HasFinalized (r.at' m) j := by
  obtain ⟨q0, hq0, hq0c⟩ := hcq
  obtain ⟨x0, hx0⟩ := hv.finalized_vectors (fun _ => th.bot)
  replace hx0 : ∀ P, th.fent x0 P = th.bot := hx0
  refine LEager.establish hE (E := fun st => ∀ j, Correct j → HasFinalized st j) hk hg
    (fun m hkm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hnf⟩ := Classical.not_imp.mp hj
  have hrm := r.reachable m
  have hnhj : ¬ Halted (r.at' m) j := fun hh => hnf (halted_finalized hrm j hjc hh)
  have hnfx : ∀ X, ¬ FinalizedAs (r.at' m) j X := fun X hX => hnf ⟨X, hX⟩
  have hdj := declined_mono hkm (hdk j hjc)
  -- the path votes `j` holds from correct validators are fast for `⊥`
  have hheldm : ∀ s, Correct s → ∃ F, HoldsPathVote (r.at' m) j s F ∧
      ∀ p, th.pfast F p = true ∧ th.pval F p = th.bot := by
    intro s hs
    have hholds := (hheld j hjc).resolve_left (fun hh => hnhj (halted_mono r hkm hh)) s hs
    obtain ⟨F, hF⟩ := hholds
    have hFm := holdsPathVote_mono r hkm hF
    obtain ⟨f, hf, hfb⟩ := hpv s hs
    have hFf : F = f := QChorus.reachable_one_pathvote hrm s F f
      ⟨hs, holdsPathVote_sent hrm hjc hs hFm, sentPathVote_mono r hkm hf⟩
    exact ⟨F, hFm, hFf ▸ hfb⟩
  by_cases hq : ∀ P, ∃ v, FastQuorum (r.at' m) j P v
  · by_cases hpart : Participating (r.at' m) j
    · obtain ⟨x, hx⟩ := fast_finalize_enabled_of hv ⟨hjc, hpart, hnhj⟩ hnfx hq
      exact RuleEnabled.intro (l := .fast_finalize j x) hjc trivial rfl hx
    · refine RuleEnabled.intro (l := .fast_finalize j x0) hjc trivial rfl
        (enabled_fast_finalize_iff.mpr ⟨⟨hjc, Or.inr ⟨hdj, hx0⟩, hnhj⟩, hnfx, fun P => ?_⟩)
      obtain ⟨v, hvq⟩ := hq P
      have hvb := (nonpart_empty hrm hjc hpart).2.1 P v hvq
      subst hvb
      refine ⟨th.bot, hvq, ?_⟩
      cases hgood : th.good th.bot
      · exact Or.inr ⟨rfl, hx0 P⟩
      · exact Or.inl ⟨rfl, hx0 P⟩
  · obtain ⟨P, hP⟩ := not_forall.mp hq
    refine RuleEnabled.intro (l := .note_fast j P th.bot) hjc trivial rfl
      (enabled_note_fast_iff.mpr ⟨⟨hjc, Or.inr ⟨hdj, rfl⟩, hnhj⟩, fun w hw => hP ⟨w, hw⟩,
        ⟨q0, hq0, fun S hS => ?_⟩, Or.inl rfl⟩)
    obtain ⟨F, hF, hFb⟩ := hheldm S (hq0c S hS)
    exact ⟨F, hF, (hFb P).1, (hFb P).2⟩

end Run

/-! ## Empty termination -/

/-- **Empty termination** ([FixedSchedule.md](../../../docs/FixedSchedule.md)
§3.1): if every correct validator has declined by `t`, and no correct
validator participates before `max(t, GST) + 2Δ`, every correct validator
has finalized the empty meta-block by `max(t, GST) + 2Δ` and has halted by
`max(t, GST) + 3Δ`. The proof is the file header's. -/
theorem empty_termination_of {Δ : time} : EmptyTerminationClaim th Δ := by
  intro hpos hfin hcq hv hacc r hN hE t hdeclBy hnopart
  haveI : NoMaxOrder time := noMaxOrder_of_pos hpos
  haveI : Finite node := hfin
  have hΔ : 0 ≤ Δ := hpos.le
  have hdecl : ∀ i, Correct i → ∃ n, Declined (r.at' n) i := fun i hi =>
    let ⟨n, _, hd⟩ := hdeclBy i hi; ⟨n, hd⟩
  have h2 : ∀ a : time, a + Δ + Δ = a + 2 • Δ := fun a => by rw [add_assoc, two_nsmul]
  have hT1 : max t r.gst ≤ max t r.gst + Δ := le_add_of_nonneg_right hΔ
  have hT12 : max t r.gst + Δ ≤ max t r.gst + 2 • Δ := by
    rw [← h2]; exact le_add_of_nonneg_right hΔ
  -- every correct validator finalizes by `max(t, GST) + 2Δ`
  have hfinBy : ∀ i, Correct i → FinalizedBy r i (max t r.gst + 2 • Δ) := by
    intro i hi
    by_cases hh : ∃ h n, Correct h ∧ r.clk n ≤ max t r.gst + Δ ∧ Halted (r.at' n) h
    · -- a correct validator halts by `max(t, GST) + Δ`: Claim 2
      obtain ⟨h, n, hh, hcn, hhn⟩ := hh
      obtain ⟨nd, hcd, hd⟩ := hdeclBy i hi
      obtain ⟨m, hcm, hm⟩ := QChorus.finalize_after_halt th Δ hpos hfin r hN hE h (r.clk n) hh
        ⟨n, le_rfl, hhn⟩ i t hi ⟨nd, hcd, Or.inr hd⟩
      refine ⟨m, le_trans hcm ?_, hm⟩
      rw [← h2]
      gcongr
      exact max_le (max_le (le_trans (le_max_left _ _) hT1) hcn) (le_trans (le_max_right _ _) hT1)
    · have hnh : NoHaltBy r (max t r.gst + Δ) := fun m j hm hj hhj => hh ⟨j, m, hj, hm, hhj⟩
      have hnp : ∀ m j, Correct j → r.clk m ≤ max t r.gst + Δ → ¬ Participating (r.at' m) j :=
        fun m j hj hm => hnopart m j hj (lt_of_le_of_lt hm (by
          rw [← h2]; exact lt_add_of_pos_right _ hpos))
      obtain ⟨N0, hcN0, hdN0⟩ := declined_together hdeclBy hi
      have hrefN0 : r.ref N0 ≤ max t r.gst := r.ref_le (le_trans hcN0 (le_max_left _ _)) (le_max_right _ _)
      -- the decline votes, held by `max(t, GST) + Δ`
      obtain ⟨k1, hNk1, hck1, hv1⟩ := decline_votes_held hN hΔ hdN0
      have hck1' : r.clk k1 ≤ max t r.gst + Δ := le_trans hck1 (by gcongr)
      have hvotes : ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' k1) j s E :=
        fun j hj => (hv1 j hj).resolve_left (hnh k1 j hck1' hj)
      have hdk1 : ∀ j, Correct j → Declined (r.at' k1) j := fun j hj => declined_mono hNk1 (hdN0 j hj)
      have hg1 : r.gst ≤ max t r.gst + Δ := le_trans (le_max_right _ _) hT1
      -- the path votes, sent by `max(t, GST) + Δ`, fast for `⊥` everywhere
      obtain ⟨k2, hk12, hck2, hpv2⟩ := pathvotes_by_empty hE hcq hv hck1' hg1 hnh hnp hdk1 hvotes
      have hrk2 := r.reachable k2
      have hpv2' : ∀ s, Correct s → ∃ f, SentPathVote (r.at' k2) s f ∧
          ∀ p, th.pfast f p = true ∧ th.pval f p = th.bot := fun s hs =>
        let ⟨f, hf⟩ := hpv2 s hs
        ⟨f, hf, fun p => (nonpart_empty hrk2 hs (hnp k2 s hs hck2)).2.2 f p hf⟩
      have hdk2 : ∀ j, Correct j → Declined (r.at' k2) j := fun j hj => declined_mono hk12 (hdk1 j hj)
      -- the path votes, held by `max(t, GST) + 2Δ`
      have hrefk2 : r.ref k2 + Δ ≤ max t r.gst + 2 • Δ := by
        rw [← h2]; gcongr; exact r.ref_le hck2 hg1
      have hck2' : r.clk k2 ≤ r.ref k2 + Δ := le_trans (r.clk_le_ref k2) (le_add_of_nonneg_right hΔ)
      let fv : node → pvec := fun s =>
        if h : ∃ f, SentPathVote (r.at' k2) s f ∧ ∀ p, th.pfast f p = true ∧ th.pval f p = th.bot
        then h.choose else default
      have hfv : ∀ s, Correct s → SentPathVote (r.at' k2) s (fv s) ∧
          ∀ p, th.pfast (fv s) p = true ∧ th.pval (fv s) p = th.bot := fun s hs => by
        simp only [fv, dif_pos (hpv2' s hs)]; exact (hpv2' s hs).choose_spec
      obtain ⟨k3, hk23, hck3, hheld⟩ := assemble r
        (fun j st => Correct j → Halted st j ∨ ∀ s, Correct s → ∃ F, HoldsPathVote st j s F)
        (fun j st l st' htr h hj => (h hj).elim
          (fun hh => Or.inl (QChorus.local_halted.mono htr j hh))
          (fun h' => Or.inr fun s hs =>
            let ⟨F, hF⟩ := h' s hs; ⟨F, QChorus.rcv_pathvote.mono htr j s F hF⟩))
        hck2' (fun j => by
          by_cases hj : Correct j
          · obtain ⟨k, hnk, hck, hres⟩ := hN.pathvotes_all_of_owed hj (Or.inr (hdk2 j hj)) hΔ
              (fun s => Correct s) fv (fun s hs => ⟨hs, (hfv s hs).1⟩)
              (fun s hs => Or.inr (hfv s hs).2)
            exact ⟨k, hnk, hck, fun _ => hres⟩
          · exact ⟨k2, le_rfl, hck2', fun h => absurd h hj⟩)
      -- the fast path, by `max(t, GST) + 2Δ`
      obtain ⟨m, -, hcm, hfm⟩ := finalized_by_empty hE hcq hv (le_trans hck3 hrefk2)
        (le_trans hg1 hT12) (fun j hj => declined_mono hk23 (hdk2 j hj))
        (fun s hs => let ⟨f, hf, hfb⟩ := hpv2' s hs; ⟨f, sentPathVote_mono r hk23 hf, hfb⟩)
        (fun j hj => hheld j hj)
      exact ⟨m, hcm, hfm i hi⟩
  intro i hi
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hcn, x, hx⟩ := hfinBy i hi
    exact ⟨n, x, hcn, hx, finalized_empty hdecl hi hx⟩
  · have := QChorus.halting_by th Δ hpos hfin hcq hacc r hN hE _ hfinBy i hi
    have hmax : max (max t r.gst + 2 • Δ) r.gst = max t r.gst + 2 • Δ :=
      max_eq_left (le_trans (le_max_right _ _) (le_trans hT1 hT12))
    have h3 : max t r.gst + 2 • Δ + Δ = max t r.gst + 3 • Δ := by
      rw [add_assoc, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
    rwa [hmax, h3] at this

end Empty

end Liveness

section EmptyTermination

open QuantumCadence
open scoped QuantumCadence.Timed

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

/-- **Empty termination** ([FixedSchedule.md](../../../docs/FixedSchedule.md)
§3.1, §4.3): if every correct validator has declined by `t`, and no correct
validator participates before `max(t, GST) + 2Δ`, every correct validator
has finalized the empty meta-block by `max(t, GST) + 2Δ` and has halted by
`max(t, GST) + 3Δ`. Premises: (N-delivery) in its weaker form, (L-eager);
finitely many validators, a supermajority of correct ones, the vectors the
handlers build, a fallback consensus that accepts a stop; `0 < Δ`. For every
fallback consensus that meets the safety level of the contract. -/
theorem empty_termination
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time) :
    EmptyTerminationClaim th Δ :=
  Liveness.empty_termination_of

end EmptyTermination

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.Liveness.finalized_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.finalized_empty

/--
info: 'QChorus.Liveness.pathvotes_by_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.pathvotes_by_empty

/--
info: 'QChorus.Liveness.finalized_by_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.finalized_by_empty

/--
info: 'QChorus.Liveness.empty_termination_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.empty_termination_of

/--
info: 'QChorus.empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.empty_termination
