import QuantumCadence.QChorus.Liveness.Enabled

/-! # QChorus.Liveness.Basic — the run-level library for Quantum Chorus

What the premises of [Schedule.lean](../Schedule.lean) give, in the form the
proofs of the timed claims ([Claims.lean](../Claims.lean)) apply. The
transition-level facts it builds on are [Steps.lean](Steps.lean) (the facts
about reachable states, `eager_fires_once`) and [Enabled.lean](Enabled.lean)
(enabledness).

* **Stability along a run.** Nothing in Quantum Chorus is ever erased (it
  has no crash): every row the claims read, once true, stays true, and so do
  the fallback consensus's records and the order of `now`. One lemma per row
  (`participating_mono`, `holdsFinalized_mono`, …), and the generic
  `stable_of_step`.
* **The clock.** `exists_last_le`: from any index whose clock is at most
  `t`, there is a last index whose clock is at most `t`, if time has no
  maximum.
* **What (L-eager) gives** (`LEager.quiescent`, `LEager.establish`,
  `LEager.establish_of_stable`): from GST on, before the clock passes a time
  `t`, the run reaches a state at which no rule action of a correct
  validator is enabled; so a condition that keeps some rule enabled until
  its effect holds has its effect by `t`.
* **What (N-delivery) gives**, per message (`NDelivery.vote_delivered`, …):
  a correct recipient that participates (for a `Finalized` message: that is
  active) when the message has been sent holds
  a message of that type from the sender, or has halted, within `Δ` of
  `max(τ, GST)`; and for a finite set of senders at one state
  (`NDelivery.finalized_all`, `NDelivery.votes_all`,
  `NDelivery.pathvotes_all`). A recipient that is active without
  participating is owed only the votes with every entry `⊥` and the path
  votes fast for `⊥` everywhere (the `_of_owed` forms).
* **(S-clock)**: the clock is `now`, so no correct validator has input to
  the fallback consensus at a time before `D + 2Δ` (`no_input_before`).

## (L-eager) needs a time without a last instant

`LEager` constrains a step only when it advances the clock, and (L-finite)
asks only that the clock reaches every time. If `time` has a greatest
element, a run may reach it and then stay: from there on no step advances
the clock, (L-eager) asks nothing, and no rule ever has to fire. Every lemma
here that turns (L-eager) into progress therefore takes `[NoMaxOrder time]`.
The claims supply it through their hypothesis `0 < Δ`
(`noMaxOrder_of_pos`; [Claims.lean](../Claims.lean), "How to read a
claim"). -/

namespace QChorus

namespace Liveness

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical

section Runs

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time]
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

variable {th : QTheory}

/-! ## Stability along a run -/

/-- **A statement every step preserves holds from then on.** -/
theorem stable_of_step (r : QRun th) {P : QState → Prop}
    (hstep : ∀ st l st', (QSys).tr th st l st' → P st → P st') {n m : Nat} (h : n ≤ m)
    (hP : P (r.at' n)) : P (r.at' m) :=
  r.toLRun.mono (fun k hk => hstep _ _ _ (r.steps k) hk) hP m h

variable (r : QRun th) {n m : Nat}

/-- Participation is never undone. -/
theorem participating_mono {i : node} (h : n ≤ m) (hp : Participating (r.at' n) i) :
    Participating (r.at' m) i :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_participating.mono htr i) h hp

/-- Being active is never undone. -/
theorem active_mono {i : node} (h : n ≤ m) (hp : Active (r.at' n) i) : Active (r.at' m) i :=
  stable_of_step r (P := fun st => Active st i) (fun _ _ _ htr h' => h'.elim
    (fun hp => Or.inl (QChorus.local_participating.mono htr i hp))
    (fun hd => Or.inr (QChorus.local_declined.mono htr i hd))) h hp

/-- Halting is never undone. -/
theorem halted_mono {i : node} (h : n ≤ m) (hp : Halted (r.at' n) i) : Halted (r.at' m) i :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_halted.mono htr i) h hp

/-- A finalization stays. -/
theorem finalizedAs_mono {i : node} {x : fmb} (h : n ≤ m) (hp : FinalizedAs (r.at' n) i x) :
    FinalizedAs (r.at' m) i x :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_finalized.mono htr i x) h hp

/-- Having finalized stays. -/
theorem hasFinalized_mono {i : node} (h : n ≤ m) (hp : HasFinalized (r.at' n) i) :
    HasFinalized (r.at' m) i :=
  let ⟨x, hx⟩ := hp
  ⟨x, finalizedAs_mono r h hx⟩

/-- A speculative finalization stays. -/
theorem specFinalized_mono {i : node} {x : fmb} (h : n ≤ m) (hp : SpecFinalized (r.at' n) i x) :
    SpecFinalized (r.at' m) i x :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_spec.mono htr i x) h hp

/-- A held chunk stays held. -/
theorem holdsChunk_mono {i : node} {p : proposer} {v : val} (h : n ≤ m)
    (hp : HoldsChunk (r.at' n) i p v) : HoldsChunk (r.at' m) i p v :=
  stable_of_step r (fun _ _ _ htr => QChorus.rcv_chunk.mono htr i p v) h hp

/-- A held vote stays held. -/
theorem holdsVote_mono {i s : node} {e : vvec} (h : n ≤ m) (hp : HoldsVote (r.at' n) i s e) :
    HoldsVote (r.at' m) i s e :=
  stable_of_step r (fun _ _ _ htr => QChorus.rcv_vote.mono htr i s e) h hp

/-- A held path vote stays held. -/
theorem holdsPathVote_mono {i s : node} {f : pvec} (h : n ≤ m)
    (hp : HoldsPathVote (r.at' n) i s f) : HoldsPathVote (r.at' m) i s f :=
  stable_of_step r (fun _ _ _ htr => QChorus.rcv_pathvote.mono htr i s f) h hp

/-- A held `Finalized` message stays held. -/
theorem holdsFinalized_mono {i s : node} {x : fmb} (h : n ≤ m)
    (hp : HoldsFinalized (r.at' n) i s x) : HoldsFinalized (r.at' m) i s x :=
  stable_of_step r (fun _ _ _ htr => QChorus.rcv_finalized.mono htr i s x) h hp

/-- A sent chunk stays sent. -/
theorem sentChunk_mono {p : proposer} {i : node} {v : val} (h : n ≤ m)
    (hp : SentChunk (r.at' n) p i v) : SentChunk (r.at' m) p i v :=
  stable_of_step r (fun _ _ _ htr => QChorus.msg_chunk.mono htr p i v) h hp

/-- A sent vote stays sent. -/
theorem sentVote_mono {s : node} {e : vvec} (h : n ≤ m) (hp : SentVote (r.at' n) s e) :
    SentVote (r.at' m) s e :=
  stable_of_step r (fun _ _ _ htr => QChorus.msg_vote.mono htr s e) h hp

/-- A sent path vote stays sent. -/
theorem sentPathVote_mono {s : node} {f : pvec} (h : n ≤ m) (hp : SentPathVote (r.at' n) s f) :
    SentPathVote (r.at' m) s f :=
  stable_of_step r (fun _ _ _ htr => QChorus.msg_pathvote.mono htr s f) h hp

/-- A sent `Finalized` message stays sent. -/
theorem sentFinalized_mono {s : node} {x : fmb} (h : n ≤ m) (hp : SentFinalized (r.at' n) s x) :
    SentFinalized (r.at' m) s x :=
  stable_of_step r (fun _ _ _ htr => QChorus.msg_finalized.mono htr s x) h hp

/-- A fast entry stays. -/
theorem entryFast_mono {i : node} {p : proposer} {v : val} (h : n ≤ m)
    (hp : EntryFast (r.at' n) i p v) : EntryFast (r.at' m) i p v :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_efast.mono htr i p v) h hp

/-- A fallback entry stays. -/
theorem entryFb_mono {i : node} {p : proposer} {v : val} (h : n ≤ m)
    (hp : EntryFb (r.at' n) i p v) : EntryFb (r.at' m) i p v :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_efb.mono htr i p v) h hp

/-- A seen fast-path threshold stays. -/
theorem fastQuorum_mono {i : node} {p : proposer} {v : val} (h : n ≤ m)
    (hp : FastQuorum (r.at' n) i p v) : FastQuorum (r.at' m) i p v :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_fastq.mono htr i p v) h hp

/-- An accepted fast entry stays accepted. -/
theorem acceptedFast_mono {i s : node} {p : proposer} {v : val} (h : n ≤ m)
    (hp : AcceptedFast (r.at' n) i s p v) : AcceptedFast (r.at' m) i s p v :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_accfast.mono htr i s p v) h hp

/-- An accepted fallback entry stays accepted. -/
theorem acceptedFb_mono {i s : node} {p : proposer} {v : val} (h : n ≤ m)
    (hp : AcceptedFb (r.at' n) i s p v) : AcceptedFb (r.at' m) i s p v :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_accfb.mono htr i s p v) h hp

/-- A clean set stays. -/
theorem cleanSet_mono {i : node} {p : proposer} {q : nodeset} (h : n ≤ m)
    (hp : CleanSet (r.at' n) i p q) : CleanSet (r.at' m) i p q :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_clean.mono htr i p q) h hp

/-- An adoption stays. -/
theorem adopted_mono {i : node} {p : proposer} {v : val} (h : n ≤ m)
    (hp : Adopted (r.at' n) i p v) : Adopted (r.at' m) i p v :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_adopted.mono htr i p v) h hp

/-- The input row stays. -/
theorem inputGiven_mono {i : node} (h : n ≤ m) (hp : InputGiven (r.at' n) i) :
    InputGiven (r.at' m) i :=
  stable_of_step r (fun _ _ _ htr => QChorus.local_input.mono htr i) h hp

/-- A decision of the fallback consensus stays. -/
theorem fbDecided_mono {i : node} {y : mb} (h : n ≤ m) (hp : fb.decided (fbPart (r.at' n)) i y) :
    fb.decided (fbPart (r.at' m)) i y :=
  stable_of_step r (fun _ _ _ htr hd => fb_decided_of_tr htr hd) h hp

/-- An input record of the fallback consensus stays. -/
theorem fbHasInput_mono {i : node} {a : mb} (h : n ≤ m)
    (hp : fb.hasInput (fbPart (r.at' n)) i a) : fb.hasInput (fbPart (r.at' m)) i a :=
  stable_of_step r (fun _ _ _ htr hd => fb_hasInput_of_tr htr hd) h hp

/-- A stop record of the fallback consensus stays. -/
theorem fbStopped_mono {i : node} (h : n ≤ m) (hp : fb.stopped (fbPart (r.at' n)) i) :
    fb.stopped (fbPart (r.at' m)) i :=
  stable_of_step r (fun _ _ _ htr hd => fb_stopped_of_tr htr hd) h hp

/-- `now` never decreases along a run. -/
theorem now_mono (h : n ≤ m) : Now (r.at' n) ≤ Now (r.at' m) := by
  have := stable_of_step r (P := fun st => Now (r.at' n) ≤ Now st)
    (fun _ _ _ htr hle => le_trans hle (now_le_of_tr htr)) h le_rfl
  exact this

/-! ### "By a time", monotone in the time -/

/-- Participating by `S` is participating by every later time. -/
theorem ParticipatesBy.mono {i : node} {S S' : time} (h : ParticipatesBy r i S) (hS : S ≤ S') :
    ParticipatesBy r i S' :=
  let ⟨n, hc, hp⟩ := h
  ⟨n, le_trans hc hS, hp⟩

/-- A validator that participates by `S` is active by `S`. -/
theorem _root_.QChorus.ParticipatesBy.activeBy {r : QRun th} {i : node} {S : time}
    (h : ParticipatesBy r i S) : ActiveBy r i S :=
  let ⟨n, hc, hp⟩ := h
  ⟨n, hc, Or.inl hp⟩

/-- Halted by `H` is halted by every later time. -/
theorem HaltedBy.mono {i : node} {H H' : time} (h : HaltedBy r i H) (hH : H ≤ H') :
    HaltedBy r i H' :=
  let ⟨n, hc, hp⟩ := h
  ⟨n, le_trans hc hH, hp⟩

/-- Finalized by `T` is finalized by every later time. -/
theorem FinalizedBy.mono {i : node} {T T' : time} (h : FinalizedBy r i T) (hT : T ≤ T') :
    FinalizedBy r i T' :=
  let ⟨n, hc, hp⟩ := h
  ⟨n, le_trans hc hT, hp⟩

/-- A correct validator that has halted by `H` has finalized by `H`
(`halted_finalized`). -/
theorem HaltedBy.finalizedBy {i : node} {H : time} (hi : Correct i) (h : HaltedBy r i H) :
    FinalizedBy r i H :=
  let ⟨n, hc, hp⟩ := h
  ⟨n, hc, halted_finalized (r.reachable n) i hi hp⟩

/-! ## The clock -/

/-- **A time without a last instant is passed by the clock**: under
`NoMaxOrder`, for every `t` some index has a clock strictly above it
((L-finite) gives only "at least"). -/
theorem exists_clk_gt [NoMaxOrder time] (t : time) : ∃ n, t < r.clk n := by
  obtain ⟨t', ht'⟩ := exists_gt t
  obtain ⟨n, hn⟩ := r.clk_unbounded t'
  exact ⟨n, lt_of_lt_of_le ht' hn⟩

/-- **The last index at or before a time**: if the clock at `n` is at most
`t`, there is an index `m ≥ n` whose clock is at most `t` and whose successor's
clock is above `t`. -/
theorem exists_last_le [NoMaxOrder time] {t : time} (hn : r.clk n ≤ t) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ t < r.clk (m + 1) := by
  have hex : ∃ k, t < r.clk k := exists_clk_gt r t
  let k := Nat.find hex
  have hk : t < r.clk k := Nat.find_spec hex
  have hnk : n < k := r.lt_of_clk_le_of_lt hn hk
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · exact not_lt.mp (Nat.find_min hex (by omega : k - 1 < k))
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]

omit [Inhabited time] in
/-- `0 < Δ` in an ordered cancellative monoid leaves time without a last
instant. -/
theorem noMaxOrder_of_pos [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time}
    (hΔ : 0 < Δ) : NoMaxOrder time :=
  ⟨fun t => ⟨t + Δ, lt_add_of_pos_right t hΔ⟩⟩

/-! ## What (L-eager) gives -/

/-- Some rule action of some correct validator is enabled: the antecedent of
(L-eager). -/
def RuleEnabled (th : QTheory) (st : QState) : Prop :=
  ∃ i l, Correct i ∧ IsRule l ∧ l.actor = some i ∧ Enabled QSys th st l

/-- An enabled rule action of a correct validator makes `RuleEnabled`. For a
concrete label, `IsRule` is `trivial` and the actor is `rfl`:
`RuleEnabled.intro hi trivial rfl he`. -/
theorem RuleEnabled.intro {st : QState} {i : node} {l : QLabel} (hi : Correct i)
    (hl : IsRule l) (ha : l.actor = some i) (he : Enabled QSys th st l) : RuleEnabled th st :=
  ⟨i, l, hi, hl, ha, he⟩

/-- From GST on, the clock stands still while a rule action of a correct
validator is enabled. -/
theorem _root_.QChorus.LEager.clk_succ_eq {r : QRun th} (hE : LEager r) {n : Nat} (hg : r.gst ≤ r.clk n)
    (h : RuleEnabled th (r.at' n)) : r.clk (n + 1) = r.clk n := by
  by_contra hne
  have hlt : r.clk n < r.clk (n + 1) := lt_of_le_of_ne (r.clk_mono n) (Ne.symm hne)
  exact absurd (lt_of_le_of_lt hg hlt) (not_lt.mpr (hE n h hlt))

/-- **Quiescence by every time after GST**: from an index with clock at most
`t ≥ GST`, the run reaches, still at clock at most `t`, a state at which no
rule action of a correct validator is enabled: the last state before the clock
passes `t` (time has no last instant). -/
theorem _root_.QChorus.LEager.quiescent [NoMaxOrder time] {r : QRun th} (hE : LEager r) {n : Nat} {t : time}
    (hn : r.clk n ≤ t) (hg : r.gst ≤ t) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ ¬ RuleEnabled th (r.at' m) := by
  obtain ⟨m, hnm, hm, hm1⟩ := exists_last_le r hn
  refine ⟨m, hnm, hm, fun h => ?_⟩
  have := hE m h (lt_of_le_of_lt hm hm1)
  exact absurd (lt_of_lt_of_le hm1 this) (not_lt.mpr hg)

/-- **(L-eager), the form a proof uses.** If, from index `n` on and as long as
the clock is at most `t ≥ GST`, every state at which `E` does not hold has an
enabled rule action of a correct validator, then `E` holds at some index
`≥ n` with clock at most `t`. -/
theorem _root_.QChorus.LEager.establish [NoMaxOrder time] {r : QRun th} (hE : LEager r) {E : QState → Prop}
    {n : Nat} {t : time} (hn : r.clk n ≤ t) (hg : r.gst ≤ t)
    (hen : ∀ m, n ≤ m → r.clk m ≤ t → ¬ E (r.at' m) → RuleEnabled th (r.at' m)) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ E (r.at' m) := by
  obtain ⟨m, hnm, hm, hq⟩ := LEager.quiescent hE hn hg
  by_cases hEm : E (r.at' m)
  · exact ⟨m, hnm, hm, hEm⟩
  · exact absurd (hen m hnm hm hEm) hq

/-- **(L-eager) for a condition that keeps a rule enabled until its effect.**
If `C` is preserved by every step, holds at index `n` with clock at most
`t ≥ GST`, and at every reachable state where `C` holds and the effect `E`
does not, some rule action of a correct validator is enabled, then `E` holds
at some index `≥ n` with clock at most `t`. The usual shape: `C` is the rule's
enabling condition (a quorum of held messages, a time reached), stable
because nothing is erased, and the rule's guard fails only once its effect
holds. -/
theorem _root_.QChorus.LEager.establish_of_stable [NoMaxOrder time] {r : QRun th} (hE : LEager r)
    {C E : QState → Prop} (hC : ∀ st l st', (QSys).tr th st l st' → C st → C st')
    (hen : ∀ st, (QSys).reachable th st → C st → ¬ E st → RuleEnabled th st)
    {n : Nat} {t : time} (hCn : C (r.at' n)) (hn : r.clk n ≤ t) (hg : r.gst ≤ t) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ E (r.at' m) :=
  LEager.establish hE hn hg fun m hnm _ hEm =>
    hen _ (r.reachable m) (stable_of_step r hC hnm hCn) hEm

/-! ## Assembling finitely many facts at one index -/

/-- **Finitely many stable facts, each established by `t` from `N`, hold
together at one index**, still by `t`: the latest of the witnesses. -/
theorem assemble {α : Type} [Finite α] (P : α → QState → Prop)
    (hmono : ∀ a st l st', (QSys).tr th st l st' → P a st → P a st') {N : Nat} {t : time}
    (hN : r.clk N ≤ t) (h : ∀ a, ∃ n, N ≤ n ∧ r.clk n ≤ t ∧ P a (r.at' n)) :
    ∃ n, N ≤ n ∧ r.clk n ≤ t ∧ ∀ a, P a (r.at' n) := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨n, hn, hc, hall⟩ := r.withinFrom_forall P
    (fun a k hk => hmono a _ _ _ (r.steps k) hk) N t hN (Finset.univ.toList)
    (fun a _ => h a)
  exact ⟨n, hn, hc, fun a => hall a (by simp)⟩

/-! ## What (N-delivery) gives -/

section Delivery

variable [AddCommMonoid time] {Δ : time}

/-- A delivery window is not empty, so `Δ ≥ 0`. -/
theorem _root_.QChorus.DeliveryStep.delta_nonneg [IsOrderedCancelAddMonoid time] {N k : Nat}
    {held : QState → Prop} {recv : QLabel} (h : DeliveryStep Δ r N held recv k) : 0 ≤ Δ :=
  le_add_iff_nonneg_right _ |>.mp (le_trans h.2.1 h.2.2.1)

/-- The index a delivery is measured from has its clock inside the window's
bound. -/
theorem _root_.QChorus.DeliveryStep.clk_le {N k : Nat} {held : QState → Prop} {recv : QLabel}
    (h : DeliveryStep Δ r N held recv k) : r.clk N ≤ r.ref N + Δ :=
  le_trans (r.clk_le_ref N) (le_trans h.2.1 h.2.2.1)

/-- GST is inside every delivery window's bound. -/
theorem _root_.QChorus.DeliveryStep.gst_le {N k : Nat} {held : QState → Prop} {recv : QLabel}
    (h : DeliveryStep Δ r N held recv k) : r.gst ≤ r.ref N + Δ :=
  le_trans (r.gst_le_ref N) (le_trans h.2.1 h.2.2.1)

/-- **A correct validator's `Vote` reaches a correct recipient that is owed
it**: if the recipient is active when the vote has been sent, and
participates then or the vote has every entry `⊥` (so it is owed under the
weaker (N-delivery), [FixedSchedule.md](../../../docs/FixedSchedule.md)
§5.1), then within `[max(τ,GST), max(τ,GST)+Δ]` the recipient holds a vote
of the sender, or has halted. (That the vote it holds is this one is the
model's `rcv_vote_backed` with `one_vote`.) -/
theorem _root_.QChorus.NDelivery.vote_delivered_of_owed {r : QRun th} (hN : NDelivery Δ r)
    {N : Nat} {s i : node} {e : vvec} (hs : Correct s) (hi : Correct i)
    (hsent : SentVote (r.at' N) s e) (hact : Active (r.at' N) i)
    (howed : Participating (r.at' N) i ∨ ∀ p, th.vent e p = th.bot) :
    ∃ k, DeliveryStep Δ r N (fun st => HoldsVote st i s e ∨ VoteNotOwed th st i e)
        (.recv_vote i s e) k ∧
      (Halted (r.at' k) i ∨ ∃ E, HoldsVote (r.at' k) i s E) := by
  obtain ⟨k, hk⟩ := hN.vote N s e i hs hi hsent
  refine ⟨k, hk, ?_⟩
  rcases hk.2.2.2 with (hh | ⟨hnp, p, hp⟩) | hd
  · exact Or.inr ⟨e, hh⟩
  · rcases howed with hpart | hbot
    · exact absurd (participating_mono r hk.1 hpart) hnp
    · exact absurd (hbot p) hp
  · rw [enabled_recv_vote_iff] at hd
    by_contra hc
    push Not at hc
    exact hd ⟨⟨hi, active_mono r hk.1 hact, hc.1⟩,
      Or.inr (sentVote_mono r hk.1 hsent), hc.2⟩

/-- **A correct validator's `Vote` reaches a correct recipient** that
participates when it has been sent: within `[max(τ,GST), max(τ,GST)+Δ]` the
recipient holds a vote of the sender, or has halted. -/
theorem _root_.QChorus.NDelivery.vote_delivered {r : QRun th} (hN : NDelivery Δ r) {N : Nat} {s i : node}
    {e : vvec} (hs : Correct s) (hi : Correct i) (hsent : SentVote (r.at' N) s e)
    (hpart : Participating (r.at' N) i) :
    ∃ k, DeliveryStep Δ r N (fun st => HoldsVote st i s e ∨ VoteNotOwed th st i e)
        (.recv_vote i s e) k ∧
      (Halted (r.at' k) i ∨ ∃ E, HoldsVote (r.at' k) i s E) :=
  hN.vote_delivered_of_owed hs hi hsent (Or.inl hpart) (Or.inl hpart)

/-- **A correct validator's `PathVote` reaches a correct recipient that is
owed it**: if the recipient is active when the path vote has been sent, and
participates then or the path vote is fast for `⊥` at every proposer, then
within the window the recipient holds a path vote of the sender, or has
halted. -/
theorem _root_.QChorus.NDelivery.pathvote_delivered_of_owed {r : QRun th} (hN : NDelivery Δ r)
    {N : Nat} {s i : node} {f : pvec} (hs : Correct s) (hi : Correct i)
    (hsent : SentPathVote (r.at' N) s f) (hact : Active (r.at' N) i)
    (howed : Participating (r.at' N) i ∨ ∀ p, th.pfast f p = true ∧ th.pval f p = th.bot) :
    ∃ k, DeliveryStep Δ r N (fun st => HoldsPathVote st i s f ∨ PathVoteNotOwed th st i f)
        (.recv_pathvote i s f) k ∧
      (Halted (r.at' k) i ∨ ∃ F, HoldsPathVote (r.at' k) i s F) := by
  obtain ⟨k, hk⟩ := hN.pathvote N s f i hs hi hsent
  refine ⟨k, hk, ?_⟩
  rcases hk.2.2.2 with (hh | ⟨hnp, p, hp⟩) | hd
  · exact Or.inr ⟨f, hh⟩
  · rcases howed with hpart | hbot
    · exact absurd (participating_mono r hk.1 hpart) hnp
    · exact absurd (hbot p) hp
  · rw [enabled_recv_pathvote_iff] at hd
    by_contra hc
    push Not at hc
    exact hd ⟨⟨hi, active_mono r hk.1 hact, hc.1⟩,
      Or.inr (sentPathVote_mono r hk.1 hsent), hc.2⟩

/-- **A correct validator's `PathVote` reaches a correct recipient** that
participates when it has been sent: within the window the recipient holds a
path vote of the sender, or has halted. -/
theorem _root_.QChorus.NDelivery.pathvote_delivered {r : QRun th} (hN : NDelivery Δ r) {N : Nat} {s i : node}
    {f : pvec} (hs : Correct s) (hi : Correct i) (hsent : SentPathVote (r.at' N) s f)
    (hpart : Participating (r.at' N) i) :
    ∃ k, DeliveryStep Δ r N (fun st => HoldsPathVote st i s f ∨ PathVoteNotOwed th st i f)
        (.recv_pathvote i s f) k ∧
      (Halted (r.at' k) i ∨ ∃ F, HoldsPathVote (r.at' k) i s F) :=
  hN.pathvote_delivered_of_owed hs hi hsent (Or.inl hpart) (Or.inl hpart)

/-- **A correct validator's `⟨Finalized, x⟩` reaches a correct recipient** that
is active when it has been sent: within the window the recipient holds a
`Finalized` message of the sender, or has halted. -/
theorem _root_.QChorus.NDelivery.finalized_delivered {r : QRun th} (hN : NDelivery Δ r) {N : Nat} {s i : node}
    {x : fmb} (hs : Correct s) (hi : Correct i) (hsent : SentFinalized (r.at' N) s x)
    (hpart : Active (r.at' N) i) :
    ∃ k, DeliveryStep Δ r N (fun st => HoldsFinalized st i s x) (.recv_finalized i s x) k ∧
      (Halted (r.at' k) i ∨ ∃ X, HoldsFinalized (r.at' k) i s X) := by
  obtain ⟨k, hk⟩ := hN.finalized N s x i hs hi hsent
  refine ⟨k, hk, ?_⟩
  rcases hk.2.2.2 with hh | hd
  · exact Or.inr ⟨x, hh⟩
  · rw [enabled_recv_finalized_iff] at hd
    by_contra hc
    push Not at hc
    exact hd ⟨⟨hi, active_mono r hk.1 hpart, hc.1⟩,
      Or.inr (sentFinalized_mono r hk.1 hsent), hc.2⟩

/-- **A correct proposer's chunk reaches its correct recipient** that
participates when it has been sent: within the window the recipient holds a
chunk of the proposer, or has halted, or the clock has passed `D` (after which
chunks are not kept, Algorithm 1, line 37 (`ln:qv:chunk`)). -/
theorem _root_.QChorus.NDelivery.chunk_delivered {r : QRun th} (hN : NDelivery Δ r) {N : Nat} {p : proposer}
    {i : node} {v : val} (hp : Correct (th.pnode p)) (hi : Correct i)
    (hsent : SentChunk (r.at' N) p i v) (hpart : Participating (r.at' N) i) :
    ∃ k, DeliveryStep Δ r N (fun st => HoldsChunk st i p v) (.recv_chunk i p v) k ∧
      (Halted (r.at' k) i ∨ (∃ w, HoldsChunk (r.at' k) i p w) ∨ th.t_dead < Now (r.at' k)) := by
  obtain ⟨k, hk⟩ := hN.chunk N p i v hp hi hsent
  refine ⟨k, hk, ?_⟩
  rcases hk.2.2.2 with hh | hd
  · exact Or.inr (Or.inl ⟨v, hh⟩)
  · rw [enabled_recv_chunk_iff] at hd
    have hbot := (sentChunk_good (r.reachable N) p i v hsent).2.2
    by_contra hc
    push Not at hc
    exact hd ⟨⟨hi, participating_mono r hk.1 hpart, hc.1⟩, hbot,
      Or.inr (sentChunk_mono r hk.1 hsent), hc.2.1, hc.2.2⟩

/-- **`Finalized` messages from a finite set of correct senders reach a correct
recipient together**: if every sender in `Q` is correct and has sent its
`⟨Finalized, x s⟩` by index `N`, and the recipient is active at `N`, then at
one index `≥ N` with clock at most `max(τ,GST)+Δ` the recipient has halted or
holds a `Finalized` message of every sender in `Q`. -/
theorem _root_.QChorus.NDelivery.finalized_all [IsOrderedCancelAddMonoid time] [Finite node]
    {r : QRun th} (hN : NDelivery Δ r) {N : Nat}
    {i : node} (hi : Correct i) (hpart : Active (r.at' N) i) (hΔ : 0 ≤ Δ)
    (Q : node → Prop) (x : node → fmb)
    (hQ : ∀ s, Q s → Correct s ∧ SentFinalized (r.at' N) s (x s)) :
    ∃ k, N ≤ k ∧ r.clk k ≤ r.ref N + Δ ∧
      (Halted (r.at' k) i ∨ ∀ s, Q s → ∃ X, HoldsFinalized (r.at' k) i s X) := by
  have hN0 : r.clk N ≤ r.ref N + Δ := le_trans (r.clk_le_ref N) (le_add_of_nonneg_right hΔ)
  obtain ⟨k, hk, hc, hall⟩ := assemble r
    (fun s st => Q s → Halted st i ∨ ∃ X, HoldsFinalized st i s X)
    (fun s st l st' htr h hq => (h hq).elim
      (fun hh => Or.inl (QChorus.local_halted.mono htr i hh))
      (fun ⟨X, hX⟩ => Or.inr ⟨X, QChorus.rcv_finalized.mono htr i s X hX⟩))
    hN0 (fun s => by
      by_cases hs : Q s
      · obtain ⟨hsc, hsent⟩ := hQ s hs
        obtain ⟨k, hk, hres⟩ := hN.finalized_delivered hsc hi hsent hpart
        exact ⟨k, hk.1, hk.2.2.1, fun _ => hres⟩
      · exact ⟨N, le_rfl, hN0, fun h => absurd h hs⟩)
  refine ⟨k, hk, hc, ?_⟩
  by_cases hh : Halted (r.at' k) i
  · exact Or.inl hh
  · exact Or.inr fun s hs => (hall s hs).resolve_left hh

/-- **Votes from a finite set of correct senders reach a correct recipient
that is owed them, together**: if every sender in `Q` is correct and has
sent its vote `e s` by index `N`, and the recipient is active at `N` and
participates then or each of those votes has every entry `⊥`, then at one
index `≥ N` with clock at most `max(τ,GST)+Δ` the recipient has halted or
holds a vote of every sender in `Q`. -/
theorem _root_.QChorus.NDelivery.votes_all_of_owed [IsOrderedCancelAddMonoid time] [Finite node]
    {r : QRun th} (hN : NDelivery Δ r) {N : Nat}
    {i : node} (hi : Correct i) (hact : Active (r.at' N) i) (hΔ : 0 ≤ Δ)
    (Q : node → Prop) (e : node → vvec)
    (hQ : ∀ s, Q s → Correct s ∧ SentVote (r.at' N) s (e s))
    (howed : ∀ s, Q s → Participating (r.at' N) i ∨ ∀ p, th.vent (e s) p = th.bot) :
    ∃ k, N ≤ k ∧ r.clk k ≤ r.ref N + Δ ∧
      (Halted (r.at' k) i ∨ ∀ s, Q s → ∃ E, HoldsVote (r.at' k) i s E) := by
  have hN0 : r.clk N ≤ r.ref N + Δ := le_trans (r.clk_le_ref N) (le_add_of_nonneg_right hΔ)
  obtain ⟨k, hk, hc, hall⟩ := assemble r
    (fun s st => Q s → Halted st i ∨ ∃ E, HoldsVote st i s E)
    (fun s st l st' htr h hq => (h hq).elim
      (fun hh => Or.inl (QChorus.local_halted.mono htr i hh))
      (fun ⟨E, hE⟩ => Or.inr ⟨E, QChorus.rcv_vote.mono htr i s E hE⟩))
    hN0 (fun s => by
      by_cases hs : Q s
      · obtain ⟨hsc, hsent⟩ := hQ s hs
        obtain ⟨k, hk, hres⟩ := hN.vote_delivered_of_owed hsc hi hsent hact (howed s hs)
        exact ⟨k, hk.1, hk.2.2.1, fun _ => hres⟩
      · exact ⟨N, le_rfl, hN0, fun h => absurd h hs⟩)
  refine ⟨k, hk, hc, ?_⟩
  by_cases hh : Halted (r.at' k) i
  · exact Or.inl hh
  · exact Or.inr fun s hs => (hall s hs).resolve_left hh

/-- **Votes from a finite set of correct senders reach a correct recipient
together**: if every sender in `Q` is correct and has sent its vote `e s` by
index `N`, and the recipient participates at `N`, then at one index `≥ N` with
clock at most `max(τ,GST)+Δ` the recipient has halted or holds a vote of every
sender in `Q`. -/
theorem _root_.QChorus.NDelivery.votes_all [IsOrderedCancelAddMonoid time] [Finite node]
    {r : QRun th} (hN : NDelivery Δ r) {N : Nat}
    {i : node} (hi : Correct i) (hpart : Participating (r.at' N) i) (hΔ : 0 ≤ Δ)
    (Q : node → Prop) (e : node → vvec)
    (hQ : ∀ s, Q s → Correct s ∧ SentVote (r.at' N) s (e s)) :
    ∃ k, N ≤ k ∧ r.clk k ≤ r.ref N + Δ ∧
      (Halted (r.at' k) i ∨ ∀ s, Q s → ∃ E, HoldsVote (r.at' k) i s E) :=
  hN.votes_all_of_owed hi (Or.inl hpart) hΔ Q e hQ fun _ _ => Or.inl hpart

/-- **Path votes from a finite set of correct senders reach a correct
recipient that is owed them, together**, as `votes_all_of_owed`: owed if the
recipient participates at `N` or each of the path votes is fast for `⊥` at
every proposer. -/
theorem _root_.QChorus.NDelivery.pathvotes_all_of_owed [IsOrderedCancelAddMonoid time] [Finite node]
    {r : QRun th} (hN : NDelivery Δ r) {N : Nat}
    {i : node} (hi : Correct i) (hact : Active (r.at' N) i) (hΔ : 0 ≤ Δ)
    (Q : node → Prop) (f : node → pvec)
    (hQ : ∀ s, Q s → Correct s ∧ SentPathVote (r.at' N) s (f s))
    (howed : ∀ s, Q s → Participating (r.at' N) i ∨
      ∀ p, th.pfast (f s) p = true ∧ th.pval (f s) p = th.bot) :
    ∃ k, N ≤ k ∧ r.clk k ≤ r.ref N + Δ ∧
      (Halted (r.at' k) i ∨ ∀ s, Q s → ∃ F, HoldsPathVote (r.at' k) i s F) := by
  have hN0 : r.clk N ≤ r.ref N + Δ := le_trans (r.clk_le_ref N) (le_add_of_nonneg_right hΔ)
  obtain ⟨k, hk, hc, hall⟩ := assemble r
    (fun s st => Q s → Halted st i ∨ ∃ F, HoldsPathVote st i s F)
    (fun s st l st' htr h hq => (h hq).elim
      (fun hh => Or.inl (QChorus.local_halted.mono htr i hh))
      (fun ⟨F, hF⟩ => Or.inr ⟨F, QChorus.rcv_pathvote.mono htr i s F hF⟩))
    hN0 (fun s => by
      by_cases hs : Q s
      · obtain ⟨hsc, hsent⟩ := hQ s hs
        obtain ⟨k, hk, hres⟩ := hN.pathvote_delivered_of_owed hsc hi hsent hact (howed s hs)
        exact ⟨k, hk.1, hk.2.2.1, fun _ => hres⟩
      · exact ⟨N, le_rfl, hN0, fun h => absurd h hs⟩)
  refine ⟨k, hk, hc, ?_⟩
  by_cases hh : Halted (r.at' k) i
  · exact Or.inl hh
  · exact Or.inr fun s hs => (hall s hs).resolve_left hh

/-- **Path votes from a finite set of correct senders reach a correct recipient
together**, as `votes_all`. -/
theorem _root_.QChorus.NDelivery.pathvotes_all [IsOrderedCancelAddMonoid time] [Finite node]
    {r : QRun th} (hN : NDelivery Δ r) {N : Nat}
    {i : node} (hi : Correct i) (hpart : Participating (r.at' N) i) (hΔ : 0 ≤ Δ)
    (Q : node → Prop) (f : node → pvec)
    (hQ : ∀ s, Q s → Correct s ∧ SentPathVote (r.at' N) s (f s)) :
    ∃ k, N ≤ k ∧ r.clk k ≤ r.ref N + Δ ∧
      (Halted (r.at' k) i ∨ ∀ s, Q s → ∃ F, HoldsPathVote (r.at' k) i s F) :=
  hN.pathvotes_all_of_owed hi (Or.inl hpart) hΔ Q f hQ fun _ _ => Or.inl hpart

end Delivery

/-! ## (S-clock) -/

/-- **No correct input to the fallback consensus before `D + 2Δ`**, under
(S-clock): at an index whose clock is below `t_adopt`, no correct validator
has an input record in the fallback consensus. Needs a proposer
(`input_after`). -/
theorem no_input_before [Nonempty proposer] {r : QRun th} (hS : SClock r) {n : Nat}
    (hc : r.clk n < th.t_adopt) {i : node} (hi : Correct i) (a : mb) :
    ¬ fb.hasInput (fbPart (r.at' n)) i a := by
  intro h
  have := input_after (r.reachable n) hi h
  rw [← hS.clock_is_now n] at this
  exact absurd hc (not_lt.mpr this)

end Runs

end Liveness

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.Liveness.stable_of_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.stable_of_step

/--
info: 'QChorus.Liveness.now_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.now_mono

/--
info: 'QChorus.Liveness.HaltedBy.finalizedBy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.HaltedBy.finalizedBy

/--
info: 'QChorus.Liveness.exists_last_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.exists_last_le

/--
info: 'QChorus.Liveness.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.assemble

/--
info: 'QChorus.Liveness.no_input_before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.no_input_before

/--
info: 'QChorus.LEager.clk_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.LEager.clk_succ_eq

/--
info: 'QChorus.LEager.quiescent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.LEager.quiescent

/--
info: 'QChorus.LEager.establish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.LEager.establish

/--
info: 'QChorus.LEager.establish_of_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.LEager.establish_of_stable

/--
info: 'QChorus.NDelivery.vote_delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.vote_delivered

/--
info: 'QChorus.NDelivery.pathvote_delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.pathvote_delivered

/--
info: 'QChorus.NDelivery.vote_delivered_of_owed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.vote_delivered_of_owed

/--
info: 'QChorus.NDelivery.pathvote_delivered_of_owed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.pathvote_delivered_of_owed

/--
info: 'QChorus.NDelivery.votes_all_of_owed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.votes_all_of_owed

/--
info: 'QChorus.NDelivery.pathvotes_all_of_owed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.pathvotes_all_of_owed

/--
info: 'QChorus.NDelivery.finalized_delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.finalized_delivered

/--
info: 'QChorus.NDelivery.chunk_delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.chunk_delivered

/--
info: 'QChorus.NDelivery.finalized_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.finalized_all

/--
info: 'QChorus.NDelivery.votes_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.votes_all

/--
info: 'QChorus.NDelivery.pathvotes_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.NDelivery.pathvotes_all
