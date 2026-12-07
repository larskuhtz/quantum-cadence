import QuantumCadence.QChorus.Certify
import QuantumCadence.QChorus.Liveness.Basic

/-! # QChorus.Liveness.Pipeline — Steps 2 to 6 of Quantum Chorus, along a run

The run-level lemmas that carry every correct validator from participating
to its input to the fallback consensus (Steps 2 to 5 of Section 4.1
(`sec:qv:description`)), and from the fallback consensus's output to its
finalization (Step 6), as the proofs of Lemma 4 (`lem:qv:termination`) and
Lemma 8 (`lem:qv:acc-f`) use them. The run-level library they build on is
[Basic.lean](Basic.lean); the model's invariants they read come from the
model's certificate ([Certify.lean](../Certify.lean)).

* **Facts about reachable states**, each read off a declared property of the
  model ([QChorus.lean](../../QChorus.lean)) in the vocabulary of
  [Schedule.lean](../Schedule.lean) and [Steps.lean](Steps.lean): a held
  vote of a correct sender is its vote; a correct path vote carries its
  sender's entries; a correct fast entry is corroborated, for every
  correct validator that holds every correct vote, by `f+1` of them; the
  accepted fast entries of correct validators agree; and the core of
  Lemma 8's proof, **two correct validators that adopt different values
  for a proposer** (`adoption_split`).
* **One stage per step** (`votes_by`, `entries_by`, `pathvotes_by`,
  `accepted_by`, `clean_by`, `adopted_by`, `inputs_by`,
  `finalized_of_decided`): from an index at which every correct validator
  participates and the stage's inputs hold, the stage's effect holds at
  every correct validator by every time `t ≥ GST` at or after the index,
  provided no correct validator has halted by `t` (`NoHaltBy`): (L-eager)
  lets no time pass while one of them still has the stage's rule enabled.
  Each stage is one application of `LEager.establish` to the effect at
  every correct validator (and every proposer) at once, so none of them
  needs finitely many proposers.
* **The two deliveries** (`votes_held_by`, `pathvotes_held_by`): every
  correct validator holds a vote and a path vote of every correct validator
  within `Δ` of `max(τ, GST)`, by (N-delivery).
* **The deadlines** (`reach_deadline`): under (S-clock) the run has a state
  at each of `D`, `D + Δ`, `D + 2Δ`.
* **The fallback consensus's part of the run**: an input, a stop or a
  decision reads the same on the part's run as on the run
  ([PartProjection.lean](../../PartProjection.lean)). -/

namespace QChorus

namespace Liveness

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical

section Pipeline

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
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

variable {th : QTheory}

/-! ## Facts about reachable states -/

section States

variable {st : QState}

/-- The vote a correct validator holds from a correct sender is the one the
sender broadcast (the model's `rcv_vote_backed` and `one_vote`). -/
theorem holdsVote_eq (hr : (QSys).reachable th st) {i s : node} {e e' : vvec} (hi : Correct i)
    (hs : Correct s) (h : HoldsVote st i s e) (h' : SentVote st s e') : e = e' :=
  QChorus.reachable_one_vote hr s e e'
    ⟨hs, QChorus.reachable_rcv_vote_backed hr i s e ⟨hi, hs, h⟩, h'⟩

/-- A path vote a correct validator holds from a correct sender was sent by
it (the model's `rcv_pathvote_backed`). -/
theorem holdsPathVote_sent (hr : (QSys).reachable th st) {i s : node} {f : pvec} (hi : Correct i)
    (hs : Correct s) (h : HoldsPathVote st i s f) : SentPathVote st s f :=
  QChorus.reachable_rcv_pathvote_backed hr i s f ⟨hi, hs, h⟩

/-- A correct path vote carries its sender's entry for every proposer, fast
or fallback (the model's `pathvote_entries`). -/
theorem sentPathVote_entry (hr : (QSys).reachable th st) {s : node} {f : pvec} (hs : Correct s)
    (h : SentPathVote st s f) (p : proposer) :
    (th.pfast f p = true ∧ EntryFast st s p (th.pval f p)) ∨
      (th.pfast f p = false ∧ EntryFb st s p (th.pval f p)) :=
  QChorus.reachable_pathvote_entries hr s f p ⟨hs, h⟩

/-- The fast entry of a correct path vote is its sender's fast entry. -/
theorem sentPathVote_fast (hr : (QSys).reachable th st) {s : node} {f : pvec} {p : proposer}
    (hs : Correct s) (h : SentPathVote st s f) (hf : th.pfast f p = true) :
    EntryFast st s p (th.pval f p) := by
  rcases sentPathVote_entry hr hs h p with ⟨-, he⟩ | ⟨hf', -⟩
  · exact he
  · rw [hf] at hf'; cases hf'

/-- **A correct fast entry is corroborated** for every correct validator that
holds a vote of every correct validator: `f+1` of the votes it holds name the
entry's value. The entry rests on a supermajority of votes naming it
(`efast_backed`), which contains `f+1` correct senders
(`honest_third_in_supermajority`), and the vote the validator holds from each
of them is that sender's one vote. The step "the `f+1` corroborating votes
eventually reach every correct validator" of the proof of Lemma 4
(`lem:qv:termination`). -/
theorem efast_corroborated (hr : (QSys).reachable th st) {j s : node} {p : proposer} {v : val}
    (hj : Correct j) (hs : Correct s) (hfast : EntryFast st s p v)
    (hvotes : ∀ a, Correct a → ∃ E, HoldsVote st j a E) :
    ∃ q, nset.greater_than_third q ∧
      ∀ S, nset.member S q = true → ∃ E, HoldsVote st j S E ∧ th.vent E p = v := by
  obtain ⟨Q, hQ, hQS⟩ := QChorus.reachable_efast_backed hr s p v ⟨hs, hfast⟩
  obtain ⟨q, hq, hqm⟩ := cnt.honest_third_in_supermajority Q hQ
  refine ⟨q, hq, fun S hS => ?_⟩
  obtain ⟨hSQ, hSc⟩ := hqm S hS
  obtain ⟨E, hE, hEv⟩ := hQS S hSQ
  obtain ⟨E', hE'⟩ := hvotes S hSc
  have hsent : SentVote st S E := QChorus.reachable_rcv_vote_backed hr s S E ⟨hs, hSc, hE⟩
  exact ⟨E', hE', by rw [holdsVote_eq hr hj hSc hE' hsent]; exact hEv⟩

/-- **The accepted fast entries of correct validators agree**: a fast entry
for `p` that `j` accepted from a correct validator is that validator's fast
entry (`accfast_held`, `rcv_pathvote_backed`, `pathvote_entries`), and correct
fast entries for one proposer agree (`efast_agree`). What makes the entries
of the correct validators a clean set (proof of Lemma 4
(`lem:qv:termination`)). -/
theorem acceptedFast_agree (hr : (QSys).reachable th st) {j S S' : node} {p : proposer}
    {v v' : val} (hj : Correct j) (hS : Correct S) (hS' : Correct S')
    (h : AcceptedFast st j S p v) (h' : AcceptedFast st j S' p v') : v = v' := by
  obtain ⟨F, hF, hfF, rfl⟩ := QChorus.reachable_accfast_held hr j S p v ⟨hj, h⟩
  obtain ⟨F', hF', hfF', rfl⟩ := QChorus.reachable_accfast_held hr j S' p v' ⟨hj, h'⟩
  exact QChorus.reachable_efast_agree hr S S' p _ _
    ⟨hS, hS', sentPathVote_fast hr hS (holdsPathVote_sent hr hj hS hF) hfF,
      sentPathVote_fast hr hS' (holdsPathVote_sent hr hj hS' hF') hfF'⟩

/-- **Two correct validators that adopt different values for a proposer**
— the core of the proof of Lemma 8 (`lem:qv:acc-f`). If correct `i` and `k`
have adopted `U ≠ U'` for `p`, then one of four holds: `i` holds path votes
from a supermajority whose entries for `p` are fallback entries (its clean
set for `p` has no fast entry), the same for `k`, two correct validators hold
two votes of one validator that differ at `p`, or no correct validator has a
fast entry for `p`. The paper's case analysis: with a correct fast entry for
`v` and fast entries `u_i`, `u_k` in both clean sets, adopting from a fast
entry is a function of its value (`adopted_fast`), so `u_i ≠ u_k` and one of
them, say `u_i`, differs from `v`; the `f+1` votes `i` holds for `u_i`
(`accfast_corrob`) and the supermajority the correct fast entry rests on
(`efast_backed`) share a sender (`supermajority_meets_third`). -/
theorem adoption_split (hr : (QSys).reachable th st) {i k : node} {p : proposer} {U U' : val}
    (hi : Correct i) (hk : Correct k) (hU : Adopted st i p U) (hU' : Adopted st k p U')
    (hne : U ≠ U') :
    (∃ q, nset.supermajority q ∧
      ∀ s, nset.member s q = true → ∃ F, HoldsPathVote st i s F ∧ th.pfast F p = false) ∨
    (∃ q, nset.supermajority q ∧
      ∀ s, nset.member s q = true → ∃ F, HoldsPathVote st k s F ∧ th.pfast F p = false) ∨
    (∃ j j' w e e', Correct j ∧ Correct j' ∧ HoldsVote st j w e ∧ HoldsVote st j' w e' ∧
      th.vent e p ≠ th.vent e' p) ∨
    (∀ c v, Correct c → ¬ EntryFast st c p v) := by
  by_cases hc : ∃ c v, Correct c ∧ EntryFast st c p v
  swap
  · exact Or.inr (Or.inr (Or.inr fun c v hc' h => hc ⟨c, v, hc', h⟩))
  obtain ⟨c, v, hcc, hcv⟩ := hc
  -- a clean set without a fast entry gives a supermajority of fallback path votes
  have hfb : ∀ x X, Correct x → Adopted st x p X →
      (∃ q, nset.supermajority q ∧
        ∀ s, nset.member s q = true → ∃ F, HoldsPathVote st x s F ∧ th.pfast F p = false) ∨
      ∃ Q S u, CleanSet st x p Q ∧ nset.member S Q = true ∧ AcceptedFast st x S p u := by
    intro x X hx hX
    obtain ⟨Q, hQ⟩ := QChorus.reachable_adopted_clean hr x p X ⟨hx, hX⟩
    by_cases hf : ∃ S u, nset.member S Q = true ∧ AcceptedFast st x S p u
    · obtain ⟨S, u, hS, hu⟩ := hf
      exact Or.inr ⟨Q, S, u, hQ, hS, hu⟩
    · refine Or.inl ⟨Q, QChorus.reachable_clean_super hr x p Q ⟨hx, hQ⟩, fun S hS => ?_⟩
      obtain ⟨w, hw⟩ := QChorus.reachable_clean_accepted hr x p Q S ⟨hx, hQ, hS⟩
      rcases hw with hw | hw
      · exact absurd ⟨S, w, hS, hw⟩ hf
      · obtain ⟨F, hF, hpf, -⟩ := QChorus.reachable_accfb_held hr x S p w ⟨hx, hw⟩
        exact ⟨F, hF, hpf⟩
  rcases hfb i U hi hU with h | ⟨Q, S, u, hQ, hS, hu⟩
  · exact Or.inl h
  rcases hfb k U' hk hU' with h | ⟨Q', S', u', hQ', hS', hu'⟩
  · exact Or.inr (Or.inl h)
  -- both clean sets hold fast entries: the adopted values are their checked values
  have hchk : (th.good u = true ∧ U = u) ∨ (¬ th.good u = true ∧ U = th.bot) :=
    QChorus.reachable_adopted_fast hr i p U Q S u ⟨hi, hU, hQ, hS, hu⟩
  have hchk' : (th.good u' = true ∧ U' = u') ∨ (¬ th.good u' = true ∧ U' = th.bot) :=
    QChorus.reachable_adopted_fast hr k p U' Q' S' u' ⟨hk, hU', hQ', hS', hu'⟩
  have huu : u ≠ u' := by
    rintro rfl
    rcases hchk with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ <;> rcases hchk' with ⟨hg', rfl⟩ | ⟨hg', rfl⟩
    · exact hne rfl
    · exact hg' hg
    · exact hg hg'
    · exact hne rfl
  -- a fast entry accepted for a value other than `v` gives a vote equivocation
  have heq : ∀ x S u, Correct x → AcceptedFast st x S p u → u ≠ v →
      ∃ j j' w e e', Correct j ∧ Correct j' ∧ HoldsVote st j w e ∧ HoldsVote st j' w e' ∧
        th.vent e p ≠ th.vent e' p := by
    intro x S u hx hu huv
    obtain ⟨q, hq, hqS⟩ := QChorus.reachable_accfast_corrob hr x S p u ⟨hx, hu⟩
    obtain ⟨Q, hQ, hQS⟩ := QChorus.reachable_efast_backed hr c p v ⟨hcc, hcv⟩
    obtain ⟨a, haQ, haq⟩ := cnt.supermajority_meets_third Q q hQ hq
    obtain ⟨e, he, hev⟩ := hQS a haQ
    obtain ⟨e', he', hev'⟩ := hqS a haq
    exact ⟨c, x, a, e, e', hcc, hx, he, he', by rw [hev, hev']; exact fun h => huv h.symm⟩
  by_cases huv : u = v
  · subst huv
    exact Or.inr (Or.inr (Or.inl (heq k S' u' hk hu' (Ne.symm huu))))
  · exact Or.inr (Or.inr (Or.inl (heq i S u hi hu huv)))

/-- A meta-block of the fallback consensus is determined by its entries (the
model's assumption `ent_ext`, which every reachable state's configuration
meets). -/
theorem ent_ext_of (hr : (QSys).reachable th st) :
    ∀ x y : mb, (∀ P, fb.ent x P = fb.ent y P) → x = y :=
  (assumptions_of_reachable hr).2.2.1

/-- **A correct validator that gave its input has an input record in the
fallback consensus**: `fb_input` gives the input through the contract's
`input` relation, whose effect is the record (`input_effect`), and records
stay. The converse of `hasInput_adopted`, by a plain induction. -/
theorem inputGiven_hasInput (hr : (QSys).reachable th st) :
    ∀ i, Correct i → InputGiven st i → ∃ a, fb.hasInput st.fb_st i a := by
  induction hr with
  | init st _ hinit => intro i _ h; exact (bool_contra h (QChorus.local_input.init hinit i)).elim
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro i hi h
    by_cases h0 : InputGiven st i
    · obtain ⟨a, ha⟩ := ih i hi h0
      exact ⟨a, fb_hasInput_of_tr htr ha⟩
    · obtain ⟨a, rfl⟩ := inputGiven_new htr h0 h
      exact ⟨a, fb.input_effect _ _ _ _ (fb_input_fb htr)⟩

end States

/-! ## Assembling along a run -/

/-- **Finitely many stable facts, each true at some index from `N` on, hold
together at one index**: the latest of the witnesses. -/
theorem assemble_eventually (r : QRun th) {α : Type} [Finite α] (P : α → QState → Prop)
    (hmono : ∀ a st l st', (QSys).tr th st l st' → P a st → P a st') {N : Nat}
    (h : ∀ a, ∃ n, N ≤ n ∧ P a (r.at' n)) : ∃ n, N ≤ n ∧ ∀ a, P a (r.at' n) := by
  have : Fintype α := Fintype.ofFinite α
  choose f hf hP using h
  refine ⟨max N (Finset.univ.sup f), le_max_left _ _, fun a => ?_⟩
  exact stable_of_step r (hmono a)
    (le_trans (Finset.le_sup (Finset.mem_univ a)) (le_max_right _ _)) (hP a)

/-- No correct validator has halted at any index whose clock is at most
`t`. -/
def NoHaltBy (r : QRun th) (t : time) : Prop :=
  ∀ m j, r.clk m ≤ t → Correct j → ¬ Halted (r.at' m) j

/-- A correct validator that participates at `n` is running at every later
index by `t` if no correct validator has halted by `t`. -/
theorem active_of {r : QRun th} {t : time} (hnh : NoHaltBy r t) {n m : Nat} {j : node}
    (hj : Correct j) (hp : Participating (r.at' n) j) (hnm : n ≤ m) (hm : r.clk m ≤ t) :
    Running (r.at' m) j :=
  ⟨hj, participating_mono r hnm hp, hnh m j hm hj⟩

/-- **The deadlines are states of the run**: under (S-clock), from an index
whose clock is at most a deadline `d` (`D`, `D + Δ` or `D + 2Δ`), the run
reaches an index whose clock is `d`: the clock stops at `d`. -/
theorem reach_deadline [NoMaxOrder time] {r : QRun th} (hS : SClock r) {n : Nat} {d : time}
    (hd : d = th.t_dead ∨ d = th.t_path ∨ d = th.t_adopt) (hn : r.clk n ≤ d) :
    ∃ m, n ≤ m ∧ r.clk m = d := by
  obtain ⟨m, hnm, hm, hm1⟩ := exists_last_le r hn
  refine ⟨m, hnm, le_antisymm hm (not_lt.mp fun hlt => ?_)⟩
  exact absurd (hS.stops_at_deadlines m d hd hlt) (not_le.mpr hm1)

/-- A deadline the clock has reached is reached by `now`, under (S-clock). -/
theorem now_ge {r : QRun th} (hS : SClock r) {n m : Nat} {d : time} (hd : d ≤ r.clk n)
    (hnm : n ≤ m) : d ≤ Now (r.at' m) := by
  rw [← hS.clock_is_now m]
  exact le_trans hd (r.clk_le_of_le hnm)

/-! ## The stages

Each stage: from an index `n` at which every correct validator participates
and the stage's inputs hold, its effect holds at every correct validator at
some index `≥ n` whose clock is at most `t`, for every `t ≥ GST` at or after
`clk n` by which no correct validator has halted. -/

section Stages

variable [NoMaxOrder time] {r : QRun th} (hE : LEager r) {n : Nat} {t : time}
  (hn : r.clk n ≤ t) (hg : r.gst ≤ t)
include hE hn hg

/-- **Step 2, the vote** (Algorithm 1, line 46 (`ln:qv:vote`)): once time has
reached `D`, every correct validator broadcasts its vote. -/
theorem votes_by (hnh : NoHaltBy r t) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hv : VectorsExist th) (hS : SClock r) (hD : th.t_dead ≤ r.clk n) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ ∀ j, Correct j → ∃ e, SentVote (r.at' m) j e := by
  refine LEager.establish hE
    (E := fun st => ∀ j, Correct j → ∃ e, SentVote st j e) hn hg (fun m hnm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  obtain ⟨e, he⟩ := vote_enabled_of hv (active_of hnh hjc (hpart j hjc) hnm hm)
    (fun e h => hj ⟨e, h⟩) (Or.inl (now_ge hS hD hnm))
  exact RuleEnabled.intro (l := .vote j e) hjc trivial rfl he

/-- **Step 3, the entries** (Algorithm 1, lines 49–51
(`ln:qv:fastroot`–`ln:qv:decode`)): once time has reached `D + Δ` and every
correct validator holds a vote of every correct validator, every correct
validator has an entry for every proposer — fast if a supermajority of the
votes it holds name one value, fallback otherwise (the correct validators'
votes are a supermajority, `CorrectQuorumExists`). -/
theorem entries_by (hnh : NoHaltBy r t) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hS : SClock r) (hcq : CorrectQuorumExists (node := node)) (hP : th.t_path ≤ r.clk n)
    (hvotes : ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' n) j s E) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧
      ∀ j, Correct j → ∀ p, ∃ v, EntryFast (r.at' m) j p v ∨ EntryFb (r.at' m) j p v := by
  obtain ⟨q0, hq0, hq0c⟩ := hcq
  refine LEager.establish hE
    (E := fun st => ∀ j, Correct j → ∀ p, ∃ v, EntryFast st j p v ∨ EntryFb st j p v) hn hg (fun m hnm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  obtain ⟨p, hp⟩ := not_forall.mp hj
  have hrm := r.reachable m
  have hnone : ∀ w, ¬ EntryFast (r.at' m) j p w ∧ ¬ EntryFb (r.at' m) j p w :=
    fun w => ⟨fun h => hp ⟨w, Or.inl h⟩, fun h => hp ⟨w, Or.inr h⟩⟩
  have hnpv : ∀ F, ¬ SentPathVote (r.at' m) j F := fun F hF => by
    rcases sentPathVote_entry hrm hjc hF p with ⟨-, h⟩ | ⟨-, h⟩
    · exact hp ⟨_, Or.inl h⟩
    · exact hp ⟨_, Or.inr h⟩
  have ha := active_of hnh hjc (hpart j hjc) hnm hm
  have hnow := now_ge hS hP hnm
  by_cases h1 : ∃ q w, nset.supermajority q ∧
      ∀ S, nset.member S q = true → ∃ E, HoldsVote (r.at' m) j S E ∧ th.vent E p = w
  · obtain ⟨q, w, hq, hqS⟩ := h1
    exact RuleEnabled.intro (l := .entry_fast j p w) hjc trivial rfl
      (enabled_entry_fast_iff.mpr ⟨ha.orDeclined, hnone, hnpv, q, hq, hqS⟩)
  have hsup : ∃ q, nset.supermajority q ∧
      ∀ S, nset.member S q = true → ∃ E, HoldsVote (r.at' m) j S E := by
    refine ⟨q0, hq0, fun S hS => ?_⟩
    obtain ⟨E, hE'⟩ := hvotes j hjc S (hq0c S hS)
    exact ⟨E, holdsVote_mono r hnm hE'⟩
  by_cases h2 : ∃ w, w ≠ th.bot ∧ th.good w = true ∧ ∃ q, nset.greater_than_third q ∧
      ∀ S, nset.member S q = true → ∃ E, HoldsVote (r.at' m) j S E ∧ th.vent E p = w
  · obtain ⟨w, hw, hgw, hq⟩ := h2
    exact RuleEnabled.intro (l := .entry_fb_root j p w) hjc trivial rfl
      (enabled_entry_fb_root_iff.mpr ⟨ha, hnone, hnpv, hnow, hsup, h1, hw, hgw, hq⟩)
  refine RuleEnabled.intro (l := .entry_fb_bot j p) hjc trivial rfl
    (enabled_entry_fb_bot_iff.mpr ⟨ha, hnone, hnpv, hnow, hsup, h1, ?_⟩)
  by_cases h3 : ∃ q w, nset.greater_than_third q ∧ w ≠ th.bot ∧
      ∀ S, nset.member S q = true → ∃ E, HoldsVote (r.at' m) j S E ∧ th.vent E p = w
  · obtain ⟨q, w, hq, hw, hqS⟩ := h3
    refine Or.inr ⟨q, w, hq, hw, ?_, hqS⟩
    cases hgw : th.good w
    · rfl
    · exact absurd ⟨w, hw, hgw, q, hq, hqS⟩ h2
  · exact Or.inl h3

/-- **Step 3, the path vote** (Algorithm 1, line 58 (`ln:qv:pathvote`)): with
an entry for every proposer, every correct validator broadcasts its path
vote. -/
theorem pathvotes_by (hnh : NoHaltBy r t) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hv : VectorsExist th)
    (hent : ∀ j, Correct j → ∀ p, ∃ v, EntryFast (r.at' n) j p v ∨ EntryFb (r.at' n) j p v) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ ∀ j, Correct j → ∃ f, SentPathVote (r.at' m) j f := by
  refine LEager.establish hE
    (E := fun st => ∀ j, Correct j → ∃ f, SentPathVote st j f) hn hg (fun m hnm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  have hentm : ∀ p, ∃ v, EntryFast (r.at' m) j p v ∨ EntryFb (r.at' m) j p v := fun p => by
    obtain ⟨v, hv'⟩ := hent j hjc p
    exact ⟨v, hv'.imp (entryFast_mono r hnm) (entryFb_mono r hnm)⟩
  obtain ⟨f, hf⟩ := pathvote_enabled_of hv (active_of hnh hjc (hpart j hjc) hnm hm)
    (fun f h => hj ⟨f, h⟩) hentm
  exact RuleEnabled.intro (l := .pathvote j f) hjc trivial rfl hf

/-- **Step 4, acceptance** (Algorithm 1, line 18 (`ln:qv:accept`)): every
correct validator that holds a vote and a path vote of every correct
validator accepts the entry for every proposer of every correct path vote —
a fallback entry on receipt, a fast entry once `f+1` held votes corroborate
it (`efast_corroborated`). -/
theorem accepted_by (hnh : NoHaltBy r t) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hvotes : ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' n) j s E)
    (hpv : ∀ j, Correct j → ∀ s, Correct s → ∃ F, HoldsPathVote (r.at' n) j s F) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ ∀ j, Correct j → ∀ s, Correct s → ∀ p,
      ∃ v, AcceptedFast (r.at' m) j s p v ∨ AcceptedFb (r.at' m) j s p v := by
  refine LEager.establish hE
    (E := fun st => ∀ j, Correct j → ∀ s, Correct s → ∀ p, ∃ v, AcceptedFast st j s p v ∨ AcceptedFb st j s p v) hn hg (fun m hnm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  obtain ⟨s, hs⟩ := not_forall.mp hj
  obtain ⟨hsc, hs⟩ := Classical.not_imp.mp hs
  obtain ⟨p, hp⟩ := not_forall.mp hs
  have hrm := r.reachable m
  have ha := active_of hnh hjc (hpart j hjc) hnm hm
  obtain ⟨F, hF⟩ := hpv j hjc s hsc
  have hFm := holdsPathVote_mono r hnm hF
  cases hpf : th.pfast F p
  · exact RuleEnabled.intro (l := .accept_fb j s p (th.pval F p)) hjc trivial rfl
      (enabled_accept_fb_iff.mpr ⟨ha, ⟨F, hFm, hpf, rfl⟩, fun h => hp ⟨_, Or.inr h⟩⟩)
  · have hfast := sentPathVote_fast hrm hsc (holdsPathVote_sent hrm hjc hsc hFm) hpf
    have hvm : ∀ a, Correct a → ∃ E, HoldsVote (r.at' m) j a E := fun a ha' => by
      obtain ⟨E, hE'⟩ := hvotes j hjc a ha'
      exact ⟨E, holdsVote_mono r hnm hE'⟩
    exact RuleEnabled.intro (l := .accept_fast j s p (th.pval F p)) hjc trivial rfl
      (enabled_accept_fast_iff.mpr ⟨ha, ⟨F, hFm, hpf, rfl⟩,
        efast_corroborated hrm hjc hsc hfast hvm, fun h => hp ⟨_, Or.inl h⟩⟩)

/-- **Step 4, the clean set** (Algorithm 1, line 21 (`ln:qv:clean`)): once a
correct validator has accepted the entry of every correct validator for a
proposer, the correct validators' entries are a clean set (a supermajority,
`CorrectQuorumExists`, whose accepted fast entries agree,
`acceptedFast_agree`), so it obtains one. -/
theorem clean_by (hnh : NoHaltBy r t) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hcq : CorrectQuorumExists (node := node))
    (hacc : ∀ j, Correct j → ∀ s, Correct s → ∀ p,
      ∃ v, AcceptedFast (r.at' n) j s p v ∨ AcceptedFb (r.at' n) j s p v) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ ∀ j, Correct j → ∀ p, ∃ Q, CleanSet (r.at' m) j p Q := by
  obtain ⟨q0, hq0, hq0c⟩ := hcq
  refine LEager.establish hE
    (E := fun st => ∀ j, Correct j → ∀ p, ∃ Q, CleanSet st j p Q) hn hg (fun m hnm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  obtain ⟨p, hp⟩ := not_forall.mp hj
  have hrm := r.reachable m
  refine RuleEnabled.intro (l := .fix_clean j p q0) hjc trivial rfl
    (enabled_fix_clean_iff.mpr ⟨active_of hnh hjc (hpart j hjc) hnm hm,
      fun Q h => hp ⟨Q, h⟩, hq0, fun S hS => ?_, fun S S' v v' ⟨hS, hS', h, h'⟩ =>
        acceptedFast_agree hrm hjc (hq0c S hS) (hq0c S' hS') h h'⟩)
  obtain ⟨v, hv'⟩ := hacc j hjc S (hq0c S hS) p
  exact ⟨v, hv'.imp (acceptedFast_mono r hnm) (acceptedFb_mono r hnm)⟩

/-- **Step 5, adoption** (Algorithm 1, lines 26–29
(`ln:qv:adoptcheck`–`ln:qv:adoptbot`)): once time has reached `D + 2Δ`, a
correct validator with a clean set for every proposer adopts a value for
each. The adoption rule always applies: its three cases cover every clean
set. -/
theorem adopted_by (hnh : NoHaltBy r t) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hS : SClock r) (hA : th.t_adopt ≤ r.clk n)
    (hcl : ∀ j, Correct j → ∀ p, ∃ Q, CleanSet (r.at' n) j p Q) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ ∀ j, Correct j → ∀ p, ∃ v, Adopted (r.at' m) j p v := by
  refine LEager.establish hE
    (E := fun st => ∀ j, Correct j → ∀ p, ∃ v, Adopted st j p v) hn hg (fun m hnm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  obtain ⟨p, hp⟩ := not_forall.mp hj
  have hnone : ∀ w, ¬ Adopted (r.at' m) j p w := fun w h => hp ⟨w, h⟩
  have ha := active_of hnh hjc (hpart j hjc) hnm hm
  have hnow := now_ge hS hA hnm
  obtain ⟨Q, hQ⟩ := hcl j hjc p
  have hQm := cleanSet_mono r hnm hQ
  by_cases h1 : ∃ S u, nset.member S Q = true ∧ AcceptedFast (r.at' m) j S p u
  · obtain ⟨S, u, hS', hu⟩ := h1
    cases hgu : th.good u
    · exact RuleEnabled.intro (l := .adopt_fast j p u th.bot) hjc trivial rfl
        (enabled_adopt_fast_iff.mpr ⟨ha, hnow, hnone, ⟨Q, S, hQm, hS', hu⟩, Or.inr ⟨hgu, rfl⟩⟩)
    · exact RuleEnabled.intro (l := .adopt_fast j p u u) hjc trivial rfl
        (enabled_adopt_fast_iff.mpr ⟨ha, hnow, hnone, ⟨Q, S, hQm, hS', hu⟩, Or.inl ⟨hgu, rfl⟩⟩)
  have hnf : ∀ S w, nset.member S Q = true → ¬ AcceptedFast (r.at' m) j S p w :=
    fun S w hS' h => h1 ⟨S, w, hS', h⟩
  by_cases h2 : ∃ q u, nset.greater_than_third q ∧ u ≠ th.bot ∧
      ∀ S, nset.member S q = true → nset.member S Q = true ∧ AcceptedFb (r.at' m) j S p u
  · obtain ⟨q, u, hq, hu, hqS⟩ := h2
    exact RuleEnabled.intro (l := .adopt_fb_root j p u) hjc trivial rfl
      (enabled_adopt_fb_root_iff.mpr ⟨ha, hnow, hnone, ⟨Q, hQm, hnf, q, hq, hqS⟩, hu⟩)
  · exact RuleEnabled.intro (l := .adopt_fb_bot j p) hjc trivial rfl
      (enabled_adopt_fb_bot_iff.mpr ⟨ha, hnow, hnone, Q, hQm, hnf, h2⟩)

/-- **Step 5, the input** (Algorithm 1, line 70 (`ln:qv:input`)): with a value
adopted for every proposer, every correct validator inputs the meta-block of
those values to the fallback consensus, which accepts it
(`FbAcceptsInputs`). -/
theorem inputs_by (hnh : NoHaltBy r t) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hv : VectorsExist th) (hacc : FbAcceptsInputs (fb := fb))
    (had : ∀ j, Correct j → ∀ p, ∃ v, Adopted (r.at' n) j p v) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ ∀ j, Correct j → InputGiven (r.at' m) j := by
  refine LEager.establish hE
    (E := fun st => ∀ j, Correct j → InputGiven st j) hn hg (fun m hnm hm hnE => ?_)
  obtain ⟨j, hj⟩ := not_forall.mp hnE
  obtain ⟨hjc, hj⟩ := Classical.not_imp.mp hj
  have hadm : ∀ p, ∃ v, Adopted (r.at' m) j p v := fun p => by
    obtain ⟨v, hv'⟩ := had j hjc p
    exact ⟨v, adopted_mono r hnm hv'⟩
  obtain ⟨a, ha⟩ := fb_input_enabled_of hv hacc (r.reachable m)
    (active_of hnh hjc (hpart j hjc) hnm hm) hj hadm
  exact RuleEnabled.intro (l := .fb_input j a) hjc trivial rfl ha

/-- **Step 6** (Algorithm 1, line 73 (`ln:qv:fallbackdecide`)): a correct
validator that participates and at which the fallback consensus has output
finalizes by every `t ≥ GST` at or after that. No condition on halting: a
halted correct validator has finalized. -/
theorem finalized_of_decided (hv : VectorsExist th) {i : node} {y : mb} (hi : Correct i)
    (hp : Participating (r.at' n) i) (hy : fb.decided (fbPart (r.at' n)) i y) :
    ∃ m, n ≤ m ∧ r.clk m ≤ t ∧ HasFinalized (r.at' m) i := by
  refine LEager.establish hE
    (E := fun st => HasFinalized st i) hn hg (fun m hnm _ hnE => ?_)
  have hrm := r.reachable m
  have ha : Running (r.at' m) i :=
    ⟨hi, participating_mono r hnm hp, fun hh => hnE (halted_finalized hrm i hi hh)⟩
  obtain ⟨x, hx⟩ := fallback_finalize_enabled_of hv hrm ha (fun X h => hnE ⟨X, h⟩)
    (fbDecided_mono r hnm hy)
  exact RuleEnabled.intro (l := .fallback_finalize i y x) hi trivial rfl hx

end Stages

/-! ## The two deliveries -/

section Delivery

variable [AddCommMonoid time] [IsOrderedCancelAddMonoid time] [Finite node] {Δ : time}
  {r : QRun th}

/-- **Every correct validator holds a vote of every correct validator** within
`Δ` of `max(τ, GST)`, `τ` the clock at an index `n` by which every correct
validator has voted and participates, if none has halted by then
((N-delivery)). -/
theorem votes_held_by (hN : NDelivery Δ r) (hΔ : 0 ≤ Δ) {n : Nat}
    (hnh : NoHaltBy r (r.ref n + Δ)) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hsent : ∀ s, Correct s → ∃ e, SentVote (r.at' n) s e) :
    ∃ m, n ≤ m ∧ r.clk m ≤ r.ref n + Δ ∧
      ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' m) j s E := by
  have hN0 : r.clk n ≤ r.ref n + Δ := le_trans (r.clk_le_ref n) (le_add_of_nonneg_right hΔ)
  let e : node → vvec := fun s => if h : ∃ e, SentVote (r.at' n) s e then h.choose else default
  have hQ : ∀ s, Correct s → Correct s ∧ SentVote (r.at' n) s (e s) := fun s hs =>
    ⟨hs, by simp only [e, dif_pos (hsent s hs)]; exact (hsent s hs).choose_spec⟩
  exact assemble r (fun j st => Correct j → ∀ s, Correct s → ∃ E, HoldsVote st j s E)
    (fun j st l st' htr h hj s hs => let ⟨E, hE'⟩ := h hj s hs; ⟨E, QChorus.rcv_vote.mono htr j s E hE'⟩)
    hN0 (fun j => by
      by_cases hj : Correct j
      · obtain ⟨k, hnk, hck, hres⟩ := hN.votes_all hj (hpart j hj) hΔ (fun s => Correct s) e hQ
        refine ⟨k, hnk, hck, fun _ => ?_⟩
        rcases hres with hh | h
        · exact absurd hh (hnh k j hck hj)
        · exact h
      · exact ⟨n, le_rfl, hN0, fun h => absurd h hj⟩)

/-- **Every correct validator holds a path vote of every correct validator**
within `Δ` of `max(τ, GST)`, as `votes_held_by`. -/
theorem pathvotes_held_by (hN : NDelivery Δ r) (hΔ : 0 ≤ Δ) {n : Nat}
    (hnh : NoHaltBy r (r.ref n + Δ)) (hpart : ∀ j, Correct j → Participating (r.at' n) j)
    (hsent : ∀ s, Correct s → ∃ f, SentPathVote (r.at' n) s f) :
    ∃ m, n ≤ m ∧ r.clk m ≤ r.ref n + Δ ∧
      ∀ j, Correct j → ∀ s, Correct s → ∃ F, HoldsPathVote (r.at' m) j s F := by
  have hN0 : r.clk n ≤ r.ref n + Δ := le_trans (r.clk_le_ref n) (le_add_of_nonneg_right hΔ)
  let f : node → pvec := fun s => if h : ∃ f, SentPathVote (r.at' n) s f then h.choose else default
  have hQ : ∀ s, Correct s → Correct s ∧ SentPathVote (r.at' n) s (f s) := fun s hs =>
    ⟨hs, by simp only [f, dif_pos (hsent s hs)]; exact (hsent s hs).choose_spec⟩
  exact assemble r (fun j st => Correct j → ∀ s, Correct s → ∃ F, HoldsPathVote st j s F)
    (fun j st l st' htr h hj s hs =>
      let ⟨F, hF⟩ := h hj s hs; ⟨F, QChorus.rcv_pathvote.mono htr j s F hF⟩)
    hN0 (fun j => by
      by_cases hj : Correct j
      · obtain ⟨k, hnk, hck, hres⟩ :=
          hN.pathvotes_all hj (hpart j hj) hΔ (fun s => Correct s) f hQ
        refine ⟨k, hnk, hck, fun _ => ?_⟩
        rcases hres with hh | h
        · exact absurd hh (hnh k j hck hj)
        · exact h
      · exact ⟨n, le_rfl, hN0, fun h => absurd h hj⟩)

end Delivery

/-! ## The fallback consensus's part of the run

What a field of the contract's temporal level reads on the part's run
(`partRun`, [PartProjection.lean](../../PartProjection.lean)) is what the run
reads at `fb_st`. -/

section Part

variable {r : QRun th}
  (p : (stutterComp (fbComponent th)).Projection (liftRun (fbComponent th) r).toLRun)

/-- An input record on the part's run is one on the run. -/
theorem part_hasInput_of {j : node} (h : ∃ n a, fb.hasInput (fbPart (r.at' n)) j a) :
    ∃ k x, fb.hasInput ((partRun p).at' k) j x := by
  obtain ⟨n, a, h⟩ := h
  obtain ⟨k, hk⟩ := (partRun_eventually_iff p (fun st => ∃ x, fb.hasInput st j x)).mpr ⟨n, a, h⟩
  exact ⟨k, hk⟩

/-- A stop record on the part's run is one on the run. -/
theorem part_not_stopped_of {j : node} (h : ∀ n, ¬ fb.stopped (fbPart (r.at' n)) j) :
    ∀ k, ¬ fb.stopped ((partRun p).at' k) j :=
  (partRun_forall_iff p (fun st => ¬ fb.stopped st j)).mpr h

/-- A decision on the part's run is one on the run, at the index where the
part entered that state. -/
theorem part_decided {j : node} {k : Nat} {y : mb} (h : fb.decided ((partRun p).at' k) j y) :
    fb.decided (fbPart (r.at' (p.entry k))) j y := by
  rw [partRun_at'] at h
  exact h

end Part

end Pipeline

end Liveness

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.Liveness.efast_corroborated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.efast_corroborated

/--
info: 'QChorus.Liveness.acceptedFast_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.acceptedFast_agree

/--
info: 'QChorus.Liveness.adoption_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.adoption_split

/--
info: 'QChorus.Liveness.inputGiven_hasInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.inputGiven_hasInput

/--
info: 'QChorus.Liveness.entries_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.entries_by

/--
info: 'QChorus.Liveness.accepted_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.accepted_by

/--
info: 'QChorus.Liveness.adopted_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.adopted_by

/--
info: 'QChorus.Liveness.votes_held_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.votes_held_by

/--
info: 'QChorus.Liveness.part_decided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.part_decided
