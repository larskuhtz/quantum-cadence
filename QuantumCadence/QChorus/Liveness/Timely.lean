import QuantumCadence.QChorus.Certify
import QuantumCadence.QChorus.Liveness.Halting
import QuantumCadence.QChorus.Liveness.Pipeline

/-! # QChorus.Liveness.Timely — the timeline of a timely slot

What happens, and by when, in a **timely slot** of Quantum Chorus
([QChorus.lean](../../QChorus.lean), Algorithm 1 (`alg:qv1`)): the slot's
starting time `D − Δ` is at least GST and every correct validator
participates by then ((S-timely), [Schedule.lean](../Schedule.lean)). These
are the steps the paper's proofs of Lemma 3 (`lem:qv:censorship`), Lemma 7
(`lem:qv:acc-half`) and Lemma 8 (`lem:qv:acc-f`) walk through, each stated
once, generally, for any of them to use:

| Lemma | What it says |
|---|---|
| `timely_chunk_at_vote` | a correct validator holds a correct proposer's chunk when it votes |
| `timely_voted` | every correct validator has voted by `D` |
| `timely_votes_held` | every correct validator holds every correct vote by `D + Δ` |
| `timely_votes_before_entry` | a correct validator holds every correct vote when it forms a fallback entry |
| `timely_pathvoted` | every correct validator has formed its entries and sent its path vote by `D + Δ` |
| `timely_pathvotes_held` | every correct validator holds every correct path vote by `D + 2Δ` |
| `fast_path_by` | if the correct path votes are all fast, a correct validator fast-finalizes within `Δ` |

The timeline holds while no correct validator halts (`NoHaltBy`): a halted
validator sends nothing more. The proofs that use it settle the other case
by Claim 2 (`clm:qv:halting`).

Besides these, the transition-level facts they rest on: only `vote s e`
and `decline s e` make `s` send the vote `e` (`sentVote_new`), only a
fallback-entry step forms a fallback entry (`entryFb_new`), and their
run-level forms
(`vote_step_of_sent`, `entryFb_step`); the index at which (S-clock) stops the
clock at a deadline (`SClock.exists_clk_eq`).

The model's safety facts come from its certificate
([Certify.lean](../Certify.lean)); the run-level library is
[Basic.lean](Basic.lean). -/

namespace QChorus

namespace Liveness

open QuantumCadence
open Classical

/-! ## What one step sets -/

section StepFacts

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

/-- Expose one action's transition body. -/
local macro "qchorus_tr" h:ident : tactic =>
  `(tactic| (simp only [QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "qchorus_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

/-- One step, every label: evaluate the transition body `h` of the label
`l` and close the goal by `grind`. -/
local macro "qchorus_step" l:ident h:ident : tactic =>
  `(tactic| (revert $h:ident
             cases $l:ident <;> intro $h:ident <;> qchorus_tr $h <;>
               (repeat (obtain ⟨_, $h:ident⟩ := $h:ident)) <;> (try split at $h:ident) <;>
               (try (obtain ⟨_, _, hpost⟩ := $h:ident; subst hpost)) <;> (try subst $h:ident) <;>
               qchorus_field_simp <;> first | grind | aesop))

variable {th : QTheory} {st st' : QState}

set_option maxHeartbeats 4000000 in
/-- **Only `vote s e` and `decline s e` send the vote `e` of `s`**
(Algorithm 1, line 46 (`ln:qv:vote`); [FixedSchedule.md](../../../docs/FixedSchedule.md)
§2.2): a step after which `s` has sent `e`, and before which it had not, is
one of these actions. -/
theorem sentVote_new {l : QLabel} (htr : (QSys).tr th st l st') {s : node} {e : vvec}
    (h0 : ¬ SentVote st s e) (h1 : SentVote st' s e) : l = .vote s e ∨ l = .decline s e := by
  qchorus_step l htr

set_option maxHeartbeats 4000000 in
/-- **Only a fallback-entry step forms a fallback entry** (Algorithm 1,
line 51 (`ln:qv:decode`)): a step after which `i`'s entry for `p` is
fallback for `v`, and before which it was not, is `entry_fb_root i p v`, or
`entry_fb_bot i p` with `v = ⊥`. -/
theorem entryFb_new {l : QLabel} (htr : (QSys).tr th st l st') {i : node} {p : proposer} {v : val}
    (h0 : ¬ EntryFb st i p v) (h1 : EntryFb st' i p v) :
    l = .entry_fb_root i p v ∨ (l = .entry_fb_bot i p ∧ v = th.bot) := by
  qchorus_step l htr

end StepFacts

/-! ## The timeline -/

section Runs

open scoped QuantumCadence.Timed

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

/-! ### Steps of a run -/

/-- **The step at which a statement first holds**: if it is false at the start
of the run and true at index `n`, some step before `n` turns it from false
to true. -/
theorem exists_first_step (r : QRun th) {P : QState → Prop} {n : Nat} (h0 : ¬ P (r.at' 0))
    (hn : P (r.at' n)) : ∃ m, m < n ∧ ¬ P (r.at' m) ∧ P (r.at' (m + 1)) := by
  induction n with
  | zero => exact absurd hn h0
  | succ k ih =>
    by_cases hk : P (r.at' k)
    · obtain ⟨m, hm, h1, h2⟩ := ih hk
      exact ⟨m, by omega, h1, h2⟩
    · exact ⟨k, by omega, hk, hn⟩

/-- The action that fires at a step is enabled at the state it fires from. -/
theorem enabled_step (r : QRun th) (m : Nat) : Enabled QSys th (r.at' m) (r.lbl m) :=
  ⟨_, r.steps m⟩

/-- **A sent vote was cast at an earlier step**: if `s` has sent the vote `e`
at index `n`, the action of some step before `n` is `vote s e` or
`decline s e`. -/
theorem vote_step_of_sent (r : QRun th) {n : Nat} {s : node} {e : vvec}
    (h : SentVote (r.at' n) s e) :
    ∃ m, m < n ∧ (r.lbl m = .vote s e ∨ r.lbl m = .decline s e) := by
  obtain ⟨m, hm, h0, h1⟩ := exists_first_step r (P := fun st => SentVote st s e)
    (fun h' => bool_contra h' (QChorus.msg_vote.init r.starts s e)) h
  exact ⟨m, hm, sentVote_new (r.steps m) h0 h1⟩

/-- **A fallback entry was formed at an earlier step**: if `i`'s entry for `p`
is fallback for `v` at index `n`, the action of some step before `n` is
`entry_fb_root i p v`, or `entry_fb_bot i p` with `v = ⊥`. -/
theorem entryFb_step (r : QRun th) {n : Nat} {i : node} {p : proposer} {v : val}
    (h : EntryFb (r.at' n) i p v) :
    ∃ m, m < n ∧ (r.lbl m = .entry_fb_root i p v ∨ (r.lbl m = .entry_fb_bot i p ∧ v = th.bot)) := by
  obtain ⟨m, hm, h0, h1⟩ := exists_first_step r (P := fun st => EntryFb st i p v)
    (fun h' => bool_contra h' (QChorus.local_efb.init r.starts i p v)) h
  exact ⟨m, hm, entryFb_new (r.steps m) h0 h1⟩

/-- At a fallback-entry step of `i` (`IsFallbackEntryOf`), `i` is running and
time has reached `D + Δ` (`t_path`): the guards of `entry_fb_root` and
`entry_fb_bot` (Algorithm 1, line 51 (`ln:qv:decode`)). -/
theorem fallbackEntry_guard (r : QRun th) {i : node} {m : Nat}
    (hm : IsFallbackEntryOf i (r.lbl m)) : Running (r.at' m) i ∧ th.t_path ≤ Now (r.at' m) := by
  have he := enabled_step r m
  generalize r.lbl m = l at hm he
  cases l with
  | entry_fb_root j p v =>
    simp only [IsFallbackEntryOf] at hm
    subst hm
    obtain ⟨ha, -, -, ht, -⟩ := enabled_entry_fb_root_iff.mp he
    exact ⟨ha, ht⟩
  | entry_fb_bot j p =>
    simp only [IsFallbackEntryOf] at hm
    subst hm
    obtain ⟨ha, -, -, ht, -⟩ := enabled_entry_fb_bot_iff.mp he
    exact ⟨ha, ht⟩
  | _ => simp only [IsFallbackEntryOf] at hm

/-- **(S-clock) stops the clock at each deadline**: from an index whose clock
is at most a deadline `d` (`D`, `D + Δ` or `D + 2Δ`), the run reaches an index
whose clock is exactly `d`. -/
theorem _root_.QChorus.SClock.exists_clk_eq [NoMaxOrder time] {r : QRun th} (hS : SClock r)
    {d : time} (hd : d = th.t_dead ∨ d = th.t_path ∨ d = th.t_adopt) {n : Nat}
    (hn : r.clk n ≤ d) : ∃ m, n ≤ m ∧ r.clk m = d := by
  obtain ⟨m, hnm, hm, hm1⟩ := exists_last_le r hn
  refine ⟨m, hnm, le_antisymm hm ?_⟩
  by_contra hlt
  exact absurd (hS.stops_at_deadlines m d hd (not_le.mp hlt)) (not_le.mpr hm1)

/-- No halt by `t'` is no halt by every earlier `t` (`NoHaltBy`,
[Pipeline.lean](Pipeline.lean): the hypothesis under which the timeline of a
timely slot runs; the proofs that use it settle the other case by Claim 2
(`clm:qv:halting`)). -/
theorem NoHaltBy.mono {r : QRun th} {t t' : time} (h : NoHaltBy r t') (ht : t ≤ t') :
    NoHaltBy r t :=
  fun n j hn hj => h n j (le_trans hn ht) hj

/-! ### The slot's start -/

section Timely

variable [AddCommMonoid time] {Δ : time}

/-- **Every correct validator participates at one index by the starting
time** `s = D − Δ` ((S-timely)), if there is a correct validator at all. -/
theorem timely_participating [Finite node] {r : QRun th} (hT : STimely Δ r) {i₀ : node}
    (hi₀ : Correct i₀) :
    ∃ s N, s + Δ = th.t_dead ∧ r.gst ≤ s ∧ r.clk N ≤ s ∧
      ∀ i, Correct i → Participating (r.at' N) i := by
  obtain ⟨s, hs, hg, hp⟩ := hT
  obtain ⟨n₀, hc₀, -⟩ := hp i₀ hi₀
  have h0 : r.clk 0 ≤ s := le_trans (r.clk_le_of_le (Nat.zero_le _)) hc₀
  obtain ⟨N, -, hcN, hall⟩ := assemble r (fun i st => Correct i → Participating st i)
    (fun i _ _ _ htr h hi => QChorus.local_participating.mono htr i (h hi)) h0
    (fun i => by
      by_cases hi : Correct i
      · obtain ⟨n, hcn, hpn⟩ := hp i hi
        exact ⟨n, Nat.zero_le _, hcn, fun _ => hpn⟩
      · exact ⟨0, le_rfl, h0, fun h => absurd h hi⟩)
  exact ⟨s, N, hs, hg, hcN, hall⟩

variable [IsOrderedCancelAddMonoid time]

omit [Inhabited time] in
/-- The starting time is at most `D`. -/
theorem start_le_dead {s d : time} (hΔ : 0 ≤ Δ) (hs : s + Δ = d) : s ≤ d := by
  rw [← hs]; exact le_add_of_nonneg_right hΔ

/-- **A correct validator holds a correct proposer's chunk when it votes**, in
a timely slot. The paper's proof of Lemma 3 (`lem:qv:censorship`): the
proposer sends its chunks upon starting, by `D − Δ ≥ GST`, every correct
validator participates from `D − Δ` on, so the chunk is delivered during
`[D − Δ, D]`, and (L-instant) puts the delivery before a vote cast at `D`; a
vote cast before `D` needs a chunk of every proposer (Algorithm 1, line 46
(`ln:qv:vote`)). Premises: (S-timely), (S-clock) (the clock is `now`),
(L-instant) (its chunk part). -/
theorem timely_chunk_at_vote {r : QRun th} (hT : STimely Δ r) (hS : SClock r)
    (hI : LInstant Δ r) {p : proposer} (hp : Correct (th.pnode p)) {j : node} (hj : Correct j)
    {m : Nat} {e : vvec} (hm : r.lbl m = .vote j e) : ∃ w, HoldsChunk (r.at' m) j p w := by
  obtain ⟨s, hsD, hgs, hpart⟩ := hT
  obtain ⟨np, hcp, hpp⟩ := hpart (th.pnode p) hp
  obtain ⟨v, hvb, -, hsent⟩ := proposer_chunks (r.reachable np) p hp hpp
  obtain ⟨nj, hcj, hpj⟩ := hpart j hj
  have hcN : r.clk (max np nj) ≤ s := le_trans (clk_max_le r hcp hcj) (max_self s).le
  have hsentN : SentChunk (r.at' (max np nj)) p j v := sentChunk_mono r (le_max_left _ _) (hsent j)
  have hpartN : Participating (r.at' (max np nj)) j := participating_mono r (le_max_right _ _) hpj
  have hwin : r.ref (max np nj) + Δ ≤ th.t_dead := by
    rw [← hsD]; gcongr; exact r.ref_le hcN hgs
  -- the vote's guard at the step that casts it
  have he : Enabled QSys th (r.at' m) (.vote j e) := hm ▸ enabled_step r m
  obtain ⟨hact, -, htime, -⟩ := enabled_vote_iff.mp he
  rcases htime with hD | hall
  · obtain ⟨n, ⟨hNn, -, hcn, hheld⟩, hbefore⟩ :=
      hI.chunk_before_vote (max np nj) p j v hp hj hsentN
    have hDm : th.t_dead ≤ r.clk m := by rw [hS.clock_is_now m]; exact hD
    have hnm : n ≤ m := hbefore m e hm (le_trans hwin hDm)
    rcases hheld with hh | hd
    · exact ⟨v, holdsChunk_mono r hnm hh⟩
    · by_contra hno
      have hnow : Now (r.at' n) ≤ th.t_dead := by
        rw [← hS.clock_is_now n]; exact le_trans hcn hwin
      exact hd (enabled_recv_chunk_iff.mpr ⟨⟨hj, participating_mono r hNn hpartN,
        fun hh => hact.2.2 (halted_mono r hnm hh)⟩, hvb, Or.inr (sentChunk_mono r hNn hsentN),
        fun w hw => hno ⟨w, holdsChunk_mono r hnm hw⟩, hnow⟩)
  · exact hall p

/-! ### The vote -/

/-- **Every correct validator has voted by `D`**, at one index, in a timely
slot in which no correct validator halts by `D`: from `D` on, the vote rule
(Algorithm 1, line 46 (`ln:qv:vote`)) is enabled until it fires, and (S-clock)
stops the clock at `D`. Premises: (S-timely), (S-clock), (L-eager);
`VectorsExist`, finitely many validators, `0 < Δ`. -/
theorem timely_voted [Finite node] (hΔ : 0 < Δ) (hv : VectorsExist th) {r : QRun th}
    (hT : STimely Δ r) (hS : SClock r) (hE : LEager r) (hnh : NoHaltBy r th.t_dead)
    {i₀ : node} (hi₀ : Correct i₀) :
    ∃ N, r.clk N ≤ th.t_dead ∧
      ∀ j, Correct j → Participating (r.at' N) j ∧ ∃ e, SentVote (r.at' N) j e := by
  haveI : NoMaxOrder time := noMaxOrder_of_pos hΔ
  obtain ⟨s, N0, hsD, hgs, hcN0, hpartN0⟩ := timely_participating hT hi₀
  have hsle : s ≤ th.t_dead := start_le_dead hΔ.le hsD
  obtain ⟨N1, hN01, hcN1⟩ := hS.exists_clk_eq (Or.inl rfl) (le_trans hcN0 hsle)
  have hg : r.gst ≤ th.t_dead := le_trans hgs hsle
  have hone : ∀ j, Correct j →
      ∃ n, N1 ≤ n ∧ r.clk n ≤ th.t_dead ∧ (Halted (r.at' n) j ∨ ∃ e, SentVote (r.at' n) j e) := by
    intro j hj
    exact LEager.establish_of_stable hE
      (C := fun st => th.t_dead ≤ Now st ∧ Participating st j)
      (E := fun st => Halted st j ∨ ∃ e, SentVote st j e)
      (fun st l st' htr hC => ⟨le_trans hC.1 (now_le_of_tr htr),
        QChorus.local_participating.mono htr j hC.2⟩)
      (fun st _ hC hnE => by
        obtain ⟨hnh', hnv⟩ := not_or.mp hnE
        obtain ⟨e, he⟩ := vote_enabled_of hv ⟨hj, hC.2, hnh'⟩ (fun E hE => hnv ⟨E, hE⟩)
          (Or.inl hC.1)
        exact RuleEnabled.intro (l := .vote j e) hj trivial rfl he)
      ⟨by rw [← hS.clock_is_now N1, hcN1], participating_mono r hN01 (hpartN0 j hj)⟩
      hcN1.le hg
  obtain ⟨N, -, hcN, hall⟩ := assemble r
    (fun j st => Correct j → Participating st j ∧ ∃ e, SentVote st j e)
    (fun j _ _ _ htr h hj => let ⟨hp, e, he⟩ := h hj
      ⟨QChorus.local_participating.mono htr j hp, e, QChorus.msg_vote.mono htr j e he⟩)
    hcN1.le (fun j => by
      by_cases hj : Correct j
      · obtain ⟨n, hn, hcn, hres⟩ := hone j hj
        rcases hres with hh | hvote
        · exact absurd hh (hnh n j hcn hj)
        · exact ⟨n, hn, hcn, fun _ =>
            ⟨participating_mono r (le_trans hN01 hn) (hpartN0 j hj), hvote⟩⟩
      · exact ⟨N1, le_rfl, hcN1.le, fun h => absurd h hj⟩)
  exact ⟨N, hcN, hall⟩

/-- **Every correct validator holds every correct vote by `D + Δ`**, at one
index, in a timely slot in which no correct validator halts by `D + Δ`: the
votes are cast by `D ≥ GST` and delivered within `Δ`. The vote held from a
correct sender is the one it sent. Premises: (S-timely), (S-clock),
(L-eager), (N-delivery); `VectorsExist`, finitely many validators,
`0 < Δ`. -/
theorem timely_votes_held [Finite node] (hΔ : 0 < Δ) (hv : VectorsExist th) {r : QRun th}
    (hT : STimely Δ r) (hS : SClock r) (hE : LEager r) (hN : NDelivery Δ r)
    (hnh : NoHaltBy r (th.t_dead + Δ)) {i₀ : node} (hi₀ : Correct i₀) :
    ∃ N, r.clk N ≤ th.t_dead + Δ ∧ ∀ j, Correct j → Participating (r.at' N) j ∧
      ∀ s, Correct s → ∃ e, SentVote (r.at' N) s e ∧ HoldsVote (r.at' N) j s e := by
  have hDle : th.t_dead ≤ th.t_dead + Δ := le_add_of_nonneg_right hΔ.le
  obtain ⟨Nv, hcNv, hNv⟩ := timely_voted hΔ hv hT hS hE (hnh.mono hDle) hi₀
  obtain ⟨s, hsD, hgs, -⟩ := hT
  have hwin : r.ref Nv + Δ ≤ th.t_dead + Δ := by
    gcongr; exact r.ref_le hcNv (le_trans hgs (start_le_dead hΔ.le hsD))
  let ev : node → vvec := fun s => if h : Correct s then ((hNv s h).2).choose else default
  have hev : ∀ s, Correct s → Correct s ∧ SentVote (r.at' Nv) s (ev s) := fun s hs =>
    ⟨hs, by simp only [ev, dif_pos hs]; exact ((hNv s hs).2).choose_spec⟩
  have hNv0 : r.clk Nv ≤ th.t_dead + Δ := le_trans hcNv hDle
  obtain ⟨N, -, hcN, hall⟩ := assemble r
    (fun j st => Correct j → Participating st j ∧
      ∀ s, Correct s → ∃ e, SentVote st s e ∧ HoldsVote st j s e)
    (fun j _ _ _ htr h hj => let ⟨hp, hh⟩ := h hj
      ⟨QChorus.local_participating.mono htr j hp, fun s hs => let ⟨e, h1, h2⟩ := hh s hs
        ⟨e, QChorus.msg_vote.mono htr s e h1, QChorus.rcv_vote.mono htr j s e h2⟩⟩)
    hNv0 (fun j => by
      by_cases hj : Correct j
      · obtain ⟨k, hk, hck, hres⟩ := hN.votes_all hj (hNv j hj).1 hΔ.le Correct ev hev
        have hck' : r.clk k ≤ th.t_dead + Δ := le_trans hck hwin
        rcases hres with hh | hheld
        · exact absurd hh (hnh k j hck' hj)
        · refine ⟨k, hk, hck', fun _ => ⟨participating_mono r hk (hNv j hj).1, fun s hs => ?_⟩⟩
          obtain ⟨E, hE⟩ := hheld s hs
          exact ⟨E, QChorus.reachable_rcv_vote_backed (r.reachable k) j s E ⟨hj, hs, hE⟩, hE⟩
      · exact ⟨Nv, le_rfl, hNv0, fun h => absurd h hj⟩)
  exact ⟨N, hcN, hall⟩

/-- **A correct validator holds every correct vote when it forms a fallback
entry**, in a timely slot in which no correct validator halts by `D`: the
votes are cast by `D ≥ GST`, a fallback entry is formed at `D + Δ` or later
(Algorithm 1, line 51 (`ln:qv:decode`)), and (L-instant) puts each vote's
delivery before it. The paper's "by time `D + Δ`, `p_w` has received the
`Vote`s of all `n − t` correct validators" (proof of Lemma 7
(`lem:qv:acc-half`)). The vote held from a correct sender is the one it
sent. Premises: (S-timely), (S-clock), (L-eager), (L-instant) (its vote
part), (S-config) for `t_path = D + Δ`; `VectorsExist`, finitely many
validators, `0 < Δ`. -/
theorem timely_votes_before_entry [Finite node] (hΔ : 0 < Δ) (hv : VectorsExist th)
    (hpath : th.t_path = th.t_dead + Δ) {r : QRun th} (hT : STimely Δ r) (hS : SClock r)
    (hE : LEager r) (hI : LInstant Δ r) (hnh : NoHaltBy r th.t_dead) {w : node} (hw : Correct w)
    {m : Nat} (hm : IsFallbackEntryOf w (r.lbl m)) :
    ∀ s, Correct s → ∃ e, SentVote (r.at' m) s e ∧ HoldsVote (r.at' m) w s e := by
  obtain ⟨Nv, hcNv, hNv⟩ := timely_voted hΔ hv hT hS hE hnh hw
  obtain ⟨s₀, hsD, hgs, -⟩ := hT
  obtain ⟨hact, hpm⟩ := fallbackEntry_guard r hm
  have hclk : r.ref Nv + Δ ≤ r.clk m := by
    rw [hS.clock_is_now m]
    refine le_trans ?_ (hpath.symm.trans_le hpm)
    gcongr; exact r.ref_le hcNv (le_trans hgs (start_le_dead hΔ.le hsD))
  intro s hs
  obtain ⟨e, he⟩ := (hNv s hs).2
  obtain ⟨n, ⟨hNn, -, -, hheld⟩, hbefore⟩ := hI.vote_before_entry Nv s e w hs hw he
  have hnm : n ≤ m := hbefore m hm hclk
  have hsent : SentVote (r.at' m) s e := sentVote_mono r (le_trans hNn hnm) he
  rcases hheld with hh | hd
  · exact ⟨e, hsent, holdsVote_mono r hnm hh⟩
  · by_contra hno
    have hnot : ∀ E, ¬ HoldsVote (r.at' n) w s E := fun E hE => hno ⟨E,
      QChorus.reachable_rcv_vote_backed (r.reachable m) w s E ⟨hw, hs, holdsVote_mono r hnm hE⟩,
      holdsVote_mono r hnm hE⟩
    exact hd (enabled_recv_vote_iff.mpr ⟨⟨hw, Or.inl (participating_mono r hNn (hNv w hw).1),
      fun hh => hact.2.2 (halted_mono r hnm hh)⟩, Or.inr (sentVote_mono r hNn he), hnot⟩)

/-! ### The path vote -/

/-- **Every correct validator has formed its entries and sent its path vote by
`D + Δ`**, at one index, in a timely slot in which no correct validator halts
by `D + Δ`: by `D + Δ` it holds every correct vote, a supermajority; from
`D + Δ` on, for each proposer one of the three entry rules is enabled until
it has an entry (Algorithm 1, lines 49–51 (`ln:qv:fastroot`–`ln:qv:decode`)),
and then the path vote rule (Algorithm 1, line 58 (`ln:qv:pathvote`)); and
(S-clock) stops the clock at `D + Δ`. A correct path vote carries its sender's
entries (the model's `pathvote_entries`). Premises: (S-timely), (S-clock),
(L-eager), (N-delivery), (S-config) for `t_path = D + Δ`; `VectorsExist`, a
supermajority of correct validators, finitely many validators, `0 < Δ`. -/
theorem timely_pathvoted [Finite node] (hΔ : 0 < Δ) (hv : VectorsExist th)
    (hcq : CorrectQuorumExists (node := node)) (hpath : th.t_path = th.t_dead + Δ) {r : QRun th}
    (hT : STimely Δ r) (hS : SClock r) (hE : LEager r) (hN : NDelivery Δ r)
    (hnh : NoHaltBy r (th.t_dead + Δ)) {i₀ : node} (hi₀ : Correct i₀) :
    ∃ N, r.clk N ≤ th.t_dead + Δ ∧ ∀ j, Correct j → Participating (r.at' N) j ∧
      ∃ F, SentPathVote (r.at' N) j F := by
  haveI : NoMaxOrder time := noMaxOrder_of_pos hΔ
  obtain ⟨q₀, hq₀, hq₀c⟩ := hcq
  obtain ⟨Nh, hcNh, hNh⟩ := timely_votes_held hΔ hv hT hS hE hN hnh hi₀
  obtain ⟨N1, hNh1, hcN1⟩ := hS.exists_clk_eq (d := th.t_path) (Or.inr (Or.inl rfl))
    (by rw [hpath]; exact hcNh)
  rw [hpath] at hcN1
  obtain ⟨s₀, hsD, hgs, -⟩ := hT
  have hg : r.gst ≤ th.t_dead + Δ :=
    le_trans hgs (le_trans (start_le_dead hΔ.le hsD) (le_add_of_nonneg_right hΔ.le))
  have hone : ∀ j, Correct j → ∃ n, N1 ≤ n ∧ r.clk n ≤ th.t_dead + Δ ∧
      (Halted (r.at' n) j ∨ ∃ F, SentPathVote (r.at' n) j F) := by
    intro j hj
    exact LEager.establish_of_stable hE
      (C := fun st => th.t_path ≤ Now st ∧ Participating st j ∧
        ∀ s, Correct s → ∃ e, HoldsVote st j s e)
      (E := fun st => Halted st j ∨ ∃ F, SentPathVote st j F)
      (fun st l st' htr hC => ⟨le_trans hC.1 (now_le_of_tr htr),
        QChorus.local_participating.mono htr j hC.2.1,
        fun s hs => let ⟨e, he⟩ := hC.2.2 s hs; ⟨e, QChorus.rcv_vote.mono htr j s e he⟩⟩)
      (fun st _ hC hnE => by
        obtain ⟨hnh', hnp'⟩ := not_or.mp hnE
        have hnp : ∀ F, ¬ SentPathVote st j F := fun F hF => hnp' ⟨F, hF⟩
        have hact : Running st j := ⟨hj, hC.2.1, hnh'⟩
        by_cases hall : ∀ P, ∃ v, EntryFast st j P v ∨ EntryFb st j P v
        · obtain ⟨f, he⟩ := pathvote_enabled_of hv hact hnp hall
          exact RuleEnabled.intro (l := .pathvote j f) hj trivial rfl he
        obtain ⟨P, hP⟩ := Classical.not_forall.mp hall
        have hnone : ∀ w, ¬ EntryFast st j P w ∧ ¬ EntryFb st j P w :=
          fun w => ⟨fun h => hP ⟨w, Or.inl h⟩, fun h => hP ⟨w, Or.inr h⟩⟩
        by_cases hfq : ∃ q x, nset.supermajority q ∧
            ∀ S, nset.member S q = true → ∃ E, HoldsVote st j S E ∧ th.vent E P = x
        · obtain ⟨q, x, hq, hqS⟩ := hfq
          exact RuleEnabled.intro (l := .entry_fast j P x) hj trivial rfl
            (enabled_entry_fast_iff.mpr ⟨hact.orDeclined, hnone, hnp, q, hq, hqS⟩)
        have hsup : ∃ q, nset.supermajority q ∧
            ∀ S, nset.member S q = true → ∃ E, HoldsVote st j S E :=
          ⟨q₀, hq₀, fun S hS => hC.2.2 S (hq₀c S hS)⟩
        by_cases hroot : ∃ q x, nset.greater_than_third q ∧ x ≠ th.bot ∧
            ∀ S, nset.member S q = true → ∃ E, HoldsVote st j S E ∧ th.vent E P = x
        · obtain ⟨q, x, hq, hx, hqS⟩ := hroot
          by_cases hgood : th.good x = true
          · exact RuleEnabled.intro (l := .entry_fb_root j P x) hj trivial rfl
              (enabled_entry_fb_root_iff.mpr ⟨hact, hnone, hnp, hC.1, hsup, hfq, hx, hgood,
                q, hq, hqS⟩)
          · exact RuleEnabled.intro (l := .entry_fb_bot j P) hj trivial rfl
              (enabled_entry_fb_bot_iff.mpr ⟨hact, hnone, hnp, hC.1, hsup, hfq,
                Or.inr ⟨q, x, hq, hx, by simpa using hgood, hqS⟩⟩)
        · exact RuleEnabled.intro (l := .entry_fb_bot j P) hj trivial rfl
            (enabled_entry_fb_bot_iff.mpr ⟨hact, hnone, hnp, hC.1, hsup, hfq, Or.inl hroot⟩))
      ⟨by rw [← hS.clock_is_now N1, hcN1, hpath],
        participating_mono r hNh1 (hNh j hj).1,
        fun s hs => let ⟨e, _, he⟩ := (hNh j hj).2 s hs; ⟨e, holdsVote_mono r hNh1 he⟩⟩
      hcN1.le hg
  obtain ⟨N, -, hcN, hall⟩ := assemble r
    (fun j st => Correct j → Participating st j ∧ ∃ F, SentPathVote st j F)
    (fun j _ _ _ htr h hj => let ⟨hp, F, hF⟩ := h hj
      ⟨QChorus.local_participating.mono htr j hp, F, QChorus.msg_pathvote.mono htr j F hF⟩)
    hcN1.le (fun j => by
      by_cases hj : Correct j
      · obtain ⟨n, hn, hcn, hres⟩ := hone j hj
        rcases hres with hh | hpv
        · exact absurd hh (hnh n j hcn hj)
        · exact ⟨n, hn, hcn, fun _ =>
            ⟨participating_mono r (le_trans hNh1 hn) (hNh j hj).1, hpv⟩⟩
      · exact ⟨N1, le_rfl, hcN1.le, fun h => absurd h hj⟩)
  exact ⟨N, hcN, hall⟩

/-- **Every correct validator holds every correct path vote by `D + 2Δ`**, or
has halted, at one index, in a timely slot in which no correct validator
halts by `D + Δ`: the path votes are sent by `D + Δ` (`timely_pathvoted`) and
delivered within `Δ`. The path vote held from a correct sender is the one it
sent. Premises: those of `timely_pathvoted`. -/
theorem timely_pathvotes_held [Finite node] (hΔ : 0 < Δ) (hv : VectorsExist th)
    (hcq : CorrectQuorumExists (node := node)) (hpath : th.t_path = th.t_dead + Δ) {r : QRun th}
    (hT : STimely Δ r) (hS : SClock r) (hE : LEager r) (hN : NDelivery Δ r)
    (hnh : NoHaltBy r (th.t_dead + Δ)) {i₀ : node} (hi₀ : Correct i₀) :
    ∃ N, r.clk N ≤ th.t_dead + 2 • Δ ∧ ∀ i, Correct i → Halted (r.at' N) i ∨
      ∀ s, Correct s → ∃ F, SentPathVote (r.at' N) s F ∧ HoldsPathVote (r.at' N) i s F := by
  obtain ⟨Np, hcNp, hNp⟩ := timely_pathvoted hΔ hv hcq hpath hT hS hE hN hnh hi₀
  obtain ⟨s₀, hsD, hgs, -⟩ := hT
  have h2 : th.t_dead + 2 • Δ = th.t_dead + Δ + Δ := by rw [two_nsmul, add_assoc]
  have hwin : r.ref Np + Δ ≤ th.t_dead + 2 • Δ := by
    rw [h2]; gcongr
    exact r.ref_le hcNp
      (le_trans hgs (le_trans (start_le_dead hΔ.le hsD) (le_add_of_nonneg_right hΔ.le)))
  have hNp0 : r.clk Np ≤ th.t_dead + 2 • Δ :=
    le_trans (r.clk_le_ref Np) (le_trans (le_add_of_nonneg_right hΔ.le) hwin)
  let pv : node → pvec := fun s => if h : Correct s then ((hNp s h).2).choose else default
  have hpv : ∀ s, Correct s → Correct s ∧ SentPathVote (r.at' Np) s (pv s) := fun s hs =>
    ⟨hs, by simp only [pv, dif_pos hs]; exact ((hNp s hs).2).choose_spec⟩
  obtain ⟨N, -, hcN, hall⟩ := assemble r
    (fun i st => Correct i → Halted st i ∨
      ∀ s, Correct s → ∃ F, SentPathVote st s F ∧ HoldsPathVote st i s F)
    (fun i _ _ _ htr h hi => (h hi).elim (fun hh => Or.inl (QChorus.local_halted.mono htr i hh))
      (fun hh => Or.inr fun s hs => let ⟨F, h1, h2⟩ := hh s hs
        ⟨F, QChorus.msg_pathvote.mono htr s F h1, QChorus.rcv_pathvote.mono htr i s F h2⟩))
    hNp0 (fun i => by
      by_cases hi : Correct i
      · obtain ⟨k, hk, hck, hres⟩ := hN.pathvotes_all hi (hNp i hi).1 hΔ.le Correct pv hpv
        refine ⟨k, hk, le_trans hck hwin, fun _ => ?_⟩
        rcases hres with hh | hheld
        · exact Or.inl hh
        · refine Or.inr fun s hs => ?_
          obtain ⟨F, hF⟩ := hheld s hs
          exact ⟨F, QChorus.reachable_rcv_pathvote_backed (r.reachable k) i s F ⟨hi, hs, hF⟩, hF⟩
      · exact ⟨Np, le_rfl, hNp0, fun h => absurd h hi⟩)
  exact ⟨N, hcN, hall⟩

end Timely

/-! ### The fast path -/

section FastPath

variable [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time}

/-- **The fast path within `Δ`** (Algorithm 1, lines 64–65
(`ln:qv:fastcheck`–`ln:qv:fastdecide`)): if at index `N` every correct
validator has sent a path vote all of whose entries are fast, then every
correct validator that participates at `N` has finalized by `max(τ, GST) + Δ`,
`τ` the clock at `N`. The paper's step in the proof of Lemma 7
(`lem:qv:acc-half`): "If, for every proposer, the entries of all correct
validators were fast entries naming the same value, `p_i` would hold, for
every proposer, `n − t ≥ 2f + 1` `PathVote`s with matching fast entries, and
would finalize by time `D + 2Δ`."

That the correct fast entries for a proposer name one value is the model's
`efast_agree`; the `f+1` votes the fast-path threshold needs for a root are
among the supermajority the validator's own fast entry rests on
(`efast_backed`). Premises: (N-delivery) (its path-vote part), (L-eager);
`VectorsExist`, a supermajority of correct validators, finitely many
validators, `0 < Δ`. Neither timeliness nor (S-clock) is needed. -/
theorem fast_path_by [Finite node] (hΔ : 0 < Δ) (hv : VectorsExist th)
    (hcq : CorrectQuorumExists (node := node)) {r : QRun th} (hN : NDelivery Δ r) (hE : LEager r)
    {N : Nat} (hpv : ∀ s, Correct s → ∃ F, SentPathVote (r.at' N) s F ∧ ∀ p, th.pfast F p = true)
    {i : node} (hi : Correct i) (hpart : Participating (r.at' N) i) :
    FinalizedBy r i (r.ref N + Δ) := by
  haveI : NoMaxOrder time := noMaxOrder_of_pos hΔ
  obtain ⟨q₀, hq₀, hq₀c⟩ := hcq
  let pv : node → pvec := fun s => if h : Correct s then (hpv s h).choose else default
  have hpvs : ∀ s, Correct s → SentPathVote (r.at' N) s (pv s) ∧ ∀ p, th.pfast (pv s) p = true :=
    fun s hs => by simp only [pv, dif_pos hs]; exact (hpv s hs).choose_spec
  obtain ⟨k, hk, hck, hres⟩ := hN.pathvotes_all hi hpart hΔ.le Correct pv
    (fun s hs => ⟨hs, (hpvs s hs).1⟩)
  rcases hres with hh | hheld
  · exact ⟨k, hck, halted_finalized (r.reachable k) i hi hh⟩
  have hg : r.gst ≤ r.ref N + Δ := le_trans (r.gst_le_ref N) (le_add_of_nonneg_right hΔ.le)
  obtain ⟨m, -, hcm, hfm⟩ := LEager.establish_of_stable hE
    (C := fun st => Participating st i ∧ (∀ s, Correct s → SentPathVote st s (pv s)) ∧
      ∀ s, Correct s → ∃ F, HoldsPathVote st i s F)
    (E := fun st => HasFinalized st i)
    (fun st l st' htr hC => ⟨QChorus.local_participating.mono htr i hC.1,
      fun s hs => QChorus.msg_pathvote.mono htr s _ (hC.2.1 s hs),
      fun s hs => let ⟨F, hF⟩ := hC.2.2 s hs; ⟨F, QChorus.rcv_pathvote.mono htr i s F hF⟩⟩)
    (fun st hr hC hnf => by
      have hact : Running st i := ⟨hi, hC.1, fun hh => hnf (halted_finalized hr i hi hh)⟩
      -- `i`'s own entries are fast, for the values of its path vote
      have hfi : ∀ p, EntryFast st i p (th.pval (pv i) p) := fun p => by
        rcases QChorus.reachable_pathvote_entries hr i (pv i) p ⟨hi, hC.2.1 i hi⟩ with h | h
        · exact h.2
        · exact absurd ((hpvs i hi).2 p) (by rw [h.1]; simp)
      -- the path vote held from each correct validator is fast for the same value
      have hagree : ∀ p s F, Correct s → HoldsPathVote st i s F →
          th.pfast F p = true ∧ th.pval F p = th.pval (pv i) p := fun p s F hs hF => by
        have hsF := QChorus.reachable_rcv_pathvote_backed hr i s F ⟨hi, hs, hF⟩
        obtain rfl := QChorus.reachable_one_pathvote hr s F (pv s) ⟨hs, hsF, hC.2.1 s hs⟩
        refine ⟨(hpvs s hs).2 p, ?_⟩
        rcases QChorus.reachable_pathvote_entries hr s (pv s) p ⟨hs, hsF⟩ with h | h
        · exact QChorus.reachable_efast_agree hr s i p _ _ ⟨hs, hi, h.2, hfi p⟩
        · exact absurd ((hpvs s hs).2 p) (by rw [h.1]; simp)
      by_cases hfq : ∀ P, ∃ w, FastQuorum st i P w
      · obtain ⟨x, he⟩ := fast_finalize_enabled_of hv hact (fun X hX => hnf ⟨X, hX⟩) hfq
        exact RuleEnabled.intro (l := .fast_finalize i x) hi trivial rfl he
      obtain ⟨P, hP⟩ := Classical.not_forall.mp hfq
      refine RuleEnabled.intro (l := .note_fast i P (th.pval (pv i) P)) hi trivial rfl
        (enabled_note_fast_iff.mpr ⟨hact.orDeclined, fun w hw => hP ⟨w, hw⟩, ⟨q₀, hq₀, fun S hS => ?_⟩, ?_⟩)
      · obtain ⟨F, hF⟩ := hC.2.2 S (hq₀c S hS)
        exact ⟨F, hF, hagree P S F (hq₀c S hS) hF⟩
      · by_cases hb : th.pval (pv i) P = th.bot
        · exact Or.inl hb
        · obtain ⟨Q, hQ, hQS⟩ := QChorus.reachable_efast_backed hr i P _ ⟨hi, hfi P⟩
          obtain ⟨q', hq', hq'S⟩ := cnt.honest_third_in_supermajority Q hQ
          exact Or.inr ⟨q', hq', fun S hS => hQS S (hq'S S hS).1⟩)
    ⟨participating_mono r hk hpart, fun s hs => sentPathVote_mono r hk (hpvs s hs).1, hheld⟩
    hck hg
  exact ⟨m, hcm, hfm⟩

end FastPath

end Runs

end Liveness

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.Liveness.sentVote_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.sentVote_new

/--
info: 'QChorus.Liveness.entryFb_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.entryFb_new

/--
info: 'QChorus.SClock.exists_clk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.SClock.exists_clk_eq

/--
info: 'QChorus.Liveness.timely_chunk_at_vote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.timely_chunk_at_vote

/--
info: 'QChorus.Liveness.timely_voted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.timely_voted

/--
info: 'QChorus.Liveness.timely_votes_held' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.timely_votes_held

/--
info: 'QChorus.Liveness.timely_votes_before_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.timely_votes_before_entry

/--
info: 'QChorus.Liveness.timely_pathvoted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.timely_pathvoted

/--
info: 'QChorus.Liveness.timely_pathvotes_held' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.timely_pathvotes_held

/--
info: 'QChorus.Liveness.fast_path_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.fast_path_by
