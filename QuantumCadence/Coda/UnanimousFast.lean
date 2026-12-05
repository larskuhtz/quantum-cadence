import QuantumCadence.Coda.Liveness.Basic
import QuantumCadence.ByzQuorum

/-! # Coda.UnanimousFast — the two-delay decision of the leaderless view

`Coda.unanimous_fast : UnanimousFastClaim Δ th`
([Schedule.lean](Schedule.lean)): in an admissible run of Coda, if every
correct validator starts at one time `t ≥ GST` with the same meta-block `x`,
and none has stopped by `t + Δ`, then every correct validator has decided or
stopped by `t + 2Δ`. This is the contract's field `unanimous_fast`
(Design §4.2) for Coda, which the proof of Lemma 8 (`lem:qv:acc-f`) uses
of the fallback: "When all correct validators start Coda at the same time,
after GST, with the same meta-block, this view decides within two message
delays" (Section 5 (`sec:fallback-implementation`), the leaderless view).

## The proof, as the paper gives it

1. Every correct validator starts at exactly `t` (it has input by `t`, and
   nothing before `t`), enters view 1 with guard `x` and broadcasts
   `VOTE1(1, x)` (`uf_start`).
2. No correct validator leaves view 1, and none echoes, before `t + 5Δ`
   (`uf_view1`): an echo needs an expired timer (the view-change rules) or
   `f+1` echoes, one of them correct (amplification), and leaving a view
   needs echoes; the first view-1 timer of a correct validator expires at
   `t + 5Δ` exactly, since every correct validator entered view 1 at
   `t ≥ GST` (T-punctual). So the view-1 messages of correct validators stay
   alive until then (N-alive), and their recipients keep them.
3. By `t + Δ` every correct validator holds the `VOTE1(1, x)` of every
   correct validator (N-delivery), a supermajority
   (`ByzNodeSetHonestQuorum`), so it locks: `lock` is enabled until it
   sends a `VOTE2` of view 1, and (L-eager) fires it before the clock
   advances. Its `VOTE2` carries the lock `x`, because every lock of view 1
   rests on `2f+1` `VOTE1`s, one of them correct and hence for `x`, and
   `timeout` cannot have fired before `t + 5Δ`.
4. By `t + 2Δ` every correct validator holds those `VOTE2`s (N-delivery
   again: they are sent by `t + Δ`, and `t + 2Δ < t + 5Δ`), so `decide` is
   enabled until it has decided or stopped, and (L-eager) settles it at the
   same clock value.

No correct validator has stopped while it locks (the antecedent "no correct
party has stopped by `t + Δ`"); in the last step stopping is an allowed
outcome. (L-instant) is not needed: every delivery has `3Δ` of slack before
the timer it races, which is where `0 < Δ` is used.

## Hypotheses

Besides `Admissible`: finitely many validators (`Fintype node`, to assemble
a quorum's messages at one state) and a supermajority of correct validators
(`ByzNodeSetHonestQuorum`), both configuration hypotheses of Design §7.1;
`0 < Δ`; and a time algebra in which `t + 2Δ < t + 5Δ` follows from
`0 < Δ` (`IsOrderedCancelAddMonoid`). -/

namespace Coda

open Classical
open QuantumCadence

section UnanimousFast

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}
  {time : Type} [LinearOrder time]

/-- **Step 1: every correct validator starts at exactly `t`.** If `p` has
input `x` at a state with clock at most `t`, and no input at any state
before `t`, then `p` enters view 1 at a state with clock `t`, with guard
`x`, having broadcast `VOTE1(1, x)`. -/
theorem uf_start (r : TCodaRun th time) {x : mb} {t : time}
    (hnoearly : ∀ p, ¬ nset.is_byz p = true → ∀ n y, ¬ t ≤ r.clk n → ¬ StartedWith (r.at' n) p y)
    {p : node} (hp : ¬ nset.is_byz p = true) {n : Nat} (hn : r.clk n ≤ t)
    (h : StartedWith (r.at' n) p x) :
    ∃ m, r.clk m = t ∧ EntersAt r p vord.zero m ∧ GuardIs (r.at' m) p vord.zero x ∧
      Sent (r.at' m) p (.vote1 vord.zero x) := by
  obtain ⟨k, hk, -, -, hent, hsw, hg, hv⟩ := start_of_startedWith r h
  have h1 : r.clk (k + 1) ≤ t := le_trans (r.clk_le_of_le (Nat.succ_le_of_lt hk)) hn
  have h2 : t ≤ r.clk (k + 1) := by
    by_contra hc
    exact hnoearly p hp (k + 1) x hc hsw
  exact ⟨k + 1, le_antisymm h1 h2, hent, hg, hv⟩

/-- **No view-1 timer of a correct validator expires before `t + 5Δ`**,
when every correct validator entered view 1 at `t ≥ GST` (T-punctual). -/
theorem uf_timer_late [AddCommMonoid time] {Δ : time} (r : TCodaRun th time) (hpunct : TimerPunctual Δ r) {x : mb}
    {t : time} (hgt : r.gst ≤ t)
    (hstart : ∀ p, ¬ nset.is_byz p = true → ∃ n, r.clk n ≤ t ∧ StartedWith (r.at' n) p x)
    (hnoearly : ∀ p, ¬ nset.is_byz p = true → ∀ n y, ¬ t ≤ r.clk n → ¬ StartedWith (r.at' n) p y)
    {s : node} (hs : ¬ nset.is_byz s = true) {n : Nat} (h : TimerExpired (r.at' n) s vord.zero) :
    t + 5 • Δ ≤ r.clk n := by
  obtain ⟨n₀, hn₀, hsw⟩ := hstart s hs
  obtain ⟨m, hm, hent, -, -⟩ := uf_start r hnoearly hs hn₀ hsw
  have := timer_not_before r hpunct hs hent (hm ▸ hgt) h
  rwa [hm] at this

/-- **Step 2: before `t + 5Δ`, no correct validator has entered a view other
than view 1, and none has echoed.** By induction along the run: the first
correct echo would need an expired timer of the sender's current view (the
view-change rules; that view is view 1, whose timer expires at `t + 5Δ`) or
`f+1` held echoes, one of them from a correct sender (amplification); and
entering a view other than view 1 needs held echoes, again one from a
correct sender. -/
theorem uf_view1 [AddCommMonoid time] {Δ : time} (r : TCodaRun th time) (hpunct : TimerPunctual Δ r) {x : mb}
    {t : time} (hgt : r.gst ≤ t)
    (hstart : ∀ p, ¬ nset.is_byz p = true → ∃ n, r.clk n ≤ t ∧ StartedWith (r.at' n) p x)
    (hnoearly : ∀ p, ¬ nset.is_byz p = true → ∀ n y, ¬ t ≤ r.clk n → ¬ StartedWith (r.at' n) p y) :
    ∀ n, r.clk n < t + 5 • Δ → ∀ s, ¬ nset.is_byz s = true →
      (∀ V, Entered (r.at' n) s V → V = vord.zero) ∧ (∀ V P e, ¬ Sent (r.at' n) s (.echo V P e)) := by
  intro n
  induction n with
  | zero =>
    intro _ s _
    exact ⟨fun V h => (false_of_true_false h (Coda.local_entered.init r.starts s V)).elim,
      fun V P e h => false_of_true_false h (Coda.msg_echo.init r.starts s V P e)⟩
  | succ n ih =>
    intro hc s hs
    have hcn : r.clk n < t + 5 • Δ := lt_of_le_of_lt (r.clk_mono n) hc
    have ih' := ih hcn
    have htr := r.steps n
    -- No correct validator holds an echo of a correct sender at `n`.
    have hheld : ∀ i S V P e, ¬ nset.is_byz i = true → ¬ nset.is_byz S = true →
        Holds (r.at' n) i S (.echo V P e) → False := fun i S V P e hi hS h =>
      (ih' S hS).2 V P e (Coda.reachable_rcv_echo_sent (r.reachable n) i S V P e hi hS h)
    -- No correct validator's view-1 timer has expired at `n`.
    have htimer : ¬ TimerExpired (r.at' n) s vord.zero := fun h =>
      absurd (uf_timer_late r hpunct hgt hstart hnoearly hs h) (not_le.mpr hcn)
    refine ⟨fun V h => ?_, fun V P e h => ?_⟩
    · by_cases h0 : Entered (r.at' n) s V
      · exact (ih' s hs).1 V h0
      · rcases entered_set htr h0 h with ⟨y, -, rfl⟩ | ⟨v, y, hl⟩ | ⟨y, hl⟩
        · rfl
        · rw [hl] at htr
          obtain ⟨-, -, -, -, hq⟩ := (enter_next_enabled_iff _ s v V y).mp ⟨_, htr⟩
          obtain ⟨Q, hQ, hall⟩ := hq default
          obtain ⟨S, hSQ, hS⟩ := correct_of_supermajority hQ
          exact (hheld s S _ _ _ hs hS (hall S hSQ)).elim
        · rw [hl] at htr
          obtain ⟨-, -, -, hq⟩ := (catch_up_enabled_iff _ s V y).mp ⟨_, htr⟩
          obtain ⟨Q, hQ, hall⟩ := hq default
          obtain ⟨S, hSQ, hS⟩ := correct_of_gtt hQ
          exact (hheld s S _ _ _ hs hS (hall S hSQ)).elim
    · by_cases h0 : Sent (r.at' n) s (.echo V P e)
      · exact (ih' s hs).2 V P e h0
      · rcases echo_set htr h0 h with ⟨q, y, hl, -⟩ | ⟨q, hl⟩ | ⟨q, hl, -⟩ | hl <;> rw [hl] at htr
        · obtain ⟨-, -, ⟨hV, -⟩, htm, -⟩ := (vc_lock_enabled_iff _ s V q y P).mp ⟨_, htr⟩
          obtain rfl := (ih' s hs).1 V hV
          exact htimer htm
        · obtain ⟨-, -, ⟨hV, -⟩, htm, -⟩ := (vc_guard_enabled_iff _ s V q P e).mp ⟨_, htr⟩
          obtain rfl := (ih' s hs).1 V hV
          exact htimer htm
        · obtain ⟨-, -, ⟨hV, -⟩, htm, -⟩ := (vc_allsafe_enabled_iff _ s V q P).mp ⟨_, htr⟩
          obtain rfl := (ih' s hs).1 V hV
          exact htimer htm
        · obtain ⟨-, -, -, ⟨Q, hQ, hall⟩, -⟩ := (amplify_enabled_iff _ s V P e).mp ⟨_, htr⟩
          obtain ⟨S, hSQ, hS⟩ := correct_of_gtt hQ
          exact hheld s S _ _ _ hs hS (hall S hSQ)

/-- The arithmetic of the proof: with `0 < Δ`, `t + Δ + Δ < t + 5Δ`. -/
theorem uf_slack [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (t : time) : t + Δ + Δ < t + 5 • Δ := by
  have h3 : (0 : time) < Δ + Δ + Δ := add_pos (add_pos hΔ hΔ) hΔ
  have h5 : t + Δ + Δ + (Δ + Δ + Δ) = t + 5 • Δ := by
    rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [add_nsmul, one_nsmul, add_assoc]
  rw [← h5]
  exact lt_add_of_pos_right _ h3

/-- **The two-delay decision of the leaderless view** (Section 5
(`sec:fallback-implementation`); used in the proof of Lemma 8
(`lem:qv:acc-f`)): `UnanimousFastClaim Δ th` for Coda, for finitely many
validators with a supermajority of correct ones, and `0 < Δ`. -/
theorem unanimous_fast [Fintype node] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (th : Coda.Theory node nodeset proposer entry mb view) : UnanimousFastClaim Δ th := by
  intro r adm x t hgt hstart hnoearly hnostop p hp
  have hslack := uf_slack hΔ t
  have hΔ0 : (0 : time) ≤ Δ := le_of_lt hΔ
  have h1 : t + Δ < t + 5 • Δ := lt_of_le_of_lt (le_add_of_nonneg_right hΔ0) hslack
  have hview := uf_view1 r adm.punctual hgt hstart hnoearly
  -- Being in view 1, and keeping it, before `t + 5Δ`.
  have hin : ∀ q n, ¬ nset.is_byz q = true → r.clk n < t + 5 • Δ → Entered (r.at' n) q vord.zero →
      InView (r.at' n) q vord.zero := fun q n hq hc he =>
    ⟨he, fun W hW => by rw [(hview n hc q hq).1 W hW]; exact vord.le_refl _⟩
  have hkeeps : ∀ q n, ¬ nset.is_byz q = true → r.clk n < t + 5 • Δ →
      Entered (r.at' n) q vord.zero → Keeps (r.at' n) q vord.zero := fun q n hq hc he =>
    ⟨⟨_, he⟩, fun W hW => Or.inl (by rw [(hview n hc q hq).1 W hW]; exact vord.le_refl _)⟩
  have halive : ∀ s n (msg : Msg proposer entry mb view), ¬ nset.is_byz s = true →
      r.clk n < t + 5 • Δ → msg.viewOf = vord.zero → Sent (r.at' n) s msg →
      Alive (r.at' n) s msg := fun s n msg hs hc hv hsent =>
    ⟨hsent, fun U V _ hV => by rw [(hview n hc s hs).1 V hV]; exact zero_vle U⟩
  -- Step 1: a common index `M` by time `t` from which every correct
  -- validator has started.
  have hstarted : ∀ q, ¬ nset.is_byz q = true → ∃ n, 0 ≤ n ∧ r.clk n ≤ t ∧ ∀ k, n ≤ k →
      Entered (r.at' k) q vord.zero ∧ GuardIs (r.at' k) q vord.zero x ∧
        Sent (r.at' k) q (.vote1 vord.zero x) := by
    intro q hq
    obtain ⟨n₀, hn₀, hsw⟩ := hstart q hq
    obtain ⟨m, hm, hent, hg, hv⟩ := uf_start r hnoearly hq hn₀ hsw
    exact ⟨m, Nat.zero_le _, le_of_eq hm, fun k hk =>
      ⟨entered_run r hent.1 hk, guard_run r hg hk, sent_run r hv hk⟩⟩
  obtain ⟨S₀, -, hS₀⟩ := correct_of_supermajority hhq.honestQuorum_supermajority
  obtain ⟨n₀, hc₀, -⟩ := hstart S₀ hS₀
  obtain ⟨M, -, hMt, hM⟩ :=
    exists_common_from_fintype r (fun q => ¬ nset.is_byz q = true) _ 0 t
      (le_trans (r.clk_le_of_le (Nat.zero_le n₀)) hc₀) hstarted
  have hclkM : r.clk M = t := by
    refine le_antisymm hMt ?_
    obtain ⟨n₁, hn₁, hsw⟩ := hstart S₀ hS₀
    obtain ⟨m, hm, hent, -, -⟩ := uf_start r hnoearly hS₀ hn₁ hsw
    by_contra hlt
    have hmM : M < m := r.lt_of_clk_le_of_lt le_rfl (by rw [hm]; exact lt_of_not_ge hlt)
    exact hent.2 M hmM (hM S₀ hS₀ M le_rfl).1
  have hrefM : r.ref M = t := by rw [r.ref_eq_of_gst_le (hclkM ▸ hgt), hclkM]
  have hgeM : ∀ n, M ≤ n → t ≤ r.clk n := fun n hn => hclkM ▸ r.clk_le_of_le hn
  -- Step 3: every correct validator `q` sends `VOTE2(1, x, x)` by `t + Δ`.
  have hlocked : ∀ q, ¬ nset.is_byz q = true → ∃ j, M ≤ j ∧ r.clk j ≤ t + Δ ∧
      Sent (r.at' j) q (.vote2Lock vord.zero x x) := by
    intro q hq
    -- By `t + Δ`, `q` holds the `VOTE1(1, x)` of every correct validator.
    have hvote1 : ∀ s, ¬ nset.is_byz s = true → ∃ n, M ≤ n ∧ r.clk n ≤ t + Δ ∧ ∀ k, n ≤ k →
        Holds (r.at' k) q s (.vote1 vord.zero x) := by
      intro s hs
      have := delivered r adm.delivery adm.noCrash hs hq (msg := .vote1 vord.zero x) (m := M)
        (fun n hn hc => halive s n _ hs (lt_of_le_of_lt (hrefM ▸ hc) h1) rfl (hM s hs n hn).2.2)
        (fun n hn hc => hkeeps q n hq (lt_of_le_of_lt (hrefM ▸ hc) h1) (hM q hq n hn).1)
      rwa [hrefM] at this
    obtain ⟨n₁, hMn₁, hc₁, hh₁⟩ :=
      exists_common_from_fintype r (fun s => ¬ nset.is_byz s = true) _ M (t + Δ)
        (by rw [hclkM]; exact le_add_of_nonneg_right hΔ0) hvote1
    have hg₁ : r.gst ≤ r.clk n₁ := le_trans hgt (hgeM n₁ hMn₁)
    have hT₁ : r.clk n₁ < t + 5 • Δ := lt_of_le_of_lt hc₁ h1
    -- `lock` is enabled until `q` has sent a `VOTE2` of view 1; (L-eager) settles it.
    obtain ⟨j, hn₁j, hcj, hsv⟩ := settles r adm.eager hg₁ ⟨_, hT₁⟩
      (l := .lock q vord.zero x x) trivial hq (G := fun st => SentVote2 st q vord.zero)
      (fun j hj hcj => by
        by_cases hs2 : SentVote2 (r.at' j) q vord.zero
        · exact Or.inl hs2
        · have hcj' : r.clk j ≤ t + Δ := (le_of_eq hcj).trans hc₁
          have hjM : M ≤ j := le_trans hMn₁ hj
          exact Or.inr ((lock_enabled_iff _ q _ x x).mpr ⟨hq, hnostop q hq j hcj',
            hin q j hq (lt_of_le_of_lt hcj' h1) (hM q hq j hjM).1,
            ⟨hhq.honestQuorum, hhq.honestQuorum_supermajority,
              fun S hS => hh₁ S (hhq.honestQuorum_correct S hS) j hj⟩,
            hs2, (hM q hq j hjM).2.1⟩))
    have hjM : M ≤ j := le_trans hMn₁ hn₁j
    have hcj' : r.clk j ≤ t + Δ := (le_of_eq hcj).trans hc₁
    refine ⟨j, hjM, hcj', ?_⟩
    rcases hsv with ⟨y, g, hy⟩ | ⟨g, hg⟩
    · -- The lock rests on `2f+1` `VOTE1(1, y)`, one correct, so `y = x`;
      -- and its guard is `q`'s guard of view 1, `x`.
      obtain ⟨k, hkj, h0, h1', htr⟩ := step_of_first r
        (P := fun st => Sent st q (.vote2Lock vord.zero y g))
        (fun h => false_of_true_false h (Coda.msg_vote2_lock.init r.starts q _ y g)) hy
      have hl := vote2Lock_set htr h0 h1'
      rw [hl] at htr
      obtain ⟨-, -, -, ⟨Q, hQ, hall⟩, -, hgk⟩ := (lock_enabled_iff _ q _ y g).mp ⟨_, htr⟩
      obtain ⟨S, hSQ, hS⟩ := correct_of_supermajority hQ
      have hSy : Sent (r.at' k) S (.vote1 vord.zero y) :=
        Coda.reachable_rcv_vote1_sent (r.reachable k) q S _ y hq hS (hall S hSQ)
      have hyx : y = x := Coda.reachable_one_vote1 (r.reachable j) S _ y x hS
        (sent_run r hSy (le_of_lt hkj)) (hM S hS j hjM).2.2
      have hgx : g = x := Coda.reachable_guard_unique (r.reachable j) q _ g x hq
        (guard_run r hgk (le_of_lt hkj)) (hM q hq j hjM).2.1
      rw [hyx, hgx] at hy
      exact hy
    · -- `timeout` needs the view-1 timer, which expires only at `t + 5Δ`.
      exfalso
      obtain ⟨k, hkj, h0, h1', htr⟩ := step_of_first r
        (P := fun st => Sent st q (.vote2None vord.zero g))
        (fun h => false_of_true_false h (Coda.msg_vote2_none.init r.starts q _ g)) hg
      have hl := vote2None_set htr h0 h1'
      rw [hl] at htr
      obtain ⟨-, -, -, htm, -⟩ := (timeout_enabled_iff _ q _ g).mp ⟨_, htr⟩
      have hlate := uf_timer_late r adm.punctual hgt hstart hnoearly hq htm
      exact absurd (lt_of_le_of_lt (le_trans hlate (r.clk_le_of_le (le_of_lt hkj)))
        (lt_of_le_of_lt hcj' h1)) (lt_irrefl _)
  -- Step 4a: by `t + 2Δ`, `p` holds the `VOTE2(1, x, x)` of every correct validator.
  have hvote2 : ∀ s, ¬ nset.is_byz s = true → ∃ n, M ≤ n ∧ r.clk n ≤ t + Δ + Δ ∧ ∀ k, n ≤ k →
      Holds (r.at' k) p s (.vote2Lock vord.zero x x) := by
    intro s hs
    obtain ⟨j, hjM, hcj, hsent⟩ := hlocked s hs
    have hrefj : r.ref j = r.clk j := r.ref_eq_of_gst_le (le_trans hgt (hgeM j hjM))
    have hwin : r.ref j + Δ ≤ t + Δ + Δ := by rw [hrefj]; exact add_le_add hcj le_rfl
    obtain ⟨n, hjn, hcn, hh⟩ := delivered r adm.delivery adm.noCrash hs hp
      (msg := .vote2Lock vord.zero x x) (m := j)
      (fun n hn hc => halive s n _ hs (lt_of_le_of_lt (hc.trans hwin) hslack) rfl
        (sent_run r hsent hn))
      (fun n hn hc => hkeeps p n hp (lt_of_le_of_lt (hc.trans hwin) hslack)
        (hM p hp n (le_trans hjM hn)).1)
    exact ⟨n, le_trans hjM hjn, hcn.trans hwin, hh⟩
  obtain ⟨n₂, hMn₂, hc₂, hh₂⟩ :=
    exists_common_from_fintype r (fun s => ¬ nset.is_byz s = true) _ M (t + Δ + Δ)
      (by rw [hclkM]; exact le_trans (le_add_of_nonneg_right hΔ0) (le_add_of_nonneg_right hΔ0))
      hvote2
  -- Step 4b: `decide` is enabled until `p` has decided or stopped; (L-eager) settles it.
  have hg₂ : r.gst ≤ r.clk n₂ := le_trans hgt (hgeM n₂ hMn₂)
  have hT₂ : r.clk n₂ < t + 5 • Δ := lt_of_le_of_lt hc₂ hslack
  obtain ⟨j, -, hcj, hG⟩ := settles r adm.eager hg₂ ⟨_, hT₂⟩
    (l := .decide p vord.zero x) trivial hp
    (G := fun st => (∃ y, HasDecided st p y) ∨ HasStopped st p) (fun j hj hcj => by
      by_cases hG : (∃ y, HasDecided (r.at' j) p y) ∨ HasStopped (r.at' j) p
      · exact Or.inl hG
      · have hG' := not_or.mp hG
        have hcj' : r.clk j < t + 5 • Δ := lt_of_le_of_lt ((le_of_eq hcj).trans hc₂) hslack
        exact Or.inr ((decide_enabled_iff _ p _ x).mpr ⟨hp, hG'.2,
          ⟨vord.zero, hin p j hp hcj' (hM p hp j (le_trans hMn₂ hj)).1, Or.inl rfl⟩,
          ⟨hhq.honestQuorum, hhq.honestQuorum_supermajority,
            fun S hS => ⟨x, hh₂ S (hhq.honestQuorum_correct S hS) j hj⟩⟩,
          fun X hX => hG'.1 ⟨X, hX⟩⟩))
  exact ⟨j, (le_of_eq hcj).trans hc₂, hG⟩

end UnanimousFast

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.unanimous_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.unanimous_fast
