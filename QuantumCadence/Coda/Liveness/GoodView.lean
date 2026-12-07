import QuantumCadence.Coda.Liveness.ViewChange

/-! # Coda.Liveness.GoodView — prompt entry and the decision in a good view

Claim 15 (`clm:coda:prompt_entry`) and the three rounds of the proof of
Lemma 12 (`lem:coda:termination`), for a view `V` other than view 1 that is
first entered by a correct validator at a state `m` at or after GST, after
every correct validator has started (`Fresh`); `τ(V)` is `r.clk m`. With a
correct leader, every correct validator decides by `τ(V) + 5Δ`
(`good_view_decides`, and `good_view_decides_by` with stops excluded only
up to that time).

## The proof, as the paper gives it

No correct validator is assumed to stop by `τ(V) + 5Δ` (`Fresh`); after
that the proof looks at no state. `entry_by` is Claim 15 from any reference
time `t ≥ GST`, and `deliver_by` the delivery it and the timed view change
([Timed.lean](Timed.lean)) use.

Throughout, no correct validator enters a view above `V` before
`τ(V) + 5Δ`, nor one above `V + 1` before `τ(V) + 10Δ` (Claim 14,
`above_floor`, `above_floor_two`), so the messages of views `V − 1` and `V`
used below stay alive and are kept long enough (Claim 12).

* **Claim 15** (`prompt_entry`): every correct validator has entered `V` by
  `τ(V) + 2Δ`. The first entry rests on `2f+1` echoes of `V − 1` for a
  meta-block `x`, `f+1` of them correct; by `τ(V) + Δ` every correct
  validator holds them, catches up to `V − 1` if it is below, and amplifies
  them; by `τ(V) + 2Δ` it holds `2f+1` of them and enters `V`.
* **Step 1** (`leader_justified`): the correct leader entered `V` by
  `enter_next` (a catch-up would need a correct echo of `V`, none of which
  exists before `τ(V) + 5Δ`) with a meta-block `x`, broadcasting
  `PREPARE(V, x)`; by `τ(V) + 3Δ` every correct validator holds it, and the
  echoes behind the leader's entry, which make `x` justified.
* **Step 2** (`vote1_by`, `vote2_by`): every correct validator broadcasts
  `VOTE1(V, x)` by `τ(V) + 3Δ` (a `VOTE1` in `V` it sent earlier is for the
  leader's one `PREPARE`), and `VOTE2(V, x, ·)` by `τ(V) + 4Δ` (a lock rests
  on a correct `VOTE1`, so it is `x`; a timeout cannot fire before
  `τ(V) + 5Δ`).
* **Step 3** (`decides_by`): by `τ(V) + 5Δ` every correct validator holds
  `2f+1` `VOTE2(V, x, ·)` while `V` is its current or previous view, and
  decides.

Every delivery has slack before the timer or the view change it races, so
no premise orders a delivery against a rule firing at the same instant. -/

namespace Coda

open Classical
open QuantumCadence

section GoodView

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}
  {time : Type} [LinearOrder time]

/-- The clock at the larger of two indices is bounded by any bound of both. -/
theorem clk_max_le (r : TCodaRun th time) {a b : Nat} {T : time} (ha : r.clk a ≤ T)
    (hb : r.clk b ≤ T) : r.clk (max a b) ≤ T := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

/-- Having started stays along the run. -/
theorem started_run (r : TCodaRun th time) {i : node} {m n : Nat} (h : Started (r.at' m) i)
    (hmn : m ≤ n) : Started (r.at' n) i := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W, entered_run r hW hmn⟩

/-- **Delivery by a deadline** (N-delivery, Claim 12
(`clm:coda:forever_alive`)), measured from a time `t ≥ GST`: a message of a
correct sender, sent by index `j₀` at a time `t + aΔ` at most, whose view is
`B` or the one below, is held by a correct recipient from some index on whose
time is in `[GST, t + cΔ]`, for `a + 1 ≤ c`, provided that up to `t + cΔ`
neither the sender nor the recipient is above `B` and the recipient has
started. -/
theorem deliver_by [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 ≤ Δ)
    {r : TCodaRun th time} (adm : Admissible Δ r) {t : time} (hgt : r.gst ≤ t) {s i : node}
    (hs : ¬ nset.is_byz s = true) (hi : ¬ nset.is_byz i = true) {msg : Msg proposer entry mb view}
    {j₀ : Nat} {B : view} {a c : Nat} (hsent : Sent (r.at' j₀) s msg) (hc₀ : r.clk j₀ ≤ t + a • Δ)
    (hac : a + 1 ≤ c) (hB : msg.viewOf = B ∨ vord.next msg.viewOf B)
    (hbound : ∀ n, j₀ ≤ n → r.clk n ≤ t + c • Δ →
      (∀ W, Entered (r.at' n) s W → vord.le W B) ∧ Started (r.at' n) i ∧
        ∀ W, Entered (r.at' n) i W → vord.le W B) :
    ∃ n, j₀ ≤ n ∧ r.gst ≤ r.clk n ∧ r.clk n ≤ t + c • Δ ∧ ∀ k, n ≤ k → Holds (r.at' k) i s msg := by
  have hwin : r.ref j₀ + Δ ≤ t + c • Δ :=
    le_trans (t_step (r.ref_le hc₀ (le_trans hgt (t_self hΔ t a)))) (t_le hΔ _ hac)
  obtain ⟨n, hmn, hlo, hhi, hh⟩ := adm.delivery s i msg j₀ hs hi (fun n hn hc =>
    alive_of_entered_le (sent_run r hsent hn) hB (hbound n hn (le_trans hc hwin)).1)
  have hg : r.gst ≤ r.clk n := le_trans (r.gst_le_ref j₀) hlo
  have hheld : Holds (r.at' n) i s msg := by
    rcases hh with hh | hdis
    · exact hh
    · have hb := hbound n hmn (le_trans hhi hwin)
      exact absurd ((recv_enabled_iff (th := th) _ i s msg).mpr ⟨hi, Or.inr (sent_run r hsent hmn),
        keeps_of_entered_le hb.2.1 hB hb.2.2⟩) hdis
  exact ⟨n, hmn, hg, le_trans hhi hwin, fun k hk => holds_run r adm.noCrash hi hg hheld hk⟩

/-- **Every correct validator enters a view within `2Δ` of a reference
time** (Claim 15 (`clm:coda:prompt_entry`), from any time `t ≥ GST`). Let
`V`, a view other than view 1, be entered by a correct validator by index
`N`, at which every correct validator has started, with `r.clk N ≤ t`. If up
to `t + 2Δ` no correct validator is above `V` and none stops, every correct
validator has entered `V` by `t + 2Δ`. The first entry into `V` rests on
`2f+1` echoes of the view `v` below it for a meta-block `x`, `f+1` of them
correct (Claim 11 (`clm:coda:entry_downward_closed`)); by `t + Δ` every
correct validator holds them, catches up to `v` if it is below, and
amplifies them; by `t + 2Δ` it holds `2f+1` of them and enters `V`. -/
theorem entry_by [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    {r : TCodaRun th time} (adm : Admissible Δ r) {V : view} (hV : V ≠ vord.zero) {N : Nat}
    {t : time} (hgt : r.gst ≤ t) (hN : r.clk N ≤ t)
    (hent : ∃ j, ¬ nset.is_byz j = true ∧ Entered (r.at' N) j V)
    (hstart : ∀ i, ¬ nset.is_byz i = true → Started (r.at' N) i)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ t + 2 • Δ → ¬ HasStopped (r.at' n) i)
    (htop : ∀ n j W, ¬ nset.is_byz j = true → r.clk n ≤ t + 2 • Δ → Entered (r.at' n) j W →
      vord.le W V) :
    ∀ i, ¬ nset.is_byz i = true → ∃ n, N ≤ n ∧ r.clk n ≤ t + 2 • Δ ∧ Entered (r.at' n) i V := by
  obtain ⟨j₀, hj₀, hE₀⟩ := hent
  obtain ⟨m, hm⟩ := exists_firstCorrectEntry r ⟨N, j₀, hj₀, hE₀⟩
  have hmN : m ≤ N := firstCorrectEntry_le r hm hj₀ hE₀
  obtain ⟨k₀, j, v, x, hmk, hj, -, hnx, hq, -⟩ := entry_downward_closed r hm hV
  have hk₀N : k₀ ≤ N := by omega
  have hN0 : r.clk N ≤ t + (0 : Nat) • Δ := by rw [zero_nsmul, add_zero]; exact hN
  have hst : ∀ i, ¬ nset.is_byz i = true → ∀ k, N ≤ k → Started (r.at' k) i :=
    fun i hi k hk => started_run r (hstart i hi) hk
  have h12 : t + 1 • Δ ≤ t + 2 • Δ := t_le hΔ.le _ (by decide)
  -- A delivery's bound: up to `t + 2Δ`, no correct validator is above `V`.
  have hbnd : ∀ s i, ¬ nset.is_byz s = true → ¬ nset.is_byz i = true → ∀ n, N ≤ n →
      r.clk n ≤ t + 2 • Δ → (∀ W, Entered (r.at' n) s W → vord.le W V) ∧ Started (r.at' n) i ∧
        ∀ W, Entered (r.at' n) i W → vord.le W V :=
    fun s i hs hi n hn hc =>
      ⟨fun W hW => htop n s W hs hc hW, hst i hi n hn, fun W hW => htop n i W hi hc hW⟩
  -- For every proposer, `f+1` correct senders of the echoes of `v` behind the first entry.
  have hR : ∀ p, ∃ R, nset.greater_than_third R ∧ ∀ S, nset.member S R = true →
      ¬ nset.is_byz S = true ∧ Sent (r.at' N) S (.echo v p (th.ent x p)) := by
    intro p
    obtain ⟨Q, hQ, hall⟩ := hq p
    obtain ⟨R, hR, hRQ⟩ := cnt.honest_third_in_supermajority Q hQ
    refine ⟨R, hR, fun S hS => ⟨(hRQ S hS).2, ?_⟩⟩
    have hk : Sent (r.at' k₀) S (.echo v p (th.ent x p)) :=
      Coda.reachable_rcv_echo_sent (r.reachable k₀) j S v p _ hj (hRQ S hS).2 (hall S (hRQ S hS).1)
    exact sent_run r hk hk₀N
  choose R hRgtt hRmem using hR
  -- By `t + Δ`, every correct validator holds them.
  have hhold : ∀ i, ¬ nset.is_byz i = true → ∃ n, N ≤ n ∧ r.clk n ≤ t + 1 • Δ ∧
      ∀ k, n ≤ k → ∀ p S, nset.member S (R p) = true →
        Holds (r.at' k) i S (.echo v p (th.ent x p)) := by
    intro i hi
    obtain ⟨n, hNn, hc, hn⟩ := exists_common_from_fintype r (α := proposer × node)
      (fun ps => nset.member ps.2 (R ps.1) = true)
      (fun ps k => Holds (r.at' k) i ps.2 (.echo v ps.1 (th.ent x ps.1))) N (t + 1 • Δ)
      (le_trans hN0 (t_le hΔ.le _ (by decide))) (fun ps hps => by
        obtain ⟨n, hn, -, hc, hh⟩ := deliver_by hΔ.le adm hgt (hRmem ps.1 ps.2 hps).1 hi
          (hRmem ps.1 ps.2 hps).2 hN0 (by decide : 0 + 1 ≤ 1) (Or.inr hnx) (fun k hk hc =>
            hbnd _ i (hRmem ps.1 ps.2 hps).1 hi k hk (le_trans hc h12))
        exact ⟨n, hn, hc, hh⟩)
    exact ⟨n, hNn, hc, fun k hk p S hS => hn (p, S) hS k hk⟩
  -- By `t + Δ`, every correct validator has caught up to `v` and amplified the echoes.
  have hecho : ∀ i, ¬ nset.is_byz i = true → ∃ n, N ≤ n ∧ r.clk n ≤ t + 1 • Δ ∧
      ∀ k, n ≤ k → ∀ p, Sent (r.at' k) i (.echo v p (th.ent x p)) := by
    intro i hi
    obtain ⟨n₁, hNn₁, hc₁, hn₁⟩ := hhold i hi
    have hr₁ : r.ref n₁ ≤ t + 1 • Δ := r.ref_le hc₁ (le_trans hgt (t_self hΔ.le _ 1))
    obtain ⟨j₁, hj₁, hcj₁, W₁, hW₁, hvW₁⟩ := settles_ref r adm.eager n₁ (t_above hΔ _)
      (l := .catch_up i v x) trivial hi (G := fun st => ∃ W, Entered st i W ∧ vord.le v W)
      (fun j hj hcj => by
        by_cases hG : ∃ W, Entered (r.at' j) i W ∧ vord.le v W
        · exact Or.inl hG
        · right
          obtain ⟨W, hW⟩ := hst i hi j (le_trans hNn₁ hj)
          obtain ⟨C, hC⟩ := inView_exists (r.reachable j) i W hW
          exact (catch_up_enabled_iff _ i v x).mpr ⟨hi,
            hnostop i hi j (le_trans (le_trans hcj hr₁) h12),
            ⟨C, hC, (vle_or_lt v C).resolve_left (fun h => hG ⟨C, hC.1, h⟩)⟩,
            fun P => ⟨R P, hRgtt P, fun S hS => hn₁ j hj P S hS⟩⟩)
    have hr₂ : r.ref j₁ ≤ t + 1 • Δ :=
      r.ref_le (le_trans hcj₁ hr₁) (le_trans hgt (t_self hΔ.le _ 1))
    have hpc : ∀ k, j₁ ≤ k → r.clk k ≤ t + 2 • Δ → InPrevOrCurrent (r.at' k) i v :=
      fun k hk hck => by
        obtain ⟨C, hC⟩ := inView_exists (r.reachable k) i W₁ (entered_run r hW₁ hk)
        have h1 : vord.le v C := vord.le_trans _ _ _ hvW₁ (hC.2 W₁ (entered_run r hW₁ hk))
        rcases veq_or_eq_of_between hnx h1 (htop k i C hi hck hC.1) with rfl | rfl
        · exact ⟨_, hC, Or.inl rfl⟩
        · exact ⟨_, hC, Or.inr hnx⟩
    obtain ⟨n₃, hNn₃, hc₃, hn₃⟩ := exists_common_from_fintype r (α := proposer) (fun _ => True)
      (fun p k => Sent (r.at' k) i (.echo v p (th.ent x p))) N (t + 1 • Δ)
      (le_trans hN0 (t_le hΔ.le _ (by decide))) (fun p _ => by
        obtain ⟨j₂, hj₂, hcj₂, hsent⟩ := settles_ref r adm.eager j₁ (t_above hΔ _)
          (l := .amplify i v p (th.ent x p)) trivial hi
          (G := fun st => Sent st i (.echo v p (th.ent x p))) (fun j hj hcj => by
            by_cases hG : Sent (r.at' j) i (.echo v p (th.ent x p))
            · exact Or.inl hG
            · have hc2 : r.clk j ≤ t + 2 • Δ := le_trans (le_trans hcj hr₂) h12
              exact Or.inr ((amplify_enabled_iff _ i v p _).mpr ⟨hi, hnostop i hi j hc2,
                hpc j hj hc2, ⟨R p, hRgtt p, fun S hS => hn₁ j (le_trans hj₁ hj) p S hS⟩, hG⟩))
        exact ⟨j₂, le_trans hNn₁ (le_trans hj₁ hj₂), le_trans hcj₂ hr₂,
          fun k hk => sent_run r hsent hk⟩)
    exact ⟨n₃, hNn₃, hc₃, fun k hk p => hn₃ p trivial k hk⟩
  -- By `t + 2Δ`, every correct validator holds `2f+1` of them and enters `V`.
  intro i hi
  obtain ⟨n₄, hNn₄, hc₄, hn₄⟩ := exists_common_from_fintype r (α := node × proposer)
    (fun sp => ¬ nset.is_byz sp.1 = true)
    (fun sp k => Holds (r.at' k) i sp.1 (.echo v sp.2 (th.ent x sp.2))) N (t + 2 • Δ)
    (le_trans hN0 (t_le hΔ.le _ (by decide))) (fun sp hsp => by
      obtain ⟨n, hNn, hc, hn⟩ := hecho sp.1 hsp
      obtain ⟨n', hn', -, hc', hh⟩ := deliver_by hΔ.le adm hgt hsp hi (hn n le_rfl sp.2) hc
        (by decide : 1 + 1 ≤ 2) (Or.inr hnx) (fun k hk hck => hbnd sp.1 i hsp hi k (le_trans hNn hk) hck)
      exact ⟨n', le_trans hNn hn', hc', hh⟩)
  have hr₄ : r.ref n₄ ≤ t + 2 • Δ := r.ref_le hc₄ (le_trans hgt (t_self hΔ.le _ 2))
  obtain ⟨j₃, hj₃, hcj₃, hE⟩ := settles_ref r adm.eager n₄ (t_above hΔ _)
    (l := .enter_next i v V x) trivial hi (G := fun st => Entered st i V) (fun j hj hcj => by
      by_cases hG : Entered (r.at' j) i V
      · exact Or.inl hG
      · right
        have hc2 : r.clk j ≤ t + 2 • Δ := le_trans hcj hr₄
        obtain ⟨W, hW⟩ := hst i hi j (le_trans hNn₄ hj)
        obtain ⟨C, hC⟩ := inView_exists (r.reachable j) i W hW
        have hCV : vord.lt C V := vlt_of_le_of_ne (htop j i C hi hc2 hC.1) (fun h => hG (h ▸ hC.1))
        exact (enter_next_enabled_iff _ i v V x).mpr ⟨hi, hnostop i hi j hc2,
          ⟨C, hC, vle_of_lt_next hnx hCV⟩, hnx, fun P => ⟨hhq.honestQuorum,
            hhq.honestQuorum_supermajority, fun S hS =>
              hn₄ (S, P) (hhq.honestQuorum_correct S hS) j hj⟩⟩)
  exact ⟨j₃, le_trans hNn₄ hj₃, le_trans hcj₃ hr₄, hE⟩

/-- **The situation of Claim 15 (`clm:coda:prompt_entry`)**: an admissible
run in which no correct validator stops by `τ(V) + 5Δ`; `V`, a view other than view 1 with
successor `U`, is first entered by a correct validator at state `m`, at or
after GST; and from index `M ≥ m`, at the same clock as `m`, every correct
validator has started. -/
structure Fresh [AddCommMonoid time] (Δ : time) (r : TCodaRun th time) (V U : view) (m M : Nat) :
    Prop where
  /-- The run is admissible. -/
  adm : Admissible Δ r
  /-- No correct validator stops by `τ(V) + 5Δ`. -/
  nostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ r.clk m + 5 • Δ →
    ¬ HasStopped (r.at' n) i
  /-- `m` is the first correct entry into `V`. -/
  first : FirstCorrectEntryAt r V m
  /-- `V` is not view 1. -/
  ne_zero : V ≠ vord.zero
  /-- `U` is `V + 1`. -/
  next : vord.next V U
  /-- The first entry is at or after GST. -/
  gst_le : r.gst ≤ r.clk m
  /-- `M` is not before `m` … -/
  le_M : m ≤ M
  /-- … and at the same clock. -/
  clk_M : r.clk M = r.clk m
  /-- From `M` on, every correct validator has started. -/
  started : ∀ i, ¬ nset.is_byz i = true → ∀ k, M ≤ k → Started (r.at' k) i

section Fresh

variable [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time}
  {r : TCodaRun th time} {V U : view} {m M : Nat}

omit [IsOrderedCancelAddMonoid time] in
/-- From `M` on, the clock is at least `τ(V)`. -/
theorem Fresh.tau_le (hf : Fresh Δ r V U m M) {n : Nat} (hn : M ≤ n) : r.clk m ≤ r.clk n :=
  hf.clk_M ▸ r.clk_le_of_le hn

omit [IsOrderedCancelAddMonoid time] in
/-- From `M` on, the clock is at or after GST. -/
theorem Fresh.gst_le_of (hf : Fresh Δ r V U m M) {n : Nat} (hn : M ≤ n) : r.gst ≤ r.clk n :=
  le_trans hf.gst_le (hf.tau_le hn)

/-- **Before `τ(V) + 5Δ`, no correct validator is above `V`** (Claim 14
(`clm:coda:view_floor`)). -/
theorem Fresh.le5 (hf : Fresh Δ r V U m M) {n : Nat} {j : node} {W : view}
    (hj : ¬ nset.is_byz j = true) (hc : r.clk n < r.clk m + 5 • Δ) (h : Entered (r.at' n) j W) :
    vord.le W V :=
  vle_of_not_lt (fun hlt =>
    absurd (above_floor r hf.adm.punctual hf.first hf.gst_le hj h hlt) (not_le.mpr hc))

/-- **Before `τ(V) + 10Δ`, no correct validator is above `V + 1`** (Claim 14
(`clm:coda:view_floor`), twice). -/
theorem Fresh.le10 (hΔ : 0 < Δ) (hf : Fresh Δ r V U m M) {n : Nat} {j : node} {W : view}
    (hj : ¬ nset.is_byz j = true) (hc : r.clk n < r.clk m + 10 • Δ) (h : Entered (r.at' n) j W) :
    vord.le W U :=
  vle_of_not_lt (fun hlt =>
    absurd (above_floor_two hΔ.le r hf.adm.punctual hf.first hf.gst_le hf.next hj h hlt)
      (not_le.mpr hc))

/-- **Delivery within the floor**: a message of a correct sender sent by
index `j₀ ≥ M`, at a time `τ(V) + aΔ` at most, reaches a correct recipient
by `τ(V) + cΔ` for `a + 1 ≤ c`, provided no correct validator is above the
message's bound view `B` before `τ(V) + bΔ`, for `c < b`. -/
theorem Fresh.deliver_le (hΔ : 0 < Δ) (hf : Fresh Δ r V U m M) {s i : node}
    (hs : ¬ nset.is_byz s = true) (hi : ¬ nset.is_byz i = true) {msg : Msg proposer entry mb view}
    {j₀ : Nat} {B : view} {a c b : Nat} (hsent : Sent (r.at' j₀) s msg) (hj₀ : M ≤ j₀)
    (hc₀ : r.clk j₀ ≤ r.clk m + a • Δ) (hac : a + 1 ≤ c) (hcb : c < b)
    (hB : msg.viewOf = B ∨ vord.next msg.viewOf B)
    (hbound : ∀ n j W, ¬ nset.is_byz j = true → r.clk n < r.clk m + b • Δ →
      Entered (r.at' n) j W → vord.le W B) :
    ∃ n, j₀ ≤ n ∧ r.clk n ≤ r.clk m + c • Δ ∧ ∀ k, n ≤ k → Holds (r.at' k) i s msg := by
  have hwin : r.ref j₀ + Δ ≤ r.clk m + c • Δ := by
    rw [r.ref_eq_of_gst_le (hf.gst_le_of hj₀)]
    exact le_trans (t_step hc₀) (t_le hΔ.le _ hac)
  have hlt : r.clk m + c • Δ < r.clk m + b • Δ := t_lt hΔ _ hcb
  obtain ⟨n, hn, hcn, hh⟩ := Coda.deliver r hf.adm hs hi hsent hB (fun n hn hc =>
    have hc' : r.clk n < r.clk m + b • Δ := lt_of_le_of_lt (le_trans hc hwin) hlt
    ⟨fun W hW => hbound n s W hs hc' hW, hf.started i hi n (le_trans hj₀ hn),
      fun W hW => hbound n i W hi hc' hW⟩)
  exact ⟨n, hn, le_trans hcn hwin, hh⟩

omit [LinearOrder time] [IsOrderedCancelAddMonoid time] in
/-- `τ(V) + 0Δ` is `τ(V)`. -/
theorem t_zero (τ : time) : τ + (0 : Nat) • Δ = τ := by rw [zero_nsmul, add_zero]

/-- **Claim 15 (`clm:coda:prompt_entry`)**: every correct validator has
entered `V` by `τ(V) + 2Δ`. -/
theorem prompt_entry [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hf : Fresh Δ r V U m M) :
    ∀ i, ¬ nset.is_byz i = true →
      ∃ n, M ≤ n ∧ r.clk n ≤ r.clk m + 2 • Δ ∧ Entered (r.at' n) i V := by
  obtain ⟨j, hj, hE⟩ := hf.first.1
  exact entry_by hΔ hf.adm hf.ne_zero hf.gst_le (le_of_eq hf.clk_M)
    ⟨j, hj, entered_run r hE hf.le_M⟩ (fun i hi => hf.started i hi M le_rfl)
    (fun i hi n hc => hf.nostop i hi n (le_trans hc (t_le hΔ.le _ (by decide))))
    (fun n j W hj hc h => hf.le5 hj (lt_of_le_of_lt hc (t_lt hΔ _ (by decide))) h)

/-- **Step 1 of Lemma 12 (`lem:coda:termination`)**: the correct leader `L`
of `V` has broadcast `PREPARE(V, x)` by `τ(V) + 2Δ`, and by `τ(V) + 3Δ`
every correct validator holds it, with `x` justified. -/
theorem leader_justified [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hf : Fresh Δ r V U m M) {L : node} (hL : th.leader V L = true)
    (hLc : ¬ nset.is_byz L = true) :
    ∃ x, (∃ n₀, M ≤ n₀ ∧ r.clk n₀ ≤ r.clk m + 2 • Δ ∧ Sent (r.at' n₀) L (.prepare V x)) ∧
      ∀ i, ¬ nset.is_byz i = true → ∃ n, M ≤ n ∧ r.clk n ≤ r.clk m + 3 • Δ ∧ ∀ k, n ≤ k →
        Holds (r.at' k) i L (.prepare V x) ∧ Justified th (r.at' k) i V x := by
  obtain ⟨nL, hMnL, hcL, hEL⟩ := prompt_entry hΔ hf L hLc
  obtain ⟨eL, heL, hent⟩ := exists_entersAt r hEL
  obtain ⟨kL, rfl⟩ : ∃ k, eL = k + 1 := by
    rcases eL with _ | k
    · exact absurd hent.1 (fun h => false_of_true_false h (Coda.local_entered.init r.starts L V))
    · exact ⟨k, rfl⟩
  have hc2 : r.clk (kL + 1) ≤ r.clk m + 2 • Δ := le_trans (r.clk_le_of_le heL) hcL
  have htr := r.steps kL
  rcases entered_set htr (hent.2 kL (Nat.lt_succ_self kL)) hent.1 with
    ⟨x, -, hV0⟩ | ⟨v', x, hl⟩ | ⟨x, hl⟩
  · exact absurd hV0 hf.ne_zero
  · rw [hl] at htr
    obtain ⟨-, -, -, hnx, hq⟩ := (enter_next_enabled_iff _ L v' V x).mp ⟨_, htr⟩
    have hprep := enter_next_prepare htr hL
    set n₀ := max M (kL + 1) with hn₀
    have hc₀ : r.clk n₀ ≤ r.clk m + 2 • Δ :=
      clk_max_le r (by rw [hf.clk_M]; exact t_self hΔ.le _ 2) hc2
    have hMn₀ : M ≤ n₀ := le_max_left _ _
    have hprep₀ : Sent (r.at' n₀) L (.prepare V x) := sent_run r hprep (le_max_right _ _)
    -- For every proposer, `f+1` correct senders of the echoes behind the leader's entry.
    have hR : ∀ p, ∃ R, nset.greater_than_third R ∧ ∀ S, nset.member S R = true →
        ¬ nset.is_byz S = true ∧ Sent (r.at' n₀) S (.echo v' p (th.ent x p)) := by
      intro p
      obtain ⟨Q, hQ, hall⟩ := hq p
      obtain ⟨R, hR, hRQ⟩ := cnt.honest_third_in_supermajority Q hQ
      refine ⟨R, hR, fun S hS => ⟨(hRQ S hS).2, ?_⟩⟩
      have hk : Sent (r.at' kL) S (.echo v' p (th.ent x p)) :=
        Coda.reachable_rcv_echo_sent (r.reachable kL) L S v' p _ hLc (hRQ S hS).2 (hall S (hRQ S hS).1)
      exact sent_run r hk (le_trans (Nat.le_succ kL) (le_max_right _ _))
    choose R hRgtt hRmem using hR
    refine ⟨x, ⟨n₀, hMn₀, hc₀, hprep₀⟩, fun i hi => ?_⟩
    obtain ⟨n₁, hMn₁, hc₁, hn₁⟩ := exists_common_from_fintype r (α := proposer × node)
      (fun ps => nset.member ps.2 (R ps.1) = true)
      (fun ps k => Holds (r.at' k) i ps.2 (.echo v' ps.1 (th.ent x ps.1))) n₀ (r.clk m + 3 • Δ)
      (le_trans hc₀ (t_le hΔ.le _ (by decide))) (fun ps hps =>
        hf.deliver_le hΔ (hRmem ps.1 ps.2 hps).1 hi (hRmem ps.1 ps.2 hps).2 hMn₀ hc₀
          (by decide) (by decide : 3 < 5) (Or.inr hnx) (fun _ _ _ hj hc h => hf.le5 hj hc h))
    obtain ⟨n₂, hn₂, hc₂, hh₂⟩ := hf.deliver_le hΔ hLc hi hprep₀ hMn₀ hc₀ (by decide)
      (by decide : 3 < 10) (Or.inr hf.next) (fun _ _ _ hj hc h => hf.le10 hΔ hj hc h)
    refine ⟨max n₁ n₂, le_trans hMn₀ (le_trans hMn₁ (le_max_left _ _)), clk_max_le r hc₁ hc₂,
      fun k hk => ⟨hh₂ k (le_trans (le_max_right _ _) hk), v', hnx, fun P =>
        ⟨R P, hRgtt P, fun S hS => hn₁ (P, S) hS k (le_trans (le_max_left _ _) hk)⟩⟩⟩
  · rw [hl] at htr
    obtain ⟨-, -, -, hq⟩ := (catch_up_enabled_iff _ L V x).mp ⟨_, htr⟩
    obtain ⟨Q, hQ, hall⟩ := hq default
    obtain ⟨S, hSQ, hS⟩ := correct_of_gtt hQ
    have hsent : Sent (r.at' kL) S (.echo V default (th.ent x default)) :=
      Coda.reachable_rcv_echo_sent (r.reachable kL) L S V default _ hLc hS (hall S hSQ)
    have h5 := view_floor r hf.adm.punctual hf.first hf.gst_le kL S _ _ hS hsent
    exact absurd (lt_of_le_of_lt (le_trans h5 (le_trans (r.clk_mono kL) hc2))
      (t_lt hΔ _ (by decide : 2 < 5))) (lt_irrefl _)

omit [IsOrderedCancelAddMonoid time] in
/-- **A correct `VOTE1` in `V` is for the leader's proposal**: in a view
other than view 1, a correct validator votes only for a `PREPARE` held from
the leader, and the correct leader sends one. -/
theorem vote1_is_proposal (hf : Fresh Δ r V U m M) {L : node} (hL : th.leader V L = true)
    (hLc : ¬ nset.is_byz L = true) {x : mb} {n₀ : Nat} (hprep : Sent (r.at' n₀) L (.prepare V x))
    {i : node} (hi : ¬ nset.is_byz i = true) {X : mb} {n : Nat}
    (h : Sent (r.at' n) i (.vote1 V X)) : X = x := by
  obtain ⟨k, -, h0, h1, htr⟩ := step_of_first r (P := fun st => Sent st i (.vote1 V X))
    (fun h => false_of_true_false h (Coda.msg_vote1.init r.starts i V X)) h
  rcases vote1_set htr h0 h1 with ⟨-, hV0⟩ | hl
  · exact absurd hV0 hf.ne_zero
  · rw [hl] at htr
    obtain ⟨-, -, -, ⟨L', hL', hh⟩, -, -⟩ := (vote1_enabled_iff _ i V X).mp ⟨_, htr⟩
    obtain rfl := leader_unique r.holds hL' hL
    have hX : Sent (r.at' k) L' (.prepare V X) :=
      Coda.reachable_rcv_prepare_sent (r.reachable k) i L' V X hi hLc hh
    exact Coda.reachable_one_prepare (r.reachable (max k n₀)) L' V X x hLc
      (sent_run r hX (le_max_left _ _)) (sent_run r hprep (le_max_right _ _))

/-- **Step 2 of Lemma 12 (`lem:coda:termination`), first vote**: every correct
validator has broadcast `VOTE1(V, x)` by `τ(V) + 3Δ`. -/
theorem vote1_by [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hf : Fresh Δ r V U m M) {L : node} (hL : th.leader V L = true)
    (hLc : ¬ nset.is_byz L = true) {x : mb} {n₀ : Nat} (hprep : Sent (r.at' n₀) L (.prepare V x))
    (hjust : ∀ i, ¬ nset.is_byz i = true → ∃ n, M ≤ n ∧ r.clk n ≤ r.clk m + 3 • Δ ∧ ∀ k, n ≤ k →
      Holds (r.at' k) i L (.prepare V x) ∧ Justified th (r.at' k) i V x) :
    ∀ i, ¬ nset.is_byz i = true →
      ∃ n, M ≤ n ∧ r.clk n ≤ r.clk m + 3 • Δ ∧ Sent (r.at' n) i (.vote1 V x) := by
  intro i hi
  obtain ⟨n₁, hMn₁, hc₁, hn₁⟩ := hjust i hi
  obtain ⟨n₂, hMn₂, hc₂, hE₂⟩ := prompt_entry hΔ hf i hi
  have hc₃ : r.clk (max n₁ n₂) ≤ r.clk m + 3 • Δ :=
    clk_max_le r hc₁ (le_trans hc₂ (t_le hΔ.le _ (by decide)))
  obtain ⟨j, hj, hcj, X, hX⟩ := settles r hf.adm.eager (hf.gst_le_of (le_trans hMn₁ (le_max_left _ _)))
    (t_above hΔ _) (l := .vote1 i V x) trivial hi (G := fun st => ∃ X, Sent st i (.vote1 V X))
    (fun j hj hcj => by
      by_cases hG : ∃ X, Sent (r.at' j) i (.vote1 V X)
      · exact Or.inl hG
      · have hc5 : r.clk j < r.clk m + 5 • Δ := hcj ▸ lt_of_le_of_lt hc₃ (t_lt hΔ _ (by decide))
        obtain ⟨hh, hju⟩ := hn₁ j (le_trans (le_max_left _ _) hj)
        exact Or.inr ((vote1_enabled_iff _ i V x).mpr ⟨hi, hf.nostop i hi j hc5.le,
          ⟨entered_run r hE₂ (le_trans (le_max_right _ _) hj), fun W hW => hf.le5 hi hc5 hW⟩,
          ⟨L, hL, hh⟩, hju, fun X hX => hG ⟨X, hX⟩⟩))
  obtain rfl := vote1_is_proposal hf hL hLc hprep hi hX
  exact ⟨j, le_trans hMn₁ (le_trans (le_max_left _ _) hj), hcj ▸ hc₃, hX⟩

/-- **Step 2 of Lemma 12 (`lem:coda:termination`), second vote**: every
correct validator has broadcast `VOTE2(V, x, ·)` by `τ(V) + 4Δ`. -/
theorem vote2_by [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hf : Fresh Δ r V U m M) {x : mb}
    (hv1 : ∀ i, ¬ nset.is_byz i = true →
      ∃ n, M ≤ n ∧ r.clk n ≤ r.clk m + 3 • Δ ∧ Sent (r.at' n) i (.vote1 V x)) :
    ∀ i, ¬ nset.is_byz i = true →
      ∃ n, M ≤ n ∧ r.clk n ≤ r.clk m + 4 • Δ ∧ ∃ g, Sent (r.at' n) i (.vote2Lock V x g) := by
  intro i hi
  have hM0 : r.clk M ≤ r.clk m + 4 • Δ := by rw [hf.clk_M]; exact t_self hΔ.le _ 4
  obtain ⟨n₁, hMn₁, hc₁, hn₁⟩ := exists_common_from_fintype r (α := node)
    (fun s => ¬ nset.is_byz s = true) (fun s k => Holds (r.at' k) i s (.vote1 V x)) M
    (r.clk m + 4 • Δ) hM0 (fun s hs => by
      obtain ⟨n, hMn, hc, hsent⟩ := hv1 s hs
      exact hf.deliver_le hΔ hs hi hsent hMn hc (by decide) (by decide : 4 < 10)
        (Or.inr hf.next) (fun _ _ _ hj hc h => hf.le10 hΔ hj hc h) |>.imp
        fun n h => ⟨le_trans hMn h.1, h.2.1, h.2.2⟩)
  obtain ⟨n₂, hMn₂, hc₂, hE₂⟩ := prompt_entry hΔ hf i hi
  obtain ⟨g, hg⟩ := guard_exists (r.reachable n₂) i V hE₂
  have hc₃ : r.clk (max n₁ n₂) ≤ r.clk m + 4 • Δ :=
    clk_max_le r hc₁ (le_trans hc₂ (t_le hΔ.le _ (by decide)))
  have hc5 : ∀ j, r.clk j = r.clk (max n₁ n₂) → r.clk j < r.clk m + 5 • Δ := fun j hcj =>
    hcj ▸ lt_of_le_of_lt hc₃ (t_lt hΔ _ (by decide))
  obtain ⟨j, hj, hcj, hv⟩ := settles r hf.adm.eager (hf.gst_le_of (le_trans hMn₁ (le_max_left _ _)))
    (t_above hΔ _) (l := .lock i V x g) trivial hi (G := fun st => SentVote2 st i V)
    (fun j hj hcj => by
      by_cases hG : SentVote2 (r.at' j) i V
      · exact Or.inl hG
      · exact Or.inr ((lock_enabled_iff _ i V x g).mpr ⟨hi, hf.nostop i hi j (hc5 j hcj).le,
          ⟨entered_run r hE₂ (le_trans (le_max_right _ _) hj), fun W hW => hf.le5 hi (hc5 j hcj) hW⟩,
          ⟨hhq.honestQuorum, hhq.honestQuorum_supermajority, fun S hS =>
            hn₁ S (hhq.honestQuorum_correct S hS) j (le_trans (le_max_left _ _) hj)⟩,
          hG, guard_run r hg (le_trans (le_max_right _ _) hj)⟩))
  have hMj : M ≤ j := le_trans hMn₁ (le_trans (le_max_left _ _) hj)
  refine ⟨j, hMj, hcj ▸ hc₃, ?_⟩
  rcases hv with ⟨y, g', hy⟩ | ⟨g', hg'⟩
  · -- The lock rests on a correct `VOTE1(V, y)`, and that validator voted `x`.
    obtain ⟨k, hk, Q, hQ, hall⟩ := lock_step_quorum r hy
    obtain ⟨C, hCQ, hC⟩ := correct_of_supermajority hQ
    have hCy : Sent (r.at' k) C (.vote1 V y) :=
      Coda.reachable_rcv_vote1_sent (r.reachable k) i C V y hi hC (hall C hCQ)
    obtain ⟨nC, -, -, hCx⟩ := hv1 C hC
    obtain rfl := Coda.reachable_one_vote1 (r.reachable (max j nC)) C V y x hC
      (sent_run r hCy (le_trans (le_of_lt hk) (le_max_left _ _))) (sent_run r hCx (le_max_right _ _))
    exact ⟨g', hy⟩
  · -- A timeout needs the timer of `V`, which expires no earlier than `τ + 5Δ`.
    exfalso
    obtain ⟨k, hk, h0, h1, htr⟩ := step_of_first r (P := fun st => Sent st i (.vote2None V g'))
      (fun h => false_of_true_false h (Coda.msg_vote2_none.init r.starts i V g')) hg'
    rw [vote2None_set htr h0 h1] at htr
    obtain ⟨-, -, -, htm, -⟩ := (timeout_enabled_iff _ i V g').mp ⟨_, htr⟩
    obtain ⟨e, -, he⟩ := exists_entersAt r hE₂
    have hme : r.clk m ≤ r.clk e := r.clk_le_of_le (firstCorrectEntry_le r hf.first hi he.1)
    have h5 := timer_not_before r hf.adm.punctual hi he (le_trans hf.gst_le hme) htm
    exact absurd (lt_of_le_of_lt (le_trans (add_le_add hme le_rfl) (le_trans h5 (r.clk_le_of_le
      (le_of_lt hk)))) (hc5 j hcj)) (lt_irrefl _)

/-- **Step 3 of Lemma 12 (`lem:coda:termination`)**: every correct validator
has decided by `τ(V) + 5Δ`. -/
theorem decides_by [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hf : Fresh Δ r V U m M) {x : mb}
    (hv2 : ∀ i, ¬ nset.is_byz i = true →
      ∃ n, M ≤ n ∧ r.clk n ≤ r.clk m + 4 • Δ ∧ ∃ g, Sent (r.at' n) i (.vote2Lock V x g)) :
    ∀ i, ¬ nset.is_byz i = true →
      ∃ n y, r.clk n ≤ r.clk m + 5 • Δ ∧ HasDecided (r.at' n) i y := by
  intro i hi
  have hM0 : r.clk M ≤ r.clk m + 5 • Δ := by rw [hf.clk_M]; exact t_self hΔ.le _ 5
  obtain ⟨n₁, hMn₁, hc₁, hn₁⟩ := exists_common_from_fintype r (α := node)
    (fun s => ¬ nset.is_byz s = true) (fun s k => ∃ g, Holds (r.at' k) i s (.vote2Lock V x g)) M
    (r.clk m + 5 • Δ) hM0 (fun s hs => by
      obtain ⟨n, hMn, hc, g, hsent⟩ := hv2 s hs
      obtain ⟨n', hn', hc', hh⟩ := hf.deliver_le hΔ hs hi hsent hMn hc (by decide)
        (by decide : 5 < 10) (Or.inr hf.next) (fun _ _ _ hj hc h => hf.le10 hΔ hj hc h)
      exact ⟨n', le_trans hMn hn', hc', fun k hk => ⟨g, hh k hk⟩⟩)
  obtain ⟨n₂, hMn₂, hc₂, hE₂⟩ := prompt_entry hΔ hf i hi
  have hc₃ : r.clk (max n₁ n₂) ≤ r.clk m + 5 • Δ :=
    clk_max_le r hc₁ (le_trans hc₂ (t_le hΔ.le _ (by decide)))
  obtain ⟨j, -, hcj, y, hy⟩ := settles r hf.adm.eager
    (hf.gst_le_of (le_trans hMn₁ (le_max_left _ _))) (t_above hΔ _) (l := .decide i V x) trivial hi
    (G := fun st => ∃ y, HasDecided st i y) (fun j hj hcj => by
      by_cases hG : ∃ y, HasDecided (r.at' j) i y
      · exact Or.inl hG
      · right
        have hEj := entered_run r hE₂ (le_trans (le_max_right _ _) hj)
        obtain ⟨C, hC⟩ := inView_exists (r.reachable j) i V hEj
        have hc10 : r.clk j < r.clk m + 10 • Δ := hcj ▸ lt_of_le_of_lt hc₃ (t_lt hΔ _ (by decide))
        have hpc : InPrevOrCurrent (r.at' j) i V := by
          rcases veq_or_eq_of_between hf.next (hC.2 V hEj) (hf.le10 hΔ hi hc10 hC.1) with rfl | rfl
          · exact ⟨_, hC, Or.inl rfl⟩
          · exact ⟨_, hC, Or.inr hf.next⟩
        exact (decide_enabled_iff _ i V x).mpr ⟨hi, hf.nostop i hi j (hcj.trans_le hc₃), hpc,
          ⟨hhq.honestQuorum, hhq.honestQuorum_supermajority, fun S hS =>
            hn₁ S (hhq.honestQuorum_correct S hS) j (le_trans (le_max_left _ _) hj)⟩,
          fun X hX => hG ⟨X, hX⟩⟩)
  exact ⟨j, y, hcj ▸ hc₃, hy⟩

end Fresh

/-- **The decision in a good view, with a horizon on stopping** (Claim 15
(`clm:coda:prompt_entry`) and the proof of Lemma 12
(`lem:coda:termination`)): in an admissible run, if `V` is not view 1, its
leader is correct, its first correct entry is at a state `m` at or after
GST, every correct validator has started by `τ(V) = r.clk m`, and no correct
validator has stopped by `τ(V) + 5Δ`, then every correct validator has
decided by `τ(V) + 5Δ`. -/
theorem good_view_decides_by [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (hsucc : ViewsHaveSuccessors view) {r : TCodaRun th time} (adm : Admissible Δ r)
    {V : view} {m : Nat}
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ r.clk m + 5 • Δ →
      ¬ HasStopped (r.at' n) i)
    (hfirst : FirstCorrectEntryAt r V m) (hV : V ≠ vord.zero)
    (hg : r.gst ≤ r.clk m) (hL : CorrectLeader th V)
    (hst : ∀ i, ¬ nset.is_byz i = true → ∃ n, r.clk n ≤ r.clk m ∧ Started (r.at' n) i) :
    ∀ i, ¬ nset.is_byz i = true →
      ∃ n y, r.clk n ≤ r.clk m + 5 • Δ ∧ HasDecided (r.at' n) i y := by
  obtain ⟨M, hmM, hcM, hM⟩ := exists_common_from_fintype r (α := node)
    (fun i => ¬ nset.is_byz i = true) (fun i k => Started (r.at' k) i) m (r.clk m) le_rfl
    (fun i hi => by
      obtain ⟨n, hc, hs⟩ := hst i hi
      exact ⟨max m n, le_max_left _ _, clk_max_le r le_rfl hc,
        fun k hk => started_run r hs (le_trans (le_max_right _ _) hk)⟩)
  obtain ⟨U, hU⟩ := hsucc V
  have hf : Fresh Δ r V U m M := ⟨adm, hnostop, hfirst, hV, hU, hg, hmM,
    le_antisymm hcM (r.clk_le_of_le hmM), hM⟩
  obtain ⟨L, hLl, hLc⟩ := hL
  obtain ⟨x, ⟨n₀, -, -, hprep⟩, hjust⟩ := leader_justified hΔ hf hLl hLc
  exact decides_by hΔ hf (vote2_by hΔ hf (vote1_by hΔ hf hLl hLc hprep hjust))

/-- **The decision in a good view** (Claim 15 (`clm:coda:prompt_entry`) and
the proof of Lemma 12 (`lem:coda:termination`)): in an admissible run in
which no correct validator stops, if `V` is not view 1, its leader is
correct, its first correct entry is at a state `m` at or after GST, and
every correct validator has started by `τ(V) = r.clk m`, then every correct
validator has decided by `τ(V) + 5Δ`. -/
theorem good_view_decides [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (hsucc : ViewsHaveSuccessors view) {r : TCodaRun th time} (adm : Admissible Δ r)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i)
    {V : view} {m : Nat} (hfirst : FirstCorrectEntryAt r V m) (hV : V ≠ vord.zero)
    (hg : r.gst ≤ r.clk m) (hL : CorrectLeader th V)
    (hst : ∀ i, ¬ nset.is_byz i = true → ∃ n, r.clk n ≤ r.clk m ∧ Started (r.at' n) i) :
    ∀ i, ¬ nset.is_byz i = true →
      ∃ n y, r.clk n ≤ r.clk m + 5 • Δ ∧ HasDecided (r.at' n) i y :=
  good_view_decides_by hΔ hsucc adm (fun i hi n _ => hnostop i hi n) hfirst hV hg hL hst

end GoodView

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.prompt_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.prompt_entry

/--
info: 'Coda.leader_justified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.leader_justified

/--
info: 'Coda.good_view_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.good_view_decides

/--
info: 'Coda.good_view_decides_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.good_view_decides_by

/--
info: 'Coda.entry_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.entry_by
