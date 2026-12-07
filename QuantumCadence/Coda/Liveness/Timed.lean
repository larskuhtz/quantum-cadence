import QuantumCadence.Coda.Termination

/-! # Coda.Liveness.Timed — the view change, with times

Claim 13 (`clm:coda:all_enter`) says that every view is eventually entered;
the proof of Coda's latency constant ([Latency.lean](../Latency.lean))
needs to know by when. This file proves the view change with times, from a
reference time `t ≥ GST` by which every correct validator has started, with
"no correct validator stops" required only up to the time each statement
covers.

## The decomposition

* **`leave_by`, the view change in `2Δ`.** If by `t + 7Δ` every correct
  validator is in view `V` with its timer of `V` expired, some correct
  validator enters `V + 1` by `t + 9Δ`. Steps 2 to 5 of the proof of
  Claim 13 with times: suppose not; then up to `t + 9Δ` no correct validator
  is above `V`, so every message of `V` stays alive and is kept (Claim 12
  (`clm:coda:forever_alive`)). Every correct validator times out or has
  locked by `t + 7Δ`; accepts every correct `VOTE2` of `V` by `t + 8Δ`;
  echoes a common entry for every proposer at that time (`echo_common`
  ([ViewChange.lean](ViewChange.lean))); and by `t + 9Δ` a correct validator
  holds `2f+1` of those echoes and enters `V + 1`, against the supposition.
* **`view_ends_by`, every later view lasts at most `9Δ`.** If the first
  correct entry into `V` is at `τ(V) ≥ GST` and every correct validator has
  started by then, some correct validator enters `V + 1` by `τ(V) + 9Δ`:
  every correct validator is in `V` by `τ(V) + 2Δ` (Claim 15
  (`clm:coda:prompt_entry`)), and its timer expires `5Δ` after its entry
  (T-punctual), by `τ(V) + 7Δ`.
* **`first_view_ends_by`, the view in progress ends by `t + 9Δ`.** Let `V`
  be the greatest view a correct validator has entered by `t`. Every
  correct validator is in `V` by `t + 2Δ` (`entry_by`
  ([GoodView.lean](GoodView.lean)): the echoes behind the first entry into
  `V` are alive, since nobody is above `V`), and its timer of `V` has
  expired by `t + 7Δ`: `5Δ` after its entry if that is at or after GST
  (T-punctual), by `GST + 5Δ ≤ t + 5Δ` otherwise (T-bounded). This is the
  one place (T-bounded) is used.
* **`chain_by`, `vstar_by`.** With `V` the greatest view entered by `t`
  (`exists_top`), the view `d + 1` above it is entered by
  `t + 9(d + 1)Δ`; under (L-rotation) at the window `k`, one of the `k`
  views above `V` has a correct leader, so the paper's `V*` (the first view
  above view 1 not entered before `t` and with a correct leader) is first
  entered at a time in `[t, t + 9kΔ]`.

Every statement takes "no correct validator stops" up to the last time it
looks at, and no further; that is what lets the latency bound be used in a
run in which validators stop afterwards. -/

namespace Coda

open Classical
open QuantumCadence

section Timed

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}
  {time : Type} [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  {Δ : time}

/-- **The view change in `2Δ`** (proof of Claim 13 (`clm:coda:all_enter`),
Steps 2 to 5, with times). Let `t ≥ GST`, let every correct validator have
started by index `N`, with `r.clk N ≤ t`, and let no correct validator stop
up to `t + 9Δ`. If by `t + 7Δ` every correct validator has entered `V` with
its timer of `V` expired, then some correct validator enters `V + 1` by
`t + 9Δ`. -/
theorem leave_by [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) {r : TCodaRun th time}
    (adm : Admissible Δ r) {V U : view} (hU : vord.next V U) {N : Nat} {t : time}
    (hgt : r.gst ≤ t) (hN : r.clk N ≤ t)
    (hstart : ∀ i, ¬ nset.is_byz i = true → Started (r.at' N) i)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ t + 9 • Δ → ¬ HasStopped (r.at' n) i)
    (hready : ∀ i, ¬ nset.is_byz i = true → ∃ n, N ≤ n ∧ r.clk n ≤ t + 7 • Δ ∧
      Entered (r.at' n) i V ∧ TimerExpired (r.at' n) i V) :
    ∃ n j, ¬ nset.is_byz j = true ∧ r.clk n ≤ t + 9 • Δ ∧ Entered (r.at' n) j U := by
  by_contra hne
  have hne' : ∀ n j, ¬ nset.is_byz j = true → r.clk n ≤ t + 9 • Δ → ¬ Entered (r.at' n) j U :=
    fun n j hj hc hE => hne ⟨n, j, hj, hc, hE⟩
  -- Up to `t + 9Δ`, no correct validator is above `V`.
  have htop : ∀ n j W, ¬ nset.is_byz j = true → r.clk n ≤ t + 9 • Δ → Entered (r.at' n) j W →
      vord.le W V := fun n j W hj hc hW => by
    by_contra hlt
    obtain ⟨j', hj', h'⟩ := entered_down (r.reachable n) j U W hj hW
      (vnext_le hU ((vle_or_lt W V).resolve_left hlt))
    exact hne' n j' hj' hc h'
  have h78 : t + 7 • Δ ≤ t + 8 • Δ := t_le hΔ.le _ (by decide)
  have h79 : t + 7 • Δ ≤ t + 9 • Δ := t_le hΔ.le _ (by decide)
  have h89 : t + 8 • Δ ≤ t + 9 • Δ := t_le hΔ.le _ (by decide)
  have hst : ∀ i, ¬ nset.is_byz i = true → ∀ k, N ≤ k → Started (r.at' k) i :=
    fun i hi k hk => started_run r (hstart i hi) hk
  have hbnd : ∀ s i, ¬ nset.is_byz s = true → ¬ nset.is_byz i = true → ∀ n, N ≤ n →
      r.clk n ≤ t + 9 • Δ → (∀ W, Entered (r.at' n) s W → vord.le W V) ∧ Started (r.at' n) i ∧
        ∀ W, Entered (r.at' n) i W → vord.le W V :=
    fun s i hs hi n hn hc =>
      ⟨fun W hW => htop n s W hs hc hW, hst i hi n hn, fun W hW => htop n i W hi hc hW⟩
  -- By `t + 7Δ`, every correct validator has broadcast a `VOTE2` of `V`: it
  -- times out, unless it has locked.
  have hv2 : ∀ i, ¬ nset.is_byz i = true → ∃ n, N ≤ n ∧ r.clk n ≤ t + 7 • Δ ∧ ∀ k, n ≤ k →
      Entered (r.at' k) i V ∧ TimerExpired (r.at' k) i V ∧ SentVote2 (r.at' k) i V := by
    intro i hi
    obtain ⟨n₁, hN₁, hc₁, hE, hTm⟩ := hready i hi
    obtain ⟨g, hg⟩ := guard_exists (r.reachable n₁) i V hE
    have hr₁ : r.ref n₁ ≤ t + 7 • Δ := r.ref_le hc₁ (le_trans hgt (t_self hΔ.le _ 7))
    obtain ⟨j, hj, hcj, hv⟩ := settles_ref r adm.eager n₁ (t_above hΔ _) (l := .timeout i V g)
      trivial hi (G := fun st => SentVote2 st i V) (fun j hj hcj => by
        by_cases hG : SentVote2 (r.at' j) i V
        · exact Or.inl hG
        · have hc9 : r.clk j ≤ t + 9 • Δ := le_trans (le_trans hcj hr₁) h79
          exact Or.inr ((timeout_enabled_iff _ i V g).mpr ⟨hi, hnostop i hi j hc9,
            ⟨entered_run r hE hj, fun W hW => htop j i W hi hc9 hW⟩, timer_run r hTm hj, hG,
            guard_run r hg hj⟩))
    exact ⟨j, le_trans hN₁ hj, le_trans hcj hr₁, fun k hk =>
      ⟨entered_run r hE (le_trans hj hk), timer_run r hTm (le_trans hj hk), sentVote2_run r hv hk⟩⟩
  -- By `t + 8Δ`, every correct validator has accepted the `VOTE2` of `V` of
  -- every correct validator: one without a lock on receipt, one with lock
  -- `x` once it holds the `f+1` correct `VOTE1(V, x)` behind the lock.
  have hacc : ∀ i s, ¬ nset.is_byz i = true → ¬ nset.is_byz s = true → ∃ n, N ≤ n ∧
      r.gst ≤ r.clk n ∧ r.clk n ≤ t + 8 • Δ ∧ ∀ k, n ≤ k →
        (∃ x g, Sent (r.at' k) s (.vote2Lock V x g) ∧ AccLock (r.at' k) i s V x g) ∨
          (∃ g, Sent (r.at' k) s (.vote2None V g) ∧ AccNone (r.at' k) i s V g) := by
    intro i s hi hsc
    obtain ⟨n₁, hN₁, hc₁, hn₁⟩ := hv2 s hsc
    rcases (hn₁ n₁ le_rfl).2.2 with ⟨x, g, hx⟩ | ⟨g, hgn⟩
    · obtain ⟨R, hR, hRm⟩ := lock_vote1_third r hsc hx
      obtain ⟨n₂, hn₂, hg₂, hc₂, hh₂⟩ := deliver_by hΔ.le adm hgt hsc hi hx hc₁
        (by decide : 7 + 1 ≤ 8) (Or.inl rfl)
        (fun k hk hc => hbnd s i hsc hi k (le_trans hN₁ hk) (le_trans hc h89))
      obtain ⟨n₃, -, hc₃, hh₃⟩ := exists_common_from_fintype r (α := node)
        (fun S => nset.member S R = true) (fun S k => Holds (r.at' k) i S (.vote1 V x)) n₁
        (t + 8 • Δ) (le_trans hc₁ h78) (fun S hS => by
          obtain ⟨n, hn, -, hc, hh⟩ := deliver_by hΔ.le adm hgt (hRm S hS).1 hi (hRm S hS).2 hc₁
            (by decide : 7 + 1 ≤ 8) (Or.inl rfl)
            (fun k hk hc => hbnd S i (hRm S hS).1 hi k (le_trans hN₁ hk) (le_trans hc h89))
          exact ⟨n, hn, hc, hh⟩)
      have hc₀ : r.clk (max n₂ n₃) ≤ t + 8 • Δ := clk_max_le r hc₂ hc₃
      have hg₀ : r.gst ≤ r.clk (max n₂ n₃) := le_trans hg₂ (r.clk_le_of_le (le_max_left _ _))
      obtain ⟨j, hj, hcj, hG⟩ := settles r adm.eager hg₀ (t_above hΔ _)
        (l := .accept_lock i s V x g) trivial hi
        (G := fun st => (∃ X G, AccLock st i s V X G) ∨ (∃ G, AccNone st i s V G))
        (fun j hj hcj => by
          by_cases hG : (∃ X G, AccLock (r.at' j) i s V X G) ∨ (∃ G, AccNone (r.at' j) i s V G)
          · exact Or.inl hG
          · have hG' := not_or.mp hG
            have hc9 : r.clk j ≤ t + 9 • Δ := le_trans (hcj.trans_le hc₀) h89
            have hNj : N ≤ j := le_trans hN₁ (le_trans hn₂ (le_trans (le_max_left _ _) hj))
            exact Or.inr ((accept_lock_enabled_iff _ i s V x g).mpr ⟨hi, hnostop i hi j hc9,
              keeps_of_entered_le (hst i hi j hNj) (Or.inl rfl) (fun W hW => htop j i W hi hc9 hW),
              hh₂ j (le_trans (le_max_left _ _) hj),
              ⟨fun X G h => hG'.1 ⟨X, G, h⟩, fun G h => hG'.2 ⟨G, h⟩⟩,
              ⟨R, hR, fun S hS => hh₃ S hS j (le_trans (le_max_right _ _) hj)⟩⟩))
      have hn₁j : n₁ ≤ j := le_trans hn₂ (le_trans (le_max_left _ _) hj)
      have hxj := sent_run r hx hn₁j
      have hacc : AccLock (r.at' j) i s V x g := by
        rcases hG with ⟨X, G, hXG⟩ | ⟨G, hG⟩
        · obtain ⟨rfl, rfl⟩ := (Coda.reachable_one_vote2 (r.reachable j) s V X x G g hsc).1
            (accLock_sent (r.reachable j) hi hsc hXG) hxj
          exact hXG
        · exact absurd (accNone_sent (r.reachable j) hi hsc hG)
            ((Coda.reachable_one_vote2 (r.reachable j) s V x x g G hsc).2.2 hxj)
      have hgj : r.gst ≤ r.clk j := le_of_le_of_eq hg₀ hcj.symm
      exact ⟨j, le_trans hN₁ hn₁j, hgj, hcj.trans_le hc₀, fun k hk =>
        Or.inl ⟨x, g, sent_run r hxj hk, accLock_run r adm.noCrash hi hgj hacc hk⟩⟩
    · obtain ⟨n₂, hn₂, hg₂, hc₂, hh₂⟩ := deliver_by hΔ.le adm hgt hsc hi hgn hc₁
        (by decide : 7 + 1 ≤ 8) (Or.inl rfl)
        (fun k hk hc => hbnd s i hsc hi k (le_trans hN₁ hk) (le_trans hc h89))
      obtain ⟨j, hj, hcj, hG⟩ := settles r adm.eager hg₂ (t_above hΔ _)
        (l := .accept_none i s V g) trivial hi
        (G := fun st => (∃ X G, AccLock st i s V X G) ∨ (∃ G, AccNone st i s V G))
        (fun j hj hcj => by
          by_cases hG : (∃ X G, AccLock (r.at' j) i s V X G) ∨ (∃ G, AccNone (r.at' j) i s V G)
          · exact Or.inl hG
          · have hG' := not_or.mp hG
            have hc9 : r.clk j ≤ t + 9 • Δ := le_trans (hcj.trans_le hc₂) h89
            have hNj : N ≤ j := le_trans hN₁ (le_trans hn₂ hj)
            exact Or.inr ((accept_none_enabled_iff _ i s V g).mpr ⟨hi, hnostop i hi j hc9,
              keeps_of_entered_le (hst i hi j hNj) (Or.inl rfl) (fun W hW => htop j i W hi hc9 hW),
              hh₂ j hj, ⟨fun X G h => hG'.1 ⟨X, G, h⟩, fun G h => hG'.2 ⟨G, h⟩⟩⟩))
      have hn₁j : n₁ ≤ j := le_trans hn₂ hj
      have hgj := sent_run r hgn hn₁j
      have hacc : AccNone (r.at' j) i s V g := by
        rcases hG with ⟨X, G, hXG⟩ | ⟨G, hG⟩
        · exact absurd hgj ((Coda.reachable_one_vote2 (r.reachable j) s V X X G g hsc).2.2
            (accLock_sent (r.reachable j) hi hsc hXG))
        · obtain rfl := (Coda.reachable_one_vote2 (r.reachable j) s V g g G g hsc).2.1
            (accNone_sent (r.reachable j) hi hsc hG) hgj
          exact hG
      have hgst : r.gst ≤ r.clk j := le_of_le_of_eq hg₂ hcj.symm
      exact ⟨j, le_trans hN₁ hn₁j, hgst, hcj.trans_le hc₂, fun k hk =>
        Or.inr ⟨g, sent_run r hgj hk, accNone_run r adm.noCrash hi hgst hacc hk⟩⟩
  -- A common index `N₁`, by `t + 8Δ`, from which all of the above holds for
  -- every correct validator and every pair of them.
  obtain ⟨i₀, -, hi₀⟩ := correct_of_supermajority hhq.honestQuorum_supermajority
  obtain ⟨N₁, hNN₁, hc₁, hall⟩ := exists_common_from_fintype r (α := node × node)
    (fun is => ¬ nset.is_byz is.1 = true ∧ ¬ nset.is_byz is.2 = true)
    (fun is k => r.gst ≤ r.clk k ∧
      (Entered (r.at' k) is.1 V ∧ TimerExpired (r.at' k) is.1 V ∧ SentVote2 (r.at' k) is.1 V) ∧
      ((∃ x g, Sent (r.at' k) is.2 (.vote2Lock V x g) ∧ AccLock (r.at' k) is.1 is.2 V x g) ∨
        (∃ g, Sent (r.at' k) is.2 (.vote2None V g) ∧ AccNone (r.at' k) is.1 is.2 V g)))
    N (t + 8 • Δ) (le_trans hN (t_self hΔ.le _ 8)) (fun is h => by
      obtain ⟨na, hNa, hga, hca, ha⟩ := hacc is.1 is.2 h.1 h.2
      obtain ⟨nb, -, hcb, hb⟩ := hv2 is.1 h.1
      exact ⟨max na nb, le_trans hNa (le_max_left _ _), clk_max_le r hca (le_trans hcb h78),
        fun k hk => ⟨le_trans hga (r.clk_le_of_le (le_trans (le_max_left _ _) hk)),
          hb k (le_trans (le_max_right _ _) hk), ha k (le_trans (le_max_left _ _) hk)⟩⟩)
  have hg₁ : r.gst ≤ r.clk N₁ := (hall (i₀, i₀) ⟨hi₀, hi₀⟩ N₁ le_rfl).1
  have hc9 : ∀ k, r.clk k = r.clk N₁ → r.clk k ≤ t + 9 • Δ :=
    fun k hk => le_trans (hk.trans_le hc₁) h89
  -- At `N₁`'s clock, all correct validators echo a common entry per proposer.
  obtain ⟨w, hw⟩ := echo_common adm.eager hg₁ (t_above hΔ _)
    (fun i k hi _ hck => hnostop i hi k (hc9 k hck))
    (fun i k hi hk hck =>
      ⟨(hall (i, i) ⟨hi, hi⟩ k hk).2.1.1, fun W hW => htop k i W hi (hc9 k hck) hW⟩)
    (fun i k hi hk _ => (hall (i, i) ⟨hi, hi⟩ k hk).2.1.2.1)
    (fun i hi => (hall (i, i) ⟨hi, hi⟩ N₁ le_rfl).2.1.2.2)
    (fun i s k hi hsc hk _ => (hall (i, s) ⟨hi, hsc⟩ k hk).2.2)
  -- By `t + 9Δ`, a correct validator holds them and enters `V + 1`.
  obtain ⟨x, hx⟩ := hmb w
  obtain ⟨n₄, hNn₄, hc₄, hn₄⟩ := exists_common_from_fintype r (α := node × proposer)
    (fun sp => ¬ nset.is_byz sp.1 = true)
    (fun sp k => Holds (r.at' k) i₀ sp.1 (.echo V sp.2 (w sp.2))) N₁ (t + 9 • Δ)
    (le_trans hc₁ h89) (fun sp hsp => by
      obtain ⟨n, hn, hcn, hsn⟩ := hw sp.1 hsp
      obtain ⟨n', hn', -, hc', hh⟩ := deliver_by hΔ.le adm hgt hsp hi₀ (hsn n le_rfl sp.2)
        (hcn.trans_le hc₁) (by decide : 8 + 1 ≤ 9) (Or.inl rfl)
        (fun k hk hck => hbnd sp.1 i₀ hsp hi₀ k (le_trans hNN₁ (le_trans hn hk)) hck)
      exact ⟨n', le_trans hn hn', hc', hh⟩)
  have hg₄ : r.gst ≤ r.clk n₄ := le_trans hg₁ (r.clk_le_of_le hNn₄)
  obtain ⟨j, hj, hcj, hE⟩ := settles r adm.eager hg₄ (t_above hΔ _) (l := .enter_next i₀ V U x)
    trivial hi₀ (G := fun st => Entered st i₀ U) (fun j hj hcj => by
      by_cases hG : Entered (r.at' j) i₀ U
      · exact Or.inl hG
      · right
        have hc9' : r.clk j ≤ t + 9 • Δ := hcj.trans_le hc₄
        obtain ⟨W, hW⟩ := hst i₀ hi₀ j (le_trans hNN₁ (le_trans hNn₄ hj))
        obtain ⟨C, hC⟩ := inView_exists (r.reachable j) i₀ W hW
        exact (enter_next_enabled_iff _ i₀ V U x).mpr ⟨hi₀, hnostop i₀ hi₀ j hc9',
          ⟨C, hC, htop j i₀ C hi₀ hc9' hC.1⟩, hU, fun P => ⟨hhq.honestQuorum,
            hhq.honestQuorum_supermajority, fun S hS => by
              rw [hx P]
              exact hn₄ (S, P) (hhq.honestQuorum_correct S hS) j hj⟩⟩)
  exact hne' j i₀ hi₀ (hcj.trans_le hc₄) hE

/-- **Every later view lasts at most `9Δ`** (`τ(V + 1) ≤ τ(V) + 9Δ` for
`τ(V) ≥ GST`). If the first correct entry into `V`, a view other than view
1, is at a state `m` at or after GST, every correct validator has started by
`τ(V) = r.clk m`, and no correct validator stops up to `τ(V) + 9Δ`, then
some correct validator enters `V + 1` by `τ(V) + 9Δ`. Every correct
validator is in `V` by `τ(V) + 2Δ` (Claim 15 (`clm:coda:prompt_entry`)),
its timer expires `5Δ` after its entry (T-punctual), and `leave_by`. -/
theorem view_ends_by [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) {r : TCodaRun th time}
    (adm : Admissible Δ r) {V U : view} (hU : vord.next V U) (hV : V ≠ vord.zero) {m : Nat}
    (hfirst : FirstCorrectEntryAt r V m) (hg : r.gst ≤ r.clk m)
    (hst : ∀ i, ¬ nset.is_byz i = true → ∃ n, r.clk n ≤ r.clk m ∧ Started (r.at' n) i)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ r.clk m + 9 • Δ →
      ¬ HasStopped (r.at' n) i) :
    ∃ n j, ¬ nset.is_byz j = true ∧ r.clk n ≤ r.clk m + 9 • Δ ∧ Entered (r.at' n) j U := by
  obtain ⟨M, hmM, hcM, hM⟩ := exists_common_from_fintype r (α := node)
    (fun i => ¬ nset.is_byz i = true) (fun i k => Started (r.at' k) i) m (r.clk m) le_rfl
    (fun i hi => by
      obtain ⟨n, hc, hs⟩ := hst i hi
      exact ⟨max m n, le_max_left _ _, clk_max_le r le_rfl hc,
        fun k hk => started_run r hs (le_trans (le_max_right _ _) hk)⟩)
  have hf : Fresh Δ r V U m M := ⟨adm,
    fun i hi n hc => hnostop i hi n (le_trans hc (t_le hΔ.le _ (by decide))), hfirst, hV, hU, hg,
    hmM, le_antisymm hcM (r.clk_le_of_le hmM), hM⟩
  refine leave_by hΔ hmb adm hU hg hcM (fun i hi => hM i hi M le_rfl) hnostop (fun i hi => ?_)
  obtain ⟨n₁, hMn₁, hc₁, hE⟩ := prompt_entry hΔ hf i hi
  obtain ⟨e, he, hent⟩ := exists_entersAt r hE
  have hme : r.clk m ≤ r.clk e := r.clk_le_of_le (firstCorrectEntry_le r hfirst hi hent.1)
  obtain ⟨q, hq, hcq⟩ := adm.punctual.onTime e i V hi hent (le_trans hg hme)
  have htr := r.steps q
  rw [hq] at htr
  have hcq' : r.clk (q + 1) ≤ r.clk m + 7 • Δ := by
    rw [hcq]
    calc r.clk e + 5 • Δ ≤ (r.clk m + 2 • Δ) + 5 • Δ :=
          add_le_add (le_trans (r.clk_le_of_le he) hc₁) le_rfl
      _ = r.clk m + 7 • Δ := by rw [add_assoc, ← add_nsmul]
  exact ⟨max n₁ (q + 1), le_trans hMn₁ (le_max_left _ _),
    clk_max_le r (le_trans hc₁ (t_le hΔ.le _ (by decide))) hcq',
    entered_run r hE (le_max_left _ _), timer_run r (expire_timer_effect htr) (le_max_right _ _)⟩

/-- **The view in progress ends by `t + 9Δ`.** Let `t ≥ GST`, and let `N`
be an index with `r.clk N ≤ t` at which every correct validator has
started, some correct validator has entered `V`, and none a view above `V`.
If no correct validator stops up to `t + 9Δ`, some correct validator enters
`V + 1` by `t + 9Δ`. Every correct validator is in `V` by `t + 2Δ` (view 1
by its start; a later view by `entry_by`), and its timer of `V` has expired
by `t + 7Δ`: `5Δ` after its entry if that is at or after GST (T-punctual),
by `GST + 5Δ` otherwise (T-bounded); then `leave_by`. -/
theorem first_view_ends_by [Fintype node] [Fintype proposer]
    [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) {r : TCodaRun th time}
    (adm : Admissible Δ r) (hbd : TimerBounded Δ r) {V U : view} (hU : vord.next V U) {N : Nat}
    {t : time} (hgt : r.gst ≤ t) (hN : r.clk N ≤ t)
    (hent : ∃ j, ¬ nset.is_byz j = true ∧ Entered (r.at' N) j V)
    (htopN : ∀ j W, ¬ nset.is_byz j = true → Entered (r.at' N) j W → vord.le W V)
    (hstart : ∀ i, ¬ nset.is_byz i = true → Started (r.at' N) i)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ t + 9 • Δ → ¬ HasStopped (r.at' n) i) :
    ∃ n j, ¬ nset.is_byz j = true ∧ r.clk n ≤ t + 9 • Δ ∧ Entered (r.at' n) j U := by
  by_contra hne
  have htop : ∀ n j W, ¬ nset.is_byz j = true → r.clk n ≤ t + 9 • Δ → Entered (r.at' n) j W →
      vord.le W V := fun n j W hj hc hW => by
    by_contra hlt
    obtain ⟨j', hj', h'⟩ := entered_down (r.reachable n) j U W hj hW
      (vnext_le hU ((vle_or_lt W V).resolve_left hlt))
    exact hne ⟨n, j', hj', hc, h'⟩
  apply hne
  refine leave_by hΔ hmb adm hU hgt hN hstart hnostop (fun i hi => ?_)
  have h29 : t + 2 • Δ ≤ t + 9 • Δ := t_le hΔ.le _ (by decide)
  -- In `V` by `t + 2Δ`.
  obtain ⟨n₁, hNn₁, hc₁, hE⟩ : ∃ n, N ≤ n ∧ r.clk n ≤ t + 2 • Δ ∧ Entered (r.at' n) i V := by
    by_cases hV : V = vord.zero
    · obtain ⟨W, hW⟩ := hstart i hi
      refine ⟨N, le_rfl, le_trans hN (t_self hΔ.le _ 2), ?_⟩
      have hW0 : W = vord.zero := veq_zero_of_le (hV ▸ htopN i W hi hW)
      rw [hV, ← hW0]
      exact hW
    · exact entry_by hΔ adm hV hgt hN hent hstart
        (fun i hi n hc => hnostop i hi n (le_trans hc h29))
        (fun n j W hj hc h => htop n j W hj (le_trans hc h29) h) i hi
  -- Its timer of `V` has expired by `t + 7Δ`.
  obtain ⟨e, he, hent'⟩ := exists_entersAt r hE
  obtain ⟨q, hq, hcq⟩ : ∃ q, r.lbl q = .expire_timer i V ∧ r.clk (q + 1) ≤ t + 7 • Δ := by
    by_cases hge : r.gst ≤ r.clk e
    · obtain ⟨q, hq, hcq⟩ := adm.punctual.onTime e i V hi hent' hge
      refine ⟨q, hq, ?_⟩
      rw [hcq]
      calc r.clk e + 5 • Δ ≤ (t + 2 • Δ) + 5 • Δ :=
            add_le_add (le_trans (r.clk_le_of_le he) hc₁) le_rfl
        _ = t + 7 • Δ := by rw [add_assoc, ← add_nsmul]
    · obtain ⟨q, hq, hcq⟩ := hbd e i V hi hent' (lt_of_not_ge hge)
      exact ⟨q, hq, le_trans hcq (le_trans (add_le_add hgt le_rfl) (t_le hΔ.le _ (by decide)))⟩
  have htr := r.steps q
  rw [hq] at htr
  exact ⟨max n₁ (q + 1), le_trans hNn₁ (le_max_left _ _),
    clk_max_le r (le_trans hc₁ (t_le hΔ.le _ (by decide))) hcq,
    entered_run r hE (le_max_left _ _), timer_run r (expire_timer_effect htr) (le_max_right _ _)⟩

/-- **The greatest view entered by `t`.** If every correct validator has
started by `t`, there is a last index `N` whose clock is at most `t`, at
which every correct validator has started, and a view `vchain a` of the
chain that some correct validator has entered there and above which none
has. Every state whose clock is at most `t` is at or before `N`. -/
theorem exists_top [hhq : ByzNodeSetHonestQuorum node nodeset nset] (hΔ : 0 < Δ)
    (hsucc : ViewsHaveSuccessors view) (r : TCodaRun th time) {t : time}
    (hstart : ∀ i, ¬ nset.is_byz i = true → ∃ n, r.clk n ≤ t ∧ Started (r.at' n) i) :
    ∃ N a, r.clk N ≤ t ∧ (∀ n, r.clk n ≤ t → n ≤ N) ∧
      (∀ i, ¬ nset.is_byz i = true → Started (r.at' N) i) ∧
      (∃ j, ¬ nset.is_byz j = true ∧ Entered (r.at' N) j (vchain hsucc a)) ∧
      (∀ j W, ¬ nset.is_byz j = true → Entered (r.at' N) j W → vord.le W (vchain hsucc a)) := by
  obtain ⟨i₀, -, hi₀⟩ := correct_of_supermajority hhq.honestQuorum_supermajority
  obtain ⟨n₀, hc₀, -⟩ := hstart i₀ hi₀
  obtain ⟨n₁, hn₁⟩ := r.clk_unbounded (t + Δ)
  have hex : ∃ n, t < r.clk n := ⟨n₁, lt_of_lt_of_le (lt_add_of_pos_right t hΔ) hn₁⟩
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · have h0 := Nat.find_spec hex
      rw [h] at h0
      exact absurd (lt_of_lt_of_le h0 (r.clk_le_of_le (Nat.zero_le n₀))) (not_lt.mpr hc₀)
    · exact h
  have hNle : ∀ n, r.clk n ≤ t → n ≤ Nat.find hex - 1 := fun n hn => by
    have : n < Nat.find hex := by
      by_contra h
      exact absurd (lt_of_lt_of_le (Nat.find_spec hex) (r.clk_le_of_le (not_lt.mp h)))
        (not_lt.mpr hn)
    omega
  have hcN : r.clk (Nat.find hex - 1) ≤ t := not_lt.mp (Nat.find_min hex (by omega))
  have hstN : ∀ i, ¬ nset.is_byz i = true → Started (r.at' (Nat.find hex - 1)) i := fun i hi => by
    obtain ⟨n, hc, hs⟩ := hstart i hi
    exact started_run r hs (hNle n hc)
  obtain ⟨L, hL⟩ := entered_finite r (Nat.find hex - 1)
  obtain ⟨K, hK⟩ := vchain_eventually_notin hsucc L
  have hexa : ∃ a, ∀ j, ¬ nset.is_byz j = true →
      ¬ Entered (r.at' (Nat.find hex - 1)) j (vchain hsucc (a + 1)) :=
    ⟨K, fun j _ h => hK (K + 1) (by omega) (hL j _ h)⟩
  refine ⟨Nat.find hex - 1, Nat.find hexa, hcN, hNle, hstN, ?_, fun j W hj hW => ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hexa) with h0 | hpa
    · obtain ⟨W, hW⟩ := hstN i₀ hi₀
      obtain ⟨j, hj, h⟩ := entered_down (r.reachable _) i₀ vord.zero W hi₀ hW (zero_vle W)
      exact ⟨j, hj, by rw [h0]; exact h⟩
    · by_contra hno
      apply Nat.find_min hexa (by omega : Nat.find hexa - 1 < Nat.find hexa)
      intro j hj h
      rw [show Nat.find hexa - 1 + 1 = Nat.find hexa by omega] at h
      exact hno ⟨j, hj, h⟩
  · by_contra hlt
    obtain ⟨j', hj', h'⟩ := entered_down (r.reachable _) j _ W hj hW
      (vnext_le (vchain_next hsucc _) ((vle_or_lt W _).resolve_left hlt))
    exact Nat.find_spec hexa j' hj' h'

/-- **The views above the one in progress, with times.** With `N` and
`vchain a` as `exists_top` gives them for `t ≥ GST`, and no correct
validator stopping up to `t + 9KΔ`: for every `d < K`, the view `d + 1`
above `vchain a` is entered by a correct validator by `t + 9(d + 1)Δ`. The
first by `first_view_ends_by`; each later one by `view_ends_by`, since a
view above `vchain a` is first entered after `t`. -/
theorem chain_by [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    {r : TCodaRun th time} (adm : Admissible Δ r) (hbd : TimerBounded Δ r) {t : time}
    (hgt : r.gst ≤ t) {N a : Nat} (hN : r.clk N ≤ t) (hNle : ∀ n, r.clk n ≤ t → n ≤ N)
    (hstart : ∀ i, ¬ nset.is_byz i = true → Started (r.at' N) i)
    (hent : ∃ j, ¬ nset.is_byz j = true ∧ Entered (r.at' N) j (vchain hsucc a))
    (htopN : ∀ j W, ¬ nset.is_byz j = true → Entered (r.at' N) j W → vord.le W (vchain hsucc a))
    {K : Nat}
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ t + (9 * K) • Δ →
      ¬ HasStopped (r.at' n) i) :
    ∀ d, d + 1 ≤ K → ∃ n j, ¬ nset.is_byz j = true ∧ r.clk n ≤ t + (9 * (d + 1)) • Δ ∧
      Entered (r.at' n) j (vchain hsucc (a + d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro hK
    obtain ⟨n, j, hj, hc, h⟩ := first_view_ends_by hΔ hmb adm hbd (vchain_next hsucc a) hgt hN
      hent htopN hstart (fun i hi n hc => hnostop i hi n (le_trans hc (t_le hΔ.le _ (by omega))))
    exact ⟨n, j, hj, hc, h⟩
  | succ d ih =>
    intro hK
    obtain ⟨n, j, hj, hc, h⟩ := ih (by omega)
    obtain ⟨m, hm⟩ := exists_firstCorrectEntry r ⟨n, j, hj, h⟩
    have hmn : m ≤ n := firstCorrectEntry_le r hm hj h
    have hlt : vord.lt (vchain hsucc a) (vchain hsucc (a + d + 1)) := vchain_lt hsucc (by omega)
    have htm : t < r.clk m := by
      by_contra hle
      obtain ⟨j', hj', h'⟩ := hm.1
      exact vnot_le_of_lt hlt (htopN j' _ hj' (entered_run r h' (hNle m (not_lt.mp hle))))
    have hV0 : vchain hsucc (a + d + 1) ≠ vord.zero := fun h0 => by
      have h1 := vchain_lt hsucc (k := 0) (k' := a + d + 1) (by omega)
      rw [h0] at h1
      exact vlt_irrefl vord.zero h1
    have hcm : r.clk m + 9 • Δ ≤ t + (9 * (d + 1 + 1)) • Δ :=
      calc r.clk m + 9 • Δ ≤ (t + (9 * (d + 1)) • Δ) + 9 • Δ :=
            add_le_add (le_trans (r.clk_le_of_le hmn) hc) le_rfl
        _ = t + (9 * (d + 1 + 1)) • Δ := by
            rw [add_assoc, ← add_nsmul, show 9 * (d + 1) + 9 = 9 * (d + 1 + 1) by omega]
    obtain ⟨n', j', hj', hc', h'⟩ := view_ends_by hΔ hmb adm (vchain_next hsucc (a + d + 1)) hV0
      hm (le_trans hgt htm.le) (fun i hi => ⟨N, le_trans hN htm.le, hstart i hi⟩)
      (fun i hi n hcn => hnostop i hi n
        (le_trans hcn (le_trans hcm (t_le hΔ.le _ (by omega)))))
    exact ⟨n', j', hj', le_trans hc' hcm, h'⟩

/-- **`V*` is entered by `t + 9kΔ`** (the remark after Lemma 12
(`lem:coda:termination`), with a time). Let every correct validator have
started by `t ≥ GST`, let (L-rotation) hold at the window `k`, and let no
correct validator stop up to `t + 9kΔ`. Then the paper's `V*` at `t`, the
first view above view 1 that no correct validator enters before `t` and
whose leader is correct, is first entered by a correct validator at a state
`m` with `t ≤ r.clk m ≤ t + 9kΔ`: one of the `k` views above the greatest
view entered by `t` has a correct leader (`chain_by`), and `V*` is at most
that view. -/
theorem vstar_by [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    {r : TCodaRun th time} (adm : Admissible Δ r) (hbd : TimerBounded Δ r) {k : Nat}
    (hrot : LeaderRotation k th) {t : time} (hgt : r.gst ≤ t)
    (hstart : ∀ i, ¬ nset.is_byz i = true → ∃ n, r.clk n ≤ t ∧ Started (r.at' n) i)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ t + (9 * k) • Δ →
      ¬ HasStopped (r.at' n) i) :
    ∃ (V : view) (m : Nat), IsVStar r t V ∧ FirstCorrectEntryAt r V m ∧ t ≤ r.clk m ∧
      r.clk m ≤ t + (9 * k) • Δ := by
  obtain ⟨N, a, hN, hNle, hstN, hent, htopN⟩ := exists_top hΔ hsucc r hstart
  obtain ⟨j, W, hjk, hVP, hCL⟩ := hrot (vchain hsucc (a + 1))
  obtain rfl := viewPlus_vchain hsucc _ j W hVP
  obtain ⟨n, i, hi, hc, hE⟩ := chain_by hΔ hmb hsucc adm hbd hgt hN hNle hstN hent htopN hnostop j
    (by omega)
  have hcand : VStarCandidate r t (vchain hsucc (a + 1 + j)) := by
    refine ⟨vchain_lt hsucc (k := 0) (by omega), ?_, hCL⟩
    rintro ⟨n', i', hi', hn', hE'⟩
    exact vnot_le_of_lt (vchain_lt hsucc (by omega : a < a + 1 + j))
      (htopN i' _ hi' (entered_run r hE' (hNle n' hn'.le)))
  obtain ⟨k', hvs⟩ := exists_vstar hsucc (r := r) ⟨k, hrot⟩ t
  have hle : vord.le (vchain hsucc k') (vchain hsucc (a + j + 1)) := by
    rw [show a + j + 1 = a + 1 + j by omega]
    exact hvs.2 _ hcand
  obtain ⟨i', hi', hE'⟩ := entered_down (r.reachable n) i _ _ hi hE hle
  obtain ⟨m, hm⟩ := exists_firstCorrectEntry r ⟨n, i', hi', hE'⟩
  have hmn := firstCorrectEntry_le r hm hi' hE'
  refine ⟨_, m, hvs, hm, ?_,
    le_trans (r.clk_le_of_le hmn) (le_trans hc (t_le hΔ.le _ (by omega)))⟩
  by_contra hlt
  obtain ⟨i₁, hi₁, hE₁⟩ := hm.1
  exact hvs.1.2.1 ⟨m, i₁, hi₁, not_le.mp hlt, hE₁⟩

end Timed

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.leave_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.leave_by

/--
info: 'Coda.view_ends_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.view_ends_by

/--
info: 'Coda.first_view_ends_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.first_view_ends_by

/--
info: 'Coda.vstar_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.vstar_by
