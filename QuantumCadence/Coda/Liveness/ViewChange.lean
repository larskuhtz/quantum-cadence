import QuantumCadence.Coda.Liveness.Views
import Mathlib.Data.Fintype.Prod

/-! # Coda.Liveness.ViewChange — every view is entered (Claim 13)

Claim 13 (`clm:coda:all_enter`): for every view `V ≥ 1`, some correct
validator eventually enters `V`. Over an abstract view order "every view" is
every view of the chain view 1, view 2, … (`vchain`), the views reached from
view 1 by immediate successors; a view off the chain is above all of them
(`vchain_or_above`) and is never needed.

## The proof, as the paper gives it

By induction along the chain (`all_enter`). Suppose `V` is entered by a
correct validator and no correct validator ever enters a view above `V`
(`Stuck`); the paper's `V_max`. Then:

1. **Every correct validator eventually enters `V`** (`stuck_in_view`). For
   `V` = view 1 this is the start. Otherwise the first entry into `V` rests
   on `2f+1` echoes of the view `v` below it for every entry of a meta-block
   `x` (Claim 11), `f+1` of them correct and alive for ever (Claim 12); every
   correct validator receives them, catches up to `v` if it is below,
   amplifies them, and on the `2f+1` amplified echoes enters `V`.
2. **Every correct validator broadcasts a `VOTE2` of `V`**
   (`stuck_vote2`): its timer of `V` expires (T-punctual) and it times out,
   unless it has locked.
3. **Every correct validator accepts every correct `VOTE2` of `V`**
   (`stuck_accept`): one without a lock on receipt, one with lock `x` once
   it holds `f+1` `VOTE1(V, x)`, which the locker's own `2f+1` provide.
4. **All correct validators echo a common value for every proposer**
   (`stuck_echo`), by the view-change rule on the honest quorum, whose
   accepted `VOTE2`s are the same at every correct validator: its lock if
   one of them has a lock (no two correct validators lock different
   meta-blocks in a view, `lock_agree`), otherwise the guard entry shared by
   `f+1` of them, or `ALLSAFE`. The argument is `echo_common`, at one clock
   reading, which the timed view change ([Timed.lean](Timed.lean)) uses
   too.
5. These echoes reach every correct validator, which enters the view above
   `V` (`stuck_false`): a contradiction.

Step 4 is where `EntryVectorsAreMetaBlocks` is used: the echoed entries are
those of a meta-block only by the hypothesis. The paper's uniqueness of the
shared guard entry ("two such values would require `2f+2 > |S*|` messages")
is not needed: a validator echoes every entry shared by `f+1` guards, and
the proof takes any one of them. -/

namespace Coda

open Classical
open QuantumCadence

/-! ## The chain of views -/

section Chain

variable {view : Type} [vord : TotalOrderWithMinimum view]

/-- **The chain of views**: view 1, and each next the immediate successor of
the previous one. With every view having a successor, `vchain k` is the
paper's view `k + 1`. -/
noncomputable def vchain (hsucc : ViewsHaveSuccessors view) : Nat → view
  | 0 => vord.zero
  | k + 1 => Classical.choose (hsucc (vchain hsucc k))

/-- `vchain (k + 1)` is the view after `vchain k`. -/
theorem vchain_next (hsucc : ViewsHaveSuccessors view) (k : Nat) :
    vord.next (vchain hsucc k) (vchain hsucc (k + 1)) :=
  Classical.choose_spec (hsucc (vchain hsucc k))

/-- The chain only grows. -/
theorem vchain_lt (hsucc : ViewsHaveSuccessors view) {k k' : Nat} (h : k < k') :
    vord.lt (vchain hsucc k) (vchain hsucc k') := by
  induction k', h using Nat.le_induction with
  | base => exact vlt_of_next (vchain_next hsucc k)
  | succ k' _ ih => exact vlt_of_lt_of_le ih (vle_of_lt (vlt_of_next (vchain_next hsucc k')))

/-- The chain only grows, `≤` form. -/
theorem vchain_le (hsucc : ViewsHaveSuccessors view) {k k' : Nat} (h : k ≤ k') :
    vord.le (vchain hsucc k) (vchain hsucc k') := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact vord.le_refl _
  · exact vle_of_lt (vchain_lt hsucc hlt)

/-- The chain is injective. -/
theorem vchain_inj (hsucc : ViewsHaveSuccessors view) {k k' : Nat}
    (h : vchain hsucc k = vchain hsucc k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hlt
  · exact absurd h (fun h' => vlt_irrefl _ (h' ▸ vchain_lt hsucc hlt))
  · exact heq
  · exact absurd h (fun h' => vlt_irrefl _ (h' ▸ vchain_lt hsucc hlt))

/-- **Every view is on the chain or above all of it.** -/
theorem vchain_or_above (hsucc : ViewsHaveSuccessors view) (V : view) :
    (∃ k, V = vchain hsucc k) ∨ ∀ k, vord.lt (vchain hsucc k) V := by
  by_cases h : ∃ k, V = vchain hsucc k
  · exact Or.inl h
  · refine Or.inr (fun k => ?_)
    induction k with
    | zero => exact vlt_of_le_of_ne (zero_vle V) (fun h' => h ⟨0, h'.symm⟩)
    | succ k ih =>
      exact vlt_of_le_of_ne (vnext_le (vchain_next hsucc k) ih) (fun h' => h ⟨k + 1, h'.symm⟩)

/-- `j` views above `vchain k` is `vchain (k + j)`. -/
theorem viewPlus_vchain (hsucc : ViewsHaveSuccessors view) (k : Nat) :
    ∀ (j : Nat) (W : view), ViewPlus (vchain hsucc k) j W → W = vchain hsucc (k + j)
  | 0, W, h => h
  | j + 1, W, ⟨U, hU, hnx⟩ => by
    rw [viewPlus_vchain hsucc k j U hU] at hnx
    exact vnext_unique hnx (vchain_next hsucc (k + j))

end Chain

section ViewChange

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}
  {time : Type} [LinearOrder time]

/-! ## Locks and acceptance -/

/-- **A lock rests on `2f+1` held `VOTE1`s**: the step that sent the correct
`s`'s `VOTE2(V, x, g)` had `2f+1` `VOTE1(V, x)` held by `s`. -/
theorem lock_step_quorum (r : TCodaRun th time) {s : node} {V : view} {x g : mb} {n : Nat}
    (h : Sent (r.at' n) s (.vote2Lock V x g)) :
    ∃ k, k < n ∧ ∃ Q, nset.supermajority Q ∧
      ∀ S, nset.member S Q = true → Holds (r.at' k) s S (.vote1 V x) := by
  obtain ⟨k, hk, h0, h1, htr⟩ := step_of_first r (P := fun st => Sent st s (.vote2Lock V x g))
    (fun h => false_of_true_false h (Coda.msg_vote2_lock.init r.starts s V x g)) h
  have hl := vote2Lock_set htr h0 h1
  rw [hl] at htr
  obtain ⟨-, -, -, hq, -, -⟩ := (lock_enabled_iff _ s V x g).mp ⟨_, htr⟩
  exact ⟨k, hk, hq⟩

/-- **A correct lock has `f+1` correct `VOTE1`s behind it**: correct
validators that have broadcast `VOTE1(V, x)`. -/
theorem lock_vote1_third (r : TCodaRun th time) {s : node} {V : view} {x g : mb} {n : Nat}
    (hs : ¬ nset.is_byz s = true) (h : Sent (r.at' n) s (.vote2Lock V x g)) :
    ∃ R, nset.greater_than_third R ∧
      ∀ S, nset.member S R = true → ¬ nset.is_byz S = true ∧ Sent (r.at' n) S (.vote1 V x) := by
  obtain ⟨k, hk, Q, hQ, hall⟩ := lock_step_quorum r h
  obtain ⟨R, hR, hRQ⟩ := cnt.honest_third_in_supermajority Q hQ
  refine ⟨R, hR, fun S hS => ⟨(hRQ S hS).2, ?_⟩⟩
  have hk' : Sent (r.at' k) S (.vote1 V x) :=
    Coda.reachable_rcv_vote1_sent (r.reachable k) s S V x hs (hRQ S hS).2 (hall S (hRQ S hS).1)
  exact sent_run r hk' (le_of_lt hk)

/-- **No two correct validators lock different meta-blocks in one view**
(proof of Claim 13 (`clm:coda:all_enter`), Step 3): two locks need two
supermajorities of `VOTE1`s, which share a correct sender, who votes once. -/
theorem lock_agree (r : TCodaRun th time) {s₁ s₂ : node} {V : view} {x₁ x₂ g₁ g₂ : mb} {n : Nat}
    (hs₁ : ¬ nset.is_byz s₁ = true) (hs₂ : ¬ nset.is_byz s₂ = true)
    (h₁ : Sent (r.at' n) s₁ (.vote2Lock V x₁ g₁)) (h₂ : Sent (r.at' n) s₂ (.vote2Lock V x₂ g₂)) :
    x₁ = x₂ := by
  obtain ⟨k₁, hk₁, Q₁, hQ₁, hall₁⟩ := lock_step_quorum r h₁
  obtain ⟨k₂, hk₂, Q₂, hQ₂, hall₂⟩ := lock_step_quorum r h₂
  obtain ⟨C, hC₁, hC₂, hC⟩ := nset.supermajorities_intersect_in_honest Q₁ Q₂ hQ₁ hQ₂
  have e₁ : Sent (r.at' k₁) C (.vote1 V x₁) :=
    Coda.reachable_rcv_vote1_sent (r.reachable k₁) s₁ C V x₁ hs₁ hC (hall₁ C hC₁)
  have e₂ : Sent (r.at' k₂) C (.vote1 V x₂) :=
    Coda.reachable_rcv_vote1_sent (r.reachable k₂) s₂ C V x₂ hs₂ hC (hall₂ C hC₂)
  exact Coda.reachable_one_vote1 (r.reachable n) C V x₁ x₂ hC (sent_run r e₁ (le_of_lt hk₁))
    (sent_run r e₂ (le_of_lt hk₂))

/-- An accepted `VOTE2` with a lock, of a correct sender, was sent. -/
theorem accLock_sent {st : ModelState node nodeset proposer entry mb view}
    (hr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).reachable th st)
    {i s : node} {V : view} {x g : mb} (hi : ¬ nset.is_byz i = true) (hs : ¬ nset.is_byz s = true)
    (h : AccLock st i s V x g) : Sent st s (.vote2Lock V x g) :=
  Coda.reachable_rcv_vote2_lock_sent hr i s V x g hi hs (Coda.reachable_acc_lock_held hr i s V x g hi h)

/-- An accepted `VOTE2` without a lock, of a correct sender, was sent. -/
theorem accNone_sent {st : ModelState node nodeset proposer entry mb view}
    (hr : (Coda.relationalTransitionSystem node nodeset proposer entry mb view).reachable th st)
    {i s : node} {V : view} {g : mb} (hi : ¬ nset.is_byz i = true) (hs : ¬ nset.is_byz s = true)
    (h : AccNone st i s V g) : Sent st s (.vote2None V g) :=
  Coda.reachable_rcv_vote2_none_sent hr i s V g hi hs (Coda.reachable_acc_none_held hr i s V g hi h)

/-- A `VOTE2` stays sent along the run. -/
theorem sentVote2_run (r : TCodaRun th time) {i : node} {V : view} {m n : Nat}
    (h : SentVote2 (r.at' m) i V) (hmn : m ≤ n) : SentVote2 (r.at' n) i V := by
  rcases h with ⟨x, g, h⟩ | ⟨g, h⟩
  · exact Or.inl ⟨x, g, sent_run r h hmn⟩
  · exact Or.inr ⟨g, sent_run r h hmn⟩

/-- **A common echo, before the clock advances** (proof of Claim 13
(`clm:coda:all_enter`), Step 3). Let `N₁` be an index at or after GST at
which every correct validator has broadcast a `VOTE2` of `V`, and suppose
that at every index from `N₁` on at which the clock still reads `r.clk N₁`,
every correct validator is in view `V` with its timer of `V` expired, has
not stopped, and has accepted the `VOTE2` of `V` of every correct
validator. Then all correct validators echo, for every proposer, one common
entry `w p` in `V`, at that clock reading: its lock if a member of the
honest quorum has one (no two correct validators lock different meta-blocks
in a view, `lock_agree`), otherwise an entry shared by `f+1` guards of the
honest quorum, or `ALLSAFE`. Every correct validator sees the same accepted
`VOTE2`s of the honest quorum, so all of them pick the same `w`. -/
theorem echo_common [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    {r : TCodaRun th time} (he : Eager r) {V : view} {N₁ : Nat} (hg : r.gst ≤ r.clk N₁)
    (hT : ∃ T, r.clk N₁ < T)
    (hnostop : ∀ i k, ¬ nset.is_byz i = true → N₁ ≤ k → r.clk k = r.clk N₁ →
      ¬ HasStopped (r.at' k) i)
    (hin : ∀ i k, ¬ nset.is_byz i = true → N₁ ≤ k → r.clk k = r.clk N₁ → InView (r.at' k) i V)
    (htm : ∀ i k, ¬ nset.is_byz i = true → N₁ ≤ k → r.clk k = r.clk N₁ →
      TimerExpired (r.at' k) i V)
    (hvote : ∀ i, ¬ nset.is_byz i = true → SentVote2 (r.at' N₁) i V)
    (hacc : ∀ i s k, ¬ nset.is_byz i = true → ¬ nset.is_byz s = true → N₁ ≤ k →
      r.clk k = r.clk N₁ →
      (∃ x g, Sent (r.at' k) s (.vote2Lock V x g) ∧ AccLock (r.at' k) i s V x g) ∨
        (∃ g, Sent (r.at' k) s (.vote2None V g) ∧ AccNone (r.at' k) i s V g)) :
    ∃ w : proposer → entry, ∀ i, ¬ nset.is_byz i = true → ∃ n, N₁ ≤ n ∧ r.clk n = r.clk N₁ ∧
      ∀ k, n ≤ k → ∀ p, Sent (r.at' k) i (.echo V p (w p)) := by
  have hHQ : ∀ S, nset.member S hhq.honestQuorum = true → ¬ nset.is_byz S = true :=
    hhq.honestQuorum_correct
  -- One proposer at a time, settled at `N₁`: the common entry is echoed from
  -- some index on, for every proposer.
  have hcommon : ∀ (w : proposer → entry) (rule : node → proposer → Coda.Label node nodeset proposer entry mb view),
      (∀ i p, (rule i p).IsRule ∧ (rule i p).actor = i) →
      (∀ i p j, ¬ nset.is_byz i = true → N₁ ≤ j → r.clk j = r.clk N₁ →
        ¬ Sent (r.at' j) i (.echo V p (w p)) →
        Enabled (Coda.relationalTransitionSystem node nodeset proposer entry mb view) th (r.at' j)
          (rule i p)) →
      ∀ i, ¬ nset.is_byz i = true → ∃ n, N₁ ≤ n ∧ r.clk n = r.clk N₁ ∧
        ∀ k, n ≤ k → ∀ p, Sent (r.at' k) i (.echo V p (w p)) := by
    intro w rule hrule hen i hi
    obtain ⟨n, hNn, hcn, hn⟩ := exists_common_from_fintype r (α := proposer) (fun _ => True)
      (fun p k => Sent (r.at' k) i (.echo V p (w p))) N₁ (r.clk N₁) le_rfl (fun p _ => by
        obtain ⟨j, hj, hcj, hsent⟩ := settles r he hg hT (l := rule i p) (hrule i p).1
          (by rw [(hrule i p).2]; exact hi)
          (G := fun st => Sent st i (.echo V p (w p))) (fun j hj hcj => by
            by_cases hG : Sent (r.at' j) i (.echo V p (w p))
            · exact Or.inl hG
            · exact Or.inr (hen i p j hi hj hcj hG))
        exact ⟨j, hj, le_of_eq hcj, fun k hk => sent_run r hsent hk⟩)
    exact ⟨n, hNn, le_antisymm hcn (r.clk_le_of_le hNn), fun k hk p => hn p trivial k hk⟩
  by_cases hA : ∃ s, nset.member s hhq.honestQuorum = true ∧ ∃ x g,
      Sent (r.at' N₁) s (.vote2Lock V x g)
  · -- Some member of the honest quorum has a lock `ℓ`: every correct
    -- validator echoes `ℓ`'s entries (Algorithm 2, line 48
    -- (`ln:vc:on_vote2_quorum_set_approved_lock`)).
    obtain ⟨s₀, hs₀, ℓ, g₀, hℓ⟩ := hA
    refine ⟨fun p => th.ent ℓ p, hcommon _ (fun i p => .vc_lock i V hhq.honestQuorum ℓ p)
      (fun _ _ => ⟨trivial, rfl⟩) (fun i p j hi hj hcj hG => ?_)⟩
    have hℓj := sent_run r hℓ hj
    refine (vc_lock_enabled_iff _ i V _ ℓ p).mpr ⟨hi, hnostop i j hi hj hcj, hin i j hi hj hcj,
      htm i j hi hj hcj, ⟨hhq.honestQuorum_supermajority, fun S hS => ?_, ?_⟩, hG⟩
    · rcases hacc i S j hi (hHQ S hS) hj hcj with ⟨x, g, hx, ha⟩ | ⟨g, -, ha⟩
      · obtain rfl := lock_agree r (hHQ S hS) (hHQ s₀ hs₀) hx hℓj
        exact Or.inl ⟨g, ha⟩
      · exact Or.inr ⟨g, ha⟩
    · rcases hacc i s₀ j hi (hHQ s₀ hs₀) hj hcj with ⟨x, g, hx, ha⟩ | ⟨g, hg, -⟩
      · obtain rfl := lock_agree r (hHQ s₀ hs₀) (hHQ s₀ hs₀) hx hℓj
        exact ⟨s₀, g, hs₀, ha⟩
      · exact absurd hg ((Coda.reachable_one_vote2 (r.reachable j) s₀ V ℓ ℓ g₀ g (hHQ s₀ hs₀)).2.2 hℓj)
  · -- No member has a lock: every member's `VOTE2` has none, and its guard
    -- is the same at every correct validator (Algorithm 2, lines 49–52
    -- (`ln:vc:on_vote2_quorum_set_approved_allsafe`–`ln:vc:on_vote2_quorum_allsafe_echo`)).
    have hnone : ∀ S, nset.member S hhq.honestQuorum = true →
        ∃ g, Sent (r.at' N₁) S (.vote2None V g) := by
      intro S hS
      rcases hvote S (hHQ S hS) with ⟨x, g, hx⟩ | hg
      · exact absurd ⟨S, hS, x, g, hx⟩ hA
      · exact hg
    -- The accepted `VOTE2` of a member is its `VOTE2` without a lock.
    have hmem : ∀ i S k G, ¬ nset.is_byz i = true → nset.member S hhq.honestQuorum = true →
        N₁ ≤ k → r.clk k = r.clk N₁ →
          (AccNone (r.at' k) i S V G ↔ Sent (r.at' N₁) S (.vote2None V G)) := by
      intro i S k G hi hS hk hck
      obtain ⟨g, hg⟩ := hnone S hS
      have hgk := sent_run r hg hk
      constructor
      · intro ha
        obtain rfl := (Coda.reachable_one_vote2 (r.reachable k) S V G G g G (hHQ S hS)).2.1 hgk
          (accNone_sent (r.reachable k) hi (hHQ S hS) ha)
        exact hg
      · intro hG
        obtain rfl := (Coda.reachable_one_vote2 (r.reachable k) S V G G G g (hHQ S hS)).2.1
          (sent_run r hG hk) hgk
        rcases hacc i S k hi (hHQ S hS) hk hck with ⟨x, g', hx, -⟩ | ⟨g', hg', ha⟩
        · exact absurd hgk ((Coda.reachable_one_vote2 (r.reachable k) S V x x g' G (hHQ S hS)).2.2 hx)
        · obtain rfl := (Coda.reachable_one_vote2 (r.reachable k) S V G G g' G (hHQ S hS)).2.1 hg' hgk
          exact ha
    -- An entry is shared by `f+1` guards of the honest quorum.
    let Share : proposer → entry → Prop := fun p e =>
      ∃ R, nset.greater_than_third R ∧ ∀ S, nset.member S R = true →
        nset.member S hhq.honestQuorum = true ∧ ∃ G, Sent (r.at' N₁) S (.vote2None V G) ∧ th.ent G p = e
    have hshare : ∀ i k p e, ¬ nset.is_byz i = true → N₁ ≤ k → r.clk k = r.clk N₁ →
        (GuardsShare th (r.at' k) i V hhq.honestQuorum p e ↔ Share p e) := by
      intro i k p e hi hk hck
      constructor
      · rintro ⟨R, hR, hRm⟩
        refine ⟨R, hR, fun S hS => ⟨(hRm S hS).1, ?_⟩⟩
        obtain ⟨G, ha, hGe⟩ := (hRm S hS).2
        exact ⟨G, (hmem i S k G hi (hRm S hS).1 hk hck).mp ha, hGe⟩
      · rintro ⟨R, hR, hRm⟩
        refine ⟨R, hR, fun S hS => ⟨(hRm S hS).1, ?_⟩⟩
        obtain ⟨G, hG, hGe⟩ := (hRm S hS).2
        exact ⟨G, (hmem i S k G hi (hRm S hS).1 hk hck).mpr hG, hGe⟩
    have hns : ∀ i k, ¬ nset.is_byz i = true → N₁ ≤ k → r.clk k = r.clk N₁ →
        NoneSet (r.at' k) i V hhq.honestQuorum :=
      fun i k hi hk hck => ⟨hhq.honestQuorum_supermajority, fun S hS => by
        obtain ⟨g, hg⟩ := hnone S hS
        exact ⟨g, (hmem i S k g hi hS hk hck).mpr hg⟩⟩
    let w : proposer → entry := fun p => if h : ∃ e, Share p e then h.choose else th.allsafe
    have hw : ∀ p, (∃ e, Share p e) → Share p (w p) := fun p h => by
      simp only [w, dif_pos h]
      exact h.choose_spec
    have hw' : ∀ p, ¬ (∃ e, Share p e) → w p = th.allsafe := fun p h => by
      simp only [w, dif_neg h]
    refine ⟨w, hcommon w (fun i p => if ∃ e, Share p e then .vc_guard i V hhq.honestQuorum p (w p)
        else .vc_allsafe i V hhq.honestQuorum p) (fun i p => ?_) (fun i p j hi hj hcj hG => ?_)⟩
    · by_cases h : ∃ e, Share p e
      · simp only [if_pos h]; exact ⟨trivial, rfl⟩
      · simp only [if_neg h]; exact ⟨trivial, rfl⟩
    · by_cases h : ∃ e, Share p e
      · simp only [if_pos h]
        exact (vc_guard_enabled_iff _ i V _ p (w p)).mpr ⟨hi, hnostop i j hi hj hcj,
          hin i j hi hj hcj, htm i j hi hj hcj, hns i j hi hj hcj,
          (hshare i j p (w p) hi hj hcj).mpr (hw p h), hG⟩
      · simp only [if_neg h]
        rw [hw' p h] at hG
        exact (vc_allsafe_enabled_iff _ i V _ p).mpr ⟨hi, hnostop i j hi hj hcj,
          hin i j hi hj hcj, htm i j hi hj hcj, hns i j hi hj hcj,
          fun E hE => h ⟨E, (hshare i j p E hi hj hcj).mp hE⟩, hG⟩

/-! ## The stranded view -/

/-- **The situation of the proof of Claim 13 (`clm:coda:all_enter`)**: an
admissible run in which no correct validator stops, `V` is entered by a
correct validator and no correct validator ever enters a view above it (the
paper's `V_max`), and from index `N₀` on, which is at or after GST, every
correct validator has started. -/
structure Stuck [AddCommMonoid time] (Δ : time) (r : TCodaRun th time) (V : view) (N₀ : Nat) :
    Prop where
  /-- The run is admissible. -/
  adm : Admissible Δ r
  /-- No correct validator stops. -/
  nostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i
  /-- `V` is entered by a correct validator. -/
  entered : ∃ n j, ¬ nset.is_byz j = true ∧ Entered (r.at' n) j V
  /-- No correct validator ever enters a view above `V`. -/
  top : ∀ n j W, ¬ nset.is_byz j = true → Entered (r.at' n) j W → vord.le W V
  /-- `N₀` is at or after GST. -/
  gst_le : r.gst ≤ r.clk N₀
  /-- From `N₀` on, every correct validator has started. -/
  started : ∀ i, ¬ nset.is_byz i = true → ∀ k, N₀ ≤ k → Started (r.at' k) i

section Stuck

variable [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time}

omit [IsOrderedCancelAddMonoid time] in
/-- From `N₀` on, the clock is at or after GST. -/
theorem Stuck.gst_le_of {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀) {n : Nat}
    (hn : N₀ ≤ n) : r.gst ≤ r.clk n :=
  le_trans hs.gst_le (r.clk_le_of_le hn)

omit [IsOrderedCancelAddMonoid time] in
/-- **Messages of views `V` and `V − 1` reach every correct validator**,
when `V` is stranded (Claim 12 (`clm:coda:forever_alive`)). -/
theorem Stuck.deliver {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀)
    {s i : node} (hsc : ¬ nset.is_byz s = true) (hi : ¬ nset.is_byz i = true)
    {msg : Msg proposer entry mb view} {j₀ : Nat} (hsent : Sent (r.at' j₀) s msg)
    (hB : msg.viewOf = V ∨ vord.next msg.viewOf V) :
    ∃ n, ∀ k, n ≤ k → Holds (r.at' k) i s msg := by
  obtain ⟨n, -, -, hn⟩ := Coda.deliver r hs.adm hsc hi (j₀ := max j₀ N₀)
    (sent_run r hsent (le_max_left _ _)) hB (fun n hn _ =>
      ⟨fun W hW => hs.top n s W hsc hW, hs.started i hi n (le_trans (le_max_right _ _) hn),
        fun W hW => hs.top n i W hi hW⟩)
  exact ⟨n, hn⟩

omit [IsOrderedCancelAddMonoid time] in
/-- A correct validator that has entered `V` is in view `V`, when `V` is
stranded. -/
theorem Stuck.inView {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀)
    {n : Nat} {i : node} (hi : ¬ nset.is_byz i = true) (h : Entered (r.at' n) i V) :
    InView (r.at' n) i V :=
  ⟨h, fun W hW => hs.top n i W hi hW⟩

omit [IsOrderedCancelAddMonoid time] in
/-- A correct validator keeps the messages of `V` from `N₀` on, when `V` is
stranded. -/
theorem Stuck.keeps {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀)
    {n : Nat} {i : node} (hi : ¬ nset.is_byz i = true) (hn : N₀ ≤ n) : Keeps (r.at' n) i V :=
  keeps_of_entered_le (hs.started i hi n hn) (Or.inl rfl) (fun W hW => hs.top n i W hi hW)

/-- **Step 1 of Claim 13 (`clm:coda:all_enter`)**: every correct validator
eventually enters the stranded view `V`, and stays in it. -/
theorem stuck_in_view [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀) :
    ∀ i, ¬ nset.is_byz i = true → ∃ n, ∀ k, n ≤ k → Entered (r.at' k) i V := by
  by_cases hV : V = vord.zero
  · subst hV
    intro i hi
    refine ⟨N₀, fun k hk => ?_⟩
    obtain ⟨W, hW⟩ := hs.started i hi k hk
    rw [← veq_zero_of_le (hs.top k i W hi hW)]
    exact hW
  obtain ⟨m, hm⟩ := exists_firstCorrectEntry r hs.entered
  obtain ⟨k₀, j, v, x, -, hj, -, hnx, hq, -⟩ := entry_downward_closed r hm hV
  -- For every proposer, `f+1` correct senders of the echoes behind the first entry.
  have hR : ∀ p, ∃ R, nset.greater_than_third R ∧ ∀ S, nset.member S R = true →
      ¬ nset.is_byz S = true ∧ Sent (r.at' k₀) S (.echo v p (th.ent x p)) := by
    intro p
    obtain ⟨Q, hQ, hall⟩ := hq p
    obtain ⟨R, hR, hRQ⟩ := cnt.honest_third_in_supermajority Q hQ
    exact ⟨R, hR, fun S hS => ⟨(hRQ S hS).2, Coda.reachable_rcv_echo_sent (r.reachable k₀) j S v p _
      hj (hRQ S hS).2 (hall S (hRQ S hS).1)⟩⟩
  choose R hRgtt hRmem using hR
  -- Every correct validator eventually holds them.
  have hhold : ∀ i, ¬ nset.is_byz i = true → ∃ n, ∀ k, n ≤ k → ∀ p S, nset.member S (R p) = true →
      Holds (r.at' k) i S (.echo v p (th.ent x p)) := by
    intro i hi
    obtain ⟨n, hn⟩ := exists_common_eventually (α := proposer × node)
      (fun ps => nset.member ps.2 (R ps.1) = true)
      (fun ps k => Holds (r.at' k) i ps.2 (.echo v ps.1 (th.ent x ps.1)))
      (fun ps hps => hs.deliver (hRmem ps.1 ps.2 hps).1 hi (hRmem ps.1 ps.2 hps).2 (Or.inr hnx))
    exact ⟨n, fun k hk p S hS => hn (p, S) hS k hk⟩
  -- Every correct validator catches up to `v`, then amplifies the echoes.
  have hecho : ∀ i, ¬ nset.is_byz i = true → ∃ n, ∀ k, n ≤ k → ∀ p,
      Sent (r.at' k) i (.echo v p (th.ent x p)) := by
    intro i hi
    obtain ⟨n₁, hn₁⟩ := hhold i hi
    obtain ⟨j₁, hj₁, -, W₁, hW₁, hvW₁⟩ := settles r hs.adm.eager
      (hs.gst_le_of (le_max_right n₁ N₀)) (t_above hΔ _) (l := .catch_up i v x) trivial hi
      (G := fun st => ∃ W, Entered st i W ∧ vord.le v W) (fun j hj _ => by
        by_cases hG : ∃ W, Entered (r.at' j) i W ∧ vord.le v W
        · exact Or.inl hG
        · right
          obtain ⟨W, hW⟩ := hs.started i hi j (le_trans (le_max_right _ _) hj)
          obtain ⟨C, hC⟩ := inView_exists (r.reachable j) i W hW
          refine (catch_up_enabled_iff _ i v x).mpr ⟨hi, hs.nostop i hi j,
            ⟨C, hC, (vle_or_lt v C).resolve_left (fun h => hG ⟨C, hC.1, h⟩)⟩,
            fun P => ⟨R P, hRgtt P, fun S hS => hn₁ j (le_trans (le_max_left _ _) hj) P S hS⟩⟩)
    have hjN : N₀ ≤ j₁ := le_trans (le_max_right _ _) hj₁
    have hpc : ∀ k, j₁ ≤ k → InPrevOrCurrent (r.at' k) i v := fun k hk => by
      obtain ⟨C, hC⟩ := inView_exists (r.reachable k) i W₁ (entered_run r hW₁ hk)
      have h1 : vord.le v C := vord.le_trans _ _ _ hvW₁ (hC.2 W₁ (entered_run r hW₁ hk))
      rcases veq_or_eq_of_between hnx h1 (hs.top k i C hi hC.1) with rfl | rfl
      · exact ⟨_, hC, Or.inl rfl⟩
      · exact ⟨_, hC, Or.inr hnx⟩
    obtain ⟨n₃, hn₃⟩ := exists_common_eventually (α := proposer) (fun _ => True)
      (fun p k => Sent (r.at' k) i (.echo v p (th.ent x p))) (fun p _ => by
        obtain ⟨j₂, -, -, hsent⟩ := settles r hs.adm.eager (hs.gst_le_of hjN) (t_above hΔ _)
          (l := .amplify i v p (th.ent x p)) trivial hi
          (G := fun st => Sent st i (.echo v p (th.ent x p))) (fun j hj _ => by
            by_cases hG : Sent (r.at' j) i (.echo v p (th.ent x p))
            · exact Or.inl hG
            · exact Or.inr ((amplify_enabled_iff _ i v p _).mpr ⟨hi, hs.nostop i hi j, hpc j hj,
                ⟨R p, hRgtt p, fun S hS =>
                  hn₁ j (le_trans (le_max_left _ _) (le_trans hj₁ hj)) p S hS⟩, hG⟩))
        exact ⟨j₂, fun k hk => sent_run r hsent hk⟩)
    exact ⟨n₃, fun k hk p => hn₃ p trivial k hk⟩
  -- The amplified echoes reach every correct validator, which enters `V`.
  intro i hi
  obtain ⟨n₄, hn₄⟩ := exists_common_eventually (α := node × proposer)
    (fun sp => ¬ nset.is_byz sp.1 = true)
    (fun sp k => Holds (r.at' k) i sp.1 (.echo v sp.2 (th.ent x sp.2))) (fun sp hsp => by
      obtain ⟨n, hn⟩ := hecho sp.1 hsp
      exact hs.deliver hsp hi (hn n le_rfl sp.2) (Or.inr hnx))
  obtain ⟨j₃, -, -, hE⟩ := settles r hs.adm.eager (hs.gst_le_of (le_max_right n₄ N₀))
    (t_above hΔ _) (l := .enter_next i v V x) trivial hi (G := fun st => Entered st i V)
    (fun j hj _ => by
      by_cases hG : Entered (r.at' j) i V
      · exact Or.inl hG
      · right
        obtain ⟨W, hW⟩ := hs.started i hi j (le_trans (le_max_right _ _) hj)
        obtain ⟨C, hC⟩ := inView_exists (r.reachable j) i W hW
        have hCV : vord.lt C V := vlt_of_le_of_ne (hs.top j i C hi hC.1) (fun h => hG (h ▸ hC.1))
        exact (enter_next_enabled_iff _ i v V x).mpr ⟨hi, hs.nostop i hi j,
          ⟨C, hC, vle_of_lt_next hnx hCV⟩, hnx, fun P => ⟨hhq.honestQuorum,
            hhq.honestQuorum_supermajority, fun S hS => hn₄ (S, P) (hhq.honestQuorum_correct S hS) j
              (le_trans (le_max_left _ _) hj)⟩⟩)
  exact ⟨j₃, fun k hk => entered_run r hE hk⟩

/-- **Step 2 of Claim 13 (`clm:coda:all_enter`)**: every correct validator
eventually has its timer of `V` expired and has broadcast a `VOTE2` of
`V`. -/
theorem stuck_vote2 [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀) :
    ∀ i, ¬ nset.is_byz i = true → ∃ n, ∀ k, n ≤ k →
      SentVote2 (r.at' k) i V ∧ TimerExpired (r.at' k) i V := by
  intro i hi
  obtain ⟨n₁, hn₁⟩ := stuck_in_view hΔ hs i hi
  obtain ⟨e, -, he⟩ := exists_entersAt r (hn₁ n₁ le_rfl)
  obtain ⟨n₂, ht⟩ := timer_expires r hs.adm.punctual hi he
  obtain ⟨g, hg⟩ := guard_exists (r.reachable n₁) i V (hn₁ n₁ le_rfl)
  obtain ⟨j, hj, -, hv⟩ := settles r hs.adm.eager (hs.gst_le_of (le_max_right (max n₁ n₂) N₀))
    (t_above hΔ _) (l := .timeout i V g) trivial hi (G := fun st => SentVote2 st i V)
    (fun j hj _ => by
      by_cases hG : SentVote2 (r.at' j) i V
      · exact Or.inl hG
      · have h1 : n₁ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
        have h2 : n₂ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
        exact Or.inr ((timeout_enabled_iff _ i V g).mpr ⟨hi, hs.nostop i hi j,
          hs.inView hi (hn₁ j h1), timer_run r ht h2, hG, guard_run r hg h1⟩))
  refine ⟨j, fun k hk => ⟨sentVote2_run r hv hk, timer_run r ht ?_⟩⟩
  exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj) hk

/-- **Step 2 of Claim 13 (`clm:coda:all_enter`), acceptance**: every correct
validator eventually accepts the `VOTE2` of `V` of every correct validator,
and keeps it accepted. -/
theorem stuck_accept [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀) :
    ∀ i s, ¬ nset.is_byz i = true → ¬ nset.is_byz s = true → ∃ n, ∀ k, n ≤ k →
      (∃ x g, Sent (r.at' k) s (.vote2Lock V x g) ∧ AccLock (r.at' k) i s V x g) ∨
        (∃ g, Sent (r.at' k) s (.vote2None V g) ∧ AccNone (r.at' k) i s V g) := by
  intro i s hi hsc
  obtain ⟨n₁, hn₁⟩ := stuck_vote2 hΔ hs s hsc
  rcases (hn₁ n₁ le_rfl).1 with ⟨x, g, hx⟩ | ⟨g, hg⟩
  · obtain ⟨R, hR, hRm⟩ := lock_vote1_third r hsc hx
    obtain ⟨n₂, hn₂⟩ := hs.deliver hsc hi hx (Or.inl rfl)
    obtain ⟨n₃, hn₃⟩ := exists_common_eventually (α := node) (fun S => nset.member S R = true)
      (fun S k => Holds (r.at' k) i S (.vote1 V x))
      (fun S hS => hs.deliver (hRm S hS).1 hi (hRm S hS).2 (Or.inl rfl))
    have hbase : ∀ j, max (max n₁ n₂) (max n₃ N₀) ≤ j → n₁ ≤ j ∧ n₂ ≤ j ∧ n₃ ≤ j ∧ N₀ ≤ j :=
      fun j hj => ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨j, hj, -, hG⟩ := settles r hs.adm.eager (hs.gst_le_of (hbase _ le_rfl).2.2.2)
      (t_above hΔ _) (l := .accept_lock i s V x g) trivial hi
      (G := fun st => (∃ X G, AccLock st i s V X G) ∨ (∃ G, AccNone st i s V G)) (fun j hj _ => by
        by_cases hG : (∃ X G, AccLock (r.at' j) i s V X G) ∨ (∃ G, AccNone (r.at' j) i s V G)
        · exact Or.inl hG
        · have hG' := not_or.mp hG
          obtain ⟨-, h2, h3, h4⟩ := hbase j hj
          exact Or.inr ((accept_lock_enabled_iff _ i s V x g).mpr ⟨hi, hs.nostop i hi j,
            hs.keeps hi h4, hn₂ j h2, ⟨fun X G h => hG'.1 ⟨X, G, h⟩, fun G h => hG'.2 ⟨G, h⟩⟩,
            ⟨R, hR, fun S hS => hn₃ S hS j h3⟩⟩))
    obtain ⟨h1, -, -, h4⟩ := hbase j hj
    have hxj := sent_run r hx h1
    have hacc : AccLock (r.at' j) i s V x g := by
      rcases hG with ⟨X, G, hXG⟩ | ⟨G, hG⟩
      · obtain ⟨rfl, rfl⟩ := (Coda.reachable_one_vote2 (r.reachable j) s V X x G g hsc).1
          (accLock_sent (r.reachable j) hi hsc hXG) hxj
        exact hXG
      · exact absurd (accNone_sent (r.reachable j) hi hsc hG)
          ((Coda.reachable_one_vote2 (r.reachable j) s V x x g G hsc).2.2 hxj)
    exact ⟨j, fun k hk => Or.inl ⟨x, g, sent_run r hxj hk,
      accLock_run r hs.adm.noCrash hi (hs.gst_le_of h4) hacc hk⟩⟩
  · obtain ⟨n₂, hn₂⟩ := hs.deliver hsc hi hg (Or.inl rfl)
    have hbase : ∀ j, max (max n₁ n₂) N₀ ≤ j → n₁ ≤ j ∧ n₂ ≤ j ∧ N₀ ≤ j :=
      fun j hj => ⟨by omega, by omega, by omega⟩
    obtain ⟨j, hj, -, hG⟩ := settles r hs.adm.eager (hs.gst_le_of (hbase _ le_rfl).2.2)
      (t_above hΔ _) (l := .accept_none i s V g) trivial hi
      (G := fun st => (∃ X G, AccLock st i s V X G) ∨ (∃ G, AccNone st i s V G)) (fun j hj _ => by
        by_cases hG : (∃ X G, AccLock (r.at' j) i s V X G) ∨ (∃ G, AccNone (r.at' j) i s V G)
        · exact Or.inl hG
        · have hG' := not_or.mp hG
          obtain ⟨-, h2, h3⟩ := hbase j hj
          exact Or.inr ((accept_none_enabled_iff _ i s V g).mpr ⟨hi, hs.nostop i hi j,
            hs.keeps hi h3, hn₂ j h2, ⟨fun X G h => hG'.1 ⟨X, G, h⟩, fun G h => hG'.2 ⟨G, h⟩⟩⟩))
    obtain ⟨h1, -, h3⟩ := hbase j hj
    have hgj := sent_run r hg h1
    have hacc : AccNone (r.at' j) i s V g := by
      rcases hG with ⟨X, G, hXG⟩ | ⟨G, hG⟩
      · exact absurd hgj ((Coda.reachable_one_vote2 (r.reachable j) s V X X G g hsc).2.2
          (accLock_sent (r.reachable j) hi hsc hXG))
      · obtain rfl := (Coda.reachable_one_vote2 (r.reachable j) s V g g G g hsc).2.1
          (accNone_sent (r.reachable j) hi hsc hG) hgj
        exact hG
    exact ⟨j, fun k hk => Or.inr ⟨g, sent_run r hgj hk,
      accNone_run r hs.adm.noCrash hi (hs.gst_le_of h3) hacc hk⟩⟩

/-- **Step 3 of Claim 13 (`clm:coda:all_enter`)**: all correct validators
eventually echo, for every proposer, one common entry `w p` in `V`. -/
theorem stuck_echo [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀) :
    ∃ w : proposer → entry, ∀ i, ¬ nset.is_byz i = true → ∃ n, ∀ k, n ≤ k → ∀ p,
      Sent (r.at' k) i (.echo V p (w p)) := by
  -- A common index from which every correct validator is in `V` with its
  -- timer expired, has sent its `VOTE2`, and has accepted every correct `VOTE2`.
  obtain ⟨Na, hNa⟩ := exists_common_eventually (α := node) (fun i => ¬ nset.is_byz i = true)
    (fun i k => Entered (r.at' k) i V) (stuck_in_view hΔ hs)
  obtain ⟨Nb, hNb⟩ := exists_common_eventually (α := node) (fun i => ¬ nset.is_byz i = true)
    (fun i k => SentVote2 (r.at' k) i V ∧ TimerExpired (r.at' k) i V) (stuck_vote2 hΔ hs)
  obtain ⟨Nc, hNc⟩ := exists_common_eventually (α := node × node)
    (fun is => ¬ nset.is_byz is.1 = true ∧ ¬ nset.is_byz is.2 = true)
    (fun is k => (∃ x g, Sent (r.at' k) is.2 (.vote2Lock V x g) ∧ AccLock (r.at' k) is.1 is.2 V x g) ∨
      (∃ g, Sent (r.at' k) is.2 (.vote2None V g) ∧ AccNone (r.at' k) is.1 is.2 V g))
    (fun is h => stuck_accept hΔ hs is.1 is.2 h.1 h.2)
  set N₁ := max (max Na Nb) (max Nc N₀) with hN₁
  have hle : ∀ k, N₁ ≤ k → Na ≤ k ∧ Nb ≤ k ∧ Nc ≤ k ∧ N₀ ≤ k :=
    fun k hk => ⟨by omega, by omega, by omega, by omega⟩
  have hin : ∀ i k, ¬ nset.is_byz i = true → N₁ ≤ k → InView (r.at' k) i V := fun i k hi hk =>
    hs.inView hi (hNa i hi k (hle k hk).1)
  have htm : ∀ i k, ¬ nset.is_byz i = true → N₁ ≤ k → TimerExpired (r.at' k) i V := fun i k hi hk =>
    (hNb i hi k (hle k hk).2.1).2
  have hacc : ∀ i s k, ¬ nset.is_byz i = true → ¬ nset.is_byz s = true → N₁ ≤ k →
      (∃ x g, Sent (r.at' k) s (.vote2Lock V x g) ∧ AccLock (r.at' k) i s V x g) ∨
        (∃ g, Sent (r.at' k) s (.vote2None V g) ∧ AccNone (r.at' k) i s V g) :=
    fun i s k hi hsc hk => hNc (i, s) ⟨hi, hsc⟩ k (hle k hk).2.2.1
  obtain ⟨w, hw⟩ := echo_common hs.adm.eager (hs.gst_le_of (hle N₁ le_rfl).2.2.2) (t_above hΔ _)
    (fun i k hi hk _ => hs.nostop i hi k) (fun i k hi hk _ => hin i k hi hk)
    (fun i k hi hk _ => htm i k hi hk) (fun i hi => (hNb i hi N₁ (hle N₁ le_rfl).2.1).1)
    (fun i s k hi hsc hk _ => hacc i s k hi hsc hk)
  exact ⟨w, fun i hi => (hw i hi).imp fun _ h => h.2.2⟩

/-- **The contradiction of Claim 13 (`clm:coda:all_enter`)**: the common
echoes reach a correct validator, which enters the view above `V`. -/
theorem stuck_false [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    (hΔ : 0 < Δ) (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    {r : TCodaRun th time} {V : view} {N₀ : Nat} (hs : Stuck Δ r V N₀) : False := by
  obtain ⟨w, hw⟩ := stuck_echo hΔ hs
  obtain ⟨x, hx⟩ := hmb w
  obtain ⟨U, hU⟩ := hsucc V
  obtain ⟨i, -, hi⟩ := correct_of_supermajority hhq.honestQuorum_supermajority
  obtain ⟨n, hn⟩ := exists_common_eventually (α := node × proposer)
    (fun sp => ¬ nset.is_byz sp.1 = true)
    (fun sp k => Holds (r.at' k) i sp.1 (.echo V sp.2 (w sp.2))) (fun sp hsp => by
      obtain ⟨n, hn⟩ := hw sp.1 hsp
      exact hs.deliver hsp hi (hn n le_rfl sp.2) (Or.inl rfl))
  obtain ⟨j, -, -, hE⟩ := settles r hs.adm.eager (hs.gst_le_of (le_max_right n N₀))
    (t_above hΔ _) (l := .enter_next i V U x) trivial hi (G := fun st => Entered st i U)
    (fun j hj _ => by
      by_cases hG : Entered (r.at' j) i U
      · exact Or.inl hG
      · right
        obtain ⟨W, hW⟩ := hs.started i hi j (le_trans (le_max_right _ _) hj)
        obtain ⟨C, hC⟩ := inView_exists (r.reachable j) i W hW
        exact (enter_next_enabled_iff _ i V U x).mpr ⟨hi, hs.nostop i hi j,
          ⟨C, hC, hs.top j i C hi hC.1⟩, hU, fun P => ⟨hhq.honestQuorum,
            hhq.honestQuorum_supermajority, fun S hS => by
              rw [hx P]
              exact hn (S, P) (hhq.honestQuorum_correct S hS) j (le_trans (le_max_left _ _) hj)⟩⟩)
  exact vnot_le_of_lt (vlt_of_next hU) (hs.top j i U hi hE)

end Stuck

/-- **Claim 13 (`clm:coda:all_enter`)**: in an admissible run in which every
correct validator eventually starts and none stops, every view of the chain
is eventually entered by a correct validator. -/
theorem all_enter [Fintype node] [Fintype proposer] [hhq : ByzNodeSetHonestQuorum node nodeset nset]
    [AddCommMonoid time] [IsOrderedCancelAddMonoid time] {Δ : time} (hΔ : 0 < Δ)
    (hmb : EntryVectorsAreMetaBlocks th) (hsucc : ViewsHaveSuccessors view)
    {r : TCodaRun th time} (adm : Admissible Δ r)
    (hstart : ∀ i, ¬ nset.is_byz i = true → ∃ n, Started (r.at' n) i)
    (hnostop : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i) :
    ∀ k, ∃ n j, ¬ nset.is_byz j = true ∧ Entered (r.at' n) j (vchain hsucc k) := by
  -- From some index at or after GST on, every correct validator has started.
  obtain ⟨N₁, hN₁⟩ := exists_common_eventually (α := node) (fun i => ¬ nset.is_byz i = true)
    (fun i k => Started (r.at' k) i) (fun i hi => by
      obtain ⟨n, W, hW⟩ := hstart i hi
      exact ⟨n, fun k hk => ⟨W, entered_run r hW hk⟩⟩)
  obtain ⟨N₂, hN₂⟩ := r.clk_unbounded r.gst
  have hN : r.gst ≤ r.clk (max N₁ N₂) := le_trans hN₂ (r.clk_le_of_le (le_max_right _ _))
  intro k
  induction k with
  | zero =>
    obtain ⟨S, -, hS⟩ := correct_of_supermajority hhq.honestQuorum_supermajority
    obtain ⟨n, W, hW⟩ := hstart S hS
    obtain ⟨j, hj, h⟩ := entered_down (r.reachable n) S vord.zero W hS hW (zero_vle W)
    exact ⟨n, j, hj, h⟩
  | succ k ih =>
    by_contra hne
    push Not at hne
    refine stuck_false hΔ hmb hsucc (V := vchain hsucc k) (N₀ := max N₁ N₂)
      ⟨adm, hnostop, ih, fun n j W hj hW => ?_, hN, fun i hi k hk =>
        hN₁ i hi k (le_trans (le_max_left _ _) hk)⟩
    by_contra hlt
    have hgt := (vle_or_lt W (vchain hsucc k)).resolve_left hlt
    obtain ⟨j', hj', h'⟩ := entered_down (r.reachable n) j _ W hj hW
      (vnext_le (vchain_next hsucc k) hgt)
    exact hne n j' hj' h'

end ViewChange

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.lock_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.lock_agree

/--
info: 'Coda.stuck_echo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.stuck_echo

/--
info: 'Coda.all_enter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.all_enter
