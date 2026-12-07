import QuantumCadence.System.Witness.Coda

/-! # The fallback witness, the composed run

The timed run of the composed system (Quantum Chorus running Coda,
[System.lean](../../System.lean)) in which the fallback path is taken: the
states as closed formulas in the index (`st`), one lemma per kind of step,
the labels (`lblAt`), and the run itself
(`System.FallbackWitness.run : System.TimedRun cfg`). The schedule, as a
table, and the end statements are in [Witness.lean](../Witness.lean); the
premises are proven in [Premises.lean](Premises.lean). Coda's column of the
state is `cst` from [Coda.lean](Coda.lean).

A record of Quantum Chorus is present at index `n` exactly when the step that
sets it comes before `n`, and that step is `c + i` (or `c + 3i + s` for a
receipt by `i` from `s`) for a constant `c` per record; so each transition is
linear arithmetic over the index, and each step lemma unfolds the transition
and closes it with `grind` or `omega`. -/

namespace System.FallbackWitness

open QuantumCadence
open scoped QuantumCadence.Timed

attribute [local instance] witnessQuorums witnessCounting natViewOrder
attribute [local instance high] Pi.instInhabited

/-- A state of the composed system at `cfg`. -/
abbrev S := System.State (Fin 4) (ByzNSet 4) Unit Unit ℕ ℕ
/-- A label of the composed system at `cfg`. -/
abbrev L := QChorus.Label (Fin 4) (ByzNSet 4) Unit (Val Unit) (VoteVec Unit Unit) (PathVec Unit Unit)
  (Block Unit Unit) (Entry Unit) (FbBlock Unit Unit) ℕ (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ)
/-- The composed system's transition system at `cfg`. -/
noncomputable abbrev sys := System.rts cfg
/-- Quantum Chorus's configuration, as the composed system builds it from
`cfg`. -/
abbrev thW := System.qtheory cfg

/-- Validator 0's vote: it holds the Byzantine proposer's chunk (root `()`). -/
def E1 : VoteVec Unit Unit := fun _ => some ()
/-- The vote of validators 1 and 2, who hold no chunk: `⊥`. -/
def E0 : VoteVec Unit Unit := fun _ => none
/-- Every correct validator's path vote: a fallback entry `⊥`. -/
def F0 : PathVec Unit Unit := fun _ => (false, none)
/-- The meta-block every correct validator finalizes: `⊥` for the one
proposer. -/
def Xb : Block Unit Unit := fun _ => none
/-- The clean set every correct validator fixes: the three correct
validators. -/
def Q3 : ByzNSet 4 := ⟨[0, 1, 2], by decide⟩

/-- `E1`'s entry. -/
theorem E1_apply (p : Unit) : E1 p = some () := rfl
/-- `E0`'s entry. -/
theorem E0_apply (p : Unit) : E0 p = none := rfl
/-- `F0`'s entry. -/
theorem F0_apply (p : Unit) : F0 p = (false, none) := rfl
/-- `Xb`'s entry. -/
theorem Xb_apply (p : Unit) : Xb p = none := rfl

open Classical in
/-- **The composed state at index `n`**: a closed formula in `n`, the steps'
indices as in the table of [Witness.lean](../Witness.lean); Coda's part is
`cst n`. -/
noncomputable def st (n : Nat) : S where
  msg_chunk _ _ _ := false
  msg_vote s e := decide ((s.val = 0 ∧ e = E1 ∧ 4 < n) ∨ (1 ≤ s.val ∧ s.val < 3 ∧ e = E0 ∧ 5 + s.val < n))
  msg_pathvote s f := decide (f = F0 ∧ s.val < 3 ∧ 21 + s.val < n)
  msg_finalized s x := decide (x = Xb ∧ s.val < 3 ∧ 85 + s.val < n)
  local_participating i := decide (i.val < 3 ∧ i.val < n)
  local_declined _ := false
  local_halted i := decide (i.val < 3 ∧ 97 + i.val < n)
  rcv_chunk i _ v := decide (i.val = 0 ∧ v = some () ∧ 3 < n)
  rcv_vote i s e := decide (i.val < 3 ∧ ((s.val = 0 ∧ e = E1) ∨ (1 ≤ s.val ∧ s.val < 3 ∧ e = E0)) ∧
    8 + 3 * i.val + s.val < n)
  local_efast _ _ _ := false
  local_efb i _ v := decide (v = none ∧ i.val < 3 ∧ 18 + i.val < n)
  rcv_pathvote i s f := decide (f = F0 ∧ i.val < 3 ∧ s.val < 3 ∧ 24 + 3 * i.val + s.val < n)
  local_fastq _ _ _ := false
  local_accfast _ _ _ _ := false
  local_accfb i s _ v := decide (v = none ∧ i.val < 3 ∧ s.val < 3 ∧ 33 + 3 * i.val + s.val < n)
  local_clean i _ q := decide (q = Q3 ∧ i.val < 3 ∧ 42 + i.val < n)
  local_adopted i _ v := decide (v = none ∧ i.val < 3 ∧ 46 + i.val < n)
  local_input i := decide (i.val < 3 ∧ 49 + i.val < n)
  rcv_finalized i s x := decide (x = Xb ∧ i.val < 3 ∧ s.val < 3 ∧ 88 + 3 * i.val + s.val < n)
  local_spec _ _ := false
  local_finalized i x := decide (x = Xb ∧ i.val < 3 ∧ 85 + i.val < n)
  now := clkAt n
  fb_st := cst n
  aux_seen i _ s e := decide (i.val < 3 ∧ ((s.val = 0 ∧ e = E1) ∨ (1 ≤ s.val ∧ s.val < 3 ∧ e = E0)) ∧
    18 + i.val < n)
  aux_fastq _ _ := false
  aux_fin_fast _ := false
  aux_fin_fb x := decide (x = Xb ∧ 85 < n)
  aux_avail _ _ := false

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The time order is `ℕ`'s `≤`. -/
theorem tle (a b : ℕ) : TotalOrder.le a b ↔ a ≤ b := Iff.rfl

/-- A strictly sorted list inside a finite set is no longer than the set. -/
theorem len_le_of_sub (a : List (Fin 4)) (ha : a.Pairwise (· < ·)) (T : Finset (Fin 4))
    (h : ∀ z ∈ a, z ∈ T) : a.length ≤ T.card := by
  rw [← List.toFinset_card_of_nodup ha.nodup]
  exact Finset.card_le_card fun z hz => h z (List.mem_toFinset.mp hz)

/-- A strictly sorted list longer than a set has a member outside it. -/
theorem exists_mem_not (a : List (Fin 4)) (ha : a.Pairwise (· < ·)) (T : Finset (Fin 4))
    (hl : T.card < a.length) : ∃ z ∈ a, z ∉ T := by
  by_contra hc
  push Not at hc
  exact absurd (len_le_of_sub a ha T hc) (by omega)

/-- Coda's state is constant across the stretches where it stutters. -/
theorem cst_eq_range {a b : Nat} (h : (a ≤ 49 ∧ b ≤ 49) ∨ (85 ≤ a ∧ a ≤ 97 ∧ 85 ≤ b ∧ b ≤ 97) ∨
    (100 ≤ a ∧ a ≤ 101 ∧ 100 ≤ b ∧ b ≤ 101) ∨ (104 ≤ a ∧ 104 ≤ b)) : cst a = cst b := by
  simp only [cst, Coda.State.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> (repeat (apply funext; intro)) <;> simp only [decide_eq_decide] <;> grind

/-- Unfold a transition of the composed system at `st` and simplify the
field representation. -/
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thW, System.qtheory, cfg, QChorus.State.mk.injEq,
      E1_apply, E0_apply, F0_apply, Xb_apply, System.good, byz_w, member_w,
      supermajority_w, gtt_w, clkAt, tle, Q3, -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

/-- Close a quorum goal with the quorum `{0, 1, 2}`. -/
local macro "wquorum" : tactic =>
  `(tactic| (
    refine ⟨[0, 1, 2], by decide, by decide, ?_⟩
    intro S hS
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
    rcases hS with rfl | rfl | rfl
    all_goals (try simp only [exists_or, exists_eq_right, exists_eq_right', and_true, true_and,
      exists_and_left, exists_eq, exists_const])
    all_goals (first | omega | grind)))

/-- Close one conjunct of an unfolded transition. -/
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (apply cst_eq_range; omega)
      | wquorum))

/-- Close every conjunct of an unfolded transition. -/
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

/-! ## The steps -/

/-- Correct `i` starts participating at index `i`. -/
theorem step_participate (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = i.val) :
    sys.tr thW (st n) (.participate i) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Validator 0 receives the Byzantine proposer's chunk at index 3. -/
theorem step_recv_chunk (n : Nat) (h : n = 3) :
    sys.tr thW (st n) (.recv_chunk 0 () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Validator 0, holding every chunk, votes `E1` at index 4, clock 0. -/
theorem step_vote0 (n : Nat) (h : n = 4) :
    sys.tr thW (st n) (.vote 0 E1) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- At `D + Δ`, correct `i` computes the fallback entry `⊥` at `18 + i`: no
supermajority of its votes agrees, and no root has `f + 1` of them. -/
theorem step_entry_fb_bot (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 18 + i.val) :
    sys.tr thW (st n) (.entry_fb_bot i ()) (st (n + 1)) := by
  subst h; wexpose
  and_intros
  all_goals try wclose1
  · intro a ha x hl
    rcases x with _ | ⟨⟨⟩⟩
    · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {1, 2} (by simp; omega)
      refine ⟨z, hz, fun e _ hv _ heq => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hzT
      rcases hv with ⟨h0, rfl⟩ | ⟨h1, h2, rfl⟩
      · simp [E1_apply] at heq
      · omega
    · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {0} (by simp; omega)
      refine ⟨z, hz, fun e _ hv _ heq => ?_⟩
      simp only [Finset.mem_singleton, Fin.ext_iff] at hzT
      rcases hv with ⟨h0, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact hzT h0
      · simp [E0_apply] at heq
  · left
    intro a ha x hl hx
    rcases x with _ | ⟨⟨⟩⟩
    · exact absurd rfl hx
    · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {0} (by simp; omega)
      refine ⟨z, hz, fun e _ hv _ heq => ?_⟩
      simp only [Finset.mem_singleton, Fin.ext_iff] at hzT
      rcases hv with ⟨h0, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact hzT h0
      · simp [E0_apply] at heq



/-- The vote of correct `s`: `E1` for validator 0, `E0` otherwise. -/
def voteOf (s : Fin 4) : VoteVec Unit Unit := if s.val = 0 then E1 else E0

/-- At `D`, validators 1 and 2 vote `E0` at `5 + i`. -/
theorem step_vote12 (n : Nat) (i : Fin 4) (h1 : 1 ≤ i.val) (hi : i.val < 3) (h : n = 5 + i.val) :
    sys.tr thW (st n) (.vote i E0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Correct `i` receives correct `s`'s vote at `8 + 3i + s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 8 + 3 * i.val + s.val) :
    sys.tr thW (st n) (.recv_vote i s (voteOf s)) (st (n + 1)) := by
  unfold voteOf; split_ifs <;> subst h <;> wexpose <;> wclose

/-- Correct `i` sends its path vote `F0` at `21 + i`. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 21 + i.val) :
    sys.tr thW (st n) (.pathvote i F0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Correct `i` receives correct `s`'s path vote at `24 + 3i + s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 24 + 3 * i.val + s.val) :
    sys.tr thW (st n) (.recv_pathvote i s F0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Correct `i` accepts `s`'s fallback entry at `33 + 3i + s`. -/
theorem step_accept_fb (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 33 + 3 * i.val + s.val) :
    sys.tr thW (st n) (.accept_fb i s () none) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Correct `i` fixes the clean set `Q3` at `42 + i`. -/
theorem step_fix_clean (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 42 + i.val) :
    sys.tr thW (st n) (.fix_clean i () Q3) (st (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals wclose1

/-- At `D + 2Δ`, correct `i` adopts `⊥` at `46 + i`. -/
theorem step_adopt (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 46 + i.val) :
    sys.tr thW (st n) (.adopt_fb_bot i ()) (st (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals try wclose1
  intro a ha x hl hx
  obtain ⟨z, hz, -⟩ := exists_mem_not a ha ∅ (by simp; omega)
  exact ⟨z, hz, fun _ h => absurd h hx⟩

/-- Correct `i` inputs `A` to Coda at `49 + i`. -/
theorem step_fb_input (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 49 + i.val) :
    sys.tr thW (st n) (.fb_input i A) (st (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals try wclose1
  · exact fun _ => ⟨hi, rfl⟩
  · exact c_start _ i hi rfl

/-- Coda's own steps, at 52–84 (its view `0`) and 101–103 (the timer
expiries). -/
theorem step_fb (n : Nat) (h : (52 ≤ n ∧ n < 85) ∨ (101 ≤ n ∧ n < 104)) :
    sys.tr thW (st n) (.fb_step (cst (n + 1))) (st (n + 1)) := by
  wexpose; and_intros
  all_goals try wclose1
  refine ⟨codaLbl n, ?_, coda_steps n⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases (show n < 61 ∨ (61 ≤ n ∧ n < 64) ∨ (64 ≤ n ∧ n < 73) ∨ (73 ≤ n ∧ n < 82) ∨ 82 ≤ n by omega)
      with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3
    · rw [codaLbl_recv_vote1 h1 h3]; simp [Coda.Label.isInput]
    · rw [codaLbl_lock h3 h4]; simp [Coda.Label.isInput]
    · rw [codaLbl_recv_vote2 h3 h4]; simp [Coda.Label.isInput]
    · rw [codaLbl_accept h3 h4]; simp [Coda.Label.isInput]
    · rw [codaLbl_decide h3 h2]; simp [Coda.Label.isInput]
  · rw [codaLbl_expire h1 h2]; simp [Coda.Label.isInput]

/-- Correct `i` finalizes `Xb` from Coda's decision `A` at `85 + i`. -/
theorem step_fallback_finalize (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 85 + i.val) :
    sys.tr thW (st n) (.fallback_finalize i A Xb) (st (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals try wclose1
  · show Coda.Decided (cst (85 + i.val)) i A
    simp +unfoldPartialApp [Coda.Decided, Veil.FieldRepresentation.get, cst]
    omega
  · exact fun _ => Or.inl rfl

/-- Correct `i` receives correct `s`'s `Finalized` message at
`88 + 3i + s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 88 + 3 * i.val + s.val) :
    sys.tr thW (st n) (.recv_finalized i s Xb) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Correct `i` halts at `97 + i`, stopping Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 97 + i.val) :
    sys.tr thW (st n) (.halt i Xb) (st (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals try wclose1
  rw [if_neg (by omega)]
  refine ⟨c_stop _ i hi rfl, ?_⟩
  wclose

/-- The clock moves at indices 5, 17, 45, 100 and from 104 on. -/
theorem step_tick (n : Nat) (h : n = 5 ∨ n = 17 ∨ n = 45 ∨ n = 100 ∨ 104 ≤ n) :
    sys.tr thW (st n) (.tick (clkAt (n + 1))) (st (n + 1)) := by
  wexpose; wclose

/-! ## The labels and the run -/

/-- **The label at index `n`**. -/
noncomputable def lblAt (n : Nat) : L :=
  if h : n < 3 then .participate ⟨n, by omega⟩
  else if n < 4 then .recv_chunk 0 () (some ())
  else if n < 5 then .vote 0 E1
  else if n < 6 then .tick 1
  else if h : n < 8 then .vote ⟨n - 5, by omega⟩ E0
  else if h : n < 17 then .recv_vote ⟨(n - 8) / 3, by omega⟩ ⟨(n - 8) % 3, by omega⟩ (voteOf ⟨(n - 8) % 3, by omega⟩)
  else if n < 18 then .tick 2
  else if h : n < 21 then .entry_fb_bot ⟨n - 18, by omega⟩ ()
  else if h : n < 24 then .pathvote ⟨n - 21, by omega⟩ F0
  else if h : n < 33 then .recv_pathvote ⟨(n - 24) / 3, by omega⟩ ⟨(n - 24) % 3, by omega⟩ F0
  else if h : n < 42 then .accept_fb ⟨(n - 33) / 3, by omega⟩ ⟨(n - 33) % 3, by omega⟩ () none
  else if h : n < 45 then .fix_clean ⟨n - 42, by omega⟩ () Q3
  else if n < 46 then .tick 3
  else if h : n < 49 then .adopt_fb_bot ⟨n - 46, by omega⟩ ()
  else if h : n < 52 then .fb_input ⟨n - 49, by omega⟩ A
  else if n < 85 then .fb_step (cst (n + 1))
  else if h : n < 88 then .fallback_finalize ⟨n - 85, by omega⟩ A Xb
  else if h : n < 97 then .recv_finalized ⟨(n - 88) / 3, by omega⟩ ⟨(n - 88) % 3, by omega⟩ Xb
  else if h : n < 100 then .halt ⟨n - 97, by omega⟩ Xb
  else if n < 101 then .tick 8
  else if n < 104 then .fb_step (cst (n + 1))
  else .tick (n - 95)

/-- The participations, 0–2. -/
theorem lblAt_participate {n : Nat} (h2 : n < 3) :
    lblAt n = .participate ⟨n, by omega⟩ := by
  rw [lblAt, dif_pos h2]

/-- The chunk receipt, 3. -/
theorem lblAt_recv_chunk {n : Nat} (h1 : 3 ≤ n) (h2 : n < 4) :
    lblAt n = .recv_chunk 0 () (some ()) := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_pos h2]

/-- Validator 0's vote, 4. -/
theorem lblAt_vote0 {n : Nat} (h1 : 4 ≤ n) (h2 : n < 5) :
    lblAt n = .vote 0 E1 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_pos h2]

/-- The clock step to 1, at 5. -/
theorem lblAt_tick1 {n : Nat} (h1 : 5 ≤ n) (h2 : n < 6) :
    lblAt n = .tick 1 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_pos h2]

/-- The votes at `D`, 6–7. -/
theorem lblAt_vote12 {n : Nat} (h1 : 6 ≤ n) (h2 : n < 8) :
    lblAt n = .vote ⟨n - 5, by omega⟩ E0 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_pos h2]

/-- The vote receipts, 8–16. -/
theorem lblAt_recv_vote {n : Nat} (h1 : 8 ≤ n) (h2 : n < 17) :
    lblAt n = .recv_vote ⟨(n - 8) / 3, by omega⟩ ⟨(n - 8) % 3, by omega⟩ (voteOf ⟨(n - 8) % 3, by omega⟩) := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_pos h2]

/-- The clock step to 2, at 17. -/
theorem lblAt_tick2 {n : Nat} (h1 : 17 ≤ n) (h2 : n < 18) :
    lblAt n = .tick 2 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_pos h2]

/-- The fallback entries, 18–20. -/
theorem lblAt_entry {n : Nat} (h1 : 18 ≤ n) (h2 : n < 21) :
    lblAt n = .entry_fb_bot ⟨n - 18, by omega⟩ () := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega), dif_pos h2]

/-- The path votes, 21–23. -/
theorem lblAt_pathvote {n : Nat} (h1 : 21 ≤ n) (h2 : n < 24) :
    lblAt n = .pathvote ⟨n - 21, by omega⟩ F0 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_pos h2]

/-- The path-vote receipts, 24–32. -/
theorem lblAt_recv_pathvote {n : Nat} (h1 : 24 ≤ n) (h2 : n < 33) :
    lblAt n = .recv_pathvote ⟨(n - 24) / 3, by omega⟩ ⟨(n - 24) % 3, by omega⟩ F0 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega), dif_pos h2]

/-- The acceptances, 33–41. -/
theorem lblAt_accept {n : Nat} (h1 : 33 ≤ n) (h2 : n < 42) :
    lblAt n = .accept_fb ⟨(n - 33) / 3, by omega⟩ ⟨(n - 33) % 3, by omega⟩ () none := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_pos h2]

/-- The clean sets, 42–44. -/
theorem lblAt_clean {n : Nat} (h1 : 42 ≤ n) (h2 : n < 45) :
    lblAt n = .fix_clean ⟨n - 42, by omega⟩ () Q3 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega), dif_pos h2]

/-- The clock step to 3, at 45. -/
theorem lblAt_tick3 {n : Nat} (h1 : 45 ≤ n) (h2 : n < 46) :
    lblAt n = .tick 3 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_pos h2]

/-- The adoptions, 46–48. -/
theorem lblAt_adopt {n : Nat} (h1 : 46 ≤ n) (h2 : n < 49) :
    lblAt n = .adopt_fb_bot ⟨n - 46, by omega⟩ () := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega), dif_pos h2]

/-- The inputs to Coda, 49–51. -/
theorem lblAt_input {n : Nat} (h1 : 49 ≤ n) (h2 : n < 52) :
    lblAt n = .fb_input ⟨n - 49, by omega⟩ A := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_pos h2]

/-- Coda's view, 52–84. -/
theorem lblAt_coda {n : Nat} (h1 : 52 ≤ n) (h2 : n < 85) :
    lblAt n = .fb_step (cst (n + 1)) := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega), if_pos h2]

/-- The fallback finalizations, 85–87. -/
theorem lblAt_finalize {n : Nat} (h1 : 85 ≤ n) (h2 : n < 88) :
    lblAt n = .fallback_finalize ⟨n - 85, by omega⟩ A Xb := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    if_neg (show ¬ n < 85 by omega), dif_pos h2]

/-- The `Finalized` receipts, 88–96. -/
theorem lblAt_recv_finalized {n : Nat} (h1 : 88 ≤ n) (h2 : n < 97) :
    lblAt n = .recv_finalized ⟨(n - 88) / 3, by omega⟩ ⟨(n - 88) % 3, by omega⟩ Xb := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    if_neg (show ¬ n < 85 by omega), dif_neg (show ¬ n < 88 by omega), dif_pos h2]

/-- The halts, 97–99. -/
theorem lblAt_halt {n : Nat} (h1 : 97 ≤ n) (h2 : n < 100) :
    lblAt n = .halt ⟨n - 97, by omega⟩ Xb := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    if_neg (show ¬ n < 85 by omega), dif_neg (show ¬ n < 88 by omega),
    dif_neg (show ¬ n < 97 by omega), dif_pos h2]

/-- The clock step to 8, at 100. -/
theorem lblAt_tick8 {n : Nat} (h1 : 100 ≤ n) (h2 : n < 101) :
    lblAt n = .tick 8 := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    if_neg (show ¬ n < 85 by omega), dif_neg (show ¬ n < 88 by omega),
    dif_neg (show ¬ n < 97 by omega), dif_neg (show ¬ n < 100 by omega), if_pos h2]

/-- Coda's timer expiries, 101–103. -/
theorem lblAt_expire {n : Nat} (h1 : 101 ≤ n) (h2 : n < 104) :
    lblAt n = .fb_step (cst (n + 1)) := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    if_neg (show ¬ n < 85 by omega), dif_neg (show ¬ n < 88 by omega),
    dif_neg (show ¬ n < 97 by omega), dif_neg (show ¬ n < 100 by omega),
    if_neg (show ¬ n < 101 by omega), if_pos h2]

/-- The idle tail, from 104. -/
theorem lblAt_idle {n : Nat} (h1 : 104 ≤ n) :
    lblAt n = .tick (n - 95) := by
  rw [lblAt, dif_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega),
    if_neg (show ¬ n < 5 by omega), if_neg (show ¬ n < 6 by omega), dif_neg (show ¬ n < 8 by omega),
    dif_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    dif_neg (show ¬ n < 21 by omega), dif_neg (show ¬ n < 24 by omega),
    dif_neg (show ¬ n < 33 by omega), dif_neg (show ¬ n < 42 by omega),
    dif_neg (show ¬ n < 45 by omega), if_neg (show ¬ n < 46 by omega),
    dif_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    if_neg (show ¬ n < 85 by omega), dif_neg (show ¬ n < 88 by omega),
    dif_neg (show ¬ n < 97 by omega), dif_neg (show ¬ n < 100 by omega),
    if_neg (show ¬ n < 101 by omega), if_neg (show ¬ n < 104 by omega)]

/-- Discharge an index bound of a step lemma. -/
local macro "widx" : tactic => `(tactic| ((try dsimp only) <;> omega))

/-- In the idle tail the clock is the index less 96. -/
theorem clkAt_tail {m : Nat} (h : 105 ≤ m) : clkAt m = m - 96 := by
  simp only [clkAt]; split_ifs <;> omega

/-- **Every step of the run is a transition of the composed system.** -/
theorem steps (n : Nat) : sys.tr thW (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n < 3 ∨ (3 ≤ n ∧ n < 4) ∨ (4 ≤ n ∧ n < 5) ∨ (5 ≤ n ∧ n < 6) ∨ (6 ≤ n ∧ n < 8) ∨ (8 ≤ n ∧ n < 17) ∨ (17 ≤ n ∧ n < 18) ∨ (18 ≤ n ∧ n < 21) ∨ (21 ≤ n ∧ n < 24) ∨ (24 ≤ n ∧ n < 33) ∨ (33 ≤ n ∧ n < 42) ∨ (42 ≤ n ∧ n < 45) ∨ (45 ≤ n ∧ n < 46) ∨ (46 ≤ n ∧ n < 49) ∨ (49 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 85) ∨ (85 ≤ n ∧ n < 88) ∨ (88 ≤ n ∧ n < 97) ∨ (97 ≤ n ∧ n < 100) ∨ (100 ≤ n ∧ n < 101) ∨ (101 ≤ n ∧ n < 104) ∨ 104 ≤ n by omega)
    with h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · rw [lblAt_participate h2]
    exact step_participate n _ (by widx) (by widx)
  · rw [lblAt_recv_chunk h1 h2]
    exact step_recv_chunk n (by omega)
  · rw [lblAt_vote0 h1 h2]
    exact step_vote0 n (by omega)
  · rw [lblAt_tick1 h1 h2]
    obtain rfl : n = 5 := by omega
    exact step_tick 5 (by omega)
  · rw [lblAt_vote12 h1 h2]
    exact step_vote12 n _ (by widx) (by widx) (by widx)
  · rw [lblAt_recv_vote h1 h2]
    exact step_recv_vote n _ _ (by widx) (by widx) (by widx)
  · rw [lblAt_tick2 h1 h2]
    obtain rfl : n = 17 := by omega
    exact step_tick 17 (by omega)
  · rw [lblAt_entry h1 h2]
    exact step_entry_fb_bot n _ (by widx) (by widx)
  · rw [lblAt_pathvote h1 h2]
    exact step_pathvote n _ (by widx) (by widx)
  · rw [lblAt_recv_pathvote h1 h2]
    exact step_recv_pathvote n _ _ (by widx) (by widx) (by widx)
  · rw [lblAt_accept h1 h2]
    exact step_accept_fb n _ _ (by widx) (by widx) (by widx)
  · rw [lblAt_clean h1 h2]
    exact step_fix_clean n _ (by widx) (by widx)
  · rw [lblAt_tick3 h1 h2]
    obtain rfl : n = 45 := by omega
    exact step_tick 45 (by omega)
  · rw [lblAt_adopt h1 h2]
    exact step_adopt n _ (by widx) (by widx)
  · rw [lblAt_input h1 h2]
    exact step_fb_input n _ (by widx) (by widx)
  · rw [lblAt_coda h1 h2]
    exact step_fb n (by omega)
  · rw [lblAt_finalize h1 h2]
    exact step_fallback_finalize n _ (by widx) (by widx)
  · rw [lblAt_recv_finalized h1 h2]
    exact step_recv_finalized n _ _ (by widx) (by widx) (by widx)
  · rw [lblAt_halt h1 h2]
    exact step_halt n _ (by widx) (by widx)
  · rw [lblAt_tick8 h1 h2]
    obtain rfl : n = 100 := by omega
    exact step_tick 100 (by omega)
  · rw [lblAt_expire h1 h2]
    exact step_fb n (by omega)
  · rw [lblAt_idle h1]
    have := step_tick n (by omega)
    rwa [clkAt_tail (by omega), show n + 1 - 96 = n - 95 by omega] at this

/-- **The run starts in an initial state.** -/
theorem starts : sys.init thW (st 0) := by
  simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thW, System.qtheory, cfg, QChorus.State.mk.injEq,
      cst_zero, clkAt, -Veil.funextEq]

/-- The fallback contract instance the composed system uses: Coda's. -/
@[implicit_reducible]
noncomputable def fbW : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => witnessQuorums.is_byz n) :=
  System.fbOf cfg

attribute [local instance] fbW

/-- **The composed run**: the states `st`, the labels `lblAt`, the clock
`clkAt`, GST 0. -/
noncomputable def run : System.TimedRun cfg where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := starts
  steps := steps
  clk := clkAt
  clk_mono := clkAt_mono
  clk_unbounded t := ⟨t + 105, by simp only [clkAt]; split_ifs <;> omega⟩
  gst := 0

end System.FallbackWitness
