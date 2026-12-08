import QuantumCadence.QChorus.WitnessMixed.Coda

/-! # The mixed witness, the run

The timed run of Quantum Chorus running Coda in the mixed case
([WitnessMixed.lean](../WitnessMixed.lean) has the schedule as a table): the
states as closed formulas in the index (`mst`), one lemma per kind of step,
the labels (`mlbl`), and the run itself (`mrun : System.TimedRun cfg`). The
configuration, the votes, path votes and meta-blocks are those of the
fallback witness ([System/Witness/Run.lean](../../System/Witness/Run.lean));
Coda's column is `System.FallbackWitness.cst`, the clock `mclk`
([Coda.lean](Coda.lean)).

A record of Quantum Chorus is present at index `n` exactly when the step that
sets it comes before `n`; so each transition is linear arithmetic over the
index, and each step lemma unfolds the transition and closes it with `grind`
or `omega`. -/

namespace QChorus.WitnessMixed

open QuantumCadence
open scoped QuantumCadence.Timed
open System.FallbackWitness

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
attribute [local instance high] Pi.instInhabited

open Classical in
/-- **The state at index `n`**: a closed formula in `n`, the steps' indices
as in the table of [WitnessMixed.lean](../WitnessMixed.lean); Coda's part is
`cst n`. -/
noncomputable def mst (n : Nat) : S where
  msg_chunk _ _ _ := false
  msg_vote s e := decide ((s.val = 0 ∧ e = E1 ∧ 2 < n) ∨
    (1 ≤ s.val ∧ s.val < 3 ∧ e = E0 ∧ 4 + s.val < n))
  msg_pathvote s f := decide (f = F0 ∧ ((s.val = 0 ∧ 17 < n) ∨
    (1 ≤ s.val ∧ s.val < 3 ∧ 26 + s.val < n)))
  msg_finalized s x := decide (x = Xb ∧ s.val < 3 ∧ 85 + s.val < n)
  local_participating i := decide ((i.val = 0 ∧ 0 < n) ∨ (1 ≤ i.val ∧ i.val < 3 ∧ 22 + i.val < n))
  local_declined i := decide (1 ≤ i.val ∧ i.val < 3 ∧ 4 + i.val < n)
  local_halted i := decide (i.val < 3 ∧ 97 + i.val < n)
  rcv_chunk i _ v := decide (i.val = 0 ∧ v = some () ∧ 1 < n)
  rcv_vote i s e := decide (((s.val = 0 ∧ e = E1) ∨ (1 ≤ s.val ∧ s.val < 3 ∧ e = E0)) ∧
    ((i.val = 0 ∧ s.val = 0 ∧ 3 < n) ∨ (i.val = 0 ∧ 1 ≤ s.val ∧ 6 + s.val < n) ∨
      (1 ≤ i.val ∧ i.val < 3 ∧ 6 + 3 * i.val + s.val < n)))
  local_efast _ _ _ := false
  local_efb i _ v := decide (v = none ∧ ((i.val = 0 ∧ 16 < n) ∨
    (1 ≤ i.val ∧ i.val < 3 ∧ 24 + i.val < n)))
  rcv_pathvote i s f := decide (f = F0 ∧ ((s.val = 0 ∧ i.val = 0 ∧ 18 < n) ∨
    (s.val = 0 ∧ 1 ≤ i.val ∧ i.val < 3 ∧ 19 + i.val < n) ∨
    (1 ≤ s.val ∧ s.val < 3 ∧ i.val < 3 ∧ 28 + 2 * i.val + s.val < n)))
  local_fastq _ _ _ := false
  local_accfast _ _ _ _ := false
  local_accfb i s _ v := decide (v = none ∧ ((i.val = 0 ∧ s.val = 0 ∧ 19 < n) ∨
    (i.val = 0 ∧ 1 ≤ s.val ∧ s.val < 3 ∧ 34 + s.val < n) ∨
    (1 ≤ i.val ∧ i.val < 3 ∧ s.val < 3 ∧ 34 + 3 * i.val + s.val < n)))
  local_clean i _ q := decide (q = Q3 ∧ i.val < 3 ∧ 43 + i.val < n)
  local_adopted i _ v := decide (v = none ∧ i.val < 3 ∧ 46 + i.val < n)
  local_input i := decide (i.val < 3 ∧ 49 + i.val < n)
  rcv_finalized i s x := decide (x = Xb ∧ i.val < 3 ∧ s.val < 3 ∧ 88 + 3 * i.val + s.val < n)
  local_spec _ _ := false
  local_finalized i x := decide (x = Xb ∧ i.val < 3 ∧ 85 + i.val < n)
  now := mclk n
  fb_st := cst n
  aux_seen i _ s e := decide (((s.val = 0 ∧ e = E1) ∨ (1 ≤ s.val ∧ s.val < 3 ∧ e = E0)) ∧
    ((i.val = 0 ∧ 16 < n) ∨ (1 ≤ i.val ∧ i.val < 3 ∧ 24 + i.val < n)))
  aux_fastq _ _ := false
  aux_fin_fast _ := false
  aux_fin_fb x := decide (x = Xb ∧ 85 < n)
  aux_avail _ _ := false

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Unfold a transition of the composed system at `mst` and simplify the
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
      instIsSubReaderOfRefl.readFrom_id, mst, thW, System.qtheory, cfg, QChorus.State.mk.injEq,
      E1_apply, E0_apply, F0_apply, Xb_apply, System.good, byz_w, member_w,
      supermajority_w, gtt_w, mclk, tle, Q3, -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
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

/-- Validator 0 starts participating at index 0; validators 1 and 2, which
have declined, at `22 + i` (clock 3). -/
theorem step_participate (n : Nat) (i : Fin 4)
    (h : (i.val = 0 ∧ n = 0) ∨ (1 ≤ i.val ∧ i.val < 3 ∧ n = 22 + i.val)) :
    sys.tr thW (mst n) (.participate i) (mst (n + 1)) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ <;> wexpose <;> wclose

/-- Validator 0 receives the Byzantine proposer's chunk at index 1. -/
theorem step_recv_chunk (n : Nat) (h : n = 1) :
    sys.tr thW (mst n) (.recv_chunk 0 () (some ())) (mst (n + 1)) := by
  subst h; wexpose; wclose

/-- Validator 0, holding every chunk, votes `E1` at index 2, clock 0. -/
theorem step_vote0 (n : Nat) (h : n = 2) :
    sys.tr thW (mst n) (.vote 0 E1) (mst (n + 1)) := by
  subst h; wexpose; wclose

/-- At `D`, validators 1 and 2, which have not been opened, decline at
`4 + i`: they cast the vote `E0`, `⊥` for the one proposer. -/
theorem step_decline (n : Nat) (i : Fin 4) (h1 : 1 ≤ i.val) (hi : i.val < 3) (h : n = 4 + i.val) :
    sys.tr thW (mst n) (.decline i E0) (mst (n + 1)) := by
  subst h; wexpose; wclose

/-- Correct `i` receives correct `s`'s vote: validator 0 its own at 3, the
others' at `6 + s`; validators 1 and 2 (declined) at `6 + 3i + s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4)
    (h : (i.val = 0 ∧ s.val = 0 ∧ n = 3) ∨ (i.val = 0 ∧ 1 ≤ s.val ∧ s.val < 3 ∧ n = 6 + s.val) ∨
      (1 ≤ i.val ∧ i.val < 3 ∧ s.val < 3 ∧ n = 6 + 3 * i.val + s.val)) :
    sys.tr thW (mst n) (.recv_vote i s (voteOf s)) (mst (n + 1)) := by
  unfold voteOf
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;> split_ifs <;>
    wexpose <;> wclose

/-- At `D + Δ`, correct `i` computes the fallback entry `⊥`: validator 0 at
16 (clock 2), validators 1 and 2, once they participate, at `24 + i`
(clock 3). No supermajority of its votes agrees, and no root has `f + 1` of
them. -/
theorem step_entry_fb_bot (n : Nat) (i : Fin 4)
    (h : (i.val = 0 ∧ n = 16) ∨ (1 ≤ i.val ∧ i.val < 3 ∧ n = 24 + i.val)) :
    sys.tr thW (mst n) (.entry_fb_bot i ()) (mst (n + 1)) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ <;> wexpose
  all_goals
    and_intros
    all_goals try wclose1
    · intro a ha x hl
      rcases x with _ | ⟨⟨⟩⟩
      · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {1, 2} (by simp; omega)
        refine ⟨z, hz, fun e hv _ heq => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hzT
        rcases hv with ⟨h0, rfl⟩ | ⟨h1, h2, rfl⟩
        · simp [E1_apply] at heq
        · omega
      · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {0} (by simp; omega)
        refine ⟨z, hz, fun e hv _ heq => ?_⟩
        simp only [Finset.mem_singleton, Fin.ext_iff] at hzT
        rcases hv with ⟨h0, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact hzT h0
        · simp [E0_apply] at heq
    · left
      intro a ha x hl hx
      rcases x with _ | ⟨⟨⟩⟩
      · exact absurd rfl hx
      · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {0} (by simp; omega)
        refine ⟨z, hz, fun e hv _ heq => ?_⟩
        simp only [Finset.mem_singleton, Fin.ext_iff] at hzT
        rcases hv with ⟨h0, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact hzT h0
        · simp [E0_apply] at heq

/-- Correct `i` sends its path vote `F0`: validator 0 at 17, validators 1
and 2 at `26 + i`. -/
theorem step_pathvote (n : Nat) (i : Fin 4)
    (h : (i.val = 0 ∧ n = 17) ∨ (1 ≤ i.val ∧ i.val < 3 ∧ n = 26 + i.val)) :
    sys.tr thW (mst n) (.pathvote i F0) (mst (n + 1)) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ <;> wexpose <;> wclose

/-- Correct `i` receives correct `s`'s path vote: validator 0's by
validator 0 at 18 and by validators 1 and 2 (declined) at `19 + i`; the
others' at `28 + 2i + s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4)
    (h : (s.val = 0 ∧ i.val = 0 ∧ n = 18) ∨ (s.val = 0 ∧ 1 ≤ i.val ∧ i.val < 3 ∧ n = 19 + i.val) ∨
      (1 ≤ s.val ∧ s.val < 3 ∧ i.val < 3 ∧ n = 28 + 2 * i.val + s.val)) :
    sys.tr thW (mst n) (.recv_pathvote i s F0) (mst (n + 1)) := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;> wexpose <;> wclose

/-- Correct `i` accepts `s`'s fallback entry: validator 0 its own at 19,
the others' at `34 + s`; validators 1 and 2 at `34 + 3i + s`. -/
theorem step_accept_fb (n : Nat) (i s : Fin 4)
    (h : (i.val = 0 ∧ s.val = 0 ∧ n = 19) ∨ (i.val = 0 ∧ 1 ≤ s.val ∧ s.val < 3 ∧ n = 34 + s.val) ∨
      (1 ≤ i.val ∧ i.val < 3 ∧ s.val < 3 ∧ n = 34 + 3 * i.val + s.val)) :
    sys.tr thW (mst n) (.accept_fb i s () none) (mst (n + 1)) := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;> wexpose <;> wclose

/-- Correct `i` fixes the clean set `Q3` at `43 + i`. -/
theorem step_fix_clean (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 43 + i.val) :
    sys.tr thW (mst n) (.fix_clean i () Q3) (mst (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals wclose1

/-- At `D + 2Δ`, correct `i` adopts `⊥` at `46 + i`. -/
theorem step_adopt (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 46 + i.val) :
    sys.tr thW (mst n) (.adopt_fb_bot i ()) (mst (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals try wclose1
  intro a ha x hl hx
  obtain ⟨z, hz, -⟩ := exists_mem_not a ha ∅ (by simp; omega)
  exact ⟨z, hz, fun _ h => absurd h hx⟩

/-- Correct `i` inputs `A` to Coda at `49 + i`. -/
theorem step_fb_input (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 49 + i.val) :
    sys.tr thW (mst n) (.fb_input i A) (mst (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals try wclose1
  · exact fun _ => ⟨hi, rfl⟩
  · exact c_start _ i hi rfl

/-- Coda's own steps, at 52–84 (its view `0`) and 101–103 (the timer
expiries). -/
theorem step_fb (n : Nat) (h : (52 ≤ n ∧ n < 85) ∨ (101 ≤ n ∧ n < 104)) :
    sys.tr thW (mst n) (.fb_step (cst (n + 1))) (mst (n + 1)) := by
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
    sys.tr thW (mst n) (.fallback_finalize i A Xb) (mst (n + 1)) := by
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
    sys.tr thW (mst n) (.recv_finalized i s Xb) (mst (n + 1)) := by
  subst h; wexpose; wclose

/-- Correct `i` halts at `97 + i`, stopping Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 97 + i.val) :
    sys.tr thW (mst n) (.halt i Xb) (mst (n + 1)) := by
  subst h; wexpose; and_intros
  all_goals try wclose1
  rw [if_neg (by omega)]
  refine ⟨c_stop _ i hi rfl, ?_⟩
  wclose

/-- The clock moves at indices 4, 15, 22, 100 and from 104 on. -/
theorem step_tick (n : Nat) (h : n = 4 ∨ n = 15 ∨ n = 22 ∨ n = 100 ∨ 104 ≤ n) :
    sys.tr thW (mst n) (.tick (mclk (n + 1))) (mst (n + 1)) := by
  wexpose; wclose

/-! ## The labels and the run -/

/-- **The label at index `n`**. -/
noncomputable def mlbl (n : Nat) : L :=
  if n < 1 then .participate 0
  else if n < 2 then .recv_chunk 0 () (some ())
  else if n < 3 then .vote 0 E1
  else if n < 4 then .recv_vote 0 0 (voteOf 0)
  else if n < 5 then .tick 1
  else if h : n < 7 then .decline ⟨n - 4, by omega⟩ E0
  else if h : n < 9 then .recv_vote 0 ⟨n - 6, by omega⟩ (voteOf ⟨n - 6, by omega⟩)
  else if h : n < 15 then
    .recv_vote ⟨(n - 6) / 3, by omega⟩ ⟨(n - 6) % 3, by omega⟩ (voteOf ⟨(n - 6) % 3, by omega⟩)
  else if n < 16 then .tick 2
  else if n < 17 then .entry_fb_bot 0 ()
  else if n < 18 then .pathvote 0 F0
  else if n < 19 then .recv_pathvote 0 0 F0
  else if n < 20 then .accept_fb 0 0 () none
  else if h : n < 22 then .recv_pathvote ⟨n - 19, by omega⟩ 0 F0
  else if n < 23 then .tick 3
  else if h : n < 25 then .participate ⟨n - 22, by omega⟩
  else if h : n < 27 then .entry_fb_bot ⟨n - 24, by omega⟩ ()
  else if h : n < 29 then .pathvote ⟨n - 26, by omega⟩ F0
  else if h : n < 35 then .recv_pathvote ⟨(n - 29) / 2, by omega⟩ ⟨(n - 29) % 2 + 1, by omega⟩ F0
  else if h : n < 37 then .accept_fb 0 ⟨n - 34, by omega⟩ () none
  else if h : n < 43 then .accept_fb ⟨(n - 34) / 3, by omega⟩ ⟨(n - 34) % 3, by omega⟩ () none
  else if h : n < 46 then .fix_clean ⟨n - 43, by omega⟩ () Q3
  else if h : n < 49 then .adopt_fb_bot ⟨n - 46, by omega⟩ ()
  else if h : n < 52 then .fb_input ⟨n - 49, by omega⟩ A
  else if n < 85 then .fb_step (cst (n + 1))
  else if h : n < 88 then .fallback_finalize ⟨n - 85, by omega⟩ A Xb
  else if h : n < 97 then .recv_finalized ⟨(n - 88) / 3, by omega⟩ ⟨(n - 88) % 3, by omega⟩ Xb
  else if h : n < 100 then .halt ⟨n - 97, by omega⟩ Xb
  else if n < 101 then .tick 8
  else if n < 104 then .fb_step (cst (n + 1))
  else .tick (n - 95)

/-- Validator 0's participation, 0. -/
theorem mlbl_participate0 {n : Nat} (h : n < 1) : mlbl n = .participate 0 := by
  rw [mlbl, if_pos h]
/-- The chunk receipt, 1. -/
theorem mlbl_recv_chunk {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2) :
    mlbl n = .recv_chunk 0 () (some ()) := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_pos h2]
/-- Validator 0's vote, 2. -/
theorem mlbl_vote0 {n : Nat} (h1 : 2 ≤ n) (h2 : n < 3) : mlbl n = .vote 0 E1 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega), if_pos h2]
/-- Validator 0 receives its own vote, 3. -/
theorem mlbl_recv_vote00 {n : Nat} (h1 : 3 ≤ n) (h2 : n < 4) :
    mlbl n = .recv_vote 0 0 (voteOf 0) := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_pos h2]
/-- The clock step to 1, at 4. -/
theorem mlbl_tick1 {n : Nat} (h1 : 4 ≤ n) (h2 : n < 5) : mlbl n = .tick 1 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_pos h2]
/-- The declines, 5–6. -/
theorem mlbl_decline {n : Nat} (h1 : 5 ≤ n) (h2 : n < 7) :
    mlbl n = .decline ⟨n - 4, by omega⟩ E0 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_pos h2]
/-- Validator 0 receives the declined validators' votes, 7–8. -/
theorem mlbl_recv_vote0 {n : Nat} (h1 : 7 ≤ n) (h2 : n < 9) :
    mlbl n = .recv_vote 0 ⟨n - 6, by omega⟩ (voteOf ⟨n - 6, by omega⟩) := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_pos h2]
/-- The declined validators receive the votes, 9–14. -/
theorem mlbl_recv_vote12 {n : Nat} (h1 : 9 ≤ n) (h2 : n < 15) :
    mlbl n = .recv_vote ⟨(n - 6) / 3, by omega⟩ ⟨(n - 6) % 3, by omega⟩
      (voteOf ⟨(n - 6) % 3, by omega⟩) := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega), dif_pos h2]
/-- The clock step to 2, at 15. -/
theorem mlbl_tick2 {n : Nat} (h1 : 15 ≤ n) (h2 : n < 16) : mlbl n = .tick 2 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_pos h2]
/-- Validator 0's fallback entry, 16. -/
theorem mlbl_entry0 {n : Nat} (h1 : 16 ≤ n) (h2 : n < 17) :
    mlbl n = .entry_fb_bot 0 () := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega), if_pos h2]
/-- Validator 0's path vote, 17. -/
theorem mlbl_pathvote0 {n : Nat} (h1 : 17 ≤ n) (h2 : n < 18) : mlbl n = .pathvote 0 F0 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_pos h2]
/-- Validator 0 receives its own path vote, 18. -/
theorem mlbl_recv_pathvote00 {n : Nat} (h1 : 18 ≤ n) (h2 : n < 19) :
    mlbl n = .recv_pathvote 0 0 F0 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega), if_pos h2]
/-- Validator 0 accepts its own fallback entry, 19. -/
theorem mlbl_accept00 {n : Nat} (h1 : 19 ≤ n) (h2 : n < 20) :
    mlbl n = .accept_fb 0 0 () none := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_pos h2]
/-- The declined validators receive validator 0's path vote, 20–21. -/
theorem mlbl_recv_pathvote_0 {n : Nat} (h1 : 20 ≤ n) (h2 : n < 22) :
    mlbl n = .recv_pathvote ⟨n - 19, by omega⟩ 0 F0 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega), dif_pos h2]
/-- The clock step to 3, at 22. -/
theorem mlbl_tick3 {n : Nat} (h1 : 22 ≤ n) (h2 : n < 23) : mlbl n = .tick 3 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_pos h2]
/-- The declined validators participate, 23–24. -/
theorem mlbl_participate12 {n : Nat} (h1 : 23 ≤ n) (h2 : n < 25) :
    mlbl n = .participate ⟨n - 22, by omega⟩ := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega), dif_pos h2]
/-- Their fallback entries, 25–26. -/
theorem mlbl_entry12 {n : Nat} (h1 : 25 ≤ n) (h2 : n < 27) :
    mlbl n = .entry_fb_bot ⟨n - 24, by omega⟩ () := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_pos h2]
/-- Their path votes, 27–28. -/
theorem mlbl_pathvote12 {n : Nat} (h1 : 27 ≤ n) (h2 : n < 29) :
    mlbl n = .pathvote ⟨n - 26, by omega⟩ F0 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega), dif_pos h2]
/-- The receipts of their path votes, 29–34. -/
theorem mlbl_recv_pathvote_12 {n : Nat} (h1 : 29 ≤ n) (h2 : n < 35) :
    mlbl n = .recv_pathvote ⟨(n - 29) / 2, by omega⟩ ⟨(n - 29) % 2 + 1, by omega⟩ F0 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_pos h2]
/-- Validator 0 accepts their entries, 35–36. -/
theorem mlbl_accept0 {n : Nat} (h1 : 35 ≤ n) (h2 : n < 37) :
    mlbl n = .accept_fb 0 ⟨n - 34, by omega⟩ () none := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega), dif_pos h2]
/-- Validators 1 and 2 accept every entry, 37–42. -/
theorem mlbl_accept12 {n : Nat} (h1 : 37 ≤ n) (h2 : n < 43) :
    mlbl n = .accept_fb ⟨(n - 34) / 3, by omega⟩ ⟨(n - 34) % 3, by omega⟩ () none := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_pos h2]
/-- The clean sets, 43–45. -/
theorem mlbl_clean {n : Nat} (h1 : 43 ≤ n) (h2 : n < 46) :
    mlbl n = .fix_clean ⟨n - 43, by omega⟩ () Q3 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega), dif_pos h2]
/-- The adoptions, 46–48. -/
theorem mlbl_adopt {n : Nat} (h1 : 46 ≤ n) (h2 : n < 49) :
    mlbl n = .adopt_fb_bot ⟨n - 46, by omega⟩ () := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_pos h2]
/-- The inputs to Coda, 49–51. -/
theorem mlbl_input {n : Nat} (h1 : 49 ≤ n) (h2 : n < 52) :
    mlbl n = .fb_input ⟨n - 49, by omega⟩ A := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega), dif_pos h2]
/-- Coda's view, 52–84. -/
theorem mlbl_coda {n : Nat} (h1 : 52 ≤ n) (h2 : n < 85) :
    mlbl n = .fb_step (cst (n + 1)) := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega),
    dif_neg (show ¬ n < 52 by omega), if_pos h2]
/-- The fallback finalizations, 85–87. -/
theorem mlbl_finalize {n : Nat} (h1 : 85 ≤ n) (h2 : n < 88) :
    mlbl n = .fallback_finalize ⟨n - 85, by omega⟩ A Xb := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega),
    dif_neg (show ¬ n < 52 by omega), if_neg (show ¬ n < 85 by omega), dif_pos h2]
/-- The `Finalized` receipts, 88–96. -/
theorem mlbl_recv_finalized {n : Nat} (h1 : 88 ≤ n) (h2 : n < 97) :
    mlbl n = .recv_finalized ⟨(n - 88) / 3, by omega⟩ ⟨(n - 88) % 3, by omega⟩ Xb := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega),
    dif_neg (show ¬ n < 52 by omega), if_neg (show ¬ n < 85 by omega),
    dif_neg (show ¬ n < 88 by omega), dif_pos h2]
/-- The halts, 97–99. -/
theorem mlbl_halt {n : Nat} (h1 : 97 ≤ n) (h2 : n < 100) :
    mlbl n = .halt ⟨n - 97, by omega⟩ Xb := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega),
    dif_neg (show ¬ n < 52 by omega), if_neg (show ¬ n < 85 by omega),
    dif_neg (show ¬ n < 88 by omega), dif_neg (show ¬ n < 97 by omega), dif_pos h2]
/-- The clock step to 8, at 100. -/
theorem mlbl_tick8 {n : Nat} (h1 : 100 ≤ n) (h2 : n < 101) : mlbl n = .tick 8 := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega),
    dif_neg (show ¬ n < 52 by omega), if_neg (show ¬ n < 85 by omega),
    dif_neg (show ¬ n < 88 by omega), dif_neg (show ¬ n < 97 by omega),
    dif_neg (show ¬ n < 100 by omega), if_pos h2]
/-- Coda's timer expiries, 101–103. -/
theorem mlbl_expire {n : Nat} (h1 : 101 ≤ n) (h2 : n < 104) :
    mlbl n = .fb_step (cst (n + 1)) := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega),
    dif_neg (show ¬ n < 52 by omega), if_neg (show ¬ n < 85 by omega),
    dif_neg (show ¬ n < 88 by omega), dif_neg (show ¬ n < 97 by omega),
    dif_neg (show ¬ n < 100 by omega), if_neg (show ¬ n < 101 by omega), if_pos h2]
/-- The idle tail, from 104. -/
theorem mlbl_idle {n : Nat} (h1 : 104 ≤ n) : mlbl n = .tick (n - 95) := by
  rw [mlbl, if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n < 2 by omega),
    if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
    dif_neg (show ¬ n < 7 by omega), dif_neg (show ¬ n < 9 by omega),
    dif_neg (show ¬ n < 15 by omega), if_neg (show ¬ n < 16 by omega),
    if_neg (show ¬ n < 17 by omega), if_neg (show ¬ n < 18 by omega),
    if_neg (show ¬ n < 19 by omega), if_neg (show ¬ n < 20 by omega),
    dif_neg (show ¬ n < 22 by omega), if_neg (show ¬ n < 23 by omega),
    dif_neg (show ¬ n < 25 by omega), dif_neg (show ¬ n < 27 by omega),
    dif_neg (show ¬ n < 29 by omega), dif_neg (show ¬ n < 35 by omega),
    dif_neg (show ¬ n < 37 by omega), dif_neg (show ¬ n < 43 by omega),
    dif_neg (show ¬ n < 46 by omega), dif_neg (show ¬ n < 49 by omega),
    dif_neg (show ¬ n < 52 by omega), if_neg (show ¬ n < 85 by omega),
    dif_neg (show ¬ n < 88 by omega), dif_neg (show ¬ n < 97 by omega),
    dif_neg (show ¬ n < 100 by omega), if_neg (show ¬ n < 101 by omega),
    if_neg (show ¬ n < 104 by omega)]

/-- Discharge an index condition of a step lemma. -/
local macro "widx" : tactic =>
  `(tactic| ((try simp only [Fin.val_zero, Fin.isValue, true_and, and_true]) <;> (try dsimp only) <;>
    omega))

/-- In the idle tail the clock is the index less 96. -/
theorem mclk_tail {m : Nat} (h : 105 ≤ m) : mclk m = m - 96 := by
  simp only [mclk]; split_ifs <;> omega

/-- **Every step of the run is a transition of the composed system.** -/
theorem msteps (n : Nat) : sys.tr thW (mst n) (mlbl n) (mst (n + 1)) := by
  rcases (show n < 1 ∨ (1 ≤ n ∧ n < 2) ∨ (2 ≤ n ∧ n < 3) ∨ (3 ≤ n ∧ n < 4) ∨ (4 ≤ n ∧ n < 5) ∨
      (5 ≤ n ∧ n < 7) ∨ (7 ≤ n ∧ n < 9) ∨ (9 ≤ n ∧ n < 15) ∨ (15 ≤ n ∧ n < 16) ∨
      (16 ≤ n ∧ n < 17) ∨ (17 ≤ n ∧ n < 18) ∨ (18 ≤ n ∧ n < 19) ∨ (19 ≤ n ∧ n < 20) ∨
      (20 ≤ n ∧ n < 22) ∨ (22 ≤ n ∧ n < 23) ∨ (23 ≤ n ∧ n < 25) ∨ (25 ≤ n ∧ n < 27) ∨
      (27 ≤ n ∧ n < 29) ∨ (29 ≤ n ∧ n < 35) ∨ (35 ≤ n ∧ n < 37) ∨ (37 ≤ n ∧ n < 43) ∨
      (43 ≤ n ∧ n < 46) ∨ (46 ≤ n ∧ n < 49) ∨ (49 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 85) ∨
      (85 ≤ n ∧ n < 88) ∨ (88 ≤ n ∧ n < 97) ∨ (97 ≤ n ∧ n < 100) ∨ (100 ≤ n ∧ n < 101) ∨
      (101 ≤ n ∧ n < 104) ∨ 104 ≤ n by omega)
    with h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · rw [mlbl_participate0 h2]; exact step_participate n 0 (by widx)
  · rw [mlbl_recv_chunk h1 h2]; exact step_recv_chunk n (by omega)
  · rw [mlbl_vote0 h1 h2]; exact step_vote0 n (by omega)
  · rw [mlbl_recv_vote00 h1 h2]; exact step_recv_vote n 0 0 (by widx)
  · rw [mlbl_tick1 h1 h2]
    obtain rfl : n = 4 := by omega
    exact step_tick 4 (by omega)
  · rw [mlbl_decline h1 h2]; exact step_decline n _ (by widx) (by widx) (by widx)
  · rw [mlbl_recv_vote0 h1 h2]; exact step_recv_vote n _ _ (by widx)
  · rw [mlbl_recv_vote12 h1 h2]; exact step_recv_vote n _ _ (by widx)
  · rw [mlbl_tick2 h1 h2]
    obtain rfl : n = 15 := by omega
    exact step_tick 15 (by omega)
  · rw [mlbl_entry0 h1 h2]; exact step_entry_fb_bot n _ (by widx)
  · rw [mlbl_pathvote0 h1 h2]; exact step_pathvote n _ (by widx)
  · rw [mlbl_recv_pathvote00 h1 h2]; exact step_recv_pathvote n _ _ (by widx)
  · rw [mlbl_accept00 h1 h2]; exact step_accept_fb n _ _ (by widx)
  · rw [mlbl_recv_pathvote_0 h1 h2]; exact step_recv_pathvote n _ _ (by widx)
  · rw [mlbl_tick3 h1 h2]
    obtain rfl : n = 22 := by omega
    exact step_tick 22 (by omega)
  · rw [mlbl_participate12 h1 h2]; exact step_participate n _ (by widx)
  · rw [mlbl_entry12 h1 h2]; exact step_entry_fb_bot n _ (by widx)
  · rw [mlbl_pathvote12 h1 h2]; exact step_pathvote n _ (by widx)
  · rw [mlbl_recv_pathvote_12 h1 h2]; exact step_recv_pathvote n _ _ (by widx)
  · rw [mlbl_accept0 h1 h2]; exact step_accept_fb n _ _ (by widx)
  · rw [mlbl_accept12 h1 h2]; exact step_accept_fb n _ _ (by widx)
  · rw [mlbl_clean h1 h2]; exact step_fix_clean n _ (by widx) (by widx)
  · rw [mlbl_adopt h1 h2]; exact step_adopt n _ (by widx) (by widx)
  · rw [mlbl_input h1 h2]; exact step_fb_input n _ (by widx) (by widx)
  · rw [mlbl_coda h1 h2]; exact step_fb n (by omega)
  · rw [mlbl_finalize h1 h2]; exact step_fallback_finalize n _ (by widx) (by widx)
  · rw [mlbl_recv_finalized h1 h2]
    exact step_recv_finalized n _ _ (by widx) (by widx) (by widx)
  · rw [mlbl_halt h1 h2]; exact step_halt n _ (by widx) (by widx)
  · rw [mlbl_tick8 h1 h2]
    obtain rfl : n = 100 := by omega
    exact step_tick 100 (by omega)
  · rw [mlbl_expire h1 h2]; exact step_fb n (by omega)
  · rw [mlbl_idle h1]
    have := step_tick n (by omega)
    rwa [mclk_tail (by omega), show n + 1 - 96 = n - 95 by omega] at this

/-- **The run starts in an initial state.** -/
theorem mstarts : sys.init thW (mst 0) := by
  simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, mst, thW, System.qtheory, cfg, QChorus.State.mk.injEq,
      cst_zero, mclk, -Veil.funextEq]

attribute [local instance] fbW

/-- **The mixed run**: the states `mst`, the labels `mlbl`, the clock
`mclk`, GST 0. -/
noncomputable def mrun : System.TimedRun cfg where
  at' := mst
  lbl := mlbl
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := mstarts
  steps := msteps
  clk := mclk
  clk_mono := mclk_mono
  clk_unbounded t := ⟨t + 105, by simp only [mclk]; split_ifs <;> omega⟩
  gst := 0

end QChorus.WitnessMixed
