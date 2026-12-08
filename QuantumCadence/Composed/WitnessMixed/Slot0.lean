import QuantumCadence.Composed.WitnessMixed.Coda

/-! # Composed.Witness.Mixed.Slot0 — the mixed slot's Quantum Chorus

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R2;
the mixed case of §4.3. The trajectory of slot 0's instance of Quantum
Chorus over Coda in the mixed witness ([WitnessMixed.lean](../WitnessMixed.lean)),
at the configuration of the composed witness (`scfg 0`: `D = 1`,
`D + Δ = 2`, `D + 2Δ = 3`, validator 0 the one proposer, nobody Byzantine),
with the model's clock `now` a parameter.

* `xst k t` is the instance's state after `k` steps (`0 ≤ k ≤ 142`), with
  `now = t`. Its labels (`xlbl k`):
  * 0–5, at clock 0: validator 0 proposes (step 0), validator 3 starts
    participating (1); both receive their chunk (2, 3) and vote `E1`, the
    root `()` (4, 5);
  * 6–9, at clock `D = 1`: validators 1 and 2, not opened, **decline**,
    voting `E0` (`⊥`) (6, 7); then they start participating (8, 9), as the
    gate's late opening makes them;
  * 10–21: every validator receives three votes: validators 0, 1, 2 those of
    0, 1, 2; validator 3 those of 1, 2, 3; each holds `2f = 2` votes `⊥`
    and one positive vote, so no value has a supermajority and no root
    `f + 1` votes;
  * 22–61, from `D + 2Δ = 3`: every validator forms the **fallback entry
    `⊥`** (22–25), sends the path vote `F0` (26–29), receives those of 0,
    1, 2 (30–41), accepts their entries (42–53), fixes the clean set
    `{0, 1, 2}` (54–57) and adopts `⊥` (58–61);
  * 62–121: every validator **inputs `A` to Coda** (62–65); Coda's view 0
    runs ([Coda.lean](Coda.lean)) and every validator decides `A`
    (66–117); the view timers expire (118–121);
  * 122–141: every validator finalizes `Xb`, the empty meta-block, through
    the fallback (122–125), receives the `Finalized` messages of 0, 1, 2
    (126–137) and halts, stopping Coda (138–141).
* `step_xslot`: each of the 142 steps is a transition when the clock meets
  the step's guard (`XOk`: a chunk is recorded by `D`, a decline is cast
  from `D`, an entry and an adoption from `D + 2Δ`); `step_xtick`: the
  clock moves forward without changing anything else.
* At `k = 0` no rule of any validator is enabled (nobody participates or
  has declined); from `k = 142` on none is, and no message can be received
  (everybody has halted). -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A A_apply E0 E1 F0 Xb Q3 E0_apply E1_apply F0_apply Xb_apply
  exists_mem_not)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder fbS
attribute [local instance high] Pi.instInhabited

/-- **The vote of validator `s`** in the mixed slot: positive (`E1`) for the
two participants 0 and 3, `⊥` (`E0`) for the decliners 1 and 2. -/
def xvote (s : Fin 4) : System.VoteVec Unit Unit := if s.val = 0 ∨ s.val = 3 then E1 else E0

/-! ## The states -/

open Classical in
/-- **The mixed instance's state after `k` steps, with `now = t`.** Each
record is set once the step that sets it is past. -/
noncomputable def xst (k t : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < k)
  msg_vote s e := decide ((e = E1 ∧ ((s.val = 0 ∧ 4 < k) ∨ (s.val = 3 ∧ 5 < k))) ∨
    (e = E0 ∧ ((s.val = 1 ∧ 6 < k) ∨ (s.val = 2 ∧ 7 < k))))
  msg_pathvote s f := decide (f = F0 ∧ 26 + s.val < k)
  msg_finalized s x := decide (x = Xb ∧ 122 + s.val < k)
  local_participating i := decide ((i.val = 0 ∧ 0 < k) ∨ (i.val = 3 ∧ 1 < k) ∨
    (i.val = 1 ∧ 8 < k) ∨ (i.val = 2 ∧ 9 < k))
  local_declined i := decide ((i.val = 1 ∧ 6 < k) ∨ (i.val = 2 ∧ 7 < k))
  local_halted i := decide (138 + i.val < k)
  rcv_chunk i _ v := decide (v = some () ∧ ((i.val = 0 ∧ 2 < k) ∨ (i.val = 3 ∧ 3 < k)))
  rcv_vote i s e := decide ((((s.val = 0 ∨ s.val = 3) ∧ e = E1) ∨ (1 ≤ s.val ∧ s.val < 3 ∧ e = E0)) ∧
    ((i.val < 3 ∧ s.val < 3 ∧ 10 + 3 * i.val + s.val < k) ∨ (i.val = 3 ∧ 1 ≤ s.val ∧ 18 + s.val < k)))
  local_efast _ _ _ := false
  local_efb i _ v := decide (v = none ∧ 22 + i.val < k)
  rcv_pathvote i s f := decide (f = F0 ∧ s.val < 3 ∧ 30 + 3 * i.val + s.val < k)
  local_fastq _ _ _ := false
  local_accfast _ _ _ _ := false
  local_accfb i s _ v := decide (v = none ∧ s.val < 3 ∧ 42 + 3 * i.val + s.val < k)
  local_clean i _ q := decide (q = Q3 ∧ 54 + i.val < k)
  local_adopted i _ v := decide (v = none ∧ 58 + i.val < k)
  local_input i := decide (62 + i.val < k)
  rcv_finalized i s x := decide (x = Xb ∧ s.val < 3 ∧ 126 + 3 * i.val + s.val < k)
  local_spec _ _ := false
  local_finalized i x := decide (x = Xb ∧ 122 + i.val < k)
  now := t
  fb_st := xc k
  aux_seen i _ s e := decide ((((s.val = 0 ∨ s.val = 3) ∧ e = E1) ∨ (1 ≤ s.val ∧ s.val < 3 ∧ e = E0)) ∧
    ((i.val < 3 ∧ s.val < 3) ∨ (i.val = 3 ∧ 1 ≤ s.val)) ∧ 22 + i.val < k)
  aux_fastq _ _ := false
  aux_fin_fast _ := false
  aux_fin_fb x := decide (x = Xb ∧ 122 < k)
  aux_avail _ _ := false

/-- Before its first step the mixed instance is in the regular instance's
initial state. -/
theorem xst_zero (t : Nat) : xst 0 t = qst 0 t := by
  simp only [xst, qst, Composed.Witness.fbAt, xc_zero, Nat.not_lt_zero, and_false, decide_false,
    or_false]
  rfl

/-! ## The steps -/

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step, so a given step leaves some of its
-- entries unused.
set_option linter.unusedSimpArgs false

-- Exposes a Quantum Chorus transition between two `xst` states as a
-- conjunction over the step count and the clock.
local macro "xexpose" : tactic =>
  `(tactic| (
    simp only [qsys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, xst, qth, System.qtheory, scfg, QChorus.State.mk.injEq,
      E1_apply, E0_apply, F0_apply, Xb_apply, System.good, QChorus.Witness.byz_w,
      QChorus.Witness.member_w, QChorus.Witness.supermajority_w, QChorus.Witness.gtt_w,
      System.FallbackWitness.tle, Q3, -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- Closes a quorum goal with the quorum `{0, 1, 2}`.
local macro "xquorum" : tactic =>
  `(tactic| (
    refine ⟨[0, 1, 2], by decide, by decide, ?_⟩
    intro S hS
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
    rcases hS with rfl | rfl | rfl
    all_goals (try simp only [exists_or, exists_eq_right, exists_eq_right', and_true, true_and,
      exists_and_left, exists_eq, exists_const])
    all_goals (first | omega | grind)))

-- Closes a quorum goal with the quorum `{1, 2, 3}`.
local macro "xquorum3" : tactic =>
  `(tactic| (
    refine ⟨[1, 2, 3], by decide, by decide, ?_⟩
    intro S hS
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
    rcases hS with rfl | rfl | rfl
    all_goals (try simp only [exists_or, exists_eq_right, exists_eq_right', and_true, true_and,
      exists_and_left, exists_eq, exists_const])
    all_goals (first | omega | grind)))

-- Closes one conjunct: arithmetic over the step count, an equation between
-- vectors or Coda states, or a quorum existential.
local macro "xclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (apply congrArg xc; omega)
      | (exact (xc_frame (by omega)).symm)
      | xquorum
      | xquorum3))

-- Closes every conjunct.
local macro "xclose" : tactic => `(tactic| (and_intros <;> xclose1))

variable {t : ℕ}

/-- Step 0: validator 0 proposes the value `()`, starts participating, and
sends every validator its chunk. -/
theorem step_propose (k : Nat) (h : k = 0) :
    (qsys 0).tr (qth 0) (xst k t) (.propose 0 () (some ())) (xst (k + 1) t) := by
  subst h; xexpose; xclose

/-- Steps 1, 8, 9: validator 3, then (after declining) validators 1 and 2,
start participating. -/
theorem step_participate (k : Nat) (i : Fin 4)
    (h : (i.val = 3 ∧ k = 1) ∨ (i.val = 1 ∧ k = 8) ∨ (i.val = 2 ∧ k = 9)) :
    (qsys 0).tr (qth 0) (xst k t) (.participate i) (xst (k + 1) t) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> xexpose <;> xclose

/-- Steps 2, 3: validators 0 and 3 receive their chunk, by `D`. -/
theorem step_recv_chunk (k : Nat) (i : Fin 4) (h : (i.val = 0 ∧ k = 2) ∨ (i.val = 3 ∧ k = 3))
    (ht : t ≤ 1) :
    (qsys 0).tr (qth 0) (xst k t) (.recv_chunk i () (some ())) (xst (k + 1) t) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> xexpose <;> xclose

/-- Steps 4, 5: validators 0 and 3, holding the chunk, vote `E1`. -/
theorem step_vote (k : Nat) (i : Fin 4) (h : (i.val = 0 ∧ k = 4) ∨ (i.val = 3 ∧ k = 5)) :
    (qsys 0).tr (qth 0) (xst k t) (.vote i E1) (xst (k + 1) t) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> xexpose <;> xclose

/-- Steps 6, 7: validators 1 and 2, not participating, decline at `D`,
voting `E0`. -/
theorem step_decline (k : Nat) (i : Fin 4) (h : (i.val = 1 ∧ k = 6) ∨ (i.val = 2 ∧ k = 7))
    (ht : 1 ≤ t) :
    (qsys 0).tr (qth 0) (xst k t) (.decline i E0) (xst (k + 1) t) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> xexpose <;> xclose

/-- Steps 10–21: validator `i` receives the vote of `s`: validators 0, 1, 2
those of 0, 1, 2 at `10 + 3i + s`, validator 3 those of 1, 2, 3 at
`18 + s`. -/
theorem step_recv_vote (k : Nat) (i s : Fin 4)
    (h : (i.val < 3 ∧ s.val < 3 ∧ k = 10 + 3 * i.val + s.val) ∨
      (i.val = 3 ∧ 1 ≤ s.val ∧ k = 18 + s.val)) :
    (qsys 0).tr (qth 0) (xst k t) (.recv_vote i s (xvote s)) (xst (k + 1) t) := by
  unfold xvote
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> split_ifs <;> xexpose <;> xclose

/-- Steps 22–25: validator `i` forms the fallback entry `⊥` from `D + Δ`:
of the three votes it holds, no supermajority agrees, and no root has
`f + 1` of them. -/
theorem step_entry_fb_bot (k : Nat) (i : Fin 4) (h : k = 22 + i.val) (ht : 2 ≤ t) :
    (qsys 0).tr (qth 0) (xst k t) (.entry_fb_bot i ()) (xst (k + 1) t) := by
  subst h; xexpose
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  and_intros
  all_goals try xclose1
  · rcases (show i.val < 3 ∨ i.val = 3 by omega) with hi | hi
    · xquorum
    · xquorum3
  · intro a ha x hl
    rcases x with _ | ⟨⟨⟩⟩
    · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {1, 2} (by simp; omega)
      refine ⟨z, hz, fun e hv _ heq => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hzT
      rcases hv with ⟨-, rfl⟩ | ⟨h1, h2, -⟩
      · simp [E1_apply] at heq
      · have : ((1 : Fin 4) : ℕ) = 1 := rfl
        have : ((2 : Fin 4) : ℕ) = 2 := rfl
        omega
    · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {0, 3} (by simp; omega)
      refine ⟨z, hz, fun e hv _ heq => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hzT
      rcases hv with ⟨hz0, -⟩ | ⟨-, -, rfl⟩
      · have : ((3 : Fin 4) : ℕ) = 3 := rfl
        omega
      · simp [E0_apply] at heq
  · left
    intro a ha x hl hx
    rcases (show i.val < 3 ∨ i.val = 3 by omega) with hi | hi
    · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {0} (by simp; omega)
      refine ⟨z, hz, fun e hv ht heq => ?_⟩
      simp only [Finset.mem_singleton, Fin.ext_iff] at hzT
      rcases hv with ⟨hz0, rfl⟩ | ⟨-, -, rfl⟩
      · omega
      · rcases x with _ | ⟨⟨⟩⟩ <;> simp_all [E0_apply]
    · obtain ⟨z, hz, hzT⟩ := exists_mem_not a ha {3} (by simp; omega)
      refine ⟨z, hz, fun e hv ht heq => ?_⟩
      simp only [Finset.mem_singleton, Fin.ext_iff] at hzT
      rcases hv with ⟨hz0, rfl⟩ | ⟨-, -, rfl⟩
      · have : ((3 : Fin 4) : ℕ) = 3 := rfl
        omega
      · rcases x with _ | ⟨⟨⟩⟩ <;> simp_all [E0_apply]

/-- Steps 26–29: validator `i` sends its path vote `F0`. -/
theorem step_pathvote (k : Nat) (i : Fin 4) (h : k = 26 + i.val) :
    (qsys 0).tr (qth 0) (xst k t) (.pathvote i F0) (xst (k + 1) t) := by
  subst h; xexpose; xclose

/-- Steps 30–41: validator `i` receives the path vote of `s < 3`. -/
theorem step_recv_pathvote (k : Nat) (i s : Fin 4) (hs : s.val < 3)
    (h : k = 30 + 3 * i.val + s.val) :
    (qsys 0).tr (qth 0) (xst k t) (.recv_pathvote i s F0) (xst (k + 1) t) := by
  subst h; xexpose; xclose

/-- Steps 42–53: validator `i` accepts the fallback entry of `s < 3`. -/
theorem step_accept_fb (k : Nat) (i s : Fin 4) (hs : s.val < 3) (h : k = 42 + 3 * i.val + s.val) :
    (qsys 0).tr (qth 0) (xst k t) (.accept_fb i s () none) (xst (k + 1) t) := by
  subst h; xexpose; xclose

/-- Steps 54–57: validator `i` fixes the clean set `Q3 = {0, 1, 2}`. -/
theorem step_fix_clean (k : Nat) (i : Fin 4) (h : k = 54 + i.val) :
    (qsys 0).tr (qth 0) (xst k t) (.fix_clean i () Q3) (xst (k + 1) t) := by
  subst h; xexpose; xclose

/-- Steps 58–61: at `D + 2Δ`, validator `i` adopts `⊥`. -/
theorem step_adopt (k : Nat) (i : Fin 4) (h : k = 58 + i.val) (ht : 3 ≤ t) :
    (qsys 0).tr (qth 0) (xst k t) (.adopt_fb_bot i ()) (xst (k + 1) t) := by
  subst h; xexpose; and_intros
  all_goals try xclose1
  intro a ha x hl hx
  obtain ⟨z, hz, -⟩ := exists_mem_not a ha ∅ (by simp; omega)
  exact ⟨z, hz, fun _ h => absurd h hx⟩

/-- Steps 62–65: validator `i` inputs `A` to Coda. -/
theorem step_fb_input (k : Nat) (i : Fin 4) (h : k = 62 + i.val) :
    (qsys 0).tr (qth 0) (xst k t) (.fb_input i A) (xst (k + 1) t) := by
  subst h; xexpose; and_intros
  all_goals try xclose1
  · exact fun _ => rfl
  · exact xc_start _ i rfl

/-- Steps 66–121: Coda's own steps (its view `0` and the timer expiries). -/
theorem step_fb (k : Nat) (h : 66 ≤ k ∧ k < 122) :
    (qsys 0).tr (qth 0) (xst k t) (.fb_step (xc (k + 1))) (xst (k + 1) t) := by
  xexpose; and_intros
  all_goals try xclose1
  exact ⟨xcl k, xcl_isInput h, xc_steps k⟩

/-- Steps 122–125: validator `i` finalizes `Xb` from Coda's decision `A`. -/
theorem step_fallback_finalize (k : Nat) (i : Fin 4) (h : k = 122 + i.val) :
    (qsys 0).tr (qth 0) (xst k t) (.fallback_finalize i A Xb) (xst (k + 1) t) := by
  subst h; xexpose; and_intros
  all_goals try xclose1
  · show Coda.Decided (xc (122 + i.val)) i A
    simp +unfoldPartialApp [Coda.Decided, Veil.FieldRepresentation.get, xc]
  · exact fun _ => Or.inl rfl

/-- Steps 126–137: validator `i` receives the `Finalized` message of
`s < 3`. -/
theorem step_recv_finalized (k : Nat) (i s : Fin 4) (hs : s.val < 3)
    (h : k = 126 + 3 * i.val + s.val) :
    (qsys 0).tr (qth 0) (xst k t) (.recv_finalized i s Xb) (xst (k + 1) t) := by
  subst h; xexpose; xclose

/-- Steps 138–141: validator `i` halts, stopping Coda. -/
theorem step_halt (k : Nat) (i : Fin 4) (h : k = 138 + i.val) :
    (qsys 0).tr (qth 0) (xst k t) (.halt i Xb) (xst (k + 1) t) := by
  subst h; xexpose; and_intros
  all_goals try xclose1
  exact xc_stop _ i rfl

/-- **The clock moves forward**, nothing else changes. -/
theorem step_xtick (k : Nat) {t' : Nat} (h : t ≤ t') :
    (qsys 0).tr (qth 0) (xst k t) (.tick t') (xst k t') := by
  xexpose; xclose

/-! ## The labels -/

/-- **The label of the trajectory's step `k`.** -/
noncomputable def xlbl (k : Nat) : L :=
  if k = 0 then .propose 0 () (some ())
  else if k = 1 then .participate 3
  else if k = 2 then .recv_chunk 0 () (some ())
  else if k = 3 then .recv_chunk 3 () (some ())
  else if k = 4 then .vote 0 E1
  else if k = 5 then .vote 3 E1
  else if k = 6 then .decline 1 E0
  else if k = 7 then .decline 2 E0
  else if k = 8 then .participate 1
  else if k = 9 then .participate 2
  else if h : k < 19 then
    .recv_vote ⟨(k - 10) / 3, by omega⟩ ⟨(k - 10) % 3, by omega⟩ (xvote ⟨(k - 10) % 3, by omega⟩)
  else if h : k < 22 then .recv_vote 3 ⟨k - 18, by omega⟩ (xvote ⟨k - 18, by omega⟩)
  else if h : k < 26 then .entry_fb_bot ⟨k - 22, by omega⟩ ()
  else if h : k < 30 then .pathvote ⟨k - 26, by omega⟩ F0
  else if h : k < 42 then .recv_pathvote ⟨(k - 30) / 3, by omega⟩ ⟨(k - 30) % 3, by omega⟩ F0
  else if h : k < 54 then .accept_fb ⟨(k - 42) / 3, by omega⟩ ⟨(k - 42) % 3, by omega⟩ () none
  else if h : k < 58 then .fix_clean ⟨k - 54, by omega⟩ () Q3
  else if h : k < 62 then .adopt_fb_bot ⟨k - 58, by omega⟩ ()
  else if h : k < 66 then .fb_input ⟨k - 62, by omega⟩ A
  else if k < 122 then .fb_step (xc (k + 1))
  else if h : k < 126 then .fallback_finalize ⟨k - 122, by omega⟩ A Xb
  else if h : k < 138 then
    .recv_finalized ⟨(k - 126) / 3, by omega⟩ ⟨(k - 126) % 3, by omega⟩ Xb
  else if h : k < 142 then .halt ⟨k - 138, by omega⟩ Xb
  else .tick 0

/-- **The clock guards of the trajectory**: a chunk is recorded by `D = 1`
(steps 0–3), a decline is cast from `D` (steps 6 on), an entry and an
adoption from `D + 2Δ = 3` (steps 22 on). -/
def XOk (k t : Nat) : Prop := (k < 4 → t ≤ 1) ∧ (6 ≤ k → 1 ≤ t) ∧ (22 ≤ k → 3 ≤ t)

-- Reads the label of one phase.
local macro "xlb" : tactic =>
  `(tactic| (simp (disch := omega) only [xlbl, if_pos, if_neg, dif_pos, dif_neg]))

/-- **Every step of the trajectory is a transition**, at a clock reading
that meets the step's guard. -/
theorem step_xslot (k : Nat) (hk : k < 142) (ht : XOk k t) :
    (qsys 0).tr (qth 0) (xst k t) (xlbl k) (xst (k + 1) t) := by
  obtain ⟨ht1, ht2, ht3⟩ := ht
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      (10 ≤ k ∧ k < 19) ∨ (19 ≤ k ∧ k < 22) ∨ (22 ≤ k ∧ k < 26) ∨ (26 ≤ k ∧ k < 30) ∨
      (30 ≤ k ∧ k < 42) ∨ (42 ≤ k ∧ k < 54) ∨ (54 ≤ k ∧ k < 58) ∨ (58 ≤ k ∧ k < 62) ∨
      (62 ≤ k ∧ k < 66) ∨ (66 ≤ k ∧ k < 122) ∨ (122 ≤ k ∧ k < 126) ∨ (126 ≤ k ∧ k < 138) ∨
      (138 ≤ k ∧ k < 142) by omega)
    with h | h | h | h | h | h | h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩
  · subst h; exact step_propose 0 rfl
  · subst h; exact step_participate 1 3 (by decide)
  · subst h; exact step_recv_chunk 2 0 (by decide) (ht1 (by omega))
  · subst h; exact step_recv_chunk 3 3 (by decide) (ht1 (by omega))
  · subst h; exact step_vote 4 0 (by decide)
  · subst h; exact step_vote 5 3 (by decide)
  · subst h; exact step_decline 6 1 (by decide) (ht2 (by omega))
  · subst h; exact step_decline 7 2 (by decide) (ht2 (by omega))
  · subst h; exact step_participate 8 1 (by decide)
  · subst h; exact step_participate 9 2 (by decide)
  · rw [show xlbl k = .recv_vote ⟨(k - 10) / 3, by omega⟩ ⟨(k - 10) % 3, by omega⟩
      (xvote ⟨(k - 10) % 3, by omega⟩) by xlb]
    exact step_recv_vote k _ _ (Or.inl ⟨by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩)
  · rw [show xlbl k = .recv_vote 3 ⟨k - 18, by omega⟩ (xvote ⟨k - 18, by omega⟩) by xlb]
    exact step_recv_vote k _ _ (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)
  · rw [show xlbl k = .entry_fb_bot ⟨k - 22, by omega⟩ () by xlb]
    exact step_entry_fb_bot k _ (by dsimp only; omega) (by have := ht3 (by omega); omega)
  · rw [show xlbl k = .pathvote ⟨k - 26, by omega⟩ F0 by xlb]
    exact step_pathvote k _ (by dsimp only; omega)
  · rw [show xlbl k = .recv_pathvote ⟨(k - 30) / 3, by omega⟩ ⟨(k - 30) % 3, by omega⟩ F0 by xlb]
    exact step_recv_pathvote k _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show xlbl k = .accept_fb ⟨(k - 42) / 3, by omega⟩ ⟨(k - 42) % 3, by omega⟩ () none by xlb]
    exact step_accept_fb k _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show xlbl k = .fix_clean ⟨k - 54, by omega⟩ () Q3 by xlb]
    exact step_fix_clean k _ (by dsimp only; omega)
  · rw [show xlbl k = .adopt_fb_bot ⟨k - 58, by omega⟩ () by xlb]
    exact step_adopt k _ (by dsimp only; omega) (ht3 (by omega))
  · rw [show xlbl k = .fb_input ⟨k - 62, by omega⟩ A by xlb]
    exact step_fb_input k _ (by dsimp only; omega)
  · rw [show xlbl k = .fb_step (xc (k + 1)) by xlb]
    exact step_fb k ⟨h1, h2⟩
  · rw [show xlbl k = .fallback_finalize ⟨k - 122, by omega⟩ A Xb by xlb]
    exact step_fallback_finalize k _ (by dsimp only; omega)
  · rw [show xlbl k = .recv_finalized ⟨(k - 126) / 3, by omega⟩ ⟨(k - 126) % 3, by omega⟩ Xb by xlb]
    exact step_recv_finalized k _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show xlbl k = .halt ⟨k - 138, by omega⟩ Xb by xlb]
    exact step_halt k _ (by dsimp only; omega)

/-- Step 0 is validator 0's proposal. -/
theorem xlbl_propose : xlbl 0 = .propose 0 () (some ()) := rfl

/-- Steps 1, 8, 9 are the participations of validators 3, 1, 2. -/
theorem xlbl_participate {k : Nat} (h : k = 1 ∨ k = 8 ∨ k = 9) :
    xlbl k = .participate (if k = 1 then 3 else if k = 8 then 1 else 2) := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Steps 6, 7 are the declines of validators 1, 2. -/
theorem xlbl_decline {k : Nat} (h : k = 6 ∨ k = 7) :
    xlbl k = .decline (if k = 6 then 1 else 2) E0 := by
  rcases h with rfl | rfl <;> rfl

/-- Steps 22–25 are the fallback entries. -/
theorem xlbl_entry {k : Nat} (h1 : 22 ≤ k) (h2 : k < 26) :
    xlbl k = .entry_fb_bot ⟨k - 22, by omega⟩ () := by xlb

/-- Steps 62–65 are the inputs to Coda. -/
theorem xlbl_input {k : Nat} (h1 : 62 ≤ k) (h2 : k < 66) :
    xlbl k = .fb_input ⟨k - 62, by omega⟩ A := by xlb

/-- Steps 138–141 are the halts. -/
theorem xlbl_halt {k : Nat} (h1 : 138 ≤ k) (h2 : k < 142) :
    xlbl k = .halt ⟨k - 138, by omega⟩ Xb := by xlb

/-- The trajectory's labels are no inputs at steps 2–5 and from step 10 on. -/
theorem xlbl_not_input {k : Nat} (h : (2 ≤ k ∧ k < 6) ∨ 10 ≤ k) :
    ¬ QChorus.Label.isInput (xlbl k) := by
  rcases h with ⟨h1, h2⟩ | h1
  · rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl <;> exact id
  · rcases (show (10 ≤ k ∧ k < 19) ∨ (19 ≤ k ∧ k < 22) ∨ (22 ≤ k ∧ k < 26) ∨ (26 ≤ k ∧ k < 30) ∨
        (30 ≤ k ∧ k < 42) ∨ (42 ≤ k ∧ k < 54) ∨ (54 ≤ k ∧ k < 58) ∨ (58 ≤ k ∧ k < 62) ∨
        (62 ≤ k ∧ k < 66) ∨ (66 ≤ k ∧ k < 122) ∨ (122 ≤ k ∧ k < 126) ∨ (126 ≤ k ∧ k < 138) ∨
        (138 ≤ k ∧ k < 142) ∨ 142 ≤ k by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (simp (disch := omega) only [xlbl, if_pos, if_neg, dif_pos, dif_neg]; exact id)

/-! ## The states -/

/-- Who participates after `k` steps. -/
theorem participating_xst (k t : Nat) (i : Fin 4) : Participating (xst k t) i ↔
    ((i.val = 0 ∧ 0 < k) ∨ (i.val = 3 ∧ 1 < k) ∨ (i.val = 1 ∧ 8 < k) ∨ (i.val = 2 ∧ 9 < k)) := by
  simp [Participating, xst]

/-- Who has declined after `k` steps. -/
theorem declined_xst (k t : Nat) (i : Fin 4) :
    Declined (xst k t) i ↔ ((i.val = 1 ∧ 6 < k) ∨ (i.val = 2 ∧ 7 < k)) := by
  simp [Declined, xst]

/-- Who has halted after `k` steps. -/
theorem halted_xst (k t : Nat) (i : Fin 4) : Halted (xst k t) i ↔ 138 + i.val < k := by
  simp [Halted, xst]

/-- What a validator has finalized after `k` steps: `Xb`, from step
`123 + i` on. -/
theorem finalized_xst (k t : Nat) (i : Fin 4) (v : Block Unit Unit) :
    (xst k t).local_finalized i v = true ↔ v = Xb ∧ 122 + i.val < k := by
  simp [xst]

/-- The instance's clock is `t`. -/
theorem now_xst (k t : Nat) : Now (xst k t) = t := rfl

/-- **Before the trajectory starts, no rule is enabled**: nobody
participates or has declined. -/
theorem xrule_disabled_start {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) (t : Nat) :
    ¬ Enabled (qsys 0) (qth 0) (xst 0 t) l := fun he => by
  obtain ⟨h, -⟩ := active_of_rule hl ha he
  rcases h with h | h
  · rw [participating_xst] at h; omega
  · rw [declined_xst] at h; omega

/-- From step 142 on every validator has halted. -/
theorem xhalted_end {k : Nat} (hk : 142 ≤ k) (t : Nat) (i : Fin 4) : Halted (xst k t) i :=
  (halted_xst k t i).2 (by have := i.isLt; omega)

/-- **From step 142 on, no rule is enabled**: everybody has halted. -/
theorem xrule_disabled_end {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) {k : Nat}
    (hk : 142 ≤ k) (t : Nat) : ¬ Enabled (qsys 0) (qth 0) (xst k t) l := fun he =>
  (active_of_rule hl ha he).2 (xhalted_end hk t i)

/-- A message has been sent only once the trajectory has started. -/
theorem xsent_pos {k t : Nat} :
    ((∃ p R v, SentChunk (xst k t) p R v) ∨ (∃ s e, SentVote (xst k t) s e) ∨
      (∃ s f, SentPathVote (xst k t) s f) ∨ (∃ s y, SentFinalized (xst k t) s y)) → 0 < k := by
  rintro (⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
    simp [SentChunk, SentVote, SentPathVote, SentFinalized, xst] at h <;> omega

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.step_xslot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.step_xslot

/--
info: 'Composed.Witness.Mixed.xrule_disabled_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.xrule_disabled_end
