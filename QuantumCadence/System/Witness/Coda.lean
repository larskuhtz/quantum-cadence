import QuantumCadence.System.Timed
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! # The fallback witness, Coda's part

The configuration of the fallback witness and the run of Coda inside it: the
part of the composed state that Quantum Chorus holds abstractly (`fb_st`),
written out index by index of the composed run, and the proof that this run
of Coda meets every premise of Coda's timed results
(`System.FallbackWitness.crun_admissible`, `Coda.Admissible` at `Δ = 1`).
The composed run, which carries this one as its `fb_st` column, is
[Run.lean](Run.lean); the configuration, the schedule as a table and the end
statements are in [Witness.lean](../Witness.lean).

Coda runs one view, view `0` of `ℕ` (Coda's view 1, which has no leader):
the three correct validators input the same meta-block `A` at clock 3, send
`VOTE1` for it, receive each other's, lock and send `VOTE2`, receive and
accept those, and decide `A`. Then they stop, and their view timers expire at
clock 8, five `Δ` after entering the view. Every other index of the composed
run is, for Coda, a stutter: `crash 3`, which only marks validator 3 crashed,
and validator 3 is Byzantine and never takes part. So every composed step is
a transition of Coda, which makes the projection of
[PartProjection.lean](../../PartProjection.lean) the identity on indices.

Each state is a closed formula in its composed index (`cst`), as in
[Run.lean](Run.lean): a record is present at index `n` exactly when the step
that sets it comes before `n`. -/

namespace System.FallbackWitness

open QuantumCadence
open scoped QuantumCadence.Timed
open Coda (TCodaRun ModelState)

attribute [local instance] witnessQuorums witnessCounting natViewOrder
attribute [local instance high] Pi.instInhabited

/-! ## The configuration -/

/-- **The configuration**: four validators, validator 3 Byzantine (the quorum
system `System.witnessQuorums`, passed as a local instance); one proposer
(`Unit`), at validator 3; one root (`Unit`), which passes the check; the
deadlines `D = 1`, `D + Δ = 2`, `D + 2Δ = 3`; views `ℕ`, view `0` leaderless
and validator 0 the leader of every later view. -/
def cfg : Config (Fin 4) (ByzNSet 4) Unit Unit ℕ ℕ where
  pnode := fun _ => 3
  goodRoot := fun _ => true
  t_dead := 1
  t_path := 2
  t_adopt := 3
  leader := fun V l => decide (V ≠ 0 ∧ l = 0)

/-- A state of Coda at this configuration. -/
abbrev CS := FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ
/-- A label of Coda at this configuration. -/
abbrev CL := Coda.Label (Fin 4) (ByzNSet 4) Unit (Entry Unit) (FbBlock Unit Unit) ℕ
/-- Coda's transition system at this configuration. -/
noncomputable abbrev csys :=
  Coda.relationalTransitionSystem (Fin 4) (ByzNSet 4) Unit (Entry Unit) (FbBlock Unit Unit) ℕ
/-- Coda's configuration, as the composed system builds it from `cfg`. -/
abbrev cth := codaTheory cfg

/-- **The meta-block every correct validator inputs and Coda decides**: the
entry `val ⊥` for the one proposer, whose chunk no correct validator voted
for. -/
def A : FbBlock Unit Unit := fun _ => .val none
/-- `A`'s entry. -/
theorem A_apply (p : Unit) : A p = .val none := rfl

/-! ## The states -/

open Classical in
/-- **Coda's state at composed index `n`**: a closed formula in `n`. The
three correct validators enter view `0` with input `A` at `49 + i`, send
`VOTE1` at the same step, receive `s`'s at `52 + 3i + s`, lock and send
`VOTE2` at `61 + i`, receive `s`'s at `64 + 3i + s`, accept it at
`73 + 3i + s`, decide `A` at `82 + i`, stop at `97 + i`, and their timer of
view `0` expires at `101 + i`. -/
noncomputable def cst (n : Nat) : CS where
  msg_prepare _ _ _ := false
  msg_vote1 s V x := decide (V = 0 ∧ x = A ∧ s.val < 3 ∧ 49 + s.val < n)
  msg_vote2_lock s V x g := decide (V = 0 ∧ x = A ∧ g = A ∧ s.val < 3 ∧ 61 + s.val < n)
  msg_vote2_none _ _ _ := false
  msg_echo _ _ _ _ := false
  local_entered i V := decide (V = 0 ∧ i.val < 3 ∧ 49 + i.val < n)
  local_guard i V x := decide (V = 0 ∧ x = A ∧ i.val < 3 ∧ 49 + i.val < n)
  local_decided i x := decide (x = A ∧ i.val < 3 ∧ 82 + i.val < n)
  local_stopped i := decide (i.val < 3 ∧ 97 + i.val < n)
  rcv_prepare _ _ _ _ := false
  rcv_vote1 i s V x := decide (V = 0 ∧ x = A ∧ i.val < 3 ∧ s.val < 3 ∧ 52 + 3 * i.val + s.val < n)
  rcv_vote2_lock i s V x g :=
    decide (V = 0 ∧ x = A ∧ g = A ∧ i.val < 3 ∧ s.val < 3 ∧ 64 + 3 * i.val + s.val < n)
  rcv_vote2_none _ _ _ _ := false
  rcv_echo _ _ _ _ _ := false
  rcv_acc_lock i s V x g :=
    decide (V = 0 ∧ x = A ∧ g = A ∧ i.val < 3 ∧ s.val < 3 ∧ 73 + 3 * i.val + s.val < n)
  rcv_acc_none _ _ _ _ := false
  env_timer i V := decide (V = 0 ∧ i.val < 3 ∧ 101 + i.val < n)
  aux_input i x := decide (x = A ∧ i.val < 3 ∧ 49 + i.val < n)
  aux_inp i _ E := decide (E = .val none ∧ i.val < 3 ∧ 49 + i.val < n)
  aux_echoed _ _ _ := false
  aux_vote1ed V x := decide (V = 0 ∧ x = A ∧ 49 < n)
  aux_guarded V x := decide (V = 0 ∧ x = A ∧ 49 < n)
  aux_v2 s V := decide (V = 0 ∧ s.val < 3 ∧ 61 + s.val < n)
  aux_v2lock s V x := decide (V = 0 ∧ x = A ∧ s.val < 3 ∧ 61 + s.val < n)
  aux_decided V x := decide (V = 0 ∧ x = A ∧ 82 < n)
  aux_anydecided x := decide (x = A ∧ 82 < n)

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ## Unfolding the quorum system and the view order -/

/-- Validator 3 is the Byzantine one. -/
theorem byz_w (i : Fin 4) : witnessQuorums.is_byz i = decide (i.val = 3) := rfl
/-- Membership is list membership. -/
theorem member_w (a : Fin 4) (q : ByzNSet 4) : witnessQuorums.member a q = decide (a ∈ q.val) := rfl
/-- A supermajority has at least three members. -/
theorem supermajority_w (q : ByzNSet 4) : witnessQuorums.supermajority q ↔ 3 ≤ q.val.length := by
  dsimp +instances only [witnessQuorums, byzNodeSetFinGen]; omega
/-- More than a third: at least two members. -/
theorem gtt_w (q : ByzNSet 4) : witnessQuorums.greater_than_third q ↔ 2 ≤ q.val.length := Iff.rfl
/-- The first view is `0`. -/
theorem zero_w : (natViewOrder.zero : ℕ) = 0 := rfl
/-- The view order is `ℕ`'s `≤`. -/
theorem le_w (a b : ℕ) : natViewOrder.le a b ↔ a ≤ b := Iff.rfl
/-- The strict view order is `ℕ`'s `<`. -/
theorem lt_w (a b : ℕ) : natViewOrder.lt a b ↔ a < b := Iff.rfl
/-- The next view is the successor. -/
theorem next_w (a b : ℕ) : natViewOrder.next a b ↔ a + 1 = b := Iff.rfl

/-! ## Coda's steps -/

/-- Unfold a Coda transition at `cst` and simplify the field representation. -/
local macro "cexpose" : tactic =>
  `(tactic| (
    simp only [csys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp]
    simp +unfoldPartialApp [Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.sent_vote2,
      cst, cth, codaTheory, cfg, Coda.State.mk.injEq, A_apply, byz_w, member_w,
      supermajority_w, gtt_w, zero_w, le_w, lt_w, next_w, -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

/-- Close one conjunct of an unfolded transition: linear arithmetic over the
index, a function equality pointwise, or the quorum `{0, 1, 2}`. -/
local macro "cclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2], by decide, by decide, ?_⟩; intro S hS
         simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
         rcases hS with rfl | rfl | rfl <;> grind)))

/-- Close every conjunct of an unfolded transition. -/
local macro "cclose" : tactic => `(tactic| (and_intros <;> cclose1))

/-- Correct `i` inputs `A` (and enters view `0`, sending `VOTE1`) at
`49 + i`. -/
theorem c_start (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 49 + i.val) :
    csys.tr cth (cst n) (.start i A) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- `i` receives `s`'s `VOTE1` at `52 + 3i + s`. -/
theorem c_recv_vote1 (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 52 + 3 * i.val + s.val) :
    csys.tr cth (cst n) (.recv_vote1 i s 0 A) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- `i` locks `A` and sends `VOTE2` at `61 + i`. -/
theorem c_lock (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 61 + i.val) :
    csys.tr cth (cst n) (.lock i 0 A A) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- `i` receives `s`'s `VOTE2` at `64 + 3i + s`. -/
theorem c_recv_vote2 (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 64 + 3 * i.val + s.val) :
    csys.tr cth (cst n) (.recv_vote2_lock i s 0 A A) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- `i` accepts `s`'s locked `VOTE2` at `73 + 3i + s`. -/
theorem c_accept (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 73 + 3 * i.val + s.val) :
    csys.tr cth (cst n) (.accept_lock i s 0 A A) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- `i` decides `A` at `82 + i`. -/
theorem c_decide (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 82 + i.val) :
    csys.tr cth (cst n) (.decide i 0 A) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- `i` stops at `97 + i` (the input of Quantum Chorus's `halt`). -/
theorem c_stop (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 97 + i.val) :
    csys.tr cth (cst n) (.stop i) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- `i`'s timer of view `0` expires at `101 + i`. -/
theorem c_expire (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 101 + i.val) :
    csys.tr cth (cst n) (.expire_timer i 0) (cst (n + 1)) := by
  subst h; cexpose; cclose

/-- At every other index Coda stutters: `crash 3` changes nothing, since
validator 3 never holds a message. -/
theorem c_crash (n : Nat) (h : n < 49 ∨ (85 ≤ n ∧ n < 97) ∨ n = 100 ∨ 104 ≤ n) :
    csys.tr cth (cst n) (.crash 3) (cst (n + 1)) := by
  cexpose; cclose

/-- **Coda's label at composed index `n`**: the action that explains Coda's
step there. -/
def codaLbl (n : Nat) : CL :=
  if n < 49 then .crash 3
  else if h : n < 52 then .start ⟨n - 49, by omega⟩ A
  else if h : n < 61 then .recv_vote1 ⟨(n - 52) / 3, by omega⟩ ⟨(n - 52) % 3, by omega⟩ 0 A
  else if h : n < 64 then .lock ⟨n - 61, by omega⟩ 0 A A
  else if h : n < 73 then .recv_vote2_lock ⟨(n - 64) / 3, by omega⟩ ⟨(n - 64) % 3, by omega⟩ 0 A A
  else if h : n < 82 then .accept_lock ⟨(n - 73) / 3, by omega⟩ ⟨(n - 73) % 3, by omega⟩ 0 A A
  else if h : n < 85 then .decide ⟨n - 82, by omega⟩ 0 A
  else if n < 97 then .crash 3
  else if h : n < 100 then .stop ⟨n - 97, by omega⟩
  else if n < 101 then .crash 3
  else if h : n < 104 then .expire_timer ⟨n - 101, by omega⟩ 0
  else .crash 3

/-- Before the inputs: the stutter. -/
theorem codaLbl_crash0 {n : Nat} (h2 : n < 49) :
    codaLbl n = .crash 3 := by
  rw [codaLbl, if_pos h2]

/-- The inputs. -/
theorem codaLbl_start {n : Nat} (h1 : 49 ≤ n) (h2 : n < 52) :
    codaLbl n = .start ⟨n - 49, by omega⟩ A := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_pos h2]

/-- The `VOTE1` receipts. -/
theorem codaLbl_recv_vote1 {n : Nat} (h1 : 52 ≤ n) (h2 : n < 61) :
    codaLbl n = .recv_vote1 ⟨(n - 52) / 3, by omega⟩ ⟨(n - 52) % 3, by omega⟩ 0 A := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega), dif_pos h2]

/-- The locks. -/
theorem codaLbl_lock {n : Nat} (h1 : 61 ≤ n) (h2 : n < 64) :
    codaLbl n = .lock ⟨n - 61, by omega⟩ 0 A A := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_pos h2]

/-- The `VOTE2` receipts. -/
theorem codaLbl_recv_vote2 {n : Nat} (h1 : 64 ≤ n) (h2 : n < 73) :
    codaLbl n = .recv_vote2_lock ⟨(n - 64) / 3, by omega⟩ ⟨(n - 64) % 3, by omega⟩ 0 A A := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega), dif_pos h2]

/-- The acceptances. -/
theorem codaLbl_accept {n : Nat} (h1 : 73 ≤ n) (h2 : n < 82) :
    codaLbl n = .accept_lock ⟨(n - 73) / 3, by omega⟩ ⟨(n - 73) % 3, by omega⟩ 0 A A := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega),
    dif_neg (show ¬ n < 73 by omega), dif_pos h2]

/-- The decisions. -/
theorem codaLbl_decide {n : Nat} (h1 : 82 ≤ n) (h2 : n < 85) :
    codaLbl n = .decide ⟨n - 82, by omega⟩ 0 A := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega),
    dif_neg (show ¬ n < 73 by omega), dif_neg (show ¬ n < 82 by omega), dif_pos h2]

/-- Between the decisions and the stops: the stutter. -/
theorem codaLbl_crash1 {n : Nat} (h1 : 85 ≤ n) (h2 : n < 97) :
    codaLbl n = .crash 3 := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega),
    dif_neg (show ¬ n < 73 by omega), dif_neg (show ¬ n < 82 by omega),
    dif_neg (show ¬ n < 85 by omega), if_pos h2]

/-- The stops. -/
theorem codaLbl_stop {n : Nat} (h1 : 97 ≤ n) (h2 : n < 100) :
    codaLbl n = .stop ⟨n - 97, by omega⟩ := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega),
    dif_neg (show ¬ n < 73 by omega), dif_neg (show ¬ n < 82 by omega),
    dif_neg (show ¬ n < 85 by omega), if_neg (show ¬ n < 97 by omega), dif_pos h2]

/-- The clock step to 8: the stutter. -/
theorem codaLbl_crash2 {n : Nat} (h1 : 100 ≤ n) (h2 : n < 101) :
    codaLbl n = .crash 3 := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega),
    dif_neg (show ¬ n < 73 by omega), dif_neg (show ¬ n < 82 by omega),
    dif_neg (show ¬ n < 85 by omega), if_neg (show ¬ n < 97 by omega),
    dif_neg (show ¬ n < 100 by omega), if_pos h2]

/-- The timer expiries. -/
theorem codaLbl_expire {n : Nat} (h1 : 101 ≤ n) (h2 : n < 104) :
    codaLbl n = .expire_timer ⟨n - 101, by omega⟩ 0 := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega),
    dif_neg (show ¬ n < 73 by omega), dif_neg (show ¬ n < 82 by omega),
    dif_neg (show ¬ n < 85 by omega), if_neg (show ¬ n < 97 by omega),
    dif_neg (show ¬ n < 100 by omega), if_neg (show ¬ n < 101 by omega), dif_pos h2]

/-- The idle tail: the stutter. -/
theorem codaLbl_crash3 {n : Nat} (h1 : 104 ≤ n) :
    codaLbl n = .crash 3 := by
  rw [codaLbl, if_neg (show ¬ n < 49 by omega), dif_neg (show ¬ n < 52 by omega),
    dif_neg (show ¬ n < 61 by omega), dif_neg (show ¬ n < 64 by omega),
    dif_neg (show ¬ n < 73 by omega), dif_neg (show ¬ n < 82 by omega),
    dif_neg (show ¬ n < 85 by omega), if_neg (show ¬ n < 97 by omega),
    dif_neg (show ¬ n < 100 by omega), if_neg (show ¬ n < 101 by omega),
    dif_neg (show ¬ n < 104 by omega)]

/-- Discharge an index bound of a label lemma. -/
local macro "widx" : tactic => `(tactic| ((try dsimp only) <;> omega))

/-- **Every composed index is a step of Coda**, labelled `codaLbl n`. -/
theorem coda_steps (n : Nat) : csys.tr cth (cst n) (codaLbl n) (cst (n + 1)) := by
  rcases (show n < 49 ∨ (49 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 61) ∨ (61 ≤ n ∧ n < 64) ∨
      (64 ≤ n ∧ n < 73) ∨ (73 ≤ n ∧ n < 82) ∨ (82 ≤ n ∧ n < 85) ∨ (85 ≤ n ∧ n < 97) ∨
      (97 ≤ n ∧ n < 100) ∨ n = 100 ∨ (101 ≤ n ∧ n < 104) ∨ 104 ≤ n by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | h
  · rw [codaLbl_crash0 h]; exact c_crash n (by omega)
  · rw [codaLbl_start h1 h2]; exact c_start n _ (by widx) (by widx)
  · rw [codaLbl_recv_vote1 h1 h2]; exact c_recv_vote1 n _ _ (by widx) (by widx) (by widx)
  · rw [codaLbl_lock h1 h2]; exact c_lock n _ (by widx) (by widx)
  · rw [codaLbl_recv_vote2 h1 h2]; exact c_recv_vote2 n _ _ (by widx) (by widx) (by widx)
  · rw [codaLbl_accept h1 h2]; exact c_accept n _ _ (by widx) (by widx) (by widx)
  · rw [codaLbl_decide h1 h2]; exact c_decide n _ (by widx) (by widx)
  · rw [codaLbl_crash1 h1 h2]; exact c_crash n (by omega)
  · rw [codaLbl_stop h1 h2]; exact c_stop n _ (by widx) (by widx)
  · rw [codaLbl_crash2 (by omega) (by omega)]; exact c_crash n (by omega)
  · rw [codaLbl_expire h1 h2]; exact c_expire n _ (by widx) (by widx)
  · rw [codaLbl_crash3 h]; exact c_crash n (by omega)

/-! ## The clock and the run -/

/-- **The clock at composed index `n`**: 0 up to index 5, 1 up to 17, 2 up
to 45, 3 up to 100, 8 up to 104, then one unit per step. -/
def clkAt (n : Nat) : ℕ :=
  if n ≤ 5 then 0 else if n ≤ 17 then 1 else if n ≤ 45 then 2 else if n ≤ 100 then 3
  else if n ≤ 104 then 8 else n - 96

/-- The clock never runs backwards. -/
theorem clkAt_mono (n : Nat) : clkAt n ≤ clkAt (n + 1) := by
  simp only [clkAt]; split_ifs <;> omega

/-- The configuration is valid: one proposer, ordered deadlines, and a
leader schedule with a leaderless first view and a leader for every other. -/
theorem cfg_valid : cfg.Valid where
  pnode_injective _ _ _ := rfl
  dead_le_path := by decide
  path_le_adopt := by decide
  leaders :=
    { functional := fun V l l' h h' => by
        simp only [cfg, decide_eq_true_eq] at h h'
        rw [h.2, h'.2]
      exists_leader := fun V hV => ⟨0, decide_eq_true ⟨hV, rfl⟩⟩
      none_in_view1 := fun l => by
        simp only [cfg]
        exact decide_eq_false (fun h => h.1 rfl) }

/-- Coda starts in the composed system's initial Coda state. -/
theorem cst_zero : cst 0 = codaStart := by
  simp only [cst, codaStart, Coda.State.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> (repeat (apply funext; intro)) <;> simp

/-- **Coda's timed run**: the states `cst`, the labels `codaLbl`, the clock
`clkAt`, GST 0. -/
noncomputable def crun : TCodaRun cth ℕ where
  at' := cst
  lbl := codaLbl
  holds := ((fb_init_iff cfg).mpr cfg_valid.leaders).1
  starts := by rw [cst_zero]; exact codaStart_init cfg
  steps := coda_steps
  clk := clkAt
  clk_mono := clkAt_mono
  clk_unbounded t := ⟨t + 105, by simp only [clkAt]; split_ifs <;> omega⟩
  gst := 0

/-! ## Coda's premises on the run -/

/-- Evaluate an observation of Coda's state at `cst`. -/
local macro "cobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, cst, crun])

/-- Evaluate an observation of Coda's state at `cst`, in a hypothesis. -/
local macro "cobs_at" h:ident : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, cst,
      crun] at $h:ident)

/-- A correct validator is one of `0, 1, 2`. -/
theorem correct_lt {p : Fin 4} (h : ¬ witnessQuorums.is_byz p = true) : p.val < 3 := by
  rw [byz_w] at h; simp only [decide_eq_true_eq] at h; omega

/-- With GST 0, the reference time of an index is its clock. -/
theorem ref_c (m : Nat) : crun.ref m = clkAt m := by
  simp [TLRun.ref, crun]

/-- **Delivery** at `Δ = 1`: every message a correct validator sends is held
by every correct recipient from index 73 on (clock 3), and messages are
sent from index 50 on (clock 3). -/
theorem c_delivery : Coda.Delivery 1 crun := by
  intro s i msg m hs hi halive
  have hsent := (halive m le_rfl (by rw [ref_c]; exact Nat.le_succ _)).1
  have hs3 := correct_lt hs
  have hi3 := correct_lt hi
  have hm : 49 < m := by cases msg <;> cobs_at hsent <;> omega
  refine ⟨max m 73, le_max_left _ _, ?_, ?_, Or.inl ?_⟩
  · rw [ref_c]
    show clkAt m ≤ clkAt (max m 73)
    simp only [clkAt]; split_ifs <;> omega
  · rw [ref_c]
    show clkAt (max m 73) ≤ clkAt m + 1
    simp only [clkAt]; split_ifs <;> omega
  · have hmax : 73 ≤ max m 73 := le_max_right _ _
    cases msg <;> cobs_at hsent <;> cobs <;> grind

/-- Unfold an enabledness witness of a Coda transition at `cst`. -/
local macro "cunfold" h:ident : tactic =>
  `(tactic| (
    simp only [csys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp] at $h:ident
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.justified, Coda.sent_vote2,
      Coda.lock_set, Coda.none_set, Coda.guards_share,
      Veil.FieldRepresentation.get, cst, cth, codaTheory, cfg, byz_w] at $h:ident))

/-- Before the inputs and after the stops no rule of a correct validator is
enabled in Coda. -/
theorem cquiet {n : Nat} (hn : n ≤ 48 ∨ 100 ≤ n) {l : CL} (hl : l.IsRule)
    (ha : ¬ witnessQuorums.is_byz l.actor = true) : ¬ Enabled csys cth (cst n) l := by
  rintro ⟨s', htr⟩
  cases l
  all_goals first | (simp [Coda.Label.IsRule] at hl; done) | skip
  all_goals simp only [Coda.Label.actor] at ha
  all_goals have ha3 := correct_lt ha
  all_goals cunfold htr
  all_goals grind

/-- **Eagerness**: the clock moves only at indices 5, 17, 45, 100 and from
104 on, all of them before the inputs or after the stops. -/
theorem c_eager : Coda.Eager crun := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [ref_c]
  show clkAt (n + 1) ≤ clkAt n
  by_cases hq : n ≤ 48 ∨ 100 ≤ n
  · by_cases hq' : n ≤ 4 ∨ (6 ≤ n ∧ n ≤ 16) ∨ (18 ≤ n ∧ n ≤ 44) ∨ (46 ≤ n ∧ n < 100) ∨
        (101 ≤ n ∧ n ≤ 103)
    · simp only [clkAt]; split_ifs <;> omega
    · exact absurd hen (cquiet hq hl ha)
  · simp only [clkAt]; split_ifs <;> omega

/-- Only validator 3 is ever marked crashed. -/
theorem codaLbl_crash_eq {n : Nat} {i : Fin 4} (h : codaLbl n = .crash i) : i = 3 := by
  rcases (show n < 49 ∨ (49 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 61) ∨ (61 ≤ n ∧ n < 64) ∨
      (64 ≤ n ∧ n < 73) ∨ (73 ≤ n ∧ n < 82) ∨ (82 ≤ n ∧ n < 85) ∨ (85 ≤ n ∧ n < 97) ∨
      (97 ≤ n ∧ n < 100) ∨ n = 100 ∨ (101 ≤ n ∧ n < 104) ∨ 104 ≤ n by omega)
    with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | h' | ⟨h1, h2⟩ | h'
  · rw [codaLbl_crash0 h'] at h; exact (Coda.Label.crash.inj h).symm
  · rw [codaLbl_start h1 h2] at h; cases h
  · rw [codaLbl_recv_vote1 h1 h2] at h; cases h
  · rw [codaLbl_lock h1 h2] at h; cases h
  · rw [codaLbl_recv_vote2 h1 h2] at h; cases h
  · rw [codaLbl_accept h1 h2] at h; cases h
  · rw [codaLbl_decide h1 h2] at h; cases h
  · rw [codaLbl_crash1 h1 h2] at h; exact (Coda.Label.crash.inj h).symm
  · rw [codaLbl_stop h1 h2] at h; cases h
  · rw [codaLbl_crash2 (by omega) (by omega)] at h; exact (Coda.Label.crash.inj h).symm
  · rw [codaLbl_expire h1 h2] at h; cases h
  · rw [codaLbl_crash3 h'] at h; exact (Coda.Label.crash.inj h).symm

/-- **No correct validator crashes.** -/
theorem c_noCrash : Coda.NoCrashAfterGst crun := by
  intro n i hi h
  have := codaLbl_crash_eq h
  subst this
  exact absurd rfl hi

/-- The timer expiries are those of view `0` at `101 + i`. -/
theorem codaLbl_expire_eq {n : Nat} {i : Fin 4} {V : ℕ} (h : codaLbl n = .expire_timer i V) :
    V = 0 ∧ i.val < 3 ∧ n = 101 + i.val := by
  rcases (show n < 49 ∨ (49 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 61) ∨ (61 ≤ n ∧ n < 64) ∨
      (64 ≤ n ∧ n < 73) ∨ (73 ≤ n ∧ n < 82) ∨ (82 ≤ n ∧ n < 85) ∨ (85 ≤ n ∧ n < 97) ∨
      (97 ≤ n ∧ n < 100) ∨ n = 100 ∨ (101 ≤ n ∧ n < 104) ∨ 104 ≤ n by omega)
    with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | h' | ⟨h1, h2⟩ | h'
  · rw [codaLbl_crash0 h'] at h; cases h
  · rw [codaLbl_start h1 h2] at h; cases h
  · rw [codaLbl_recv_vote1 h1 h2] at h; cases h
  · rw [codaLbl_lock h1 h2] at h; cases h
  · rw [codaLbl_recv_vote2 h1 h2] at h; cases h
  · rw [codaLbl_accept h1 h2] at h; cases h
  · rw [codaLbl_decide h1 h2] at h; cases h
  · rw [codaLbl_crash1 h1 h2] at h; cases h
  · rw [codaLbl_stop h1 h2] at h; cases h
  · rw [codaLbl_crash2 (by omega) (by omega)] at h; cases h
  · rw [codaLbl_expire h1 h2] at h
    simp only [Coda.Label.expire_timer.injEq, Fin.ext_iff] at h
    obtain ⟨h3, h4⟩ := h
    exact ⟨h4.symm, by omega, by omega⟩
  · rw [codaLbl_crash3 h'] at h; cases h

/-- Correct `i` enters view `0` at index `50 + i` and no other view. -/
theorem entersAt_eq {i : Fin 4} {V : ℕ} {m : Nat} (h : Coda.EntersAt crun i V m) :
    V = 0 ∧ i.val < 3 ∧ m = 50 + i.val := by
  obtain ⟨he, hbef⟩ := h
  cobs_at he
  refine ⟨he.1, he.2.1, ?_⟩
  by_contra hne
  apply hbef (50 + i.val) (by omega)
  cobs
  omega

/-- **Punctual timers** at `Δ = 1`: each timer, set at clock 3, expires at
clock 8, exactly five `Δ` later. -/
theorem c_punctual : Coda.TimerPunctual 1 crun where
  notEarly m i V _ hent _ n hl := by
    obtain ⟨-, -, rfl⟩ := entersAt_eq hent
    obtain ⟨-, -, rfl⟩ := codaLbl_expire_eq hl
    show clkAt (50 + i.val) + 5 • 1 ≤ clkAt (101 + i.val + 1)
    rw [show (5 • 1 : ℕ) = 5 from rfl]
    simp only [clkAt]; split_ifs <;> omega
  onTime m i V _ hent _ := by
    obtain ⟨rfl, hi3, rfl⟩ := entersAt_eq hent
    refine ⟨101 + i.val, ?_, ?_⟩
    · show codaLbl (101 + i.val) = _
      rw [codaLbl_expire (by omega) (by omega)]
      simp only [Coda.Label.expire_timer.injEq, Fin.ext_iff, and_true]; omega
    · show clkAt (101 + i.val + 1) = clkAt (50 + i.val) + 5 • 1
      rw [show (5 • 1 : ℕ) = 5 from rfl]
      simp only [clkAt]; split_ifs <;> omega
  beforeGst _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- **Leader rotation**: within every two views a correct validator
(validator 0) leads one. -/
theorem c_rotation : Coda.LeaderRotation 2 cth := by
  intro V
  refine ⟨1, V + 1, by omega, ⟨V, rfl, rfl⟩, 0, ?_, ?_⟩
  · simp [cth, codaTheory, cfg]
  · rw [byz_w]; decide

/-- **Coda's run meets every premise of Coda's timed results** at `Δ = 1`. -/
theorem crun_admissible : Coda.Admissible 1 crun :=
  ⟨c_delivery, c_eager, c_noCrash, c_punctual, ⟨2, c_rotation⟩⟩

end System.FallbackWitness
