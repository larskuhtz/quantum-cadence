import QuantumCadence.Composed.Witness.Slot
import QuantumCadence.System.Witness.Coda

/-! # Composed.WitnessByz.Slot — one slot's Quantum Chorus with a Byzantine validator that sends

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R5.
The trajectory of one slot's instance of Quantum Chorus over Coda in the
composed run with a Byzantine validator ([WitnessByz.lean](../WitnessByz.lean)):
the fast path of the composed witness's slot
([Witness/Slot.lean](../Witness/Slot.lean)), at the quorum system
`System.witnessQuorums`, in which validator 3 is Byzantine.

* Validators 0, 1, 2 are correct and run the fast path as in the composed
  witness: validator 0 proposes, 1 and 2 start participating, each receives
  its chunk and votes, receives every vote, computes its fast entry, sends its
  path vote and speculates, receives every path vote, fast-finalizes `X`,
  receives every finalization, and halts.
* **Validator 3 is Byzantine and sends**: every correct validator receives a
  vote `E`, a path vote `F` and a `⟨Finalized, X⟩` from validator 3, by the
  disjunct `is_byz s` of `recv_vote`, `recv_pathvote` and `recv_finalized`;
  the model records no message of validator 3 (`msg_…` stays false for it),
  so these receipts are possible by that disjunct only. The receipts count:
  each correct validator's fast entry, fast-path threshold and halt are
  formed holding them.
* Validator 3 takes no step itself (it is Byzantine: every action of a
  validator requires `¬ is_byz`). The trajectory keeps the composed witness's
  numbering of 84 steps; the 21 positions at which that trajectory has
  validator 3 act (`V3`) are here the instance's `tick` to the time it
  already reads, a stutter.

* `bst k t` is the instance's state after `k` steps (`0 ≤ k ≤ 84`), with
  `now = t`; `bLbl k t` its label; `step_slot`: each of the 84 steps is a
  transition at every clock reading `t ≤ x + 1`; `step_tick`: the clock moves
  forward without changing anything else.
* At `k = 0` no rule of any validator is enabled, and at `k ≥ 84` none is
  and no message can be received: every correct validator has halted, and
  validator 3 never participates. -/

namespace Composed.WitnessByz

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness (scfg scfg_valid leaderW S L)

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder

-- See `QChorus.Witness`: the model's state and label types are elaborated
-- against `Pi.instInhabited`.
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `System.witnessQuorums` (validator 3
-- Byzantine), and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = System.witnessQuorums := rfl

/-! ## The slot's transition system -/

/-- The instance's transition system at slot `x`'s configuration, with
validator 3 Byzantine. -/
noncomputable abbrev qsys (x : ℕ) := System.rts (scfg x)

/-- The instance's theory at slot `x`'s configuration. -/
abbrev qth (x : ℕ) := System.qtheory (scfg x)

/-- Coda, the fallback consensus of every slot's instance, with validator 3
Byzantine: it depends on the leader schedule only, which every slot
shares. -/
@[implicit_reducible]
noncomputable def fbB : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => System.witnessQuorums.is_byz n) :=
  System.fbOf (scfg 0)

attribute [local instance] fbB

/-- Validator 3 is the Byzantine validator. -/
theorem byz3 : System.witnessQuorums.is_byz (3 : Fin 4) = true := rfl

/-- A correct validator is one of `0, 1, 2`. -/
theorem correct_iff (i : Fin 4) : Correct i ↔ i.val < 3 := by
  show ¬ System.witnessQuorums.is_byz i = true ↔ _
  rw [System.FallbackWitness.byz_w]; simp only [decide_eq_true_eq]; omega

/-! ## The states -/

/-- **The positions at which the composed witness's trajectory has
validator 3 act**: its participation (3), chunk receipt (7), vote (11), vote
receipts (24–27), fast entry (31), path vote (35), speculation (39), path
vote receipts (52–55), fast-path threshold (59), fast finalization (63),
`Finalized` receipts (76–79) and halt (83). Here they are stutters. -/
def V3 (k : ℕ) : Prop :=
  k = 3 ∨ k = 7 ∨ k = 11 ∨ (24 ≤ k ∧ k ≤ 27) ∨ k = 31 ∨ k = 35 ∨ k = 39 ∨ (52 ≤ k ∧ k ≤ 55) ∨
    k = 59 ∨ k = 63 ∨ (76 ≤ k ∧ k ≤ 79) ∨ k = 83

instance (k : ℕ) : Decidable (V3 k) := by unfold V3; infer_instance

/-- Coda's state after `k` steps: the initial state, with correct validator
`j` stopped once its `halt` (step `80 + j`) is past. -/
def bfbAt (k : Nat) : System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (j.val < 3 ∧ 80 + j.val < k) }

/-- **The instance's state after `k` steps, with `now = t`.** Each record
of a correct validator is set once the step that sets it is past; validator
3's records are never set, and no message of validator 3 is recorded. The
correct validators' receipts from validator 3 (`rcv_vote i 3`,
`rcv_pathvote i 3`, `rcv_finalized i 3`) are set like those from the
others. -/
def bst (k t : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < k)
  msg_vote s e := decide (e = QChorus.Witness.E ∧ s.val < 3 ∧ 8 + s.val < k)
  msg_pathvote s f := decide (f = QChorus.Witness.F ∧ s.val < 3 ∧ 32 + s.val < k)
  msg_finalized s x := decide (x = QChorus.Witness.X ∧ s.val < 3 ∧ 60 + s.val < k)
  local_participating i := decide (i.val < 3 ∧ i.val < k)
  local_declined _ := false
  local_halted i := decide (i.val < 3 ∧ 80 + i.val < k)
  rcv_chunk i _ v := decide (v = some () ∧ i.val < 3 ∧ 4 + i.val < k)
  rcv_vote i s e := decide (e = QChorus.Witness.E ∧ i.val < 3 ∧ 12 + 4 * i.val + s.val < k)
  local_efast i _ v := decide (v = some () ∧ i.val < 3 ∧ 28 + i.val < k)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = QChorus.Witness.F ∧ i.val < 3 ∧ 40 + 4 * i.val + s.val < k)
  local_fastq i _ v := decide (v = some () ∧ i.val < 3 ∧ 56 + i.val < k)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = QChorus.Witness.X ∧ i.val < 3 ∧ 64 + 4 * i.val + s.val < k)
  local_spec i x := decide (x = QChorus.Witness.X ∧ i.val < 3 ∧ 36 + i.val < k)
  local_finalized i x := decide (x = QChorus.Witness.X ∧ i.val < 3 ∧ 60 + i.val < k)
  now := t
  fb_st := bfbAt k
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 56 < k)
  aux_fin_fast x := decide (x = QChorus.Witness.X ∧ 60 < k)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 56 < k)

/-- **The label of step `k`, at clock `t`**: the composed witness's
(`QChorus.Witness.lblAt k`), or the `tick` to `t` where that one is
validator 3's. -/
def bLbl (k t : Nat) : L := if V3 k then .tick t else QChorus.Witness.lblAt k

/-! ## The steps -/

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of the run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

-- Exposes a Quantum Chorus transition between two `bst` states as a
-- conjunction over the step count and the clock (as in
-- `Composed.Witness.Slot`, at `System.witnessQuorums`).
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [qsys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, bst, qth, System.qtheory, scfg, QChorus.State.mk.injEq,
      bfbAt, Coda.State.mk.injEq, QChorus.Witness.E_apply, QChorus.Witness.F_apply,
      QChorus.Witness.X_apply, System.good, System.FallbackWitness.byz_w,
      System.FallbackWitness.member_w, System.FallbackWitness.supermajority_w,
      System.FallbackWitness.gtt_w, -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- The same for the Coda transition inside `halt` (its `stop`).
local macro "wcoda" : tactic =>
  `(tactic| (
    simp +instances only [fbB, System.fbOf, Coda.fallbackConsensusSafety,
      Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, Coda.State.mk.injEq, System.FallbackWitness.byz_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- Closes one conjunct: arithmetic over the step count, an equation between
-- vectors, or a quorum existential (all four validators, validator 3's
-- messages received through `is_byz`).
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2, 3], by decide, by decide, ?_⟩; intro S hS; clear hS; grind)))

-- Closes every conjunct.
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

variable {x t : ℕ}

/-- Step 0: validator 0 proposes the value `()`, starts participating, and
sends every validator its chunk. -/
theorem step_propose (k : Nat) (h : k = 0) :
    (qsys x).tr (qth x) (bst k t) (.propose 0 () (some ())) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 1–2: validator `i ∈ {1, 2}` starts participating. -/
theorem step_participate (k : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (h3 : i.val < 3) (h : k = i.val) :
    (qsys x).tr (qth x) (bst k t) (.participate i) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 4–6: correct validator `i` receives its chunk, by `D`. -/
theorem step_recv_chunk (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 4 + i.val)
    (ht : t ≤ x + 1) :
    (qsys x).tr (qth x) (bst k t) (.recv_chunk i () (some ())) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 8–10: correct validator `i` votes `E`, as soon as it holds every
chunk. -/
theorem step_vote (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 8 + i.val) :
    (qsys x).tr (qth x) (bst k t) (.vote i QChorus.Witness.E) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 12–23: correct validator `i` receives the vote of `s`; from
`s = 3` through the disjunct `is_byz s`. -/
theorem step_recv_vote (k : Nat) (i s : Fin 4) (h3 : i.val < 3) (h : k = 12 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (bst k t) (.recv_vote i s QChorus.Witness.E) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 28–30: correct validator `i` computes the fast entry `()`. -/
theorem step_entry_fast (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 28 + i.val) :
    (qsys x).tr (qth x) (bst k t) (.entry_fast i () (some ())) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 32–34: correct validator `i` sends its path vote `F`. -/
theorem step_pathvote (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 32 + i.val) :
    (qsys x).tr (qth x) (bst k t) (.pathvote i QChorus.Witness.F) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 36–38: correct validator `i` speculatively finalizes `X`. -/
theorem step_speculate (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 36 + i.val) :
    (qsys x).tr (qth x) (bst k t) (.speculate i QChorus.Witness.X) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 40–51: correct validator `i` receives the path vote of `s`; from
`s = 3` through the disjunct `is_byz s`. -/
theorem step_recv_pathvote (k : Nat) (i s : Fin 4) (h3 : i.val < 3)
    (h : k = 40 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (bst k t) (.recv_pathvote i s QChorus.Witness.F) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 56–58: correct validator `i` records a supermajority of fast path
votes. -/
theorem step_note_fast (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 56 + i.val) :
    (qsys x).tr (qth x) (bst k t) (.note_fast i () (some ())) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 60–62: correct validator `i` fast-finalizes `X`. -/
theorem step_fast_finalize (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 60 + i.val) :
    (qsys x).tr (qth x) (bst k t) (.fast_finalize i QChorus.Witness.X) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 64–75: correct validator `i` receives the finalization of `s`;
from `s = 3` through the disjunct `is_byz s`. -/
theorem step_recv_finalized (k : Nat) (i s : Fin 4) (h3 : i.val < 3)
    (h : k = 64 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (bst k t) (.recv_finalized i s QChorus.Witness.X) (bst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 80–82: correct validator `i` halts and stops Coda. -/
theorem step_halt (k : Nat) (i : Fin 4) (h3 : i.val < 3) (h : k = 80 + i.val) :
    (qsys x).tr (qth x) (bst k t) (.halt i QChorus.Witness.X) (bst (k + 1) t) := by
  subst h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp only [Fin.ext_iff]; simp; omega
  rcases hi with rfl | rfl | rfl <;>
    (wexpose; and_intros <;> first | wclose1 | (wcoda; wclose))

/-- **The clock moves forward**, nothing else changes. -/
theorem step_tick (k : Nat) {t' : Nat} (h : t ≤ t') :
    (qsys x).tr (qth x) (bst k t) (.tick t') (bst k t') := by
  wexpose; wclose

/-- At a position of validator 3 nothing changes. -/
theorem bst_V3 {k : Nat} (h : V3 k) (t : Nat) : bst (k + 1) t = bst k t := by
  unfold V3 at h
  simp only [bst, bfbAt, QChorus.State.mk.injEq, Coda.State.mk.injEq]
  rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ | rfl | rfl | rfl | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | rfl <;>
  and_intros <;> first | trivial | rfl |
    ((repeat (apply funext; intro)); simp only [decide_eq_decide]; grind)

/-- **A position of validator 3 is a stutter**: the `tick` to the time the
instance reads. -/
theorem step_V3 (k : Nat) (h : V3 k) :
    (qsys x).tr (qth x) (bst k t) (.tick t) (bst (k + 1) t) := by
  rw [bst_V3 h]; exact step_tick k le_rfl

/-- **Every step of the trajectory is a transition**, at a clock reading no
later than `D = x + 1`. -/
theorem step_slot (k : Nat) (hk : k < 84) (ht : t ≤ x + 1) :
    (qsys x).tr (qth x) (bst k t) (bLbl k t) (bst (k + 1) t) := by
  open QChorus.Witness in
  by_cases hv : V3 k
  · rw [bLbl, if_pos hv]; exact step_V3 k hv
  rw [bLbl, if_neg hv]
  unfold V3 at hv
  rcases (show k = 0 ∨ (1 ≤ k ∧ k < 4) ∨ (4 ≤ k ∧ k < 8) ∨ (8 ≤ k ∧ k < 12) ∨ (12 ≤ k ∧ k < 28) ∨
      (28 ≤ k ∧ k < 32) ∨ (32 ≤ k ∧ k < 36) ∨ (36 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 56) ∨
      (56 ≤ k ∧ k < 60) ∨ (60 ≤ k ∧ k < 64) ∨ (64 ≤ k ∧ k < 80) ∨ (80 ≤ k ∧ k < 84) by
      omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lbl_propose h]; exact step_propose k h
  · rw [lbl_participate h1 h2]
    exact step_participate k _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only)
  · rw [lbl_recv_chunk h1 h2]; exact step_recv_chunk k _ (by dsimp only; omega) (by dsimp only; omega) ht
  · rw [lbl_vote h1 h2]; exact step_vote k _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_recv_vote h1 h2]; exact step_recv_vote k _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_entry_fast h1 h2]; exact step_entry_fast k _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_pathvote h1 h2]; exact step_pathvote k _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_speculate h1 h2]; exact step_speculate k _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_recv_pathvote h1 h2]
    exact step_recv_pathvote k _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_note_fast h1 h2]; exact step_note_fast k _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_fast_finalize h1 h2]
    exact step_fast_finalize k _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_recv_finalized h1 h2]
    exact step_recv_finalized k _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [lbl_halt h1 h2]; exact step_halt k _ (by dsimp only; omega) (by dsimp only; omega)

/-- `bst 0 0` is an initial state. -/
theorem bst_init : (qsys x).init (qth x) (bst 0 0) := by
  simp only [qsys, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, bst, qth, System.qtheory, scfg, QChorus.State.mk.injEq,
      bfbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

/-- The labels of the trajectory are no inputs at validator 3's positions
and from step 4 on. -/
theorem bLbl_not_input {k t : Nat} (h1 : 4 ≤ k ∨ V3 k) (h2 : k < 84) :
    ¬ QChorus.Label.isInput (bLbl k t) := by
  by_cases hv : V3 k
  · rw [bLbl, if_pos hv]; exact id
  · rw [bLbl, if_neg hv]
    exact Composed.Witness.lblAt_not_input (h1.resolve_right hv) h2

/-! ## The states at which the clock moves -/

/-- Who participates after `k` steps: the correct validators that have
started. -/
theorem participating_bst (k t : Nat) (i : Fin 4) :
    Participating (bst k t) i ↔ i.val < 3 ∧ i.val < k := by
  simp [Participating, bst]

/-- Who has halted after `k` steps. -/
theorem halted_bst (k t : Nat) (i : Fin 4) : Halted (bst k t) i ↔ i.val < 3 ∧ 80 + i.val < k := by
  simp [Halted, bst]

/-- Who has declined: nobody. -/
theorem declined_bst (k t : Nat) (i : Fin 4) : ¬ Declined (bst k t) i := by
  simp [Declined, bst]

/-- The instance's clock is `t`. -/
theorem now_bst (k t : Nat) : Now (bst k t) = t := rfl

open Liveness in
/-- A rule of validator `i` that is enabled has `i` active. -/
theorem active_of_rule {st : S} {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i)
    (he : Enabled (qsys x) (qth x) st l) : Active st i ∧ ¬ Halted st i := by
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => exact ⟨Or.inl (enabled_vote_iff.mp he).1.2.1, (enabled_vote_iff.mp he).1.2.2⟩
  case entry_fast =>
    have h := (enabled_entry_fast_iff.mp he).1
    exact ⟨h.2.1.elim Or.inl (fun h => Or.inr h.1), h.2.2⟩
  case entry_fb_root =>
    exact ⟨Or.inl (enabled_entry_fb_root_iff.mp he).1.2.1, (enabled_entry_fb_root_iff.mp he).1.2.2⟩
  case entry_fb_bot =>
    exact ⟨Or.inl (enabled_entry_fb_bot_iff.mp he).1.2.1, (enabled_entry_fb_bot_iff.mp he).1.2.2⟩
  case pathvote =>
    have h := (enabled_pathvote_iff.mp he).1
    exact ⟨h.2.1.elim Or.inl (fun h => Or.inr h.1), h.2.2⟩
  case speculate =>
    exact ⟨Or.inl (enabled_speculate_iff.mp he).1.2.1, (enabled_speculate_iff.mp he).1.2.2⟩
  case note_fast =>
    have h := (enabled_note_fast_iff.mp he).1
    exact ⟨h.2.1.elim Or.inl (fun h => Or.inr h.1), h.2.2⟩
  case fast_finalize =>
    have h := (enabled_fast_finalize_iff.mp he).1
    exact ⟨h.2.1.elim Or.inl (fun h => Or.inr h.1), h.2.2⟩
  case accept_fast =>
    exact ⟨Or.inl (enabled_accept_fast_iff.mp he).1.2.1, (enabled_accept_fast_iff.mp he).1.2.2⟩
  case accept_fb =>
    exact ⟨Or.inl (enabled_accept_fb_iff.mp he).1.2.1, (enabled_accept_fb_iff.mp he).1.2.2⟩
  case fix_clean =>
    exact ⟨Or.inl (enabled_fix_clean_iff.mp he).1.2.1, (enabled_fix_clean_iff.mp he).1.2.2⟩
  case adopt_fast =>
    exact ⟨Or.inl (enabled_adopt_fast_iff.mp he).1.2.1, (enabled_adopt_fast_iff.mp he).1.2.2⟩
  case adopt_fb_root =>
    exact ⟨Or.inl (enabled_adopt_fb_root_iff.mp he).1.2.1, (enabled_adopt_fb_root_iff.mp he).1.2.2⟩
  case adopt_fb_bot =>
    exact ⟨Or.inl (enabled_adopt_fb_bot_iff.mp he).1.2.1, (enabled_adopt_fb_bot_iff.mp he).1.2.2⟩
  case fb_input =>
    exact ⟨Or.inl (enabled_fb_input_iff.mp he).1.2.1, (enabled_fb_input_iff.mp he).1.2.2⟩
  case fallback_finalize =>
    exact ⟨Or.inl (enabled_fallback_finalize_iff.mp he).1.2.1,
      (enabled_fallback_finalize_iff.mp he).1.2.2⟩
  case echo_finalize => exact (enabled_echo_finalize_iff.mp he).1.2
  case halt => exact (enabled_halt_iff.mp he).1.2

/-- **Before the trajectory starts, no rule is enabled**: nobody
participates or has declined. -/
theorem rule_disabled_start {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) (t : Nat) :
    ¬ Enabled (qsys x) (qth x) (bst 0 t) l := fun he => by
  obtain ⟨h, -⟩ := active_of_rule hl ha he
  rcases h with h | h
  · exact absurd ((participating_bst 0 t i).1 h).2 (Nat.not_lt_zero _)
  · exact declined_bst 0 t i h

/-- **After the trajectory, no rule is enabled**: every correct validator
has halted, and validator 3 is not active. -/
theorem rule_disabled_end {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) {k : Nat}
    (hk : 84 ≤ k) (t : Nat) : ¬ Enabled (qsys x) (qth x) (bst k t) l := fun he => by
  obtain ⟨h, hh⟩ := active_of_rule hl ha he
  rcases h with h | h
  · exact hh ((halted_bst k t i).2 ⟨((participating_bst k t i).1 h).1, by omega⟩)
  · exact declined_bst k t i h

/-- After the trajectory, every correct validator has halted. -/
theorem halted_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i : Fin 4) (hi : Correct i) :
    Halted (bst k t) i :=
  (halted_bst k t i).2 ⟨(correct_iff i).1 hi, by have := i.isLt; omega⟩

/-- After the trajectory, no chunk can be received by a correct
validator. -/
theorem recv_chunk_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i : Fin 4) (hi : Correct i)
    (p : Unit) (v : Val Unit) : ¬ Enabled (qsys x) (qth x) (bst k t) (.recv_chunk i p v) := fun he =>
  (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (halted_end hk t i hi)

/-- After the trajectory, no vote can be received by a correct validator. -/
theorem recv_vote_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i s : Fin 4) (hi : Correct i)
    (e : System.VoteVec Unit Unit) : ¬ Enabled (qsys x) (qth x) (bst k t) (.recv_vote i s e) :=
  fun he => (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (halted_end hk t i hi)

/-- After the trajectory, no path vote can be received by a correct
validator. -/
theorem recv_pathvote_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i s : Fin 4)
    (hi : Correct i) (f : System.PathVec Unit Unit) :
    ¬ Enabled (qsys x) (qth x) (bst k t) (.recv_pathvote i s f) :=
  fun he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (halted_end hk t i hi)

/-- After the trajectory, no finalization can be received by a correct
validator. -/
theorem recv_finalized_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i s : Fin 4)
    (hi : Correct i) (y : Block Unit Unit) :
    ¬ Enabled (qsys x) (qth x) (bst k t) (.recv_finalized i s y) :=
  fun he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (halted_end hk t i hi)

/-- A message has been sent only once the trajectory has started. -/
theorem sent_pos {k t : Nat} :
    ((∃ p R v, SentChunk (bst k t) p R v) ∨ (∃ s e, SentVote (bst k t) s e) ∨
      (∃ s f, SentPathVote (bst k t) s f) ∨ (∃ s y, SentFinalized (bst k t) s y)) → 0 < k := by
  rintro (⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
    simp [SentChunk, SentVote, SentPathVote, SentFinalized, bst] at h <;> omega

/-- Nobody ever inputs to Coda: Coda's state records no input. -/
theorem no_input (k t : Nat) (i : Fin 4) (a : FbBlock Unit Unit) :
    ¬ fbB.hasInput (fbPart (bst k t)) i a := by
  simp +instances [fbB, System.fbOf, Coda.fallbackConsensusSafety, Coda.HasInput,
    fbPart, bst, bfbAt, System.codaStart, Veil.FieldRepresentation.get]

/-! ## Validator 3's messages -/

/-- **Validator 3 sends nothing the model records**: no vote, path vote or
`Finalized` message of validator 3 is ever in `msg_…`. What the correct
validators receive from it, they receive through the disjunct `is_byz s`. -/
theorem byz_not_sent (k t : Nat) :
    (∀ e, ¬ SentVote (bst k t) 3 e) ∧ (∀ f, ¬ SentPathVote (bst k t) 3 f) ∧
      (∀ y, ¬ SentFinalized (bst k t) 3 y) := by
  refine ⟨fun e => ?_, fun f => ?_, fun y => ?_⟩ <;>
    simp [SentVote, SentPathVote, SentFinalized, bst]

/-- **The correct validators hold validator 3's messages**: after step
`12 + 4i + 3` correct validator `i` holds validator 3's vote `E`, after
`40 + 4i + 3` its path vote `F`, after `64 + 4i + 3` its `⟨Finalized, X⟩`. -/
theorem holds_byz (k t : Nat) (i : Fin 4) (hi : i.val < 3) :
    (15 + 4 * i.val < k → HoldsVote (bst k t) i 3 QChorus.Witness.E) ∧
      (43 + 4 * i.val < k → HoldsPathVote (bst k t) i 3 QChorus.Witness.F) ∧
      (67 + 4 * i.val < k → HoldsFinalized (bst k t) i 3 QChorus.Witness.X) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [HoldsVote, HoldsPathVote, HoldsFinalized, bst] <;> omega

end Composed.WitnessByz

/-! ## The pinned trust base -/

/--
info: 'Composed.WitnessByz.step_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.step_slot

/--
info: 'Composed.WitnessByz.rule_disabled_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.rule_disabled_end
