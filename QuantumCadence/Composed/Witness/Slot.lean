import QuantumCadence.QChorus.Witness
import QuantumCadence.QChorus.Compose
import QuantumCadence.Composed.Witness.Periodic

/-! # Composed.Witness.Slot — one slot's Quantum Chorus, as the composed witness runs it

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, stage X3. The
trajectory of one slot's instance of Quantum Chorus over Coda in the
composed witness ([Witness.lean](../Witness.lean)): the fast path of the
Quantum Chorus witness ([QChorus/Witness.lean](../../QChorus/Witness.lean)),
run at the configuration of slot `x` (`scfg x`: deadline `D = x + 1`,
`D + Δ = x + 2`, `D + 2Δ = x + 3`, validator 0 the one proposer) and with
the model's clock `now` a parameter.

* `qst k t` is the instance's state after `k` steps of the trajectory
  (`0 ≤ k ≤ 84`), with `now = t`. Its labels are the Quantum Chorus
  witness's (`QChorus.Witness.lblAt`): validator 0 proposes, the others
  start participating, every validator receives its chunk and votes,
  receives every vote, computes its fast entry, sends its path vote and
  speculates, receives every path vote, fast-finalizes `X`, receives every
  finalization, and halts.
* `step_slot`: each of the 84 steps is a transition at every clock reading
  `t ≤ x + 1` (a chunk is recorded only up to `D`); `step_tick`: the clock
  moves forward without changing anything else.
* At `k = 0` no rule of any validator is enabled, since nobody participates
  or has declined; at `k = 84` none is, and no message can be received,
  since everybody has halted (`rule_disabled_start`, `rule_disabled_end`,
  `recv_*_disabled_end`). These are the only states at which the composed
  witness moves the clock while the instance is between two of its steps. -/

namespace Composed.Witness

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder

-- See `QChorus.Witness`: the model's state and label types are elaborated
-- against `Pi.instInhabited`.
attribute [local instance high] Pi.instInhabited

/-! ## The slot's configuration -/

/-- Coda's leader schedule, shared by every slot: view 0 (Coda's view 1)
has no leader, validator 0 leads every later view. -/
def leaderW : ℕ → Fin 4 → Bool := fun V l => decide (V ≠ 0 ∧ l = 0)

/-- **Slot `x`'s configuration** of Quantum Chorus over Coda: validator 0
is the one proposer, every root passes the check, `D = x + 1`,
`D + Δ = x + 2`, `D + 2Δ = x + 3` at `Δ = 1`, and the shared leader
schedule. -/
def scfg (x : ℕ) : System.Config (Fin 4) (ByzNSet 4) Unit Unit ℕ ℕ where
  pnode := fun _ => 0
  goodRoot := fun _ => true
  t_dead := x + 1
  t_path := x + 2
  t_adopt := x + 3
  leader := leaderW

/-- Every slot's configuration meets the model's `assumption`s. -/
theorem scfg_valid (x : ℕ) : (scfg x).Valid where
  pnode_injective _ _ _ := rfl
  dead_le_path := by simp [scfg]
  path_le_adopt := by simp [scfg]
  leaders :=
    { functional := fun V l l' h h' => by
        simp only [scfg, leaderW, decide_eq_true_eq] at h h'
        rw [h.2, h'.2]
      exists_leader := fun V hV => ⟨0, decide_eq_true ⟨hV, rfl⟩⟩
      none_in_view1 := fun l => by
        simp only [scfg, leaderW]
        exact decide_eq_false (fun h => h.1 rfl) }

/-- The state of one instance. -/
abbrev S := QChorus.Witness.S

/-- The labels of one instance. -/
abbrev L := QChorus.Witness.L

/-- The instance's transition system at slot `x`'s configuration. -/
noncomputable abbrev qsys (x : ℕ) := System.rts (scfg x)

/-- The instance's theory at slot `x`'s configuration. -/
abbrev qth (x : ℕ) := System.qtheory (scfg x)

/-- Coda, the fallback consensus of every slot's instance: it depends on the
leader schedule only, which every slot shares. -/
@[implicit_reducible]
noncomputable def fbS : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => QChorus.Witness.nsetW.is_byz n) :=
  System.fbOf (scfg 0)

attribute [local instance] fbS

/-! ## The states -/

/-- Coda's state after `k` steps of the trajectory: the initial state, with
validator `j` stopped once its `halt` (step `80 + j`) is past. -/
def fbAt (k : Nat) : System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (80 + j.val < k) }

/-- **The instance's state after `k` steps, with `now = t`**: the Quantum
Chorus witness's state at index `k`, its clock set to `t`. Each record is
set once the step that sets it is past. -/
def qst (k t : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < k)
  msg_vote s e := decide (e = QChorus.Witness.E ∧ 8 + s.val < k)
  msg_pathvote s f := decide (f = QChorus.Witness.F ∧ 32 + s.val < k)
  msg_finalized s x := decide (x = QChorus.Witness.X ∧ 60 + s.val < k)
  local_participating i := decide (i.val < k)
  local_declined _ := false
  local_halted i := decide (80 + i.val < k)
  rcv_chunk i _ v := decide (v = some () ∧ 4 + i.val < k)
  rcv_vote i s e := decide (e = QChorus.Witness.E ∧ 12 + 4 * i.val + s.val < k)
  local_efast i _ v := decide (v = some () ∧ 28 + i.val < k)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = QChorus.Witness.F ∧ 40 + 4 * i.val + s.val < k)
  local_fastq i _ v := decide (v = some () ∧ 56 + i.val < k)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = QChorus.Witness.X ∧ 64 + 4 * i.val + s.val < k)
  local_spec i x := decide (x = QChorus.Witness.X ∧ 36 + i.val < k)
  local_finalized i x := decide (x = QChorus.Witness.X ∧ 60 + i.val < k)
  now := t
  fb_st := fbAt k
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 56 < k)
  aux_fin_fast x := decide (x = QChorus.Witness.X ∧ 60 < k)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 56 < k)

/-! ## The steps -/

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of the run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

-- Exposes a Quantum Chorus transition between two `qst` states as a
-- conjunction over the step count and the clock. `Veil.funextEq` is
-- excluded: it turns the equations between vectors pointwise and loses the
-- witnesses of `∃ e, …`.
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [qsys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, qst, qth, System.qtheory, scfg, QChorus.State.mk.injEq,
      fbAt, Coda.State.mk.injEq, QChorus.Witness.E_apply, QChorus.Witness.F_apply,
      QChorus.Witness.X_apply, System.good, QChorus.Witness.byz_w, QChorus.Witness.member_w,
      QChorus.Witness.supermajority_w, QChorus.Witness.gtt_w, -Fin.val_fin_lt, -Fin.val_fin_le,
      -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- The same for the Coda transition inside `halt` (its `stop`); `+instances`
-- reaches through the fallback instance `System.fbOf`.
local macro "wcoda" : tactic =>
  `(tactic| (
    simp +instances only [System.fbOf, Coda.fallbackConsensusSafety,
      Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, Coda.State.mk.injEq, QChorus.Witness.byz_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- Closes one conjunct: arithmetic over the step count, an equation between
-- vectors, or a quorum existential (all four validators; the membership
-- hypothesis is cleared, `grind` does not need it).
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
    (qsys x).tr (qth x) (qst k t) (.propose 0 () (some ())) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 1–3: validator `i ≠ 0` starts participating. -/
theorem step_participate (k : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (h : k = i.val) :
    (qsys x).tr (qth x) (qst k t) (.participate i) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 4–7: validator `i` receives its chunk, by `D`. -/
theorem step_recv_chunk (k : Nat) (i : Fin 4) (h : k = 4 + i.val) (ht : t ≤ x + 1) :
    (qsys x).tr (qth x) (qst k t) (.recv_chunk i () (some ())) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 8–11: validator `i` votes `E`, as soon as it holds every chunk. -/
theorem step_vote (k : Nat) (i : Fin 4) (h : k = 8 + i.val) :
    (qsys x).tr (qth x) (qst k t) (.vote i QChorus.Witness.E) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 12–27: validator `i` receives the vote of `s`. -/
theorem step_recv_vote (k : Nat) (i s : Fin 4) (h : k = 12 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (qst k t) (.recv_vote i s QChorus.Witness.E) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 28–31: validator `i` computes the fast entry `()`. -/
theorem step_entry_fast (k : Nat) (i : Fin 4) (h : k = 28 + i.val) :
    (qsys x).tr (qth x) (qst k t) (.entry_fast i () (some ())) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 32–35: validator `i` sends its path vote `F`. -/
theorem step_pathvote (k : Nat) (i : Fin 4) (h : k = 32 + i.val) :
    (qsys x).tr (qth x) (qst k t) (.pathvote i QChorus.Witness.F) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 36–39: validator `i` speculatively finalizes `X`. -/
theorem step_speculate (k : Nat) (i : Fin 4) (h : k = 36 + i.val) :
    (qsys x).tr (qth x) (qst k t) (.speculate i QChorus.Witness.X) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 40–55: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (k : Nat) (i s : Fin 4) (h : k = 40 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (qst k t) (.recv_pathvote i s QChorus.Witness.F) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 56–59: validator `i` records a supermajority of fast path votes. -/
theorem step_note_fast (k : Nat) (i : Fin 4) (h : k = 56 + i.val) :
    (qsys x).tr (qth x) (qst k t) (.note_fast i () (some ())) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 60–63: validator `i` fast-finalizes `X`. -/
theorem step_fast_finalize (k : Nat) (i : Fin 4) (h : k = 60 + i.val) :
    (qsys x).tr (qth x) (qst k t) (.fast_finalize i QChorus.Witness.X) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 64–79: validator `i` receives the finalization of `s`. -/
theorem step_recv_finalized (k : Nat) (i s : Fin 4) (h : k = 64 + 4 * i.val + s.val) :
    (qsys x).tr (qth x) (qst k t) (.recv_finalized i s QChorus.Witness.X) (qst (k + 1) t) := by
  subst h; wexpose; wclose

/-- Steps 80–83: validator `i` halts and stops Coda. -/
theorem step_halt (k : Nat) (i : Fin 4) (h : k = 80 + i.val) :
    (qsys x).tr (qth x) (qst k t) (.halt i QChorus.Witness.X) (qst (k + 1) t) := by
  subst h; wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- **The clock moves forward**, nothing else changes. -/
theorem step_tick (k : Nat) {t' : Nat} (h : t ≤ t') :
    (qsys x).tr (qth x) (qst k t) (.tick t') (qst k t') := by
  wexpose; wclose

/-- **Every step of the trajectory is a transition**, at a clock reading no
later than `D = x + 1`. -/
theorem step_slot (k : Nat) (hk : k < 84) (ht : t ≤ x + 1) :
    (qsys x).tr (qth x) (qst k t) (QChorus.Witness.lblAt k) (qst (k + 1) t) := by
  open QChorus.Witness in
  rcases (show k = 0 ∨ (1 ≤ k ∧ k < 4) ∨ (4 ≤ k ∧ k < 8) ∨ (8 ≤ k ∧ k < 12) ∨ (12 ≤ k ∧ k < 28) ∨
      (28 ≤ k ∧ k < 32) ∨ (32 ≤ k ∧ k < 36) ∨ (36 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 56) ∨
      (56 ≤ k ∧ k < 60) ∨ (60 ≤ k ∧ k < 64) ∨ (64 ≤ k ∧ k < 80) ∨ (80 ≤ k ∧ k < 84) by
      omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lbl_propose h]; exact step_propose k h
  · rw [lbl_participate h1 h2]; exact step_participate k _ (by dsimp only; omega) (by dsimp only)
  · rw [lbl_recv_chunk h1 h2]; exact step_recv_chunk k _ (by dsimp only; omega) ht
  · rw [lbl_vote h1 h2]; exact step_vote k _ (by dsimp only; omega)
  · rw [lbl_recv_vote h1 h2]; exact step_recv_vote k _ _ (by dsimp only; omega)
  · rw [lbl_entry_fast h1 h2]; exact step_entry_fast k _ (by dsimp only; omega)
  · rw [lbl_pathvote h1 h2]; exact step_pathvote k _ (by dsimp only; omega)
  · rw [lbl_speculate h1 h2]; exact step_speculate k _ (by dsimp only; omega)
  · rw [lbl_recv_pathvote h1 h2]; exact step_recv_pathvote k _ _ (by dsimp only; omega)
  · rw [lbl_note_fast h1 h2]; exact step_note_fast k _ (by dsimp only; omega)
  · rw [lbl_fast_finalize h1 h2]; exact step_fast_finalize k _ (by dsimp only; omega)
  · rw [lbl_recv_finalized h1 h2]; exact step_recv_finalized k _ _ (by dsimp only; omega)
  · rw [lbl_halt h1 h2]; exact step_halt k _ (by dsimp only; omega)

/-- `qst 0 0` is an initial state. -/
theorem qst_init : (qsys x).init (qth x) (qst 0 0) := by
  simp only [qsys, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, qst, qth, System.qtheory, scfg, QChorus.State.mk.injEq,
      fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

/-- The labels of the trajectory are no inputs from step 4 on. -/
theorem lblAt_not_input {k : Nat} (h1 : 4 ≤ k) (h2 : k < 84) :
    ¬ QChorus.Label.isInput (QChorus.Witness.lblAt k) := by
  open QChorus.Witness in
  rcases (show (4 ≤ k ∧ k < 8) ∨ (8 ≤ k ∧ k < 12) ∨ (12 ≤ k ∧ k < 28) ∨
      (28 ≤ k ∧ k < 32) ∨ (32 ≤ k ∧ k < 36) ∨ (36 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 56) ∨
      (56 ≤ k ∧ k < 60) ∨ (60 ≤ k ∧ k < 64) ∨ (64 ≤ k ∧ k < 80) ∨ (80 ≤ k ∧ k < 84) by
      omega)
    with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lbl_recv_chunk h1 h2]; exact id
  · rw [lbl_vote h1 h2]; exact id
  · rw [lbl_recv_vote h1 h2]; exact id
  · rw [lbl_entry_fast h1 h2]; exact id
  · rw [lbl_pathvote h1 h2]; exact id
  · rw [lbl_speculate h1 h2]; exact id
  · rw [lbl_recv_pathvote h1 h2]; exact id
  · rw [lbl_note_fast h1 h2]; exact id
  · rw [lbl_fast_finalize h1 h2]; exact id
  · rw [lbl_recv_finalized h1 h2]; exact id
  · rw [lbl_halt h1 h2]; exact id

/-- No step of the trajectory is a vote but steps 8–11, and none computes
a fallback entry. -/
theorem lblAt_vote_fb {k : Nat} (hk : k < 84) :
    (∀ i e, QChorus.Witness.lblAt k = .vote i e → 8 ≤ k ∧ k < 12) ∧
      ∀ i, ¬ IsFallbackEntryOf i (QChorus.Witness.lblAt k) := by
  open QChorus.Witness in
  rcases (show k = 0 ∨ (1 ≤ k ∧ k < 4) ∨ (4 ≤ k ∧ k < 8) ∨ (8 ≤ k ∧ k < 12) ∨ (12 ≤ k ∧ k < 28) ∨
      (28 ≤ k ∧ k < 32) ∨ (32 ≤ k ∧ k < 36) ∨ (36 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 56) ∨
      (56 ≤ k ∧ k < 60) ∨ (60 ≤ k ∧ k < 64) ∨ (64 ≤ k ∧ k < 80) ∨ (80 ≤ k ∧ k < 84) by
      omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [lbl_propose h]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_participate h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_recv_chunk h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_vote h1 h2]; exact ⟨fun _ _ _ => ⟨h1, h2⟩, fun _ => id⟩
  · rw [lbl_recv_vote h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_entry_fast h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_pathvote h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_speculate h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_recv_pathvote h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_note_fast h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_fast_finalize h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_recv_finalized h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩
  · rw [lbl_halt h1 h2]; exact ⟨fun _ _ h => (nomatch h), fun _ => id⟩

/-! ## The states at which the clock moves -/

/-- Who participates after `k` steps. -/
theorem participating_qst (k t : Nat) (i : Fin 4) : Participating (qst k t) i ↔ i.val < k := by
  simp [Participating, qst]

/-- Who has halted after `k` steps. -/
theorem halted_qst (k t : Nat) (i : Fin 4) : Halted (qst k t) i ↔ 80 + i.val < k := by
  simp [Halted, qst]

/-- Who has declined: nobody. -/
theorem declined_qst (k t : Nat) (i : Fin 4) : ¬ Declined (qst k t) i := by
  simp [Declined, qst]

/-- The instance's clock is `t`. -/
theorem now_qst (k t : Nat) : Now (qst k t) = t := rfl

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
    ¬ Enabled (qsys x) (qth x) (qst 0 t) l := fun he => by
  obtain ⟨h, -⟩ := active_of_rule hl ha he
  rcases h with h | h
  · exact absurd ((participating_qst 0 t i).1 h) (Nat.not_lt_zero _)
  · exact declined_qst 0 t i h

/-- **After the trajectory, no rule is enabled**: everybody has halted. -/
theorem rule_disabled_end {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) {k : Nat}
    (hk : 84 ≤ k) (t : Nat) : ¬ Enabled (qsys x) (qth x) (qst k t) l := fun he =>
  (active_of_rule hl ha he).2 ((halted_qst k t i).2 (by have := i.isLt; omega))

/-- After the trajectory, nobody has halted only if … nobody: every
validator has halted. -/
theorem halted_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i : Fin 4) : Halted (qst k t) i :=
  (halted_qst k t i).2 (by have := i.isLt; omega)

/-- After the trajectory, no chunk can be received. -/
theorem recv_chunk_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i : Fin 4) (p : Unit)
    (v : Val Unit) : ¬ Enabled (qsys x) (qth x) (qst k t) (.recv_chunk i p v) := fun he =>
  (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (halted_end hk t i)

/-- After the trajectory, no vote can be received. -/
theorem recv_vote_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i s : Fin 4)
    (e : System.VoteVec Unit Unit) : ¬ Enabled (qsys x) (qth x) (qst k t) (.recv_vote i s e) :=
  fun he => (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (halted_end hk t i)

/-- After the trajectory, no path vote can be received. -/
theorem recv_pathvote_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i s : Fin 4)
    (f : System.PathVec Unit Unit) : ¬ Enabled (qsys x) (qth x) (qst k t) (.recv_pathvote i s f) :=
  fun he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (halted_end hk t i)

/-- After the trajectory, no finalization can be received. -/
theorem recv_finalized_disabled_end {k : Nat} (hk : 84 ≤ k) (t : Nat) (i s : Fin 4)
    (y : Block Unit Unit) : ¬ Enabled (qsys x) (qth x) (qst k t) (.recv_finalized i s y) :=
  fun he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (halted_end hk t i)

/-- A message has been sent only once the trajectory has started. -/
theorem sent_pos {k t : Nat} :
    ((∃ p R v, SentChunk (qst k t) p R v) ∨ (∃ s e, SentVote (qst k t) s e) ∨
      (∃ s f, SentPathVote (qst k t) s f) ∨ (∃ s y, SentFinalized (qst k t) s y)) → 0 < k := by
  rintro (⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
    simp [SentChunk, SentVote, SentPathVote, SentFinalized, qst] at h <;> omega

/-- Nobody ever inputs to Coda: Coda's state records no input. -/
theorem no_input (k t : Nat) (i : Fin 4) (a : FbBlock Unit Unit) :
    ¬ fbS.hasInput (fbPart (qst k t)) i a := by
  simp +instances [fbS, System.fbOf, Coda.fallbackConsensusSafety, Coda.HasInput,
    fbPart, qst, fbAt, System.codaStart, Veil.FieldRepresentation.get]

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.step_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.step_slot

/--
info: 'Composed.Witness.rule_disabled_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.rule_disabled_start
