import QuantumCadence.System
import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.ConcreteQuorum

/-! # QChorus.Witness — the premises of Quantum Chorus's timed results are jointly satisfiable

A conditional theorem whose premises can never hold together proves nothing.
This file exhibits **one model** of the composed system, Quantum Chorus
running Coda ([System.lean](../System.lean)): a configuration and a timed,
labelled run that meet every premise on Quantum Chorus's runs and every
configuration hypothesis of its timed results at once
(`QChorus.Witness.premises_satisfiable`). The premises are listed one by one
in [Premises.md](../../docs/Premises.md) and stated in
[Schedule.lean](Schedule.lean); Design §7.1
([Design.md](../../docs/Design.md)) derives them from Section 3
(`sec:model`). Because they are hypotheses, one model suffices.

The halting results ([Halting.lean](Halting.lean)) are then applied to the
run, as a check that their premises are the ones met here:
`run_finalize_after_halt` (Claim 2 (`clm:qv:halting`)), `run_halting_by`
(Lemma 5 (`lem:qv:eventualhalting`)) and `run_halting_bound` (Section 4.1
(`sec:qv:description`), "On halting"). `run_finalizes` and `run_halts` state
directly what the run does.

## The configuration

* Four validators, `Fin 4`, all correct: the quorum system is
  `Concrete.allCorrect 1` ([ConcreteQuorum.lean](ConcreteQuorum.lean)),
  the concrete family at `n = 4`, `f = 1` with nobody Byzantine. It is passed
  explicitly (`nsetW`), never left to instance search. With nobody Byzantine,
  `QuorumCounts 1` and `FewFaults 1` hold in the same model. `FewFaults f`
  allows `⌊f/2⌋` Byzantine validators, none at `f = 1`; with a Byzantine
  validator it would need `f ≥ 2`, so `n ≥ 7`.
* One proposer (`proposer := Unit`), at validator 0; roots are `Unit` and
  every root is good. So a vote vector, a path vector and a meta-block each
  have one entry.
* Deadlines `D = 1`, `D + Δ = 2`, `D + 2Δ = 3` at `Δ = 1`, time `ℕ`, GST 0,
  views `ℕ` (`natViewOrder`); Coda's leader schedule is the one of
  `System.witnessConfig`: view 0 is leaderless, validator 0 leads every
  later view. Coda never runs here, so the schedule only has to be valid.

## The run

The whole slot runs at clock 0, on the fast path of Algorithm 1
(`alg:qv1`): validator 0 proposes and starts participating, the others start
participating, every validator receives its chunk and votes, receives every
vote, computes its fast entry, sends its path vote and speculates, receives
every path vote, fast-finalizes the meta-block `X` (every entry the value
`()`), receives every finalization, and halts, stopping Coda — 84 steps. Then
the run idles on `tick`, one clock unit per step, `now` following the clock.
Coda never receives an input, so no fallback step happens.

The path votes go out at clock 0, not at `D + Δ`: a fast entry needs only its
supermajority (Design §5.3, "The trigger of Step 3"), so (L-eager) requires
the path vote as soon as every fast entry is in.

## How the proofs are arranged

Every state is a **closed formula in its index** (`st`): a record is present
at index `n` exactly when the step that sets it comes before `n`, and that
step is `c + i` (or `c + 4i + s` for a receipt from `s`) for a constant `c`
per record. So a transition is linear arithmetic over the index; each step
lemma unfolds the transition and closes it with `grind` or `omega`.

The clock moves only once every validator has halted. A halted validator has
no rule and no receipt enabled (the `Active` conjunct of every enabledness
lemma of [Liveness/Enabled.lean](Liveness/Enabled.lean)), so (L-eager) asks
nothing of a clock step, and every message is delivered, in the sense of
(N-delivery), at index `max N 84`, through the disjunct "the receipt is not
enabled". That index comes before every step whose clock reads past
`max(τ, GST) + Δ`, which is (L-instant). `FbAdmissible T` holds for every
temporal instance of the fallback contract because no correct validator ever
inputs to Coda, so its antecedent is false. -/

namespace QChorus.Witness

open QuantumCadence
open scoped QuantumCadence.Timed
open System

/-! ## The configuration -/

/-- Four validators, all correct: the concrete family at `n = 4`, `f = 1`
with nobody Byzantine. -/
@[implicit_reducible]
def nsetW : ByzNodeSet (Fin 4) (ByzNSet 4) := Concrete.allCorrect 1

/-- The three counting facts of the quorum system `nsetW`. -/
theorem cntW : ByzNodeSetCounting (Fin 4) (ByzNSet 4) nsetW :=
  byzNodeSetFinGen_counting (3 * 1 + 1) 1 (Nat.le_refl _) (fun _ => False) (by simp)

attribute [local instance] nsetW cntW natViewOrder

-- The model's state and label types are elaborated against `Pi.instInhabited`;
-- without the priority, instance search picks a different `Inhabited` for the
-- function sorts and the run's type does not match the transition system's.
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetW := rfl

/-- The configuration: one proposer at validator 0, every root good,
deadlines `1, 2, 3`, and the leader schedule of `System.witnessConfig`. -/
def cfg : Config (Fin 4) (ByzNSet 4) Unit Unit ℕ ℕ where
  pnode := fun _ => 0
  goodRoot := fun _ => true
  t_dead := 1
  t_path := 2
  t_adopt := 3
  leader := fun V l => decide (V ≠ 0 ∧ l = 0)

/-- The configuration meets the model's `assumption`s. -/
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

/-- The composed system's state at this configuration's sorts. -/
abbrev S := System.State (Fin 4) (ByzNSet 4) Unit Unit ℕ ℕ

/-- The composed system's labels at this configuration's sorts. -/
abbrev L := QChorus.Label (Fin 4) (ByzNSet 4) Unit (Val Unit) (VoteVec Unit Unit)
  (PathVec Unit Unit) (Block Unit Unit) (Entry Unit) (FbBlock Unit Unit) ℕ
  (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ)

/-- The composed transition system at `cfg`. -/
noncomputable abbrev sys := System.rts cfg

/-- The theory (the immutable configuration) at `cfg`. -/
abbrev thW := System.qtheory cfg

/-- The fallback consensus of the composed system, Coda at `cfg`. -/
@[implicit_reducible]
noncomputable def fbW : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => nsetW.is_byz n) :=
  System.fbOf cfg

/-! ## The states -/

/-- The vote vector every validator casts: the proposer's chunk, held. -/
def E : VoteVec Unit Unit := fun _ => some ()

/-- The path vector every validator sends: a fast entry with the value. -/
def F : PathVec Unit Unit := fun _ => (true, some ())

/-- The meta-block every validator finalizes: the proposer's entry is its
value. -/
def X : Block Unit Unit := fun _ => some ()

/-- Coda's state at index `n`: the initial state, with validator `j` stopped
once its `halt` step (index `80 + j`) is past. -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (80 + j.val < n) }

/-- The state at index `n`, a closed formula in `n`: each record is set once
the step that sets it is past. -/
def st (n : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < n)
  msg_vote s e := decide (e = E ∧ 8 + s.val < n)
  msg_pathvote s f := decide (f = F ∧ 32 + s.val < n)
  msg_finalized s x := decide (x = X ∧ 60 + s.val < n)
  local_participating i := decide (i.val < n)
  local_halted i := decide (80 + i.val < n)
  rcv_chunk i _ v := decide (v = some () ∧ 4 + i.val < n)
  rcv_vote i s e := decide (e = E ∧ 12 + 4 * i.val + s.val < n)
  local_efast i _ v := decide (v = some () ∧ 28 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F ∧ 40 + 4 * i.val + s.val < n)
  local_fastq i _ v := decide (v = some () ∧ 56 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X ∧ 64 + 4 * i.val + s.val < n)
  local_spec i x := decide (x = X ∧ 36 + i.val < n)
  local_finalized i x := decide (x = X ∧ 60 + i.val < n)
  now := n - 84
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 56 < n)
  aux_fin_fast x := decide (x = X ∧ 60 < n)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 56 < n)

/-! ## The steps -/

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of the run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

/-- `E` read at the proposer. -/
theorem E_apply (p : Unit) : E p = some () := rfl

/-- `F` read at the proposer. -/
theorem F_apply (p : Unit) : F p = (true, some ()) := rfl

/-- `X` read at the proposer. -/
theorem X_apply (p : Unit) : X p = some () := rfl

/-- Nobody is Byzantine under `nsetW`. -/
theorem byz_w (i : Fin 4) : nsetW.is_byz i = false := rfl

/-- Membership of a validator set under `nsetW`. -/
theorem member_w (a : Fin 4) (q : ByzNSet 4) : nsetW.member a q = decide (a ∈ q.val) := rfl

/-- A supermajority under `nsetW` has at least three members. -/
theorem supermajority_w (q : ByzNSet 4) : nsetW.supermajority q ↔ 3 ≤ q.val.length := by
  dsimp +instances only [nsetW, Concrete.allCorrect, byzNodeSetFinGen]; omega

/-- More than a third under `nsetW` is at least two members. -/
theorem gtt_w (q : ByzNSet 4) : nsetW.greater_than_third q ↔ 2 ≤ q.val.length := Iff.rfl

-- Exposes a Quantum Chorus transition between two `st` states as a
-- conjunction over the index. `Veil.funextEq` is excluded: it turns the
-- equations between vectors pointwise and loses the witnesses of `∃ e, …`.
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
      fbAt, Coda.State.mk.injEq, E_apply, F_apply, X_apply, System.good, byz_w, member_w,
      supermajority_w, gtt_w, -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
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
      instIsSubReaderOfRefl.readFrom_id, Coda.State.mk.injEq, byz_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- Closes one conjunct: arithmetic over the index, an equation between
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

/-- Index 0: validator 0 proposes the value `()` (Algorithm 1, line 36
(`ln:qv:disseminate`)), starts participating, and sends every validator its
chunk. -/
theorem step_propose (n : Nat) (h : n = 0) :
    sys.tr thW (st n) (.propose 0 () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 1–3: validator `i ≠ 0` starts participating. -/
theorem step_participate (n : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (h : n = i.val) :
    sys.tr thW (st n) (.participate i) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 4–7: validator `i` receives its chunk. -/
theorem step_recv_chunk (n : Nat) (i : Fin 4) (h : n = 4 + i.val) :
    sys.tr thW (st n) (.recv_chunk i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 8–11: validator `i` votes `E` (Algorithm 1, line 46
(`ln:qv:vote`)). -/
theorem step_vote (n : Nat) (i : Fin 4) (h : n = 8 + i.val) :
    sys.tr thW (st n) (.vote i E) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 12–27: validator `i` receives the vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (h : n = 12 + 4 * i.val + s.val) :
    sys.tr thW (st n) (.recv_vote i s E) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 28–31: validator `i` computes the fast entry `()` for the
proposer (Algorithm 1, line 49 (`ln:qv:fastroot`)). -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (h : n = 28 + i.val) :
    sys.tr thW (st n) (.entry_fast i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 32–35: validator `i` sends its path vote `F` (Algorithm 1,
line 58 (`ln:qv:pathvote`)). -/
theorem step_pathvote (n : Nat) (i : Fin 4) (h : n = 32 + i.val) :
    sys.tr thW (st n) (.pathvote i F) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 36–39: validator `i` speculatively finalizes `X` (Algorithm 1,
line 62 (`ln:qv:speculate`)). -/
theorem step_speculate (n : Nat) (i : Fin 4) (h : n = 36 + i.val) :
    sys.tr thW (st n) (.speculate i X) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 40–55: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (h : n = 40 + 4 * i.val + s.val) :
    sys.tr thW (st n) (.recv_pathvote i s F) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 56–59: validator `i` records a supermajority of fast path votes
for the proposer's value. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (h : n = 56 + i.val) :
    sys.tr thW (st n) (.note_fast i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 60–63: validator `i` fast-finalizes `X` (Algorithm 1, line 65
(`ln:qv:fastdecide`)). -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (h : n = 60 + i.val) :
    sys.tr thW (st n) (.fast_finalize i X) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 64–79: validator `i` receives the finalization of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (h : n = 64 + 4 * i.val + s.val) :
    sys.tr thW (st n) (.recv_finalized i s X) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 80–83: validator `i` halts and stops Coda (Algorithm 1, line 76
(`ln:qv:halt`)). -/
theorem step_halt (n : Nat) (i : Fin 4) (h : n = 80 + i.val) :
    sys.tr thW (st n) (.halt i X) (st (n + 1)) := by
  subst h; wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- From index 84 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : 84 ≤ n) :
    sys.tr thW (st n) (.tick (n - 83)) (st (n + 1)) := by
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : L :=
  if n = 0 then .propose 0 () (some ())
  else if h : n < 4 then .participate ⟨n, h⟩
  else if h : n < 8 then .recv_chunk ⟨n - 4, by omega⟩ () (some ())
  else if h : n < 12 then .vote ⟨n - 8, by omega⟩ E
  else if h : n < 28 then .recv_vote ⟨(n - 12) / 4, by omega⟩ ⟨(n - 12) % 4, by omega⟩ E
  else if h : n < 32 then .entry_fast ⟨n - 28, by omega⟩ () (some ())
  else if h : n < 36 then .pathvote ⟨n - 32, by omega⟩ F
  else if h : n < 40 then .speculate ⟨n - 36, by omega⟩ X
  else if h : n < 56 then .recv_pathvote ⟨(n - 40) / 4, by omega⟩ ⟨(n - 40) % 4, by omega⟩ F
  else if h : n < 60 then .note_fast ⟨n - 56, by omega⟩ () (some ())
  else if h : n < 64 then .fast_finalize ⟨n - 60, by omega⟩ X
  else if h : n < 80 then .recv_finalized ⟨(n - 64) / 4, by omega⟩ ⟨(n - 64) % 4, by omega⟩ X
  else if h : n < 84 then .halt ⟨n - 80, by omega⟩ X
  else .tick (n - 83)

-- The index arithmetic of a phase.
local macro "widx" : tactic => `(tactic| ((try dsimp only) <;> omega))

/-- The label at index 0. -/
theorem lbl_propose {n : Nat} (h : n = 0) : lblAt n = .propose 0 () (some ()) := by
  rw [lblAt, if_pos h]

/-- The label in the `participate` phase. -/
theorem lbl_participate {n : Nat} (h1 : 1 ≤ n) (h2 : n < 4) :
    lblAt n = .participate ⟨n, h2⟩ := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_pos h2]

/-- The label in the `recv_chunk` phase. -/
theorem lbl_recv_chunk {n : Nat} (h1 : 4 ≤ n) (h2 : n < 8) :
    lblAt n = .recv_chunk ⟨n - 4, by omega⟩ () (some ()) := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega), dif_pos h2]

/-- The label in the `vote` phase. -/
theorem lbl_vote {n : Nat} (h1 : 8 ≤ n) (h2 : n < 12) :
    lblAt n = .vote ⟨n - 8, by omega⟩ E := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_pos h2]

/-- The label in the `recv_vote` phase. -/
theorem lbl_recv_vote {n : Nat} (h1 : 12 ≤ n) (h2 : n < 28) :
    lblAt n = .recv_vote ⟨(n - 12) / 4, by omega⟩ ⟨(n - 12) % 4, by omega⟩ E := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega), dif_pos h2]

/-- The label in the `entry_fast` phase. -/
theorem lbl_entry_fast {n : Nat} (h1 : 28 ≤ n) (h2 : n < 32) :
    lblAt n = .entry_fast ⟨n - 28, by omega⟩ () (some ()) := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_pos h2]

/-- The label in the `pathvote` phase. -/
theorem lbl_pathvote {n : Nat} (h1 : 32 ≤ n) (h2 : n < 36) :
    lblAt n = .pathvote ⟨n - 32, by omega⟩ F := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega), dif_pos h2]

/-- The label in the `speculate` phase. -/
theorem lbl_speculate {n : Nat} (h1 : 36 ≤ n) (h2 : n < 40) :
    lblAt n = .speculate ⟨n - 36, by omega⟩ X := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega),
    dif_neg (show ¬ n < 36 by omega), dif_pos h2]

/-- The label in the `recv_pathvote` phase. -/
theorem lbl_recv_pathvote {n : Nat} (h1 : 40 ≤ n) (h2 : n < 56) :
    lblAt n = .recv_pathvote ⟨(n - 40) / 4, by omega⟩ ⟨(n - 40) % 4, by omega⟩ F := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega),
    dif_neg (show ¬ n < 36 by omega), dif_neg (show ¬ n < 40 by omega), dif_pos h2]

/-- The label in the `note_fast` phase. -/
theorem lbl_note_fast {n : Nat} (h1 : 56 ≤ n) (h2 : n < 60) :
    lblAt n = .note_fast ⟨n - 56, by omega⟩ () (some ()) := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega),
    dif_neg (show ¬ n < 36 by omega), dif_neg (show ¬ n < 40 by omega),
    dif_neg (show ¬ n < 56 by omega), dif_pos h2]

/-- The label in the `fast_finalize` phase. -/
theorem lbl_fast_finalize {n : Nat} (h1 : 60 ≤ n) (h2 : n < 64) :
    lblAt n = .fast_finalize ⟨n - 60, by omega⟩ X := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega),
    dif_neg (show ¬ n < 36 by omega), dif_neg (show ¬ n < 40 by omega),
    dif_neg (show ¬ n < 56 by omega), dif_neg (show ¬ n < 60 by omega), dif_pos h2]

/-- The label in the `recv_finalized` phase. -/
theorem lbl_recv_finalized {n : Nat} (h1 : 64 ≤ n) (h2 : n < 80) :
    lblAt n = .recv_finalized ⟨(n - 64) / 4, by omega⟩ ⟨(n - 64) % 4, by omega⟩ X := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega),
    dif_neg (show ¬ n < 36 by omega), dif_neg (show ¬ n < 40 by omega),
    dif_neg (show ¬ n < 56 by omega), dif_neg (show ¬ n < 60 by omega),
    dif_neg (show ¬ n < 64 by omega), dif_pos h2]

/-- The label in the `halt` phase. -/
theorem lbl_halt {n : Nat} (h1 : 80 ≤ n) (h2 : n < 84) :
    lblAt n = .halt ⟨n - 80, by omega⟩ X := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega),
    dif_neg (show ¬ n < 36 by omega), dif_neg (show ¬ n < 40 by omega),
    dif_neg (show ¬ n < 56 by omega), dif_neg (show ¬ n < 60 by omega),
    dif_neg (show ¬ n < 64 by omega), dif_neg (show ¬ n < 80 by omega), dif_pos h2]

/-- The label from index 84 on. -/
theorem lbl_tick {n : Nat} (h : 84 ≤ n) : lblAt n = .tick (n - 83) := by
  rw [lblAt, if_neg (show ¬ n = 0 by omega), dif_neg (show ¬ n < 4 by omega),
    dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 12 by omega),
    dif_neg (show ¬ n < 28 by omega), dif_neg (show ¬ n < 32 by omega),
    dif_neg (show ¬ n < 36 by omega), dif_neg (show ¬ n < 40 by omega),
    dif_neg (show ¬ n < 56 by omega), dif_neg (show ¬ n < 60 by omega),
    dif_neg (show ¬ n < 64 by omega), dif_neg (show ¬ n < 80 by omega),
    dif_neg (show ¬ n < 84 by omega)]
/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sys.tr thW (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 4) ∨ (4 ≤ n ∧ n < 8) ∨ (8 ≤ n ∧ n < 12) ∨ (12 ≤ n ∧ n < 28) ∨
      (28 ≤ n ∧ n < 32) ∨ (32 ≤ n ∧ n < 36) ∨ (36 ≤ n ∧ n < 40) ∨ (40 ≤ n ∧ n < 56) ∨
      (56 ≤ n ∧ n < 60) ∨ (60 ≤ n ∧ n < 64) ∨ (64 ≤ n ∧ n < 80) ∨ (80 ≤ n ∧ n < 84) ∨ 84 ≤ n by
      omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · rw [lbl_propose h]; exact step_propose n h
  · rw [lbl_participate h1 h2]; exact step_participate n _ (by widx) (by widx)
  · rw [lbl_recv_chunk h1 h2]; exact step_recv_chunk n _ (by widx)
  · rw [lbl_vote h1 h2]; exact step_vote n _ (by widx)
  · rw [lbl_recv_vote h1 h2]; exact step_recv_vote n _ _ (by widx)
  · rw [lbl_entry_fast h1 h2]; exact step_entry_fast n _ (by widx)
  · rw [lbl_pathvote h1 h2]; exact step_pathvote n _ (by widx)
  · rw [lbl_speculate h1 h2]; exact step_speculate n _ (by widx)
  · rw [lbl_recv_pathvote h1 h2]; exact step_recv_pathvote n _ _ (by widx)
  · rw [lbl_note_fast h1 h2]; exact step_note_fast n _ (by widx)
  · rw [lbl_fast_finalize h1 h2]; exact step_fast_finalize n _ (by widx)
  · rw [lbl_recv_finalized h1 h2]; exact step_recv_finalized n _ _ (by widx)
  · rw [lbl_halt h1 h2]; exact step_halt n _ (by widx)
  · rw [lbl_tick h]; exact step_tick n h

/-- Index 0 is an initial state. -/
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
      fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbW

/-! ## The run -/

/-- **The run**: the slot at clock 0 (indices 0–83), then `tick` from index
84 on, the clock reading `n - 84` at index `n`; GST 0. -/
noncomputable def run : QRun thW where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := starts
  steps := steps
  clk n := n - 84
  clk_mono n := by omega
  clk_unbounded t := ⟨t + 84, by omega⟩
  gst := 0

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = n - 84 := rfl

/-- The label at index `n`. -/
theorem lbl_run (n : Nat) : run.lbl n = lblAt n := rfl

/-- The run's GST. -/
theorem gst_run : run.gst = 0 := rfl

/-- The reference time `max(clk N, GST)` of index `N`. -/
theorem ref_run (N : Nat) : run.ref N = N - 84 := by
  simp only [TLRun.ref, clk_run, gst_run]; omega

/-- Every validator is correct. -/
theorem correct (i : Fin 4) : Correct i := by simp [Correct, byz_w]

/-- From index 84 on, every validator has halted. -/
theorem halted_tail {n : Nat} (hn : 84 ≤ n) (i : Fin 4) : Halted (st n) i := by
  have := i.isLt
  simp only [Halted, st, decide_eq_true_eq]; omega

open Liveness in
/-- From index 84 on, no rule of any validator is enabled: each needs its
actor active, and a halted validator is not. -/
theorem rule_disabled {n : Nat} (hn : 84 ≤ n) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sys thW (st n) l := by
  intro he
  have hh := halted_tail hn i
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => exact (enabled_vote_iff.mp he).1.2.2 hh
  case entry_fast => exact (enabled_entry_fast_iff.mp he).1.2.2 hh
  case entry_fb_root => exact (enabled_entry_fb_root_iff.mp he).1.2.2 hh
  case entry_fb_bot => exact (enabled_entry_fb_bot_iff.mp he).1.2.2 hh
  case pathvote => exact (enabled_pathvote_iff.mp he).1.2.2 hh
  case speculate => exact (enabled_speculate_iff.mp he).1.2.2 hh
  case note_fast => exact (enabled_note_fast_iff.mp he).1.2.2 hh
  case fast_finalize => exact (enabled_fast_finalize_iff.mp he).1.2.2 hh
  case accept_fast => exact (enabled_accept_fast_iff.mp he).1.2.2 hh
  case accept_fb => exact (enabled_accept_fb_iff.mp he).1.2.2 hh
  case fix_clean => exact (enabled_fix_clean_iff.mp he).1.2.2 hh
  case adopt_fast => exact (enabled_adopt_fast_iff.mp he).1.2.2 hh
  case adopt_fb_root => exact (enabled_adopt_fb_root_iff.mp he).1.2.2 hh
  case adopt_fb_bot => exact (enabled_adopt_fb_bot_iff.mp he).1.2.2 hh
  case fb_input => exact (enabled_fb_input_iff.mp he).1.2.2 hh
  case fallback_finalize => exact (enabled_fallback_finalize_iff.mp he).1.2.2 hh
  case echo_finalize => exact (enabled_echo_finalize_iff.mp he).1.2.2 hh
  case halt => exact (enabled_halt_iff.mp he).1.2.2 hh

/-- A message whose receipt is disabled from index 84 on has a delivery
step at `max N 84`, and that step comes before every step whose clock reads
`max(clk N, GST) + 1` or later. -/
theorem deliver_early (N : Nat) (held : S → Prop) (recv : L)
    (hoff : ∀ n, 84 ≤ n → ¬ Enabled sys thW (st n) recv) :
    ∃ n, DeliveryStep 1 run N held recv n ∧ ∀ m, run.ref N + 1 ≤ run.clk m → n ≤ m :=
  ⟨max N 84, ⟨le_max_left _ _, by rw [ref_run, clk_run]; omega, by rw [ref_run, clk_run]; omega,
    Or.inr (hoff _ (le_max_right _ _))⟩, fun m h => by rw [ref_run, clk_run] at h; omega⟩

/-! ## The premises on runs -/

/-- **(N-delivery)** at `Δ = 1`: every message is delivered at index
`max N 84`, where its receipt is disabled because its recipient has
halted. -/
theorem run_delivery : NDelivery 1 run where
  chunk _ _ i _ _ _ _ := (deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (halted_tail hn i)).imp fun _ h => h.1
  vote _ _ _ i _ _ _ := (deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (halted_tail hn i)).imp fun _ h => h.1
  pathvote _ _ _ i _ _ _ := (deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (halted_tail hn i)).imp fun _ h => h.1
  finalized _ _ _ i _ _ _ := (deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (halted_tail hn i)).imp fun _ h => h.1

/-- **(L-instant)** at `Δ = 1`: the delivery step of (N-delivery) comes
before every step at clock `max(τ, GST) + 1` or later, a vote or a fallback
entry included. -/
theorem run_instant : LInstant 1 run where
  chunk_before_vote _ _ i _ _ _ _ := by
    obtain ⟨n, hd, hle⟩ := deliver_early _ _ _ fun _ hn he =>
      (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (halted_tail hn i)
    exact ⟨n, hd, fun m _ _ h => hle m h⟩
  vote_before_entry _ _ _ i _ _ _ := by
    obtain ⟨n, hd, hle⟩ := deliver_early _ _ _ fun _ hn he =>
      (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (halted_tail hn i)
    exact ⟨n, hd, fun m _ h => hle m h⟩

/-- **(L-eager)**: the clock advances only from index 84 on, where no rule
is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  have hn : 84 ≤ n := by rw [clk_run, clk_run] at hclk; omega
  exact absurd he (rule_disabled hn hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock passes no deadline
without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by rw [clk_run] at h ⊢; omega

/-- **(S-timely)** at `Δ = 1`: every validator participates by clock 0,
and `0 + Δ = D`, `GST ≤ 0`. -/
theorem run_timely : STimely 1 run :=
  ⟨0, rfl, le_refl _, fun i _ => ⟨84, by rw [clk_run], by
    have := i.isLt
    simp only [Participating, run, st, decide_eq_true_eq]; omega⟩⟩

/-- **Every correct validator participates.** -/
theorem run_participate : AllParticipate run := fun i _ => ⟨84, by
  have := i.isLt
  simp only [Participating, run, st, decide_eq_true_eq]; omega⟩

/-- **The fallback part** (`FbAdmissible`), for every temporal instance `T` of the fallback
contract at every `Δ`: no correct validator inputs to Coda, so the premise's
antecedent is false. -/
theorem run_fbAdmissible : ∀ {Δ : ℕ} (T : FallbackConsensusTemporal (Fin 4) Unit (Entry Unit)
    (FbBlock Unit Unit) (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) ℕ (fun n => nsetW.is_byz n) Δ),
    FbAdmissible T run := by
  rintro _ _ ⟨n, i, a, -, hin⟩
  exfalso
  simp +instances [fbW, System.fbOf, Coda.fallbackConsensusSafety, Coda.HasInput, fbPart, run, st,
    fbAt, System.codaStart, Veil.FieldRepresentation.get] at hin

/-! ## The configuration hypotheses -/

/-- A supermajority of correct validators exists. -/
theorem cqe : @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetW :=
  Concrete.correctQuorumExists_allCorrect 1

/-- `QuorumCounts` at `f = 1`: thresholds are counts at `n = 3f + 1`. -/
theorem qc : @QuorumCounts (Fin 4) (ByzNSet 4) nsetW _ 1 := Concrete.quorumCounts_allCorrect 1

/-- `FewFaults` at `f = 1`: at most `⌊f/2⌋ = 0` validators are Byzantine. -/
theorem ff : @FewFaults (Fin 4) (ByzNSet 4) nsetW _ 1 := Concrete.fewFaults_allCorrect 1

/-- `SConfig` at `Δ = 1`: `D + Δ` and `D + 2Δ` are the path and
adoption deadlines. -/
theorem sconfig : SConfig thW 1 := ⟨rfl, rfl⟩

/-! ## Joint satisfiability -/

/-- **The premises are jointly satisfiable.** At `cfg` and `run`, with the
quorum system `nsetW` passed explicitly: the model's `assumption`s, `0 < Δ`,
finitely many validators, a correct supermajority, the
vectors existing, the fallback accepting inputs and stops, `SConfig`,
`QuorumCounts 1` and `FewFaults 1`; and every premise on runs —
(N-delivery), (L-eager), (L-instant), (S-clock), (S-timely), every correct
validator participating, and `FbAdmissible` for every temporal instance of
the fallback contract. -/
theorem premises_satisfiable :
    cfg.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetW ∧
    QChorus.VectorsExist (fb := fbW) thW ∧
    QChorus.FbAcceptsInputs (nset := nsetW) (fb := fbW) ∧
    SConfig thW 1 ∧
    @QuorumCounts (Fin 4) (ByzNSet 4) nsetW _ 1 ∧ @FewFaults (Fin 4) (ByzNSet 4) nsetW _ 1 ∧
    NDelivery 1 run ∧ LEager run ∧ LInstant 1 run ∧ SClock run ∧ STimely 1 run ∧
    AllParticipate run ∧
    ∀ {Δ : ℕ} (T : FallbackConsensusTemporal (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
      (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) ℕ (fun n => nsetW.is_byz n) Δ),
      FbAdmissible T run :=
  ⟨cfg_valid, one_pos, inferInstance, cqe, System.vectorsExist cfg,
    System.fbAcceptsInputs cfg, sconfig, qc, ff, run_delivery, run_eager, run_instant, run_clock,
    run_timely, run_participate, run_fbAdmissible⟩

/-! ## What the run does -/

/-- Every validator has halted by clock 0. -/
theorem halted_by (i : Fin 4) : HaltedBy run i 0 := ⟨84, by rw [clk_run], halted_tail le_rfl i⟩

/-- Every validator participates by clock 0. -/
theorem participates_by (i : Fin 4) : ParticipatesBy run i 0 := ⟨84, by rw [clk_run], by
  have := i.isLt
  simp only [Participating, run, st, decide_eq_true_eq]; omega⟩

/-- Every validator has finalized by clock 0. -/
theorem finalized_by (i : Fin 4) : FinalizedBy run i 0 := ⟨84, by rw [clk_run], X, by
  have := i.isLt
  simp only [FinalizedAs, run, st, decide_eq_true_eq, true_and]; omega⟩

/-- **Each correct validator fast-finalizes `X` by clock 2**: the step out
of index `60 + i` is its `fast_finalize` of `X`, at clock 0, and `X` is
finalized after it. -/
theorem run_finalizes (i : Fin 4) (_ : Correct i) :
    run.lbl (60 + i.val) = .fast_finalize i X ∧ run.clk (60 + i.val) ≤ 2 ∧
      FinalizedAs (run.at' (60 + i.val + 1)) i X := by
  have := i.isLt
  refine ⟨?_, by rw [clk_run]; omega, ?_⟩
  · rw [lbl_run, lbl_fast_finalize (by omega) (by omega)]
    simp only [QChorus.Label.fast_finalize.injEq, Fin.ext_iff, and_true]; omega
  · simp only [FinalizedAs, run, st, decide_eq_true_eq, true_and]; omega

/-- **Each correct validator halts by clock 2**: the step out of index
`80 + i` is its `halt`, at clock 0, and it has halted after it. -/
theorem run_halts (i : Fin 4) (_ : Correct i) :
    run.lbl (80 + i.val) = .halt i X ∧ run.clk (80 + i.val) ≤ 2 ∧
      Halted (run.at' (80 + i.val + 1)) i := by
  have := i.isLt
  refine ⟨?_, by rw [clk_run]; omega, ?_⟩
  · rw [lbl_run, lbl_halt (by omega) (by omega)]
    simp only [QChorus.Label.halt.injEq, Fin.ext_iff, and_true]; omega
  · simp only [Halted, run, st, decide_eq_true_eq]; omega

/-- The fallback never runs: no validator inputs to Coda, and nothing is
finalized by the fallback. -/
theorem run_fast_only (n : Nat) (i : Fin 4) (x : Block Unit Unit) :
    (run.at' n).local_input i = false ∧ (run.at' n).aux_fin_fb x = false := ⟨rfl, rfl⟩

/-! ## The halting results, applied -/

/-- `QChorus.finalize_after_halt` (Claim 2 (`clm:qv:halting`)) at this run:
validator 0 has halted by clock 0 and every validator participates by 0, so
every validator has finalized by `max(0, 0, GST) + Δ = 1`. -/
theorem run_finalize_after_halt (i : Fin 4) : FinalizedBy run i 1 :=
  QChorus.finalize_after_halt thW 1 one_pos inferInstance run run_delivery run_eager 0 0 (correct 0)
    (halted_by 0) i 0 (correct i) (participates_by i)

/-- `QChorus.halting_by` (Lemma 5 (`lem:qv:eventualhalting`)) at this run:
every validator has finalized by clock 0, so every validator has halted by
`max(0, GST) + Δ = 1`. -/
theorem run_halting_by (i : Fin 4) : HaltedBy run i 1 :=
  QChorus.halting_by thW 1 one_pos inferInstance cqe (System.fbAcceptsInputs cfg) run run_delivery
    run_eager 0 (fun j _ => finalized_by j) i (correct i)

/-- `QChorus.halting_bound` (Section 4.1 (`sec:qv:description`), "On
halting") at this run: validator 0 has halted by clock 0 and every validator
participates by 0, so every validator has halted by `max(0, 0, GST) + 2Δ =
2`. -/
theorem run_halting_bound (i : Fin 4) : HaltedBy run i 2 :=
  QChorus.halting_bound thW 1 one_pos inferInstance cqe (System.fbAcceptsInputs cfg) run
    run_delivery run_eager 0 0 (correct 0) (halted_by 0) 0 (fun j _ => participates_by j) i
    (correct i)

/-! ## The pinned trust base -/

/--
info: 'QChorus.Witness.run_delivery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_delivery

/--
info: 'QChorus.Witness.run_eager' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_eager

/--
info: 'QChorus.Witness.run_instant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_instant

/--
info: 'QChorus.Witness.run_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_clock

/--
info: 'QChorus.Witness.run_timely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_timely

/--
info: 'QChorus.Witness.run_participate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_participate

/--
info: 'QChorus.Witness.run_fbAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_fbAdmissible

/--
info: 'QChorus.Witness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms premises_satisfiable

/--
info: 'QChorus.Witness.run_finalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_finalizes

/--
info: 'QChorus.Witness.run_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_halts

/--
info: 'QChorus.Witness.run_finalize_after_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_finalize_after_halt

/--
info: 'QChorus.Witness.run_halting_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_halting_by

/--
info: 'QChorus.Witness.run_halting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_halting_bound
end QChorus.Witness
