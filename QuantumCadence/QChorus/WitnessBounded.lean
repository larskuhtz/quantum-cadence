import QuantumCadence.QChorus.WitnessDecline
import QuantumCadence.QChorus.Liveness.Bounded
import QuantumCadence.Coda.Latency
import QuantumCadence.System.Timed

/-! # QChorus.WitnessBounded — the premises of bounded halting and slot halting hold together

`QChorus.bounded_halting` and `QChorus.slot_halting`
([Liveness/Bounded.lean](Liveness/Bounded.lean)) are conditional theorems
over a fallback consensus that decides within a constant. This file shows
that their premises hold together, in one run of the composed system
(Quantum Chorus running Coda, [System.lean](../System.lean)) in which a
validator declines and then participates, and applies both results to it.

* **The fallback consensus decides within a constant**: Coda does, at
  `ℓ = (9k + 5)Δ` for the rotation window `k`, in the runs admissible for
  the bound (`Coda.bounded_decision_timed`, [Coda/Latency.lean](../Coda/Latency.lean));
  `codaBoundedDecision` reads it as the hypothesis `BoundedDecision` of the
  two claims, at this configuration.
* **A validator declines and then participates**
  (`WitnessBounded.DeclineParticipate`): validator 0 proposes, validators 1
  and 2 start participating, validator 3 declines at the deadline, voting
  `⊥`, and then starts participating. Its vote stays the decline vote; the
  three positive votes are a supermajority, so all four validators form the
  fast entry for the proposer's root, finalize the non-empty meta-block on
  the fast path and halt (`run_decline_participate`). The premises of both
  claims, the caller condition of `slot_halting` included, hold
  (`premises_satisfiable`), for every rotation window `k`.

The configuration is [WitnessDecline.lean](WitnessDecline.lean)'s
(`D = 0`, `Δ = 1`, GST 0, four correct validators), and so is the method:
every state is a closed formula in its index, the slot runs at clock 0,
the clock moves only once every validator has halted. No correct validator
inputs to Coda, so the fallback part is admissible for any predicate
(`run_fbBoundedAdmissible`); the run shows the premises consistent, not the
bound tight. -/

namespace QChorus.WitnessBounded

open QuantumCadence
open scoped QuantumCadence.Timed
open System
open WitnessDecline

attribute [local instance] Witness.nsetW Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited

/-! ## The fallback consensus decides within a constant -/

/-- **Coda decides within `(9k + 5)Δ`**, read as the hypothesis
`BoundedDecision` of the bounded claims at this configuration (`Δ = 1`):
in the runs of Coda admissible for the bound at the rotation window `k`
(`Coda.TimedBoundedAdmissible`), `Coda.bounded_decision_timed`. Its
hypotheses hold here: four validators, one proposer, a correct
supermajority, `0 < Δ`, every entry vector a meta-block, every view with a
successor. -/
theorem codaBoundedDecision (k : Nat) :
    fbD.BoundedDecision (Coda.TimedBoundedAdmissible (th := codaTheory cfgD) (1 : ℕ) k)
      ((9 * k + 5) • (1 : ℕ)) := by
  obtain ⟨hq⟩ := (correctQuorumExists_iff_honestQuorum Witness.nsetW).mp Witness.cqe
  intro tr adm t hgst hin hnostop p hp
  exact Coda.bounded_decision_timed one_pos (entryVectorsAreMetaBlocks cfgD)
    (Coda.viewsHaveSuccessors_of_enum (e := natViewOrderEnum)) k tr adm t hgst hin hnostop p hp

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of the run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

-- The Coda transition inside `halt` (its `stop`); `+instances` reaches
-- through the fallback instance `System.fbOf`.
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
      instIsSubReaderOfRefl.readFrom_id, Coda.State.mk.injEq, Witness.byz_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

-- Closes one conjunct: arithmetic over the index, an equation between
-- vectors, or a quorum existential (all four validators, or the first three).
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2, 3], by decide, by decide, ?_⟩; intro S hS; clear hS; grind)
      | (refine ⟨[0, 1, 2], by decide, by decide, ?_⟩; intro S hS; simp at hS; grind)))

-- Closes every conjunct.
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

/-! ## A validator declines and then participates -/

namespace DeclineParticipate

/-- The vote vector of validators 0–2: the proposer's chunk, held. -/
def E : VoteVec Unit Unit := fun _ => some ()

/-- The path vector of every validator: a fast entry with the value. -/
def F : PathVec Unit Unit := fun _ => (true, some ())

/-- The meta-block every validator finalizes: the proposer's entry is its
value. Not the empty one. -/
def X : Block Unit Unit := fun _ => some ()

/-- `E` read at the proposer. -/
theorem E_apply (p : Unit) : E p = some () := rfl

/-- `F` read at the proposer. -/
theorem F_apply (p : Unit) : F p = (true, some ()) := rfl

/-- `X` read at the proposer. -/
theorem X_apply (p : Unit) : X p = some () := rfl

/-- Coda's state at index `n`: the initial state, with validator `j` stopped
once its `halt` step (index `63 + j`) is past. -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with local_stopped := fun j => decide (63 + j.val < n) }

/-- The state at index `n`. Validator 0 proposes (index 0), validators 1
and 2 start participating (1–2), validator 3 declines (3) and then starts
participating (4); validators 0–2 receive their chunks (5–7) and vote
(8–10); every validator receives the votes of validators 0–2 (11–22), forms
the fast entry (23–26), sends its path vote (27–30), receives the path
votes of validators 0–2 (31–42), sees the fast-path threshold (43–46) and
finalizes `X` on the fast path (47–50); every validator receives the
`Finalized` messages of validators 0–2 (51–62) and halts (63–66). -/
def st (n : Nat) : Witness.S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < n)
  msg_vote s e := decide ((e = E ∧ s.val < 3 ∧ 8 + s.val < n) ∨ (e = E0 ∧ s.val = 3 ∧ 3 < n))
  msg_pathvote s f := decide (f = F ∧ 27 + s.val < n)
  msg_finalized s x := decide (x = X ∧ 47 + s.val < n)
  local_participating i := decide ((i.val < 3 ∧ i.val < n) ∨ (i.val = 3 ∧ 4 < n))
  local_declined i := decide (i.val = 3 ∧ 3 < n)
  local_halted i := decide (63 + i.val < n)
  rcv_chunk i _ v := decide (v = some () ∧ i.val < 3 ∧ 5 + i.val < n)
  rcv_vote i s e := decide (e = E ∧ s.val < 3 ∧ 11 + 3 * i.val + s.val < n)
  local_efast i _ v := decide (v = some () ∧ 23 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F ∧ s.val < 3 ∧ 31 + 3 * i.val + s.val < n)
  local_fastq i _ v := decide (v = some () ∧ 43 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X ∧ s.val < 3 ∧ 51 + 3 * i.val + s.val < n)
  local_spec _ _ := false
  local_finalized i x := decide (x = X ∧ 47 + i.val < n)
  now := n - 67
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 43 < n)
  aux_fin_fast x := decide (x = X ∧ 47 < n)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 43 < n)

-- Exposes a Quantum Chorus transition between two `st` states as a
-- conjunction over the index.
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sysD, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thD, System.qtheory, cfgD, Witness.cfg,
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, E_apply, F_apply, X_apply, E0_apply,
      System.good, Witness.byz_w, Witness.member_w, Witness.supermajority_w, Witness.gtt_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

/-- Index 0: validator 0 proposes `()` and sends every validator its chunk. -/
theorem step_propose (n : Nat) (h : n = 0) :
    sysD.tr thD (st n) (.propose 0 () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 1–2: validator `i` starts participating. -/
theorem step_participate (n : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (h3 : i.val < 3) (h : n = i.val) :
    sysD.tr thD (st n) (.participate i) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Index 3: validator 3 declines, voting `⊥`. -/
theorem step_decline (n : Nat) (h : n = 3) :
    sysD.tr thD (st n) (.decline 3 E0) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Index 4: validator 3, which has declined, starts participating. -/
theorem step_participate3 (n : Nat) (h : n = 4) :
    sysD.tr thD (st n) (.participate 3) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 5–7: validator `i` receives its chunk. -/
theorem step_recv_chunk (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 5 + i.val) :
    sysD.tr thD (st n) (.recv_chunk i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 8–10: validator `i` votes `E`. -/
theorem step_vote (n : Nat) (i : Fin 4) (h3 : i.val < 3) (h : n = 8 + i.val) :
    sysD.tr thD (st n) (.vote i E) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 11–22: validator `i` receives the vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (hs : s.val < 3)
    (h : n = 11 + 3 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_vote i s E) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 23–26: validator `i` forms the fast entry `()`. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (h : n = 23 + i.val) :
    sysD.tr thD (st n) (.entry_fast i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 27–30: validator `i` sends its path vote `F`. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (h : n = 27 + i.val) :
    sysD.tr thD (st n) (.pathvote i F) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 31–42: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (hs : s.val < 3)
    (h : n = 31 + 3 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_pathvote i s F) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 43–46: validator `i` sees the fast-path threshold for `()`. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (h : n = 43 + i.val) :
    sysD.tr thD (st n) (.note_fast i () (some ())) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 47–50: validator `i` finalizes `X` on the fast path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (h : n = 47 + i.val) :
    sysD.tr thD (st n) (.fast_finalize i X) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 51–62: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (hs : s.val < 3)
    (h : n = 51 + 3 * i.val + s.val) :
    sysD.tr thD (st n) (.recv_finalized i s X) (st (n + 1)) := by
  subst h; wexpose; wclose

/-- Indices 63–66: validator `i` halts and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (h : n = 63 + i.val) :
    sysD.tr thD (st n) (.halt i X) (st (n + 1)) := by
  obtain ⟨iv, hi⟩ := i
  subst h
  rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (wexpose; and_intros <;> first | wclose1 | (wcoda; wclose))

/-- From index 67 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : 67 ≤ n) :
    sysD.tr thD (st n) (.tick (n - 66)) (st (n + 1)) := by
  wexpose; wclose

/-- The label of the step out of index `n`. -/
def lblAt (n : Nat) : Witness.L :=
  if n < 1 then .propose 0 () (some ())
  else if h : n < 3 then .participate ⟨n, by omega⟩
  else if n < 4 then .decline 3 E0
  else if n < 5 then .participate 3
  else if h : n < 8 then .recv_chunk ⟨n - 5, by omega⟩ () (some ())
  else if h : n < 11 then .vote ⟨n - 8, by omega⟩ E
  else if h : n < 23 then .recv_vote ⟨(n - 11) / 3, by omega⟩ ⟨(n - 11) % 3, by omega⟩ E
  else if h : n < 27 then .entry_fast ⟨n - 23, by omega⟩ () (some ())
  else if h : n < 31 then .pathvote ⟨n - 27, by omega⟩ F
  else if h : n < 43 then .recv_pathvote ⟨(n - 31) / 3, by omega⟩ ⟨(n - 31) % 3, by omega⟩ F
  else if h : n < 47 then .note_fast ⟨n - 43, by omega⟩ () (some ())
  else if h : n < 51 then .fast_finalize ⟨n - 47, by omega⟩ X
  else if h : n < 63 then .recv_finalized ⟨(n - 51) / 3, by omega⟩ ⟨(n - 51) % 3, by omega⟩ X
  else if h : n < 67 then .halt ⟨n - 63, by omega⟩ X
  else .tick (n - 66)

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sysD.tr thD (st n) (lblAt n) (st (n + 1)) := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 3) ∨ n = 3 ∨ n = 4 ∨ (5 ≤ n ∧ n < 8) ∨ (8 ≤ n ∧ n < 11) ∨
      (11 ≤ n ∧ n < 23) ∨ (23 ≤ n ∧ n < 27) ∨ (27 ≤ n ∧ n < 31) ∨ (31 ≤ n ∧ n < 43) ∨
      (43 ≤ n ∧ n < 47) ∨ (47 ≤ n ∧ n < 51) ∨ (51 ≤ n ∧ n < 63) ∨ (63 ≤ n ∧ n < 67) ∨
      67 ≤ n by omega)
    with h | ⟨h1, h2⟩ | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · rw [show lblAt n = .propose 0 () (some ()) by
      rw [lblAt, if_pos (show n < 1 by omega)]]; exact step_propose n (by omega)
  · rw [show lblAt n = .participate ⟨n, by omega⟩ by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_pos (show n < 3 by omega)]]
    exact step_participate n _ (by dsimp only; omega) (by dsimp only; omega) rfl
  · rw [show lblAt n = .decline 3 E0 by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_pos (show n < 4 by omega)]]
    exact step_decline n h
  · rw [show lblAt n = .participate 3 by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_pos (show n < 5 by omega)]]
    exact step_participate3 n h
  · rw [show lblAt n = .recv_chunk ⟨n - 5, by omega⟩ () (some ()) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_pos (show n < 8 by omega)]]
    exact step_recv_chunk n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .vote ⟨n - 8, by omega⟩ E by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_pos (show n < 11 by omega)]]
    exact step_vote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .recv_vote ⟨(n - 11) / 3, by omega⟩ ⟨(n - 11) % 3, by omega⟩ E by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_pos (show n < 23 by omega)]]
    exact step_recv_vote n _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .entry_fast ⟨n - 23, by omega⟩ () (some ()) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_pos (show n < 27 by omega)]]
    exact step_entry_fast n _ (by dsimp only; omega)
  · rw [show lblAt n = .pathvote ⟨n - 27, by omega⟩ F by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_neg (show ¬ n < 27 by omega),
        dif_pos (show n < 31 by omega)]]
    exact step_pathvote n _ (by dsimp only; omega)
  · rw [show lblAt n = .recv_pathvote ⟨(n - 31) / 3, by omega⟩ ⟨(n - 31) % 3, by omega⟩ F by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_neg (show ¬ n < 27 by omega),
        dif_neg (show ¬ n < 31 by omega), dif_pos (show n < 43 by omega)]]
    exact step_recv_pathvote n _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .note_fast ⟨n - 43, by omega⟩ () (some ()) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_neg (show ¬ n < 27 by omega),
        dif_neg (show ¬ n < 31 by omega), dif_neg (show ¬ n < 43 by omega),
        dif_pos (show n < 47 by omega)]]
    exact step_note_fast n _ (by dsimp only; omega)
  · rw [show lblAt n = .fast_finalize ⟨n - 47, by omega⟩ X by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_neg (show ¬ n < 27 by omega),
        dif_neg (show ¬ n < 31 by omega), dif_neg (show ¬ n < 43 by omega),
        dif_neg (show ¬ n < 47 by omega), dif_pos (show n < 51 by omega)]]
    exact step_fast_finalize n _ (by dsimp only; omega)
  · rw [show lblAt n = .recv_finalized ⟨(n - 51) / 3, by omega⟩ ⟨(n - 51) % 3, by omega⟩ X by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_neg (show ¬ n < 27 by omega),
        dif_neg (show ¬ n < 31 by omega), dif_neg (show ¬ n < 43 by omega),
        dif_neg (show ¬ n < 47 by omega), dif_neg (show ¬ n < 51 by omega),
        dif_pos (show n < 63 by omega)]]
    exact step_recv_finalized n _ _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblAt n = .halt ⟨n - 63, by omega⟩ X by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_neg (show ¬ n < 27 by omega),
        dif_neg (show ¬ n < 31 by omega), dif_neg (show ¬ n < 43 by omega),
        dif_neg (show ¬ n < 47 by omega), dif_neg (show ¬ n < 51 by omega),
        dif_neg (show ¬ n < 63 by omega), dif_pos (show n < 67 by omega)]]
    exact step_halt n _ (by dsimp only; omega)
  · rw [show lblAt n = .tick (n - 66) by
      rw [lblAt, if_neg (show ¬ n < 1 by omega), dif_neg (show ¬ n < 3 by omega),
        if_neg (show ¬ n < 4 by omega), if_neg (show ¬ n < 5 by omega),
        dif_neg (show ¬ n < 8 by omega), dif_neg (show ¬ n < 11 by omega),
        dif_neg (show ¬ n < 23 by omega), dif_neg (show ¬ n < 27 by omega),
        dif_neg (show ¬ n < 31 by omega), dif_neg (show ¬ n < 43 by omega),
        dif_neg (show ¬ n < 47 by omega), dif_neg (show ¬ n < 51 by omega),
        dif_neg (show ¬ n < 63 by omega), dif_neg (show ¬ n < 67 by omega)]]
    exact step_tick n h

/-- Index 0 is an initial state. -/
theorem starts : sysD.init thD (st 0) := by
  simp only [sysD, System.rts, QChorus.relationalTransitionSystem, QChorus.Init,
    QChorus.initializer.ext.tr]
  refine ⟨0, ?_⟩
  simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, st, thD, System.qtheory, cfgD, Witness.cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbD

/-- **The run**: the slot at clock 0 (indices 0–66), then `tick` from index
67 on, the clock reading `n - 67` at index `n`; GST 0. -/
noncomputable def run : QRun thD where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfgD).mpr cfgD_valid
  starts := starts
  steps := steps
  clk n := n - 67
  clk_mono n := by omega
  clk_unbounded t := ⟨t + 67, by omega⟩
  gst := 0

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = n - 67 := rfl

/-- The reference time `max(clk N, GST)` of index `N`. -/
theorem ref_run (N : Nat) : run.ref N = N - 67 := by
  simp only [TLRun.ref, clk_run]; show max (N - 67) 0 = N - 67; omega

/-- From index 67 on, every validator has halted. -/
theorem halted_tail {n : Nat} (hn : 67 ≤ n) (i : Fin 4) : Halted (st n) i := by
  have := i.isLt
  simp only [Halted, st, decide_eq_true_eq]; omega

open Liveness in
/-- From index 67 on, no rule of any validator is enabled: each needs its
actor not to have halted. -/
theorem rule_disabled {n : Nat} (hn : 67 ≤ n) {l : Witness.L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sysD thD (st n) l := by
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

/-- A message whose receipt is disabled from index 67 on has a delivery
step at `max N 67`. -/
theorem deliver_early (N : Nat) (held : Witness.S → Prop) (recv : Witness.L)
    (hoff : ∀ n, 67 ≤ n → ¬ Enabled sysD thD (st n) recv) :
    ∃ n, DeliveryStep 1 run N held recv n :=
  ⟨max N 67, ⟨le_max_left _ _, by rw [ref_run, clk_run]; omega, by rw [ref_run, clk_run]; omega,
    Or.inr (hoff _ (le_max_right _ _))⟩⟩

/-- **(N-delivery)** at `Δ = 1`: every message is delivered at index
`max N 67`, where its receipt is disabled because its recipient has
halted. -/
theorem run_delivery : NDelivery 1 run where
  chunk _ _ i _ _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_chunk_iff.mp he).1.2.2 (halted_tail hn i)
  vote _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_vote_iff.mp he).1.2.2 (halted_tail hn i)
  pathvote _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2 (halted_tail hn i)
  finalized _ _ _ i _ _ _ := deliver_early _ _ _ fun _ hn he =>
    (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 (halted_tail hn i)

/-- **(L-eager)**: the clock advances only from index 67 on, where no rule
is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  have hn : 67 ≤ n := by rw [clk_run, clk_run] at hclk; omega
  exact absurd he (rule_disabled hn hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock passes no deadline
without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by rw [clk_run] at h ⊢; omega

/-- Every validator participates by clock 0; validator 3 after declining. -/
theorem participates_by (i : Fin 4) : ParticipatesBy run i 0 := ⟨67, by rw [clk_run], by
  have := i.isLt
  simp only [Participating, run, st, decide_eq_true_eq]; omega⟩

/-- **Synchronized participation**, at every tolerance `d`: every validator
participates by clock 0. -/
theorem run_sync (d : ℕ) : SyncParticipationWithin d run :=
  fun _ _ _ _ j _ => Liveness.ParticipatesBy.mono run (participates_by j) (Nat.zero_le _)

/-- **The fallback part is admissible for the bound**, for every predicate:
no correct validator inputs to Coda, so the premise's antecedent is false. -/
theorem run_fbBoundedAdmissible
    (Adm : TimedRun (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) ℕ fbD.init fbD.trans → Prop) :
    FbBoundedAdmissible Adm run := by
  rintro ⟨n, i, a, -, hin⟩
  exfalso
  simp +instances [fbD, System.fbOf, Coda.fallbackConsensusSafety, Coda.HasInput, fbPart, run, st,
    fbAt, System.codaStart, Veil.FieldRepresentation.get] at hin

/-- **What the run does**: validator 3 declines at index 3, with the vote
`⊥`, and participates from index 4 on; by index 67 (clock 0) every validator
has finalized `X`, which is not the empty meta-block, and halted. -/
theorem run_decline_participate :
    Declined (run.at' 4) 3 ∧ ¬ Participating (run.at' 4) 3 ∧ SentVote (run.at' 4) 3 E0 ∧
      Participating (run.at' 5) 3 ∧ X () ≠ none ∧
      ∀ i, FinalizedAs (run.at' 67) i X ∧ Halted (run.at' 67) i := by
  refine ⟨by simp only [Declined, run, st]; decide, by simp only [Participating, run, st]; decide,
    by simp only [SentVote, run, st]; decide, by simp only [Participating, run, st]; decide,
    by simp [X], fun i => ⟨?_, halted_tail le_rfl i⟩⟩
  have := i.isLt
  simp only [FinalizedAs, run, st, decide_eq_true_eq, true_and]; omega

/-- **The premises of `QChorus.bounded_halting` and `QChorus.slot_halting`
are jointly satisfiable**, with a validator that declines and then
participates, for every rotation window `k` of Coda. At `cfgD` and `run`,
with the quorum system `Witness.nsetW` passed explicitly: the model's
`assumption`s, `0 < Δ`, `0 ≤ ℓ` and `0 ≤ d`, finitely many validators, a
correct supermajority, the vectors, the fallback accepting inputs and stops,
(S-config), Coda's bounded decision at `ℓ = (9k + 5)Δ`; (N-delivery),
(L-eager), (S-clock), the fallback part admissible for the bound,
synchronized participation at `d = 0`; every validator participating, and
so active, by clock 0. -/
theorem premises_satisfiable (k : Nat) :
    cfgD.Valid ∧ (0 : ℕ) < 1 ∧ (0 : ℕ) ≤ (9 * k + 5) • 1 ∧ (0 : ℕ) ≤ 0 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) Witness.nsetW ∧
    QChorus.VectorsExist (fb := fbD) thD ∧
    QChorus.FbAcceptsInputs (nset := Witness.nsetW) (fb := fbD) ∧ SConfig thD 1 ∧
    fbD.BoundedDecision (Coda.TimedBoundedAdmissible (th := codaTheory cfgD) (1 : ℕ) k)
      ((9 * k + 5) • 1) ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧
    FbBoundedAdmissible (Coda.TimedBoundedAdmissible (th := codaTheory cfgD) (1 : ℕ) k) run ∧
    SyncParticipationWithin 0 run ∧
    (∀ i, Correct i → ParticipatesBy run i 0) ∧ (∀ i, Correct i → ActiveBy run i 0) :=
  ⟨cfgD_valid, one_pos, Nat.zero_le _, le_rfl, inferInstance, Witness.cqe,
    System.vectorsExist cfgD, System.fbAcceptsInputs cfgD, sconfigD, codaBoundedDecision k,
    run_delivery, run_eager, run_clock, run_fbBoundedAdmissible _, run_sync 0,
    fun i _ => participates_by i, fun i _ => (participates_by i).activeBy⟩

/-- **Bounded halting, applied** at the rotation window `k = 2`
(`ℓ = 23`): every validator participates by clock 0, so every validator
has halted by `max(0, GST, D) + 4Δ + ℓ = 27`. -/
theorem run_bounded_halting (i : Fin 4) : HaltedBy run i 27 :=
  QChorus.bounded_halting thD 1 _ _ one_pos (Nat.zero_le _) inferInstance Witness.cqe
    (System.vectorsExist cfgD) (System.fbAcceptsInputs cfgD) sconfigD (codaBoundedDecision 2) run
    run_delivery run_eager run_clock (run_fbBoundedAdmissible _) 0 (fun j _ => participates_by j)
    i (correct i)

/-- **Slot halting, applied** at the rotation window `k = 2` and the
tolerance `d = 0`: every validator is active by clock 0, so every validator
has halted by `max(0, GST, D) + 2Δ + d + 4Δ + ℓ = 29`. -/
theorem run_slot_halting (i : Fin 4) : HaltedBy run i 29 :=
  QChorus.slot_halting thD 1 _ _ 0 one_pos (Nat.zero_le _) le_rfl inferInstance Witness.cqe
    (System.vectorsExist cfgD) (System.fbAcceptsInputs cfgD) sconfigD (codaBoundedDecision 2) run
    run_delivery run_eager run_clock (run_fbBoundedAdmissible _) (run_sync 0) 0
    (fun j _ => (participates_by j).activeBy) i (correct i)

/-- **Bounded halting over the contract, applied** with Coda's instance of the
contract's temporal level at the rotation window `k = 2`, whose latency
constant is `23` and whose field `bounded_decision` stands in for the
hypothesis: every validator has halted by `27`. -/
theorem run_bounded_halting_temporal (i : Fin 4) : HaltedBy run i 27 := by
  obtain ⟨hq⟩ := (correctQuorumExists_iff_honestQuorum Witness.nsetW).mp Witness.cqe
  exact QChorus.bounded_halting_temporal thD 1
    (Coda.fallbackConsensusTemporal (codaTheory cfgD) one_pos (entryVectorsAreMetaBlocks cfgD)
      (Coda.viewsHaveSuccessors_of_enum (e := natViewOrderEnum)) 2)
    one_pos (Nat.zero_le _) inferInstance Witness.cqe (System.vectorsExist cfgD)
    (System.fbAcceptsInputs cfgD) sconfigD run run_delivery run_eager run_clock
    (run_fbBoundedAdmissible _) 0 (fun j _ => participates_by j) i (correct i)

end DeclineParticipate

end QChorus.WitnessBounded

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessBounded.codaBoundedDecision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.codaBoundedDecision

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.premises_satisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.premises_satisfiable

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_decline_participate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_decline_participate

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_slot_halting

/--
info: 'QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting_temporal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessBounded.DeclineParticipate.run_bounded_halting_temporal
