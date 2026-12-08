import QuantumCadence.QChorus.WitnessDecline

/-! # QChorus.WitnessExtra.NoEarlyStart — the caller condition `NoEarlyStart` as a real condition

`QChorus.slot_totality` takes the caller condition `NoEarlyStart`: no correct
validator participates before the slot's starting time `D − Δ`
([FixedSchedule.md](../../../docs/FixedSchedule.md) §5.2). In the earlier
witnesses `D = Δ = 1` over `ℕ`, so the starting time is `0` and the
condition holds of every run by arithmetic. Here `D = 2`, `Δ = 1`: the
starting time is `1`, the run's clock starts at `0`, and a participation at
clock `0` would violate the condition (`run_start`). The validators that
open the slot open it at exactly `D − Δ`, the tight case.

The run is the one of [WitnessTimed/Behind.lean](../WitnessTimed/Behind.lean)
one clock later, with one tick in front: validators 0–2 run the slot at the
starting time and halt before `D`; validator 3 declines at `D` and
participates one `Δ` later. The premises of `QChorus.slot_totality` and
`QChorus.halting_totality` hold (`premises_satisfiable`), and both are
applied (`run_slot_totality`, `run_halting_totality`).

## The configuration

`cfg` below: `Witness.cfg` ([Witness.lean](../Witness.lean)) with the
deadlines one later — four validators, `Fin 4`, all correct under the quorum
system `Witness.nsetW` (passed explicitly), one proposer at validator 0,
every root good, `Δ = 1`, time `ℕ`, deadlines `D = 2`, `D + Δ = 3`,
`D + 2Δ = 4`, so the starting time is `D − Δ = 1`. GST 0.

## The run, by clock reading

* clock 0: nothing; nobody opens the slot. The clock moves to 1.
* clock 1 (`D − Δ`): validator 0 proposes, validators 1 and 2 start
  participating; the three run the fast path, finalize the meta-block `X`
  and halt. Validator 3 is not active: every message sent to it meets a
  disabled receipt.
* clock 2 (`D`): validator 3 declines, voting `⊥`, and receives its own
  vote. The votes and path votes of 0–2 are not owed to it while it does
  not participate.
* clock 3 (`D + Δ`): validator 3 starts participating, receives the votes
  of 0–2, now owed to it, and their `Finalized` messages, and halts,
  finalizing `X`. Its vote stays the decline vote. A chunk is not recorded
  by it: time has passed `D`.
* then the clock advances by one at every step.

At every clock move no rule of any validator is enabled.

## How the proofs are arranged

Every state is a closed formula over an explicit clock reading, `stAt m c`,
the formula of [Behind.lean](../WitnessTimed/Behind.lean) at its index `m`;
the run's state at index `n ≥ 1` is the formula at `m = n − 1`, and index 0
is the formula at `0` with the clock at `0`, from which the first step is
the tick to the starting time. -/

namespace QChorus.WitnessExtra.NoEarlyStart

open QuantumCadence
open scoped QuantumCadence.Timed
open System
open Witness (S L nsetW F X F_apply X_apply)

attribute [local instance] Witness.nsetW Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `nsetW`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = nsetW := rfl

/-- The configuration: `Witness.cfg` with deadlines `2, 3, 4`. -/
def cfg : Config (Fin 4) (ByzNSet 4) Unit Unit ℕ ℕ where
  pnode := fun _ => 0
  goodRoot := fun _ => true
  t_dead := 2
  t_path := 3
  t_adopt := 4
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

/-- The composed transition system at `cfg`. -/
noncomputable abbrev sys := System.rts cfg

/-- The theory (the immutable configuration) at `cfg`. -/
abbrev thW := System.qtheory cfg

/-- The fallback consensus of the composed system, Coda at `cfg`. -/
@[implicit_reducible]
noncomputable def fbW : FallbackConsensusSafety (Fin 4) Unit (Entry Unit) (FbBlock Unit Unit)
    (FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ) (fun n => nsetW.is_byz n) :=
  System.fbOf cfg

/-- The vote of validator `s`: for the root, except validator 3's, which is
the decline vote, `⊥`. -/
def Ev (s : Fin 4) : VoteVec Unit Unit := fun _ => if s.val = 3 then none else some ()

/-- `Ev s` read at the proposer. -/
theorem Ev_apply (s : Fin 4) (p : Unit) : Ev s p = if s.val = 3 then none else some () := rfl

/-- The clock reading at index `n`: 0 at index 0; the starting time `1`
while validators 0–2 run the slot (1–52); `D = 2` while validator 3
declines (53–55); 3 while it participates, receives and halts (56–64); then
one more at every step. -/
def clkC (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 52 then 1 else if n ≤ 55 then 2 else if n ≤ 64 then 3 else n - 61

/-- Coda's state at formula index `n`: the initial state, with a validator
stopped once its `halt` step is past (formula indices 48–50 and 62). -/
def fbAt (n : Nat) : FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ :=
  { System.codaStart with
    local_stopped := fun j => decide ((j.val < 3 ∧ 48 + j.val < n) ∨ (j.val = 3 ∧ 62 < n)) }

/-- The state formula at index `n` with clock reading `c`; the run's state at
index `n + 1` (the numbers below are formula indices). Validator 0 proposes (0),
validators 1 and 2 start participating (1–2); validators 0–2 receive their
chunks (3–5), vote (6–8), receive each other's votes (9–17), form fast
entries (18–20), send path votes (21–23), receive each other's path votes
(24–32), see the fast-path threshold (33–35), finalize `X` (36–38), receive
each other's `Finalized` messages (39–47) and halt (48–50). Validator 3
declines (52), receives its vote (53), starts participating (55), receives
the votes of 0–2 (56–58) and their `Finalized` messages (59–61), and halts,
finalizing `X` (62). -/
def stAt (n c : Nat) : S where
  msg_chunk _ _ v := decide (v = some () ∧ 0 < n)
  msg_vote s e := decide (e = Ev s ∧ ((s.val < 3 ∧ 6 + s.val < n) ∨ (s.val = 3 ∧ 52 < n)))
  msg_pathvote s f := decide (f = F ∧ s.val < 3 ∧ 21 + s.val < n)
  msg_finalized s x := decide (x = X ∧ ((s.val < 3 ∧ 36 + s.val < n) ∨ (s.val = 3 ∧ 62 < n)))
  local_participating i := decide ((i.val < 3 ∧ i.val < n) ∨ (i.val = 3 ∧ 55 < n))
  local_declined i := decide (i.val = 3 ∧ 52 < n)
  local_halted i := decide ((i.val < 3 ∧ 48 + i.val < n) ∨ (i.val = 3 ∧ 62 < n))
  rcv_chunk i _ v := decide (v = some () ∧ i.val < 3 ∧ 3 + i.val < n)
  rcv_vote i s e := decide (e = Ev s ∧ ((i.val < 3 ∧ s.val < 3 ∧ 9 + 3 * i.val + s.val < n) ∨
    (i.val = 3 ∧ s.val = 3 ∧ 53 < n) ∨ (i.val = 3 ∧ s.val < 3 ∧ 56 + s.val < n)))
  local_efast i _ v := decide (v = some () ∧ i.val < 3 ∧ 18 + i.val < n)
  local_efb _ _ _ := false
  rcv_pathvote i s f := decide (f = F ∧ i.val < 3 ∧ s.val < 3 ∧ 24 + 3 * i.val + s.val < n)
  local_fastq i _ v := decide (v = some () ∧ i.val < 3 ∧ 33 + i.val < n)
  local_accfast _ _ _ _ := false
  local_accfb _ _ _ _ := false
  local_clean _ _ _ := false
  local_adopted _ _ _ := false
  local_input _ := false
  rcv_finalized i s x := decide (x = X ∧ s.val < 3 ∧
    ((i.val < 3 ∧ 39 + 3 * i.val + s.val < n) ∨ (i.val = 3 ∧ 59 + s.val < n)))
  local_spec _ _ := false
  local_finalized i x := decide (x = X ∧ ((i.val < 3 ∧ 36 + i.val < n) ∨ (i.val = 3 ∧ 62 < n)))
  now := c
  fb_st := fbAt n
  aux_seen _ _ _ _ := false
  aux_fastq _ v := decide (v = some () ∧ 33 < n)
  aux_fin_fast x := decide (x = X ∧ 36 < n)
  aux_fin_fb _ := false
  aux_avail _ v := decide (v = some () ∧ 33 < n)

/-- The state at index `n`: the formula at `n − 1` (at `0` for index 0),
with the clock reading `clkC n`. -/
def st (n : Nat) : S := stAt (n - 1) (clkC n)

set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of a run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

-- Exposes a Quantum Chorus transition between two `stAt` states as a
-- conjunction over the index.
local macro "wexpose" : tactic =>
  `(tactic| (
    simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, stAt, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, Coda.State.mk.injEq, Ev_apply, F_apply, X_apply,
      System.good, Witness.byz_w, Witness.member_w, Witness.supermajority_w, Witness.gtt_w,
      -Fin.val_fin_lt, -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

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
-- vectors, or a quorum existential (validators 0, 1, 2).
local macro "wclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (refine ⟨[0, 1, 2], by decide, by decide, ?_⟩; intro S hS; simp at hS; grind)))

-- Closes every conjunct.
local macro "wclose" : tactic => `(tactic| (and_intros <;> wclose1))

-- Evaluates the clock at an index given by linear constraints.
local macro "wclk" : tactic => `(tactic| (unfold clkC; (repeat' split) <;> omega))

/-- Fixes the clock readings of the step out of index `m + 1` (formula index
`m`) at `c`, `c'`. -/
theorem st_step {m c c' : Nat} (h : clkC (m + 1) = c) (h' : clkC (m + 2) = c') (l : L) :
    sys.tr thW (stAt m c) l (stAt (m + 1) c') → sys.tr thW (st (m + 1)) l (st (m + 2)) := by
  show _ → sys.tr thW (stAt m (clkC (m + 1))) l (stAt (m + 1) (clkC (m + 2)))
  rw [h, h']; exact id

/-- A tick at any formula index changes only the clock. -/
theorem tick_at (m c c' : Nat) (hle : c ≤ c') :
    sys.tr thW (stAt m c) (.tick c') (stAt m c') := by
  wexpose; wclose

/-- Index 0: the clock moves from 0 to the starting time `D − Δ = 1`. -/
theorem step_tick0 : sys.tr thW (st 0) (.tick 1) (st 1) := tick_at 0 0 1 (by decide)

/-! ## The steps at clock 1: validators 0–2 run the slot -/

/-- Run index 1: validator 0 proposes `()` and sends every validator its chunk. -/
theorem step_propose : sys.tr thW (st 1) (.propose 0 () (some ())) (st 2) := by
  refine st_step (m := 0) (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Run indices 2–3: validator `i` starts participating. -/
theorem step_participate (n : Nat) (i : Fin 4) (h0 : i.val ≠ 0) (hi : i.val < 3)
    (h : n = i.val) : sys.tr thW (st (n + 1)) (.participate i) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 4–6: validator `i` receives its chunk. -/
theorem step_recv_chunk (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 3 + i.val) :
    sys.tr thW (st (n + 1)) (.recv_chunk i () (some ())) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 7–9: validator `i` votes for the root. -/
theorem step_vote (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 6 + i.val) :
    sys.tr thW (st (n + 1)) (.vote i (Ev i)) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 10–18: validator `i` receives the vote of `s`. -/
theorem step_recv_vote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 9 + 3 * i.val + s.val) :
    sys.tr thW (st (n + 1)) (.recv_vote i s (Ev s)) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 19–21: validator `i` forms the fast entry for the root. -/
theorem step_entry_fast (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 18 + i.val) :
    sys.tr thW (st (n + 1)) (.entry_fast i () (some ())) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 22–24: validator `i` sends its path vote. -/
theorem step_pathvote (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 21 + i.val) :
    sys.tr thW (st (n + 1)) (.pathvote i F) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 25–33: validator `i` receives the path vote of `s`. -/
theorem step_recv_pathvote (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 24 + 3 * i.val + s.val) :
    sys.tr thW (st (n + 1)) (.recv_pathvote i s F) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 34–36: validator `i` sees the fast-path threshold for the root. -/
theorem step_note_fast (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 33 + i.val) :
    sys.tr thW (st (n + 1)) (.note_fast i () (some ())) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 37–39: validator `i` finalizes `X` on the fast path. -/
theorem step_fast_finalize (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 36 + i.val) :
    sys.tr thW (st (n + 1)) (.fast_finalize i X) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 40–48: validator `i` receives the `Finalized` message of `s`. -/
theorem step_recv_finalized (n : Nat) (i s : Fin 4) (hi : i.val < 3) (hs : s.val < 3)
    (h : n = 39 + 3 * i.val + s.val) :
    sys.tr thW (st (n + 1)) (.recv_finalized i s X) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 49–51: validator `i` halts and stops Coda. -/
theorem step_halt (n : Nat) (i : Fin 4) (hi : i.val < 3) (h : n = 48 + i.val) :
    sys.tr thW (st (n + 1)) (.halt i X) (st (n + 2)) := by
  refine st_step (c := 1) (c' := 1) (by wclk) (by wclk) _ ?_
  obtain ⟨iv, hiv⟩ := i
  simp only at hi
  subst h
  rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
    (wexpose; and_intros <;> first | wclose1 | (wcoda; wclose))

/-! ## The steps from `D` on: validator 3 -/

/-- Run index 53: validator 3 declines at `D = 2`, voting `⊥`. -/
theorem step_decline : sys.tr thW (st 53) (.decline 3 (Ev 3)) (st 54) := by
  refine st_step (m := 52) (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Run index 54: validator 3 receives its own vote. -/
theorem step_recv_vote3 : sys.tr thW (st 54) (.recv_vote 3 3 (Ev 3)) (st 55) := by
  refine st_step (m := 53) (c := 2) (c' := 2) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Run index 56: validator 3 starts participating, at `D + Δ`, after it has
declined. -/
theorem step_participate3 : sys.tr thW (st 56) (.participate 3) (st 57) := by
  refine st_step (m := 55) (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  wexpose; wclose

/-- Run indices 57–59: validator 3, now participating, receives the vote of
`s`. -/
theorem step_recv_vote3s (n : Nat) (s : Fin 4) (hs : s.val < 3) (h : n = 56 + s.val) :
    sys.tr thW (st (n + 1)) (.recv_vote 3 s (Ev s)) (st (n + 2)) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run indices 60–62: validator 3 receives the `Finalized` message of `s`. -/
theorem step_recv_finalized3 (n : Nat) (s : Fin 4) (hs : s.val < 3) (h : n = 59 + s.val) :
    sys.tr thW (st (n + 1)) (.recv_finalized 3 s X) (st (n + 2)) := by
  refine st_step (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  subst h; wexpose; wclose

/-- Run index 63: validator 3 holds `2f + 1` `Finalized` messages for `X`,
finalizes `X`, broadcasts it, halts and stops Coda (Algorithm 1, line 76
(`ln:qv:halt`)). -/
theorem step_halt3 : sys.tr thW (st 63) (.halt 3 X) (st 64) := by
  refine st_step (m := 62) (c := 3) (c' := 3) (by wclk) (by wclk) _ ?_
  wexpose; and_intros <;> first | wclose1 | (wcoda; wclose)

/-- Run indices 52, 55 and from 64 on: the clock advances by one. -/
theorem step_tick (n : Nat) (h : n = 51 ∨ n = 54 ∨ 63 ≤ n) :
    sys.tr thW (st (n + 1)) (.tick (clkC (n + 2))) (st (n + 2)) := by
  refine st_step (c := clkC (n + 1)) (c' := clkC (n + 2)) rfl rfl _ ?_
  have hle : clkC (n + 1) ≤ clkC (n + 2) := by wclk
  revert hle
  generalize clkC (n + 1) = c; generalize clkC (n + 2) = c'
  intro hle
  wexpose; wclose

/-- The label of the step out of run index `n + 1` (formula index `n`). -/
def lblB (n : Nat) : L :=
  if n = 0 then .propose 0 () (some ())
  else if h : n < 3 then .participate ⟨n, by omega⟩
  else if h : n < 6 then .recv_chunk ⟨n - 3, by omega⟩ () (some ())
  else if h : n < 9 then .vote ⟨n - 6, by omega⟩ (Ev ⟨n - 6, by omega⟩)
  else if h : n < 18 then
    .recv_vote ⟨(n - 9) / 3, by omega⟩ ⟨(n - 9) % 3, by omega⟩ (Ev ⟨(n - 9) % 3, by omega⟩)
  else if h : n < 21 then .entry_fast ⟨n - 18, by omega⟩ () (some ())
  else if h : n < 24 then .pathvote ⟨n - 21, by omega⟩ F
  else if h : n < 33 then .recv_pathvote ⟨(n - 24) / 3, by omega⟩ ⟨(n - 24) % 3, by omega⟩ F
  else if h : n < 36 then .note_fast ⟨n - 33, by omega⟩ () (some ())
  else if h : n < 39 then .fast_finalize ⟨n - 36, by omega⟩ X
  else if h : n < 48 then .recv_finalized ⟨(n - 39) / 3, by omega⟩ ⟨(n - 39) % 3, by omega⟩ X
  else if h : n < 51 then .halt ⟨n - 48, by omega⟩ X
  else if n < 52 then .tick (clkC (n + 2))
  else if n < 53 then .decline 3 (Ev 3)
  else if n < 54 then .recv_vote 3 3 (Ev 3)
  else if n < 55 then .tick (clkC (n + 2))
  else if n < 56 then .participate 3
  else if h : n < 59 then .recv_vote 3 ⟨n - 56, by omega⟩ (Ev ⟨n - 56, by omega⟩)
  else if h : n < 62 then .recv_finalized 3 ⟨n - 59, by omega⟩ X
  else if n < 63 then .halt 3 X
  else .tick (clkC (n + 2))

-- Reads the label of one phase.
local macro "wlbl" : tactic =>
  `(tactic| (simp (disch := omega) only [lblB, if_pos, if_neg, dif_pos, dif_neg]))

/-- The label of the step out of index `n`: the tick to the starting time,
then `lblB`. -/
def lblAt (n : Nat) : L := if n = 0 then .tick 1 else lblB (n - 1)

/-- Every index from 1 on steps to the next by its label. -/
theorem stepsB (n : Nat) : sys.tr thW (st (n + 1)) (lblB n) (st (n + 2)) := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 3) ∨ (3 ≤ n ∧ n < 6) ∨ (6 ≤ n ∧ n < 9) ∨ (9 ≤ n ∧ n < 18) ∨
      (18 ≤ n ∧ n < 21) ∨ (21 ≤ n ∧ n < 24) ∨ (24 ≤ n ∧ n < 33) ∨ (33 ≤ n ∧ n < 36) ∨
      (36 ≤ n ∧ n < 39) ∨ (39 ≤ n ∧ n < 48) ∨ (48 ≤ n ∧ n < 51) ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨
      n = 54 ∨ n = 55 ∨ (56 ≤ n ∧ n < 59) ∨ (59 ≤ n ∧ n < 62) ∨ n = 62 ∨ 63 ≤ n by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      h | h
  · subst h; exact step_propose
  · rw [show lblB n = .participate ⟨n, by omega⟩ by wlbl]
    exact step_participate n _ (by dsimp only; omega) (by dsimp only; omega) rfl
  · rw [show lblB n = .recv_chunk ⟨n - 3, by omega⟩ () (some ()) by wlbl]
    exact step_recv_chunk n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .vote ⟨n - 6, by omega⟩ (Ev ⟨n - 6, by omega⟩) by wlbl]
    exact step_vote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .recv_vote ⟨(n - 9) / 3, by omega⟩ ⟨(n - 9) % 3, by omega⟩
      (Ev ⟨(n - 9) % 3, by omega⟩) by wlbl]
    exact step_recv_vote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblB n = .entry_fast ⟨n - 18, by omega⟩ () (some ()) by wlbl]
    exact step_entry_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .pathvote ⟨n - 21, by omega⟩ F by wlbl]
    exact step_pathvote n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .recv_pathvote ⟨(n - 24) / 3, by omega⟩ ⟨(n - 24) % 3, by omega⟩ F by wlbl]
    exact step_recv_pathvote n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblB n = .note_fast ⟨n - 33, by omega⟩ () (some ()) by wlbl]
    exact step_note_fast n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .fast_finalize ⟨n - 36, by omega⟩ X by wlbl]
    exact step_fast_finalize n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .recv_finalized ⟨(n - 39) / 3, by omega⟩ ⟨(n - 39) % 3, by omega⟩ X by wlbl]
    exact step_recv_finalized n _ _ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)
  · rw [show lblB n = .halt ⟨n - 48, by omega⟩ X by wlbl]
    exact step_halt n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .tick (clkC (n + 2)) by wlbl]; exact step_tick n (by omega)
  · subst h; exact step_decline
  · subst h; exact step_recv_vote3
  · rw [show lblB n = .tick (clkC (n + 2)) by wlbl]; exact step_tick n (by omega)
  · subst h; exact step_participate3
  · rw [show lblB n = .recv_vote 3 ⟨n - 56, by omega⟩ (Ev ⟨n - 56, by omega⟩) by wlbl]
    exact step_recv_vote3s n _ (by dsimp only; omega) (by dsimp only; omega)
  · rw [show lblB n = .recv_finalized 3 ⟨n - 59, by omega⟩ X by wlbl]
    exact step_recv_finalized3 n _ (by dsimp only; omega) (by dsimp only; omega)
  · subst h; exact step_halt3
  · rw [show lblB n = .tick (clkC (n + 2)) by wlbl]; exact step_tick n (by omega)

/-- Every index steps to the next by its label. -/
theorem steps (n : Nat) : sys.tr thW (st n) (lblAt n) (st (n + 1)) := by
  cases n with
  | zero => exact step_tick0
  | succ m =>
    rw [show lblAt (m + 1) = lblB m by simp [lblAt]]
    exact stepsB m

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
      instIsSubReaderOfRefl.readFrom_id, st, stAt, clkC, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, fbAt, System.codaStart, Coda.State.mk.injEq, -Veil.funextEq]

attribute [local instance] fbW

/-! ## The run -/

/-- **The run**: the clock at 0 at index 0, the tick to the starting time,
then the run of [Behind.lean](../WitnessTimed/Behind.lean) one clock later;
the clock reading `clkC n` at index `n`; GST 0. -/
noncomputable def run : QRun thW where
  at' := st
  lbl := lblAt
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := starts
  steps := steps
  clk := clkC
  clk_mono n := by wclk
  clk_unbounded t := ⟨t + 65, by wclk⟩
  gst := 0

/-- The clock at index `n`. -/
theorem clk_run (n : Nat) : run.clk n = clkC n := rfl

/-- The state at index `n`. -/
theorem at_run (n : Nat) : run.at' n = st n := rfl

/-- The reference time `max(clk N, GST)` of index `N`. -/
theorem ref_run (N : Nat) : run.ref N = clkC N := by
  simp only [TLRun.ref, clk_run]; show max (clkC N) 0 = clkC N; omega

/-- Every validator is correct. -/
theorem correct (i : Fin 4) : Correct i := Witness.correct i

/-! ## (N-delivery) -/

/-- **A delivery from the index `R` on**: a message held, or with a disabled
receipt, at every index from `R` on, where the clock reads at most `τ + Δ`,
has a delivery step for the obligation at `N`. -/
theorem deliver_from {N R : Nat} {held : S → Prop} {recv : L}
    (hheld : ∀ n, R ≤ n → held (st n) ∨ ¬ Enabled sys thW (st n) recv)
    (hwin : clkC R ≤ clkC N + 1) :
    ∃ n, DeliveryStep 1 run N held recv n := by
  refine ⟨max N R, le_max_left _ _, ?_, ?_, hheld _ (le_max_right _ _)⟩ <;>
    rw [ref_run, clk_run]
  · exact run.clk_le_of_le (le_max_left _ _)
  · rcases le_total N R with h | h
    · rw [max_eq_right h]; exact hwin
    · rw [max_eq_left h]; exact Nat.le_succ _

/-- **A delivery at the index of the obligation itself**: the message is held
there, or its receipt is disabled. -/
theorem deliver_now {N : Nat} {held : S → Prop} {recv : L}
    (h : held (st N) ∨ ¬ Enabled sys thW (st N) recv) :
    ∃ n, DeliveryStep 1 run N held recv n :=
  ⟨N, le_rfl, by rw [ref_run, clk_run], by rw [ref_run, clk_run]; exact Nat.le_succ _, h⟩

/-- Validator `i` has halted at index `n`. -/
theorem halted_iff (n : Nat) (i : Fin 4) :
    Halted (st n) i ↔ (i.val < 3 ∧ 49 + i.val < n) ∨ (i.val = 3 ∧ 63 < n) :=
  ⟨fun h => by have := of_decide_eq_true h; omega, fun h => decide_eq_true (by omega)⟩

/-- Validator `i` participates at index `n`. -/
theorem participating_iff (n : Nat) (i : Fin 4) :
    Participating (st n) i ↔ (i.val < 3 ∧ i.val + 1 < n) ∨ (i.val = 3 ∧ 56 < n) :=
  ⟨fun h => by have := of_decide_eq_true h; omega, fun h => decide_eq_true (by omega)⟩

/-- Validator `i` has declined at index `n`. -/
theorem declined_iff (n : Nat) (i : Fin 4) : Declined (st n) i ↔ (i.val = 3 ∧ 53 < n) :=
  ⟨fun h => by have := of_decide_eq_true h; omega, fun h => decide_eq_true (by omega)⟩

/-- Validator 3 does not participate before index 57. -/
theorem not_participating3 {n : Nat} (hn : n ≤ 56) {i : Fin 4} (h : i.val = 3) :
    ¬ Participating (st n) i :=
  fun hp => by have := (participating_iff n i).mp hp; omega

/-- A message to validator 0, 1 or 2 sent after it has halted meets a
disabled receipt: it is not listening. -/
theorem not_listening {n : Nat} {i : Fin 4} (hi : i.val < 3) (hn : 49 + i.val < n) :
    ¬ Liveness.Listening (st n) i :=
  fun h => h.2.2 ((halted_iff n i).mpr (Or.inl ⟨hi, hn⟩))

/-- Validator 3 is not active before index 54. -/
theorem not_listening3 {n : Nat} (hn : n ≤ 53) {i : Fin 4} (h : i.val = 3) :
    ¬ Liveness.Listening (st n) i := by
  rintro ⟨-, hp | hd, -⟩
  · exact not_participating3 (by omega) h hp
  · have := (declined_iff n i).mp hd; omega

/-- **(N-delivery)** at `Δ = 1`. Among validators 0–2 every message is
received at clock 1. To validator 3: chunks are never received (it
participates after `D`); the votes and path votes of 0–2 are not owed to it
until it participates, then the votes are received within `Δ` and the path
votes meet a disabled receipt because it has halted; the `Finalized`
messages of 0–2 meet a disabled receipt until it declines and are received
at `D + Δ`; its own vote is received at once. Messages to a halted recipient
meet a disabled receipt. -/
theorem run_delivery : NDelivery 1 run where
  chunk N p i v _ _ h := by
    obtain ⟨rfl, hN0⟩ := of_decide_eq_true h
    have := i.isLt
    by_cases hi3 : i.val < 3
    · exact deliver_from (R := 5 + i.val)
        (fun n hn => Or.inl (decide_eq_true ⟨rfl, hi3, by omega⟩)) (by wclk)
    · refine deliver_now (Or.inr fun he => ?_)
      have h := Liveness.enabled_recv_chunk_iff.mp he
      by_cases hN : N ≤ 56
      · exact not_participating3 hN (by omega) h.1.2.1
      · have h' : clkC N ≤ 2 := h.2.2.2.2
        revert h' hN; wclk
  vote N s e i _ _ h := by
    have := i.isLt; have := s.isLt
    obtain ⟨rfl, ⟨hs, hN⟩ | ⟨hs, hN⟩⟩ := of_decide_eq_true h
    · by_cases hi3 : i.val < 3
      · exact deliver_from (R := 11 + 3 * i.val + s.val)
          (fun n hn => Or.inl (Or.inl (decide_eq_true ⟨rfl, Or.inl ⟨hi3, hs, by omega⟩⟩)))
          (by wclk)
      · by_cases hN' : N ≤ 56
        · exact deliver_now (Or.inl (Or.inr ⟨not_participating3 hN' (by omega), (),
            by show Ev s () ≠ none; rw [Ev_apply, if_neg (by omega)]; decide⟩))
        · exact deliver_from (R := 58 + s.val)
            (fun n hn => Or.inl (Or.inl
              (decide_eq_true ⟨rfl, Or.inr (Or.inr ⟨by omega, hs, by omega⟩)⟩)))
            (by revert hN'; wclk)
    · by_cases hi3 : i.val < 3
      · exact deliver_now (Or.inr fun he =>
          not_listening hi3 (by omega) (Liveness.enabled_recv_vote_iff.mp he).1)
      · exact deliver_from (R := 55)
          (fun n hn => Or.inl (Or.inl (decide_eq_true ⟨rfl, Or.inr (Or.inl ⟨by omega, hs, by omega⟩)⟩)))
          (by wclk)
  pathvote N s f i _ _ h := by
    have := i.isLt; have := s.isLt
    obtain ⟨rfl, hs, hN⟩ := of_decide_eq_true h
    by_cases hi3 : i.val < 3
    · exact deliver_from (R := 26 + 3 * i.val + s.val)
        (fun n hn => Or.inl (Or.inl (decide_eq_true ⟨rfl, hi3, hs, by omega⟩))) (by wclk)
    · by_cases hN' : N ≤ 56
      · exact deliver_now (Or.inl (Or.inr ⟨not_participating3 hN' (by omega), (), by decide⟩))
      · exact deliver_from (R := 64)
          (fun n hn => Or.inr fun he => (Liveness.enabled_recv_pathvote_iff.mp he).1.2.2
            ((halted_iff n i).mpr (Or.inr ⟨by omega, by omega⟩)))
          (by revert hN'; wclk)
  finalized N s x i _ _ h := by
    have := i.isLt; have := s.isLt
    obtain ⟨rfl, ⟨hs, hN⟩ | ⟨hs, hN⟩⟩ := of_decide_eq_true h
    · by_cases hi3 : i.val < 3
      · exact deliver_from (R := 41 + 3 * i.val + s.val)
          (fun n hn => Or.inl (decide_eq_true ⟨rfl, hs, Or.inl ⟨hi3, by omega⟩⟩)) (by wclk)
      · by_cases hN' : N ≤ 53
        · exact deliver_now (Or.inr fun he =>
            not_listening3 hN' (by omega) (Liveness.enabled_recv_finalized_iff.mp he).1)
        · exact deliver_from (R := 61 + s.val)
            (fun n hn => Or.inl (decide_eq_true ⟨rfl, hs, Or.inr ⟨by omega, by omega⟩⟩))
            (by revert hN'; wclk)
    · refine deliver_now (Or.inr fun he => (Liveness.enabled_recv_finalized_iff.mp he).1.2.2 ?_)
      by_cases hi3 : i.val < 3
      · exact (halted_iff N i).mpr (Or.inl ⟨hi3, by omega⟩)
      · exact (halted_iff N i).mpr (Or.inr ⟨by omega, by omega⟩)

/-! ## (L-eager) -/

open Liveness in
/-- **An enabled rule's actor is correct, active and has not halted**: every
rule needs it, at any state. -/
theorem rule_active {s : S} {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i)
    (he : Enabled sys thW s l) : Correct i ∧ Active s i ∧ ¬ Halted s i := by
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => have h := (enabled_vote_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case entry_fast =>
    have h := (enabled_entry_fast_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case entry_fb_root =>
    have h := (enabled_entry_fb_root_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case entry_fb_bot =>
    have h := (enabled_entry_fb_bot_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case pathvote =>
    have h := (enabled_pathvote_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case speculate => have h := (enabled_speculate_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case note_fast =>
    have h := (enabled_note_fast_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case fast_finalize =>
    have h := (enabled_fast_finalize_iff.mp he).1; exact ⟨h.1, h.2.1.imp_right And.left, h.2.2⟩
  case accept_fast =>
    have h := (enabled_accept_fast_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case accept_fb => have h := (enabled_accept_fb_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case fix_clean => have h := (enabled_fix_clean_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case adopt_fast =>
    have h := (enabled_adopt_fast_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case adopt_fb_root =>
    have h := (enabled_adopt_fb_root_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case adopt_fb_bot =>
    have h := (enabled_adopt_fb_bot_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case fb_input => have h := (enabled_fb_input_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case fallback_finalize =>
    have h := (enabled_fallback_finalize_iff.mp he).1; exact ⟨h.1, Or.inl h.2.1, h.2.2⟩
  case echo_finalize => exact (enabled_echo_finalize_iff.mp he).1
  case halt => exact (enabled_halt_iff.mp he).1

/-- A supermajority under `nsetW` has a member. -/
theorem sm_member {q : ByzNSet 4} (hq : nsetW.supermajority q) : ∃ S, nsetW.member S q = true := by
  rw [Witness.supermajority_w] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [Witness.member_w, h]⟩

/-- More than a third under `nsetW` has a member. -/
theorem gtt_member {q : ByzNSet 4} (hq : nsetW.greater_than_third q) :
    ∃ S, nsetW.member S q = true := by
  rw [Witness.gtt_w] at hq
  match h : q.val, hq with
  | a :: _, _ => exact ⟨a, by simp [Witness.member_w, h]⟩

/-- **No supermajority within two validators**: a supermajority under `nsetW`
has three distinct members. -/
theorem sm_two {q : ByzNSet 4} (hq : nsetW.supermajority q) (a b : Nat)
    (h : ∀ S, nsetW.member S q = true → S.val = a ∨ S.val = b) : False := by
  have hlen := (Witness.supermajority_w q).mp hq
  have hnd : (q.val.map Fin.val).Nodup := (List.Pairwise.nodup q.property).map Fin.val_injective
  have hsub : (q.val.map Fin.val).toFinset ⊆ {a, b} := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    rcases h S (by simp [Witness.member_w, hS]) with h' | h' <;> simp [h']
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at h1
  have h2 : ({a, b} : Finset Nat).card ≤ 2 := Finset.card_le_two
  omega

/-- **Where nobody is active (index 0), where validators 0–2 have halted and
validator 3 is not active (index 52), or where everyone has halted (from
index 64 on), no rule is enabled.** -/
theorem quiet_all {n : Nat} (hn : n = 0 ∨ n = 52 ∨ 64 ≤ n) {l : L} {i : Fin 4} (hl : IsRule l)
    (ha : l.actor = some i) : ¬ Enabled sys thW (st n) l := by
  intro he
  obtain ⟨-, hact, hnh⟩ := rule_active hl ha he
  have := i.isLt
  have hnh' : ¬ ((i.val < 3 ∧ 49 + i.val < n) ∨ (i.val = 3 ∧ 63 < n)) :=
    fun h => hnh ((halted_iff n i).mpr h)
  rcases hact with h | h
  · have := (participating_iff n i).mp h; omega
  · have := (declined_iff n i).mp h; omega

open Liveness in
/-- **At index 55, where the clock moves past `D`, no rule is enabled.**
Validators 0–2 have halted; validator 3 has declined, does not participate,
and holds only its own vote. -/
theorem quiet55 {l : L} {i : Fin 4} (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (st 55) l := by
  intro he
  have hi3 : i.val = 3 := by
    obtain ⟨-, hact, hnh⟩ := rule_active hl ha he
    have := i.isLt
    have hnh' : ¬ ((i.val < 3 ∧ 49 + i.val < 55) ∨ (i.val = 3 ∧ 63 < 55)) :=
      fun h => hnh ((halted_iff 55 i).mpr h)
    rcases hact with h | h
    · have := (participating_iff 55 i).mp h; omega
    · have := (declined_iff 55 i).mp h; omega
  have hnp := not_participating3 (n := 55) (by decide) hi3
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote => exact hnp (enabled_vote_iff.mp he).1.2.1
  case entry_fb_root => exact hnp (enabled_entry_fb_root_iff.mp he).1.2.1
  case entry_fb_bot => exact hnp (enabled_entry_fb_bot_iff.mp he).1.2.1
  case speculate => exact hnp (enabled_speculate_iff.mp he).1.2.1
  case accept_fast => exact hnp (enabled_accept_fast_iff.mp he).1.2.1
  case accept_fb => exact hnp (enabled_accept_fb_iff.mp he).1.2.1
  case fix_clean => exact hnp (enabled_fix_clean_iff.mp he).1.2.1
  case adopt_fast => exact hnp (enabled_adopt_fast_iff.mp he).1.2.1
  case adopt_fb_root => exact hnp (enabled_adopt_fb_root_iff.mp he).1.2.1
  case adopt_fb_bot => exact hnp (enabled_adopt_fb_bot_iff.mp he).1.2.1
  case fb_input => exact hnp (enabled_fb_input_iff.mp he).1.2.1
  case fallback_finalize => exact hnp (enabled_fallback_finalize_iff.mp he).1.2.1
  case entry_fast i p v =>
    obtain ⟨-, -, -, q, hq, hall⟩ := enabled_entry_fast_iff.mp he
    refine sm_two hq 3 3 fun S hS => ?_
    obtain ⟨E', hE, -⟩ := hall S hS
    obtain ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩⟩ := of_decide_eq_true hE
    · omega
    · exact Or.inl h
    · omega
  case pathvote i f =>
    obtain ⟨-, -, hall⟩ := enabled_pathvote_iff.mp he
    rcases hall () with ⟨-, hP⟩ | ⟨-, hP⟩
    · have := (of_decide_eq_true hP).2.1; omega
    · exact Bool.false_ne_true hP
  case note_fast i p v =>
    obtain ⟨-, -, ⟨q, hq, hall⟩, -⟩ := enabled_note_fast_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    obtain ⟨F', hF, -⟩ := hall S hS
    have := (of_decide_eq_true hF).2.1; omega
  case fast_finalize i x =>
    obtain ⟨-, -, hall⟩ := enabled_fast_finalize_iff.mp he
    obtain ⟨v, hv, -⟩ := hall ()
    have := (of_decide_eq_true hv).2.1; omega
  case echo_finalize i x =>
    obtain ⟨-, -, q, hq, hall⟩ := enabled_echo_finalize_iff.mp he
    obtain ⟨S, hS⟩ := gtt_member hq
    have := (of_decide_eq_true (hall S hS)).2.2; omega
  case halt i x =>
    obtain ⟨-, ⟨q, hq, hall⟩, -⟩ := enabled_halt_iff.mp he
    obtain ⟨S, hS⟩ := sm_member hq
    have := (of_decide_eq_true (hall S hS)).2.2; omega

/-- **(L-eager)**: the clock moves at indices 0, 52, 55 and from 64 on, where
no rule is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, _, hl, ha, he⟩ hclk
  simp only [clk_run] at hclk
  have hn : n = 0 ∨ n = 52 ∨ n = 55 ∨ 64 ≤ n := by revert hclk; wclk
  rcases hn with h | h | h | h
  · exact absurd he (quiet_all (Or.inl h) hl ha)
  · exact absurd he (quiet_all (Or.inr (Or.inl h)) hl ha)
  · subst h; exact absurd he (quiet55 hl ha)
  · exact absurd he (quiet_all (Or.inr (Or.inr h)) hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock moves by at most one per
step, so it passes no deadline without a step at it. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d _ h := by
    simp only [clk_run] at h ⊢
    have : clkC (n + 1) ≤ clkC n + 1 := by wclk
    omega

/-! ## The premises and the claims -/

/-- Every validator is active by `D = 2`: validators 0–2 participate from
clock 1, validator 3 declines at clock 2. -/
theorem active_by (i : Fin 4) : ActiveBy run i 2 := ⟨55, by decide, by
  have := i.isLt
  rw [at_run]
  rcases (show i.val < 3 ∨ i.val = 3 by omega) with h | h
  · exact Or.inl ((participating_iff 55 i).mpr (Or.inl ⟨h, by omega⟩))
  · exact Or.inr ((declined_iff 55 i).mpr ⟨h, by omega⟩)⟩

/-- Validator 0 has halted by clock 1, before `D`. -/
theorem halted_by0 : HaltedBy run 0 1 :=
  ⟨52, by decide, (halted_iff 52 0).mpr (Or.inl ⟨by decide, by decide⟩)⟩

/-- **No start before `D − Δ`**: every participation is at clock 1, the
starting time, or later. Not by arithmetic: at clock 0 a participation would
violate it (`run_start`). -/
theorem run_noEarlyStart : NoEarlyStart 1 run := fun n i _ hp => by
  have := (participating_iff n i).mp hp
  show 2 ≤ clkC n + 1
  revert this; wclk

/-- **Punctual activity**: every validator is active by `max(GST, D) = 2`. -/
theorem run_punctual : PunctualActivity run := fun i _ => active_by i

/-- **`NoEarlyStart` constrains this run**: the clock reads 0 at index 0, so
a validator participating there would have `D > clock + Δ`; nobody does;
validator 0 participates from index 2 on, where the clock reads the starting
time `D − Δ = 1` exactly. -/
theorem run_start :
    ¬ thW.t_dead ≤ run.clk 0 + 1 ∧ (∀ i, ¬ Participating (run.at' 0) i) ∧
    Participating (run.at' 2) 0 ∧ run.clk 2 + 1 = thW.t_dead := by
  refine ⟨by decide, fun i hp => ?_, (participating_iff 2 0).mpr (Or.inl ⟨by decide, by decide⟩),
    rfl⟩
  have := (participating_iff 0 i).mp hp; omega

/-- **The premises of `QChorus.slot_totality` and `QChorus.halting_totality`
are jointly satisfiable, with a starting time after the clock's start.** At
`cfg` (`D = 2`, `Δ = 1`) and `run`, with the quorum system `Witness.nsetW`
passed explicitly: the model's `assumption`s, `0 < Δ`, finitely many
validators, a correct supermajority, the fallback accepting inputs and
stops; (N-delivery), (L-eager), (S-clock); the caller conditions
`NoEarlyStart` and `PunctualActivity`; every validator active by `D = 2`;
validator 0 halted by clock 1; and `run_start`. -/
theorem premises_satisfiable :
    cfg.Valid ∧ (0 : ℕ) < 1 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) nsetW ∧
    QChorus.FbAcceptsInputs (nset := nsetW) (fb := fbW) ∧
    NDelivery 1 run ∧ LEager run ∧ SClock run ∧ NoEarlyStart 1 run ∧ PunctualActivity run ∧
    (∀ i, Correct i → ActiveBy run i 2) ∧ HaltedBy run 0 1 ∧
    (¬ thW.t_dead ≤ run.clk 0 + 1 ∧ (∀ i, ¬ Participating (run.at' 0) i) ∧
      Participating (run.at' 2) 0 ∧ run.clk 2 + 1 = thW.t_dead) :=
  ⟨cfg_valid, one_pos, inferInstance, Witness.cqe, System.fbAcceptsInputs cfg, run_delivery,
    run_eager, run_clock, run_noEarlyStart, run_punctual, fun i _ => active_by i, halted_by0,
    run_start⟩

/-- **Slot totality, applied**: validator 0 has halted by clock 1, so every
validator has halted by `max(1, GST) + 3Δ = 4`. -/
theorem run_slot_totality (i : Fin 4) : HaltedBy run i 4 :=
  QChorus.slot_totality thW 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfg) run
    run_delivery run_eager run_clock run_noEarlyStart run_punctual 0 1 (correct 0) halted_by0 i
    (correct i)

/-- **Halting totality, applied**: validator 0 has halted by clock 1 and
every validator is active by 2, so every validator has halted by
`max(2, 1, GST) + 2Δ = 4`. -/
theorem run_halting_totality (i : Fin 4) : HaltedBy run i 4 :=
  QChorus.halting_totality thW 1 one_pos inferInstance Witness.cqe (System.fbAcceptsInputs cfg) run
    run_delivery run_eager 0 1 (correct 0) halted_by0 2 (fun j _ => active_by j) i (correct i)

/-- **What validator 3 does**: it has declined by `D = 2` and does not
participate by then; it starts participating at clock 3 (index 56), one `Δ`
after `D`; every vote it ever sends is its decline vote, `⊥`; by clock 3 it
has finalized the non-empty meta-block `X` and halted. -/
theorem run_behind :
    DeclinedBy run 3 2 ∧ ¬ ParticipatesBy run 3 2 ∧
    run.lbl 56 = .participate 3 ∧ run.clk 56 = 3 ∧
    (∀ n e, SentVote (run.at' n) 3 e → ∀ p, e p = none) ∧
    FinalizedAs (run.at' 64) 3 X ∧ X () ≠ none ∧ Halted (run.at' 64) 3 ∧ run.clk 64 = 3 := by
  simp only [at_run]
  refine ⟨⟨55, by decide, ?_⟩, ?_, rfl, rfl, fun n e h p => ?_, ?_, by decide, ?_, rfl⟩
  · rw [at_run]; exact (declined_iff 55 3).mpr ⟨rfl, by decide⟩
  · rintro ⟨n, hc, hp⟩
    rw [at_run] at hp
    have := (participating_iff n 3).mp hp
    revert hc; rw [clk_run]; wclk
  · obtain ⟨rfl, ⟨h1, -⟩ | -⟩ := of_decide_eq_true h
    · exact absurd h1 (by decide)
    · rfl
  · simp [FinalizedAs, st, stAt]
  · exact (halted_iff 64 3).mpr (Or.inr ⟨rfl, by decide⟩)

end QChorus.WitnessExtra.NoEarlyStart

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.premises_satisfiable

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.run_slot_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.run_slot_totality

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.run_halting_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.run_halting_totality

/--
info: 'QChorus.WitnessExtra.NoEarlyStart.run_behind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessExtra.NoEarlyStart.run_behind
