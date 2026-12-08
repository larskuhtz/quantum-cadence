import QuantumCadence.Composed.Witness.Slot
import QuantumCadence.System.Witness.Run

/-! # Composed.Witness.Mixed.Coda — Coda inside the mixed slot

[FixedSchedule.md](../../../docs/FixedSchedule.md) §9, witness stage R2.
The run of Coda inside slot 0's instance in the mixed witness
([WitnessMixed.lean](../WitnessMixed.lean)), at the configuration of the
composed witness: four validators, nobody Byzantine (`QChorus.Witness.nsetW`),
Coda's view 0 leaderless and validator 0 the leader of every later view.

Coda runs one view, view `0` of `ℕ`: the four validators input the meta-block
`A` (`⊥` for the one proposer), send `VOTE1` for it, receive all four, lock
and send `VOTE2`, receive all four, accept three, and decide `A`; their view
timers expire; then, at their `halt` in Quantum Chorus, they stop.

`xc p` is Coda's state once slot 0's trajectory
([Slot0.lean](Slot0.lean)) has taken `p` steps: Coda's records are set at the
trajectory's steps 62–121 (the inputs at `62 + i`, Coda's own steps after
them) and 138–141 (the stops). `xcl p` is the Coda action that explains
Coda's change at step `p`; where Coda does not change it is a stutter:
`crash 0` before any message is received (it erases received messages, and
there are none), `expire_timer 0 0` once validator 0's timer of view 0 has
expired (it sets what is already set). -/

namespace Composed.Witness.Mixed

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open System.FallbackWitness (A A_apply)

attribute [local instance] QChorus.Witness.nsetW QChorus.Witness.cntW natViewOrder
attribute [local instance high] Pi.instInhabited

/-- Coda's transition system. -/
noncomputable abbrev xcsys :=
  Coda.relationalTransitionSystem (Fin 4) (ByzNSet 4) Unit (Entry Unit) (FbBlock Unit Unit) ℕ

/-- Coda's configuration inside slot 0's instance (shared by every slot). -/
abbrev xcth := System.codaTheory (scfg 0)

/-- A label of Coda. -/
abbrev XCL := Coda.Label (Fin 4) (ByzNSet 4) Unit (Entry Unit) (FbBlock Unit Unit) ℕ

/-! ## The states -/

open Classical in
/-- **Coda's state after `p` steps of slot 0's trajectory.** Validator `i`
inputs `A` (entering view `0`, sending `VOTE1`) at `62 + i`, receives `s`'s
`VOTE1` at `66 + 4i + s`, locks and sends `VOTE2` at `82 + i`, receives `s`'s
at `86 + 4i + s`, accepts the locked `VOTE2` of `s < 3` at `102 + 3i + s`,
decides `A` at `114 + i`, has its timer of view `0` expire at `118 + i`, and
stops at `138 + i`. -/
noncomputable def xc (p : Nat) : System.FbState (Fin 4) (ByzNSet 4) Unit Unit ℕ where
  msg_prepare _ _ _ := false
  msg_vote1 s V x := decide (V = 0 ∧ x = A ∧ 62 + s.val < p)
  msg_vote2_lock s V x g := decide (V = 0 ∧ x = A ∧ g = A ∧ 82 + s.val < p)
  msg_vote2_none _ _ _ := false
  msg_echo _ _ _ _ := false
  local_entered i V := decide (V = 0 ∧ 62 + i.val < p)
  local_guard i V x := decide (V = 0 ∧ x = A ∧ 62 + i.val < p)
  local_decided i x := decide (x = A ∧ 114 + i.val < p)
  local_stopped i := decide (138 + i.val < p)
  rcv_prepare _ _ _ _ := false
  rcv_vote1 i s V x := decide (V = 0 ∧ x = A ∧ 66 + 4 * i.val + s.val < p)
  rcv_vote2_lock i s V x g := decide (V = 0 ∧ x = A ∧ g = A ∧ 86 + 4 * i.val + s.val < p)
  rcv_vote2_none _ _ _ _ := false
  rcv_echo _ _ _ _ _ := false
  rcv_acc_lock i s V x g :=
    decide (V = 0 ∧ x = A ∧ g = A ∧ s.val < 3 ∧ 102 + 3 * i.val + s.val < p)
  rcv_acc_none _ _ _ _ := false
  env_timer i V := decide (V = 0 ∧ 118 + i.val < p)
  aux_input i x := decide (x = A ∧ 62 + i.val < p)
  aux_inp i _ E := decide (E = .val none ∧ 62 + i.val < p)
  aux_echoed _ _ _ := false
  aux_vote1ed V x := decide (V = 0 ∧ x = A ∧ 62 < p)
  aux_guarded V x := decide (V = 0 ∧ x = A ∧ 62 < p)
  aux_v2 s V := decide (V = 0 ∧ 82 + s.val < p)
  aux_v2lock s V x := decide (V = 0 ∧ x = A ∧ 82 + s.val < p)
  aux_decided V x := decide (V = 0 ∧ x = A ∧ 114 < p)
  aux_anydecided x := decide (x = A ∧ 114 < p)

/-- Before the inputs Coda is in its initial state. -/
theorem xc_zero : xc 0 = System.codaStart := by
  simp only [xc, System.codaStart, Coda.State.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> (repeat (apply funext; intro)) <;> simp

/-- Coda's state does not change at the trajectory's steps outside 62–121
and 138–141. -/
theorem xc_frame {p : Nat} (h : p < 62 ∨ (122 ≤ p ∧ p < 138) ∨ 142 ≤ p) : xc (p + 1) = xc p := by
  simp only [xc, Coda.State.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> (repeat (apply funext; intro)) <;> simp only [decide_eq_decide] <;> grind

/-! ## Coda's steps -/

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Unfold a Coda transition at `xc` and simplify the field representation. -/
local macro "xcexpose" : tactic =>
  `(tactic| (
    simp only [xcsys, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp]
    simp +unfoldPartialApp [Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Coda.current_view, Coda.current_or_previous, Coda.keeps, Coda.sent_vote2,
      xc, xcth, System.codaTheory, scfg, leaderW, Coda.State.mk.injEq, A_apply,
      QChorus.Witness.byz_w, QChorus.Witness.member_w, QChorus.Witness.supermajority_w,
      QChorus.Witness.gtt_w, System.FallbackWitness.zero_w, System.FallbackWitness.le_w,
      System.FallbackWitness.lt_w, System.FallbackWitness.next_w, -Fin.val_fin_lt,
      -Fin.val_fin_le, -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

/-- Close one conjunct of an unfolded transition: linear arithmetic over the
step count, a function equality pointwise, or the quorum `{0, 1, 2}`. -/
local macro "xcclose1" : tactic =>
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
local macro "xcclose" : tactic => `(tactic| (and_intros <;> xcclose1))

/-- `i` inputs `A` (and enters view `0`, sending `VOTE1`) at `62 + i`. -/
theorem xc_start (p : Nat) (i : Fin 4) (h : p = 62 + i.val) :
    xcsys.tr xcth (xc p) (.start i A) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- `i` receives `s`'s `VOTE1` at `66 + 4i + s`. -/
theorem xc_recv_vote1 (p : Nat) (i s : Fin 4) (h : p = 66 + 4 * i.val + s.val) :
    xcsys.tr xcth (xc p) (.recv_vote1 i s 0 A) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- `i` locks `A` and sends `VOTE2` at `82 + i`. -/
theorem xc_lock (p : Nat) (i : Fin 4) (h : p = 82 + i.val) :
    xcsys.tr xcth (xc p) (.lock i 0 A A) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- `i` receives `s`'s `VOTE2` at `86 + 4i + s`. -/
theorem xc_recv_vote2 (p : Nat) (i s : Fin 4) (h : p = 86 + 4 * i.val + s.val) :
    xcsys.tr xcth (xc p) (.recv_vote2_lock i s 0 A A) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- `i` accepts the locked `VOTE2` of `s < 3` at `102 + 3i + s`. -/
theorem xc_accept (p : Nat) (i s : Fin 4) (hs : s.val < 3) (h : p = 102 + 3 * i.val + s.val) :
    xcsys.tr xcth (xc p) (.accept_lock i s 0 A A) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- `i` decides `A` at `114 + i`. -/
theorem xc_decide (p : Nat) (i : Fin 4) (h : p = 114 + i.val) :
    xcsys.tr xcth (xc p) (.decide i 0 A) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- `i`'s timer of view `0` expires at `118 + i`. -/
theorem xc_expire (p : Nat) (i : Fin 4) (h : p = 118 + i.val) :
    xcsys.tr xcth (xc p) (.expire_timer i 0) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- `i` stops at `138 + i` (the input of Quantum Chorus's `halt`). -/
theorem xc_stop (p : Nat) (i : Fin 4) (h : p = 138 + i.val) :
    xcsys.tr xcth (xc p) (.stop i) (xc (p + 1)) := by
  subst h; xcexpose; xcclose

/-- Before any message is received, `crash 0` changes nothing. -/
theorem xc_crash (p : Nat) (h : p ≤ 66) : xcsys.tr xcth (xc p) (.crash 0) (xc p) := by
  xcexpose; xcclose

/-- Once validator 0's timer of view `0` has expired, its expiry changes
nothing. -/
theorem xc_reexpire (p : Nat) (h : 119 ≤ p) : xcsys.tr xcth (xc p) (.expire_timer 0 0) (xc p) := by
  xcexpose; xcclose

/-! ## Coda's labels -/

/-- **The Coda stutter at position `p`**: `crash 0` before any receipt,
`expire_timer 0 0` after validator 0's expiry. -/
def xstl (p : Nat) : XCL := if p ≤ 66 then .crash 0 else .expire_timer 0 0

/-- **Coda's label at the trajectory's step `p`**: the action that explains
Coda's change there, or the stutter. -/
def xcl (p : Nat) : XCL :=
  if h : 62 ≤ p ∧ p < 66 then .start ⟨p - 62, by omega⟩ A
  else if h : 66 ≤ p ∧ p < 82 then .recv_vote1 ⟨(p - 66) / 4, by omega⟩ ⟨(p - 66) % 4, by omega⟩ 0 A
  else if h : 82 ≤ p ∧ p < 86 then .lock ⟨p - 82, by omega⟩ 0 A A
  else if h : 86 ≤ p ∧ p < 102 then
    .recv_vote2_lock ⟨(p - 86) / 4, by omega⟩ ⟨(p - 86) % 4, by omega⟩ 0 A A
  else if h : 102 ≤ p ∧ p < 114 then
    .accept_lock ⟨(p - 102) / 3, by omega⟩ ⟨(p - 102) % 3, by omega⟩ 0 A A
  else if h : 114 ≤ p ∧ p < 118 then .decide ⟨p - 114, by omega⟩ 0 A
  else if h : 118 ≤ p ∧ p < 122 then .expire_timer ⟨p - 118, by omega⟩ 0
  else if h : 138 ≤ p ∧ p < 142 then .stop ⟨p - 138, by omega⟩
  else xstl p

/-- The stutter is a transition where Coda does not change. -/
theorem xc_stutter (p : Nat) (h : p ≤ 66 ∨ 119 ≤ p) : xcsys.tr xcth (xc p) (xstl p) (xc p) := by
  unfold xstl
  split_ifs with h1
  · exact xc_crash p h1
  · exact xc_reexpire p (by omega)

/-- **Every step of the trajectory is a Coda transition**, its own action or
the stutter. -/
theorem xc_steps (p : Nat) : xcsys.tr xcth (xc p) (xcl p) (xc (p + 1)) := by
  unfold xcl
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact xc_start p _ (by dsimp only; omega)
  · exact xc_recv_vote1 p _ _ (by dsimp only; omega)
  · exact xc_lock p _ (by dsimp only; omega)
  · exact xc_recv_vote2 p _ _ (by dsimp only; omega)
  · exact xc_accept p _ _ (by dsimp only; omega) (by dsimp only; omega)
  · exact xc_decide p _ (by dsimp only; omega)
  · exact xc_expire p _ (by dsimp only; omega)
  · exact xc_stop p _ (by dsimp only; omega)
  · rw [xc_frame (by omega)]
    exact xc_stutter p (by omega)

/-- Coda's label at a step is an input only at the inputs. -/
theorem xcl_isInput {p : Nat} (h : (66 ≤ p ∧ p < 122)) : ¬ (xcl p).isInput := by
  unfold xcl
  split_ifs <;> first | (exfalso; omega) | simp [Coda.Label.isInput]

/-- A crash label is `crash 0`, before any message is received. -/
theorem xcl_crash_eq {p : Nat} {i : Fin 4} (h : xcl p = .crash i) : i = 0 ∧ p ≤ 66 := by
  unfold xcl xstl at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases h
  exact ⟨rfl, h9⟩

/-- A crash label of the stutter is `crash 0`, before any receipt. -/
theorem xstl_crash_eq {p : Nat} {i : Fin 4} (h : xstl p = .crash i) : i = 0 ∧ p ≤ 66 := by
  unfold xstl at h
  split_ifs at h with h1
  cases h
  exact ⟨rfl, h1⟩

/-- An expiry label is an expiry of view `0`, at `118 + i` or a re-expiry
of validator 0's. -/
theorem xcl_expire_eq {p : Nat} {i : Fin 4} {V : ℕ} (h : xcl p = .expire_timer i V) :
    V = 0 ∧ ((118 ≤ p ∧ p < 122 ∧ i.val = p - 118) ∨ (i = 0 ∧ 66 < p)) := by
  unfold xcl xstl at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> cases h
  · exact ⟨rfl, Or.inl ⟨h7.1, h7.2, rfl⟩⟩
  · exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩

/-- A stutter's expiry label is validator 0's re-expiry of view `0`. -/
theorem xstl_expire_eq {p : Nat} {i : Fin 4} {V : ℕ} (h : xstl p = .expire_timer i V) :
    V = 0 ∧ i = 0 := by
  unfold xstl at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

end Composed.Witness.Mixed

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.Mixed.xc_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.Mixed.xc_steps
