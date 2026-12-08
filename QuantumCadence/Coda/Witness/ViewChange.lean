import QuantumCadence.Coda.Latency
import QuantumCadence.Coda.Witness.ViewChangeSteps1
import QuantumCadence.Coda.Witness.ViewChangeSteps2
import QuantumCadence.Coda.Witness.ViewChangePeriod
import QuantumCadence.Coda.Witness.ViewChangeQuiet

/-! # Coda.ViewChangeWitness — termination and the latency bound, with view changes

Every other Coda witness decides in view 1. This file exhibits **a run of
Coda in which view 1 does not decide, view 2 has a Byzantine leader that
sends nothing, and the decision happens in view 3**, after two view changes,
and applies the end theorems to it:

* `run_admissible : Admissible 1 run`, `run_boundedAdmissible :
  BoundedAdmissible 1 3 run`: every premise of `Coda.termination` and of
  `Coda.bounded_decision`, with (L-rotation) at the window `3` of this
  leader schedule (view 1 has no leader, view 2 a Byzantine one);
* `run_termination` (`Coda.termination`, `T₀ = 0`), `run_termination_gst`
  and `run_bounded_decision` (`Coda.bounded_decision`, `k = 3`, `t = 0`);
* `run_view_change`: what the run does. View 2's leader is Byzantine; no
  correct validator decides before clock 10; at state 129, clock 10, every
  correct validator has decided `true` in view 3, with its timers of views 1
  and 2 expired; and view 3 is the paper's `V*`, first entered at state 88,
  clock 10, so the decision happens in `V*`, as Lemma 12
  (`lem:coda:termination`) says it does, within the bound `τ(V*) + 5Δ`;
* `runG_boundedAdmissible`, `runG_termination_gst`, `runG_bounded_decision`:
  the same run with GST at 10, so that views 1 and 2, the second with the
  Byzantine leader, are entered before GST and (T-bounded) has instances.

The run, its states and the check of its steps are in
[ViewChangeRun.lean](ViewChangeRun.lean) and the files it names; the
states at which the clock advances are in
[ViewChangeQuiet.lean](ViewChangeQuiet.lean). -/

namespace Coda.ViewChangeWitness

open QuantumCadence
open scoped QuantumCadence.Timed
open Coda.TerminationWitness (nsetW cntW hqeW Q S sys L periodLabel fintypeNode fintypeProposer
  delta_pos viewsHaveSuccessors correct_lt)

attribute [local instance] nsetW cntW QuantumCadence.natViewOrder

-- One simp-lemma list serves every observable, so a given use leaves some of
-- its entries unused.
set_option linter.unusedSimpArgs false

/-! ## The run -/

/-- The label at offset `o` of the period of view `W ≥ 2` is
`periodLabel W o`. -/
theorem lbl_period {W o : Nat} (hW : 2 ≤ W) (ho : o < 54) :
    lbl (54 * W + 21 + o) = periodLabel W o := by
  simp only [lbl, if_neg (show ¬ 54 * W + 21 + o < 129 by omega)]
  rw [show (54 * W + 21 + o - 21) / 54 = W by omega, show (54 * W + 21 + o - 21) % 54 = o by omega]

/-- Every index from 129 on is an offset of the period of a view `W ≥ 2`. -/
theorem decompose {n : Nat} (h : 129 ≤ n) : ∃ W o, 2 ≤ W ∧ o < 54 ∧ n = 54 * W + 21 + o :=
  ⟨(n - 21) / 54, (n - 21) % 54, by omega, Nat.mod_lt _ (by omega), by omega⟩

/-- Every step of the period of a view `W ≥ 2`. -/
theorem step_period (W o : Nat) (hW : 2 ≤ W) (ho : o < 54) :
    sys.tr theory (st (54 * W + 21 + o)) (periodLabel W o) (st (54 * W + 21 + o + 1)) := by
  obtain ⟨W, rfl⟩ : ∃ W', W = W' + 2 := ⟨W - 2, by omega⟩
  by_cases h1 : o < 9
  · exact steps_period_0 W o (by omega) h1
  by_cases h2 : o < 18
  · exact steps_period_9 W o (by omega) h2
  by_cases h3 : o < 27
  · exact steps_period_18 W o (by omega) h3
  by_cases h4 : o < 36
  · exact steps_period_27 W o (by omega) h4
  by_cases h5 : o < 45
  · exact steps_period_36 W o (by omega) h5
  · exact steps_period_45 W o (by omega) ho

/-- Every step of the run is a transition of the model. -/
theorem steps (n : Nat) : sys.tr theory (st n) (lbl n) (st (n + 1)) := by
  by_cases h : n < 48
  · by_cases h1 : n < 12
    · exact steps_first_0 n (by omega) h1
    by_cases h2 : n < 24
    · exact steps_first_12 n (by omega) h2
    by_cases h3 : n < 36
    · exact steps_first_24 n (by omega) h3
    · exact steps_first_36 n (by omega) h
  by_cases h4 : n < 60
  · exact steps_first_48 n (by omega) h4
  by_cases h5 : n < 72
  · exact steps_first_60 n (by omega) h5
  by_cases h6 : n < 84
  · exact steps_first_72 n (by omega) h6
  by_cases h7 : n < 96
  · exact steps_first_84 n (by omega) h7
  by_cases h8 : n < 108
  · exact steps_first_96 n (by omega) h8
  by_cases h9 : n < 120
  · exact steps_first_108 n (by omega) h9
  by_cases h10 : n < 129
  · exact steps_first_120 n (by omega) h10
  obtain ⟨W, o, hW, ho, rfl⟩ := decompose (n := n) (by omega)
  rw [lbl_period hW ho]
  exact step_period W o hW ho

/-- The model's assumptions about the theory hold at `theory`. -/
theorem holds : sys.assumptions theory := by
  simp only [sys, Coda.relationalTransitionSystem, Coda.Assumptions, Coda.ent_ext,
    Coda.leader_functional, Coda.leader_exists, Coda.no_leader_view1, theory,
    instIsSubReaderOfRefl.readFrom_id]
  dsimp +instances only [QuantumCadence.natViewOrder]
  refine ⟨fun X Y h => ?_, fun V L L' h h' => ?_, fun V hV => ?_, fun L => ?_⟩
  · exact h ()
  · simp only [decide_eq_true_eq, Fin.ext_iff] at h h'
    rw [Fin.ext_iff]
    omega
  · by_cases h1 : V = 1
    · exact ⟨3, by simp [h1]⟩
    · exact ⟨0, by simp only [decide_eq_true_eq]; exact Or.inr ⟨by omega, trivial⟩⟩
  · simp

/-- The run starts in the initial state. -/
theorem starts : sys.init theory (st 0) := by
  simp only [sys, Coda.relationalTransitionSystem, Coda.Init, trSimp]
  simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      Veil.FieldRepresentation.get, st, Coda.State.mk.injEq, funext_iff]
  and_intros <;> intros <;> omega

/-- **The run**: the states `st`, the labels `lbl`, the clock `clk`, GST 0.
`runG` below is the same run with GST at 10. -/
noncomputable def run : TCodaRun theory ℕ where
  at' := st
  lbl := lbl
  holds := holds
  starts := starts
  steps := steps
  clk := clk
  clk_mono n := by simp only [clk]; split_ifs <;> omega
  clk_unbounded t := ⟨54 * t + 130, by simp only [clk]; split_ifs <;> omega⟩
  gst := 0

/-- **The run with GST at 10.** -/
noncomputable def runG : TCodaRun theory ℕ := { run with gst := 10 }

attribute [local instance] hqeW

/-- Evaluate the observables of [Schedule.lean](../Schedule.lean) at `st`. -/
local macro "wobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Sent, Holds, Entered, InView, StartedWith, HasStopped,
      HasDecided, TimerExpired, Veil.FieldRepresentation.get, st, run, runG])

/-- The same, in a hypothesis. -/
local macro "wobs_at" h:ident : tactic =>
  `(tactic| simp +unfoldPartialApp [Sent, Holds, Entered, InView, StartedWith, HasStopped,
      HasDecided, TimerExpired, Veil.FieldRepresentation.get, st, run, runG] at $h:ident)

/-! ## The premises -/

/-- The last state with the clock of state `m`: the end of its clock
plateau. Every such state is quiet (`ViewChangeQuiet.lean`), and every
message sent by `m` is held there. -/
def pend (m : Nat) : Nat :=
  if m ≤ 12 then 12 else if m ≤ 51 then 51 else if m ≤ 129 then 129
  else 54 * ((m - 22) / 54) + 75

/-- `pend m` is at or after `m`, with the same clock. -/
theorem pend_clk (m : Nat) : m ≤ pend m ∧ clk (pend m) = clk m := by
  simp only [pend, clk]; split_ifs <;> omega

/-- The four shapes of `pend m`. -/
theorem pend_cases (m : Nat) :
    m ≤ 12 ∧ pend m = 12 ∨ 12 < m ∧ m ≤ 51 ∧ pend m = 51 ∨ 51 < m ∧ m ≤ 129 ∧ pend m = 129 ∨
      129 < m ∧ pend m = 54 * ((m - 22) / 54) + 75 := by
  simp only [pend]; split_ifs <;> omega

/-- **A message sent by `m` is held by `pend m`**, and at every later state:
the receipts of the run all happen inside the plateau of the send. -/
theorem sent_held {s i : Fin 4} {msg : Msg Unit Bool Bool ℕ} {m p : Nat}
    (hs : s.val < 3) (hi : i.val < 3) (hsent : Sent (st m) s msg) (hp : pend m ≤ p) :
    Holds (st p) i s msg := by
  have hc := pend_cases m
  cases msg with
  | prepare V x =>
    cases x <;> wobs_at hsent
    all_goals (wobs; omega)
  | vote1 V x =>
    cases x <;> wobs_at hsent
    all_goals (wobs; omega)
  | vote2Lock V x g =>
    cases x <;> cases g <;> wobs_at hsent
    all_goals (wobs; omega)
  | vote2None V g =>
    cases g <;> wobs_at hsent
    all_goals (wobs; omega)
  | echo W p e =>
    cases e <;> wobs_at hsent
    all_goals (wobs; omega)

/-- With GST 0, the reference time of a state is its clock. -/
theorem ref_eq (m : Nat) : run.ref m = clk m := by
  simp [TLRun.ref, run]

/-- **(N-delivery)**: a message of a correct validator sent by state `m` is
held by every correct validator at the end of `m`'s clock plateau. -/
theorem delivery : Delivery 1 run := by
  intro s i msg m hs hi halive
  have hsent := (halive m le_rfl (by rw [ref_eq]; exact Nat.le_succ _)).1
  obtain ⟨hle, hclk⟩ := pend_clk m
  refine ⟨pend m, hle, ?_, ?_, Or.inl (sent_held (correct_lt hs) (correct_lt hi) hsent le_rfl)⟩
  · rw [ref_eq]; show clk m ≤ clk (pend m); omega
  · rw [ref_eq]; show clk (pend m) ≤ clk m + 1; omega

/-- The clock advances only out of the quiet states: 12, 51 and the period
starts `54 W + 21`, `W ≥ 2`. -/
theorem clk_step (n : Nat) :
    clk (n + 1) ≤ clk n ∨ n = 12 ∨ n = 51 ∨ ∃ W, 2 ≤ W ∧ n = 54 * W + 21 := by
  by_cases hq : 129 ≤ n ∧ (n - 21) % 54 = 0
  · exact Or.inr (Or.inr (Or.inr ⟨(n - 21) / 54, by omega, by omega⟩))
  · simp only [clk]; split_ifs <;> omega

/-- No rule action of a correct validator is enabled where the clock
advances. -/
theorem quiet_all {n : Nat} {l : L} (hl : l.IsRule) (ha : ¬ nsetW.is_byz l.actor = true)
    (hq : n = 12 ∨ n = 51 ∨ ∃ W, 2 ≤ W ∧ n = 54 * W + 21) : ¬ Enabled sys theory (st n) l := by
  rcases hq with rfl | rfl | ⟨W, hW, rfl⟩
  · exact quiet12 hl ha
  · exact quiet51 hl ha
  · obtain ⟨W, rfl⟩ : ∃ W', W = W' + 2 := ⟨W - 2, by omega⟩
    exact quiet W hl ha

/-- **(L-eager)**: the clock moves only out of a quiet state. -/
theorem eager : Eager run := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [ref_eq]
  show clk (n + 1) ≤ clk n
  rcases clk_step n with h | hq
  · exact h
  · exact absurd hen (quiet_all hl ha hq)

set_option maxHeartbeats 4000000 in
/-- No step of the run is a crash. -/
theorem lbl_ne_crash (n : Nat) (i : Fin 4) : lbl n ≠ .crash i := by
  by_cases hn : n < 129
  · interval_cases n <;> vc_label <;> simp
  · obtain ⟨W, o, hW, ho, rfl⟩ := decompose (n := n) (by omega)
    rw [lbl_period hW ho]
    interval_cases o <;> simp [periodLabel]

/-- **(C-none)**: nobody crashes. -/
theorem noCrash : NoCrashAfterGst run := fun n i _ h => absurd h (lbl_ne_crash n i)

set_option maxHeartbeats 4000000 in
/-- The only expiry of `i`'s timer for `V`: step `12 + i` for view `0`,
`51 + i` for view `1`, offset `i` of the period of `V` from view `2` on. -/
theorem lbl_expire {n : Nat} {i : Fin 4} {V : ℕ} (h : lbl n = .expire_timer i V) :
    i.val < 3 ∧ (V = 0 ∧ n = 12 + i.val ∨ V = 1 ∧ n = 51 + i.val ∨
      2 ≤ V ∧ n = 54 * V + 21 + i.val) := by
  by_cases hn : n < 129
  · revert h
    interval_cases n <;> vc_label <;>
      simp only [reduceCtorEq, false_implies, Label.expire_timer.injEq, and_imp] <;>
      (rintro rfl rfl; decide)
  · obtain ⟨W, o, hW, ho, rfl⟩ := decompose (n := n) (by omega)
    rw [lbl_period hW ho] at h
    revert h
    interval_cases o <;>
      simp only [periodLabel, reduceCtorEq, false_implies, Label.expire_timer.injEq, and_imp] <;>
      (rintro rfl rfl; refine ⟨by decide, Or.inr (Or.inr ⟨hW, rfl⟩)⟩)

/-- `i`'s timer for `V` expires at the step the table names. -/
theorem lbl_timer {i : Fin 4} (hi : i.val < 3) (V : ℕ) :
    lbl (if V = 0 then 12 + i.val else if V = 1 then 51 + i.val else 54 * V + 21 + i.val) =
      .expire_timer i V := by
  by_cases h0 : V = 0
  · subst h0
    rw [if_pos rfl]
    fin_cases i <;> first | rfl | (simp at hi)
  by_cases h1 : V = 1
  · subst h1
    rw [if_neg (show (1 : ℕ) ≠ 0 by decide), if_pos rfl]
    fin_cases i <;> first | rfl | (simp at hi)
  simp only [if_neg h0, if_neg h1]
  rw [lbl_period (by omega) (by omega)]
  fin_cases i <;> first | rfl | (simp at hi)

/-- Where `i` enters `V`: state `i + 1` for view `0`, `49 + i` for view `1`,
`88 + i` for view `2`, `54 V - 17 + i` from view `3` on. -/
theorem entersAt_bound {r : TCodaRun theory ℕ} (hr : ∀ n, r.at' n = st n)
    {i : Fin 4} {V : ℕ} {m : Nat} (h : EntersAt r i V m) :
    i.val < 3 ∧ (V = 0 ∧ m = i.val + 1 ∨ V = 1 ∧ m = 49 + i.val ∨ V = 2 ∧ m = 88 + i.val ∨
      3 ≤ V ∧ m + 17 = 54 * V + i.val) := by
  obtain ⟨he, hbef⟩ := h
  rw [hr] at he
  wobs_at he
  refine ⟨he.1, ?_⟩
  by_contra hne
  rcases he.2 with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨hV, hlt⟩
  · apply hbef (i.val + 1) (by omega); rw [hr]; wobs; omega
  · apply hbef (49 + i.val) (by omega); rw [hr]; wobs; omega
  · apply hbef (88 + i.val) (by omega); rw [hr]; wobs; omega
  · apply hbef (54 * V + i.val - 17) (by omega); rw [hr]; wobs; omega

/-- The clock at the step after `i`'s timer for `V` expires is `5Δ` after
the entry. -/
theorem timer_clk {i : Fin 4} {V : ℕ} {m : Nat}
    (he : i.val < 3 ∧ (V = 0 ∧ m = i.val + 1 ∨ V = 1 ∧ m = 49 + i.val ∨ V = 2 ∧ m = 88 + i.val ∨
      3 ≤ V ∧ m + 17 = 54 * V + i.val)) :
    clk ((if V = 0 then 12 + i.val else if V = 1 then 51 + i.val else 54 * V + 21 + i.val) + 1) =
      clk m + 5 := by
  obtain ⟨hi, h⟩ := he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hV, hm⟩
  · rw [if_pos rfl]; simp only [clk]; split_ifs <;> omega
  · rw [if_neg (show (1 : ℕ) ≠ 0 by decide), if_pos rfl]; simp only [clk]; split_ifs <;> omega
  · rw [if_neg (show (2 : ℕ) ≠ 0 by decide), if_neg (show (2 : ℕ) ≠ 1 by decide)]
    simp only [clk]; split_ifs <;> omega
  · rw [if_neg (show V ≠ 0 by omega), if_neg (show V ≠ 1 by omega)]
    simp only [clk]; split_ifs <;> omega

/-- **(T-punctual)**: every timer expires exactly `5Δ` after its entry. With
GST 0 there is no entry before GST. -/
theorem punctual : TimerPunctual 1 run where
  notEarly m i V _ hent _ n hl := by
    have he := entersAt_bound (r := run) (fun _ => rfl) hent
    obtain ⟨-, hn⟩ := lbl_expire hl
    show clk m + 5 ≤ clk (n + 1)
    simp only [clk]; split_ifs <;> omega
  onTime m i V _ hent _ := by
    have he := entersAt_bound (r := run) (fun _ => rfl) hent
    exact ⟨_, lbl_timer he.1 V, timer_clk he⟩
  beforeGst _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- **(L-rotation)** with `k = 3`: of `V`, `V + 1`, `V + 2`, one is at least
the number `2`, led by validator 0. With `k = 2` it fails at view `0`: view
`0` has no leader and view `1` a Byzantine one. -/
theorem rotation : LeaderRotation 3 theory := by
  intro V
  have h0 : ¬ nsetW.is_byz 0 = true := by
    dsimp +instances only [nsetW, byzNodeSetFinGen]; decide
  rcases Nat.lt_or_ge V 2 with hV | hV
  · rcases Nat.lt_or_ge V 1 with hV' | hV'
    · obtain rfl : V = 0 := by omega
      exact ⟨2, 2, by omega, ⟨1, ⟨0, rfl, rfl⟩, rfl⟩, 0, by simp [theory], h0⟩
    · obtain rfl : V = 1 := by omega
      exact ⟨1, 2, by omega, ⟨1, rfl, rfl⟩, 0, by simp [theory], h0⟩
  · exact ⟨0, V, by omega, rfl, 0, by simp [theory]; omega, h0⟩

/-- **The run is admissible** at `Δ = 1`. -/
theorem run_admissible : Admissible 1 run :=
  ⟨delivery, eager, noCrash, punctual, ⟨3, rotation⟩⟩

/-- **(T-bounded)**: with GST 0 no view is entered before GST. -/
theorem bounded : TimerBounded 1 run := fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)

/-- **The run is admissible for the bound** at `Δ = 1` and the rotation
window `k = 3`. -/
theorem run_boundedAdmissible : BoundedAdmissible 1 3 run :=
  ⟨run_admissible, rotation, bounded⟩

/-! ## The configuration hypotheses and the antecedents -/

/-- **Every entry vector is a meta-block**: the vector `g` is that of the
meta-block `g ()`. -/
theorem entryVectorsAreMetaBlocks : EntryVectorsAreMetaBlocks theory :=
  fun g => ⟨g (), fun _ => rfl⟩

/-- **No correct validator ever stops.** -/
theorem run_never_stops :
    ∀ i, ¬ nsetW.is_byz i = true → ∀ n, ¬ HasStopped (run.at' n) i := by
  intro i _ n
  wobs

/-- **Every correct validator has started by clock 0**, at state 3, with its
input: `true` for validators 0 and 1, `false` for validator 2. -/
theorem run_started :
    ∀ i, ¬ nsetW.is_byz i = true → ∃ n x, run.clk n ≤ 0 ∧ StartedWith (run.at' n) i x := by
  intro i hi
  have := correct_lt hi
  refine ⟨3, Decidable.decide (i.val < 2), by decide, ?_⟩
  wobs
  omega

/-! ## The theorems applied to the run -/

/-- **`Coda.termination` applies to the run**, at `T₀ = 0`. -/
theorem run_termination :
    ∃ (V : ℕ) (m : Nat), IsVStar run 0 V ∧ FirstCorrectEntryAt run V m ∧
      ∀ i, ¬ nsetW.is_byz i = true →
        ∃ n x, run.clk n ≤ run.clk m + 5 • 1 ∧ HasDecided (run.at' n) i x :=
  Coda.termination delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors run run_admissible 0
    le_rfl run_started run_never_stops

/-- **`Coda.termination_gst` applies to the run.** -/
theorem run_termination_gst :
    ∃ (V : ℕ) (m : Nat), IsVStar run run.gst V ∧ FirstCorrectEntryAt run V m ∧
      ∀ i, ¬ nsetW.is_byz i = true →
        ∃ n x, run.clk n ≤ run.clk m + 5 • 1 ∧ HasDecided (run.at' n) i x :=
  Coda.termination_gst delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors run run_admissible
    run_started run_never_stops

/-- **`Coda.bounded_decision` applies to the run**, at `k = 3` and `t = 0`:
every correct validator has decided by `(9 · 3 + 5)Δ = 32`. -/
theorem run_bounded_decision :
    ∀ i, ¬ nsetW.is_byz i = true →
      ∃ n x, run.clk n ≤ 0 + (9 * 3 + 5) • 1 ∧ HasDecided (run.at' n) i x :=
  Coda.bounded_decision delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors 3 run
    run_boundedAdmissible 0 le_rfl run_started (fun i hi n _ => run_never_stops i hi n)

/-! ## What the run does -/

/-- Correct leaders lead exactly the views from `2` on. -/
theorem correctLeader_iff (V : ℕ) : CorrectLeader theory V ↔ 2 ≤ V := by
  constructor
  · rintro ⟨L, hL, hc⟩
    have := correct_lt hc
    simp only [theory, decide_eq_true_eq, Fin.ext_iff] at hL
    omega
  · intro hV
    refine ⟨0, by simp [theory]; omega, ?_⟩
    dsimp +instances only [nsetW, byzNodeSetFinGen]; decide

/-- **View 3 (the number `2`) is the paper's `V*`** at every `T₀ ≤ 10`, and
it is first entered by a correct validator at state 88, at clock 10. -/
theorem vstar {r : TCodaRun theory ℕ} (hr : ∀ n, r.at' n = st n) (hc : ∀ n, r.clk n = clk n)
    {T₀ : ℕ} (hT : T₀ ≤ 10) : IsVStar r T₀ 2 ∧ FirstCorrectEntryAt r 2 88 := by
  refine ⟨⟨⟨show (0 : ℕ) < 2 by decide, ?_, (correctLeader_iff 2).mpr le_rfl⟩, ?_⟩, ⟨⟨0, by decide, ?_⟩, ?_⟩⟩
  · rintro ⟨n, i, -, hn, he⟩
    rw [hr] at he; rw [hc] at hn
    wobs_at he
    simp only [clk] at hn
    split_ifs at hn <;> omega
  · rintro W ⟨hW, -, hL⟩
    have := (correctLeader_iff W).mp hL
    show 2 ≤ W
    exact this
  · rw [hr]; wobs
  · intro k hk i _
    rw [hr]; wobs; omega

/-- **The view change, stated directly.**

* the leader of view 2 (the number `1`) is validator 3, which is Byzantine;
* no correct validator has decided at any state with clock below 10;
* at state 129, at clock 10, every correct validator has decided `true`, is
  in view 3 (the number `2`), and its timers of view 1 and view 2 have
  expired;
* view 3 is `V*` at `T₀ = 0`, first entered at state 88, at clock 10. -/
theorem run_view_change :
    (theory.leader 1 3 = true ∧ nsetW.is_byz 3 = true) ∧
    (∀ i n x, ¬ nsetW.is_byz i = true → HasDecided (run.at' n) i x → 10 ≤ run.clk n) ∧
    run.clk 129 = 10 ∧
    (∀ i, ¬ nsetW.is_byz i = true →
      HasDecided (run.at' 129) i true ∧ InView (run.at' 129) i 2 ∧
      TimerExpired (run.at' 129) i 0 ∧ TimerExpired (run.at' 129) i 1) ∧
    IsVStar run 0 2 ∧ FirstCorrectEntryAt run 2 88 ∧ run.clk 88 = 10 := by
  refine ⟨⟨by decide, by dsimp +instances only [nsetW, byzNodeSetFinGen]; decide⟩, ?_, by decide,
    ?_, (vstar (r := run) (T₀ := 0) (fun _ => rfl) (fun _ => rfl) (by decide)).1,
    (vstar (r := run) (T₀ := 0) (fun _ => rfl) (fun _ => rfl) (by decide)).2, by decide⟩
  · intro i n x _ h
    wobs_at h
    show 10 ≤ clk n
    simp only [clk]; split_ifs <;> omega
  · intro i hi
    have := correct_lt hi
    refine ⟨by wobs; omega, ⟨by wobs; omega, fun W hW => ?_⟩, by wobs; omega, by wobs; omega⟩
    wobs_at hW
    show W ≤ 2
    omega

/-! ## GST at 10: the Byzantine view entered before GST

The same states, labels and clock with GST at 10: views 1 and 2 are entered
before GST, at clocks 0 and 5, and their timers expire at clocks 5 and 10,
within `GST + 5Δ = 15`. So (T-bounded) and the before-GST part of
(T-punctual) have instances, among them the timers of the view with the
Byzantine leader. -/

/-- With GST 10, the reference time of a state is the later of its clock and
10. -/
theorem refG_eq (m : Nat) : runG.ref m = max (clk m) 10 := by
  simp [TLRun.ref, runG, run]

/-- **(N-delivery)** with GST 10: a message is held at the end of its
plateau, and at the latest at state 129, at clock 10. -/
theorem deliveryG : Delivery 1 runG := by
  intro s i msg m hs hi halive
  have hsent : Sent (st m) s msg := (halive m le_rfl (by
    rw [refG_eq]; show clk m ≤ max (clk m) 10 + 1; omega)).1
  obtain ⟨hle, hclk⟩ := pend_clk m
  have hc := pend_cases m
  refine ⟨max 129 (pend m), by omega, ?_, ?_,
    Or.inl (sent_held (correct_lt hs) (correct_lt hi) hsent (le_max_right _ _))⟩
  · rw [refG_eq]; show max (clk m) 10 ≤ clk (max 129 (pend m))
    simp only [clk] at hclk ⊢; split_ifs at hclk ⊢ <;> omega
  · rw [refG_eq]; show clk (max 129 (pend m)) ≤ max (clk m) 10 + 1
    simp only [clk] at hclk ⊢; split_ifs at hclk ⊢ <;> omega

/-- **(L-eager)** with GST 10, as in `run`. -/
theorem eagerG : Eager runG := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [refG_eq]
  show clk (n + 1) ≤ max (clk n) 10
  rcases clk_step n with h | hq
  · omega
  · exact absurd hen (quiet_all hl ha hq)

/-- **(T-punctual)** with GST 10: the timers of views 1 and 2, entered
before GST, expire (at clocks 5 and 10); the others exactly `5Δ` after their
entries. -/
theorem punctualG : TimerPunctual 1 runG where
  notEarly m i V _ hent _ n hl := by
    have he := entersAt_bound (r := runG) (fun _ => rfl) hent
    obtain ⟨-, hn⟩ := lbl_expire hl
    show clk m + 5 ≤ clk (n + 1)
    simp only [clk]; split_ifs <;> omega
  onTime m i V _ hent _ := by
    have he := entersAt_bound (r := runG) (fun _ => rfl) hent
    exact ⟨_, lbl_timer he.1 V, timer_clk he⟩
  beforeGst m i V _ hent _ := by
    have he := entersAt_bound (r := runG) (fun _ => rfl) hent
    exact ⟨_, lbl_timer he.1 V⟩

/-- **(T-bounded)** with GST 10: only views 1 and 2 are entered before GST,
and their timers expire at clocks 5 and 10. -/
theorem boundedG : TimerBounded 1 runG := by
  intro m i V _ hent hlt
  have he := entersAt_bound (r := runG) (fun _ => rfl) hent
  have hlt' : clk m < 10 := hlt
  refine ⟨_, lbl_timer he.1 V, ?_⟩
  show clk _ ≤ 15
  rw [timer_clk he]
  simp only [clk] at hlt' ⊢
  split_ifs at hlt' ⊢ <;> omega

/-- **The run with GST 10 is admissible for the bound** at `Δ = 1` and
`k = 3`. -/
theorem runG_boundedAdmissible : BoundedAdmissible 1 3 runG :=
  ⟨⟨deliveryG, eagerG, fun n i _ h => absurd h (lbl_ne_crash n i), punctualG, ⟨3, rotation⟩⟩,
    rotation, boundedG⟩

/-- **The view with the Byzantine leader is entered before GST**: validator 0
enters view 2 (the number `1`) at state 49, at clock 5. -/
theorem runG_byzantine_view_before_gst :
    EntersAt runG 0 1 49 ∧ runG.clk 49 < runG.gst ∧ theory.leader 1 3 = true := by
  refine ⟨⟨by wobs, fun k hk => by wobs; omega⟩, by decide, by decide⟩

/-- **`Coda.termination_gst` applies to the run with GST 10**: `V*` is view 3,
first entered at clock 10 (`vstar`), and the decision is at clock 10. -/
theorem runG_termination_gst :
    ∃ (V : ℕ) (m : Nat), IsVStar runG runG.gst V ∧ FirstCorrectEntryAt runG V m ∧
      ∀ i, ¬ nsetW.is_byz i = true →
        ∃ n x, runG.clk n ≤ runG.clk m + 5 • 1 ∧ HasDecided (runG.at' n) i x :=
  Coda.termination_gst delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors runG
    runG_boundedAdmissible.admissible
    (fun i hi => let ⟨n, x, h, hs⟩ := run_started i hi; ⟨n, x, le_trans h (Nat.zero_le 10), hs⟩)
    run_never_stops

/-- **`V*` of the run with GST 10 is view 3.** -/
theorem runG_vstar : IsVStar runG runG.gst 2 ∧ FirstCorrectEntryAt runG 2 88 :=
  vstar (r := runG) (fun _ => rfl) (fun _ => rfl) le_rfl

/-- **`Coda.bounded_decision` applies to the run with GST 10**, at `k = 3`
and `t = GST = 10`: every correct validator has decided by `10 + 32`. -/
theorem runG_bounded_decision :
    ∀ i, ¬ nsetW.is_byz i = true →
      ∃ n x, runG.clk n ≤ 10 + (9 * 3 + 5) • 1 ∧ HasDecided (runG.at' n) i x :=
  Coda.bounded_decision delta_pos entryVectorsAreMetaBlocks viewsHaveSuccessors 3 runG
    runG_boundedAdmissible 10 le_rfl
    (fun i hi => let ⟨n, x, h, hs⟩ := run_started i hi; ⟨n, x, le_trans h (Nat.zero_le 10), hs⟩)
    (fun i hi n _ => run_never_stops i hi n)

/-! ## The run as a run of the contract -/

/-- The run without its labels: a run of the contract's `TimedRun`. -/
noncomputable def trW : TimedCodaRun theory ℕ :=
  run.toTimedRun _ _ ⟨holds, starts⟩ (fun n => ⟨_, run.steps n⟩)

/-- **The unlabelled run is admissible for the bound of Coda's instance of
the contract**, `Coda.fallbackConsensusTemporal` at this configuration and
the rotation window `3`, whose latency constant is `32`. -/
theorem run_instance_boundedAdmissible :
    (Coda.fallbackConsensusTemporal theory delta_pos entryVectorsAreMetaBlocks
      viewsHaveSuccessors 3).BoundedAdmissible trW ∧
    (Coda.fallbackConsensusTemporal theory delta_pos entryVectorsAreMetaBlocks
      viewsHaveSuccessors 3).ℓ = 32 :=
  ⟨⟨run, fun _ => rfl, fun _ => rfl, rfl, run_boundedAdmissible⟩, rfl⟩

end Coda.ViewChangeWitness

/-! ## The pinned trust base -/

/--
info: 'Coda.ViewChangeWitness.run_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_admissible

/--
info: 'Coda.ViewChangeWitness.run_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_boundedAdmissible

/--
info: 'Coda.ViewChangeWitness.run_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_termination

/--
info: 'Coda.ViewChangeWitness.run_termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_termination_gst

/--
info: 'Coda.ViewChangeWitness.run_bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_bounded_decision

/--
info: 'Coda.ViewChangeWitness.run_view_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_view_change

/--
info: 'Coda.ViewChangeWitness.runG_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_boundedAdmissible

/--
info: 'Coda.ViewChangeWitness.runG_byzantine_view_before_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_byzantine_view_before_gst

/--
info: 'Coda.ViewChangeWitness.runG_termination_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_termination_gst

/--
info: 'Coda.ViewChangeWitness.runG_vstar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_vstar

/--
info: 'Coda.ViewChangeWitness.runG_bounded_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.runG_bounded_decision

/--
info: 'Coda.ViewChangeWitness.run_instance_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.ViewChangeWitness.run_instance_boundedAdmissible
