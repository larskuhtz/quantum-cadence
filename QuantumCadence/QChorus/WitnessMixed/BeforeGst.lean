import QuantumCadence.QChorus.WitnessMixed

/-! # QChorus.WitnessMixed.BeforeGst — the mixed case with Coda's view entered before GST

The premise `FbBoundedAdmissible (Coda.TimedBoundedAdmissible Δ k)` of the
bounded claims carries (T-bounded): a correct validator's view timer, for a
view entered before GST, has expired by `GST + 5Δ`. In the mixed witness
([WitnessMixed.lean](../WitnessMixed.lean)) GST is `0`, so no view is
entered before it and (T-bounded) holds vacuously. This file takes the same
run with **GST at 4** and a different clock after the halts: the clock
moves from 3 to 4 at index 100 (not to 8), Coda's timers of view `0`
expire at clock 4, and the idle tail counts on from there (`gclk`). Every
state is the mixed run's up to its clock (`gst' n`), every label up to
index 99 too.

On this run Coda's view `0` is entered at clock 3, before GST
(`run_view_before_gst`), and its timers expire at clock 4, within
`GST + 5Δ = 9`, so (T-bounded) has an instance (`gc_bounded`); Coda's run is
admissible for the bound (`gcrun_boundedAdmissible`), the fallback part of
the run of Quantum Chorus is admissible for the bound with its guard met
(`fbBounded`), every premise of `QChorus.bounded_halting` and
`QChorus.slot_halting` holds (`premises_satisfiable`), and both are applied
(`run_bounded_halting`, bound `max(3, 4, 1) + 4Δ + ℓ_fb = 31`;
`run_slot_halting`, bound `max(1, 4, 1) + 2Δ + 3 + 4Δ + ℓ_fb = 36`).

What GST at 4 changes besides (T-bounded): (N-delivery) is measured from
`max(τ, GST)`, so every message sent before GST is owed by clock 5 and is
held at index 101 (clock 4); (L-eager) and Coda's eagerness ask nothing of
the clock moves up to clock 4; Coda's (T-punctual) asks of the timers of
view `0` only that they expire. -/

namespace QChorus.WitnessMixed.BeforeGst

open QuantumCadence QChorus QChorus.Liveness
open scoped QuantumCadence.Timed
open Coda (TCodaRun ModelState)
open System.FallbackWitness

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder fbW honestW
attribute [local instance high] Pi.instInhabited

-- The quorum system in scope is `System.witnessQuorums`, and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = System.witnessQuorums := rfl

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ## The clock, the states, the labels -/

/-- **The clock at index `n`**: the mixed run's up to index 100, then 4 up
to 104, then one unit per step. -/
def gclk (n : Nat) : ℕ :=
  if n ≤ 100 then mclk n else if n ≤ 104 then 4 else n - 100

/-- The clock is monotone. -/
theorem gclk_le {a b : Nat} (h : a ≤ b) : gclk a ≤ gclk b := by
  simp only [gclk, mclk]; split_ifs <;> omega

/-- The clock never runs backwards. -/
theorem gclk_mono (n : Nat) : gclk n ≤ gclk (n + 1) := gclk_le (Nat.le_succ n)

/-- **The state at index `n`**: the mixed run's, with the clock `gclk`. -/
noncomputable def gst' (n : Nat) : S := { mst n with now := gclk n }

/-- Up to index 100 the state is the mixed run's. -/
theorem gst'_eq {n : Nat} (h : n ≤ 100) : gst' n = mst n := by
  have hc : gclk n = mclk n := by simp only [gclk, if_pos h]
  show { mst n with now := gclk n } = mst n
  rw [hc]; rfl

/-- **The label at index `n`**: the mixed run's up to index 99; the clock
step to 4 at 100, Coda's timer expiries at 101–103, the idle tail from
104. -/
noncomputable def glbl (n : Nat) : L :=
  if n < 100 then mlbl n
  else if n < 101 then .tick 4
  else if n < 104 then .fb_step (cst (n + 1))
  else .tick (n - 99)

/-- Unfold a transition of the composed system at `gst'`. -/
local macro "gexpose" : tactic =>
  `(tactic| (
    simp only [sys, System.rts, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
    simp only [trSimp]
    simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id, gst', mst, thW, System.qtheory, cfg,
      QChorus.State.mk.injEq, E1_apply, E0_apply, F0_apply, Xb_apply, System.good, byz_w,
      member_w, supermajority_w, gtt_w, gclk, mclk, tle, Q3, -Fin.val_fin_lt, -Fin.val_fin_le,
      -Veil.funextEq]
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff]))

/-- Close one conjunct of an unfolded transition. -/
local macro "gclose1" : tactic =>
  `(tactic| (
    intros
    first
      | grind
      | (repeat (apply funext; intro)); grind
      | (show (_ : ℕ) ≤ _; omega)
      | (apply cst_eq_range; omega)))

/-- The clock steps at 100 and from 104 on. -/
theorem gstep_tick (n : Nat) (h : n = 100 ∨ 104 ≤ n) :
    sys.tr thW (gst' n) (.tick (gclk (n + 1))) (gst' (n + 1)) := by
  gexpose; and_intros <;> gclose1

/-- Coda's timer expiries, at 101–103 (clock 4). -/
theorem gstep_fb (n : Nat) (h1 : 101 ≤ n) (h2 : n < 104) :
    sys.tr thW (gst' n) (.fb_step (cst (n + 1))) (gst' (n + 1)) := by
  gexpose; and_intros
  all_goals try gclose1
  refine ⟨codaLbl n, ?_, coda_steps n⟩
  rw [codaLbl_expire h1 h2]; simp [Coda.Label.isInput]

/-- **Every step of the run is a transition of the composed system.** -/
theorem gsteps (n : Nat) : sys.tr thW (gst' n) (glbl n) (gst' (n + 1)) := by
  rcases (show n < 100 ∨ n = 100 ∨ (101 ≤ n ∧ n < 104) ∨ 104 ≤ n by omega)
    with h | h | ⟨h1, h2⟩ | h
  · rw [gst'_eq (by omega), gst'_eq (by omega), glbl, if_pos h]; exact msteps n
  · subst h
    have := gstep_tick 100 (Or.inl rfl)
    rwa [show gclk (100 + 1) = 4 from rfl] at this
  · rw [glbl, if_neg (by omega), if_neg (by omega), if_pos h2]; exact gstep_fb n h1 h2
  · rw [glbl, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have := gstep_tick n (Or.inr h)
    rwa [show gclk (n + 1) = n - 99 by simp only [gclk]; split_ifs <;> omega] at this

/-- **The run with GST at 4**: the states `gst'`, the labels `glbl`, the
clock `gclk`. -/
noncomputable def grun : System.TimedRun cfg where
  at' := gst'
  lbl := glbl
  holds := (System.assumptions_iff cfg).mpr cfg_valid
  starts := by rw [gst'_eq (by omega)]; exact mstarts
  steps := gsteps
  clk := gclk
  clk_mono := gclk_mono
  clk_unbounded t := ⟨t + 105, by simp only [gclk]; split_ifs <;> omega⟩
  gst := 4

/-- The run's clock is `gclk`. -/
theorem clk_grun (n : Nat) : grun.clk n = gclk n := rfl
/-- With GST 4, the reference time of an index is `max(clk, 4)`. -/
theorem ref_grun (N : Nat) : grun.ref N = max (gclk N) 4 := rfl

/-! ## Coda's part -/

/-- **Coda's timed run** with GST at 4: the states `cst`, the labels
`codaLbl`, the clock `gclk`. -/
noncomputable def gcrun : TCodaRun cth ℕ where
  at' := cst
  lbl := codaLbl
  holds := ((System.fb_init_iff cfg).mpr cfg_valid.leaders).1
  starts := by rw [cst_zero]; exact System.codaStart_init cfg
  steps := coda_steps
  clk := gclk
  clk_mono := gclk_mono
  clk_unbounded t := ⟨t + 105, by simp only [gclk]; split_ifs <;> omega⟩
  gst := 4

/-- Evaluate an observation of Coda's state at `cst`. -/
local macro "cobs" : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, cst, gcrun])

/-- Evaluate an observation of Coda's state at `cst`, in a hypothesis. -/
local macro "cobs_at" h:ident : tactic =>
  `(tactic| simp +unfoldPartialApp [Coda.Sent, Coda.Holds, Coda.Entered, Coda.StartedWith,
      Coda.HasStopped, Coda.HasDecided, Coda.TimerExpired, Veil.FieldRepresentation.get, cst,
      gcrun] at $h:ident)

/-- The reference time of an index. -/
theorem ref_gc (m : Nat) : gcrun.ref m = max (gclk m) 4 := rfl

/-- **Delivery** at `Δ = 1`: every message a correct validator sends is
held by every correct recipient from index 73 on, so at index 101
(clock 4, GST) at the latest. -/
theorem gc_delivery : Coda.Delivery 1 gcrun := by
  intro s i msg m hs hi halive
  have hsent := (halive m le_rfl (by rw [ref_gc]; show gclk m ≤ _; omega)).1
  have hs3 := correct_lt hs
  have hi3 := correct_lt hi
  have hm : 49 < m := by cases msg <;> cobs_at hsent <;> omega
  refine ⟨max m 101, le_max_left _ _, ?_, ?_, Or.inl ?_⟩
  · rw [ref_gc]
    show max (gclk m) 4 ≤ gclk (max m 101)
    simp only [gclk, mclk]; split_ifs <;> omega
  · rw [ref_gc]
    show gclk (max m 101) ≤ max (gclk m) 4 + 1
    simp only [gclk, mclk]; split_ifs <;> omega
  · have hmax : 101 ≤ max m 101 := le_max_right _ _
    cases msg <;> cobs_at hsent <;> cobs <;> grind

/-- **Eagerness**: up to index 103 the clock does not pass GST; from 104
on every correct validator has stopped. -/
theorem gc_eager : Coda.Eager gcrun := by
  rintro n ⟨l, hl, ha, hen⟩
  rw [ref_gc]
  show gclk (n + 1) ≤ max (gclk n) 4
  by_cases hq : n ≤ 103
  · simp only [gclk, mclk]; split_ifs <;> omega
  · exact absurd hen (cquiet (Or.inr (by omega)) hl ha)

/-- **No correct validator crashes.** -/
theorem gc_noCrash : Coda.NoCrashAfterGst gcrun := by
  intro n i hi h
  have := codaLbl_crash_eq h
  subst this
  exact absurd rfl hi

/-- Correct `i` enters view `0` at index `50 + i` and no other view. -/
theorem gentersAt_eq {i : Fin 4} {V : ℕ} {m : Nat} (h : Coda.EntersAt gcrun i V m) :
    V = 0 ∧ i.val < 3 ∧ m = 50 + i.val := by
  obtain ⟨he, hbef⟩ := h
  cobs_at he
  refine ⟨he.1, he.2.1, ?_⟩
  by_contra hne
  apply hbef (50 + i.val) (by omega)
  cobs
  omega

/-- **Punctual timers** at `Δ = 1`: every view is entered before GST, at
clock 3, and its timer expires, at index `101 + i`. -/
theorem gc_punctual : Coda.TimerPunctual 1 gcrun where
  notEarly m i V _ hent hg := by
    obtain ⟨-, -, rfl⟩ := gentersAt_eq hent
    exact absurd hg (by show ¬ 4 ≤ gclk (50 + i.val); simp only [gclk, mclk]; split_ifs <;> omega)
  onTime m i V _ hent hg := by
    obtain ⟨-, -, rfl⟩ := gentersAt_eq hent
    exact absurd hg (by show ¬ 4 ≤ gclk (50 + i.val); simp only [gclk, mclk]; split_ifs <;> omega)
  beforeGst m i V _ hent _ := by
    obtain ⟨rfl, hi3, rfl⟩ := gentersAt_eq hent
    refine ⟨101 + i.val, ?_⟩
    show codaLbl (101 + i.val) = _
    rw [codaLbl_expire (by omega) (by omega)]
    simp only [Coda.Label.expire_timer.injEq, Fin.ext_iff, and_true]; omega

/-- **(T-bounded)** at `Δ = 1`, with an instance: view `0`, entered by each
correct validator at clock 3, before GST, has its timer expire at clock 4,
within `GST + 5Δ = 9`. -/
theorem gc_bounded : Coda.TimerBounded 1 gcrun := by
  intro m i V _ hent _
  obtain ⟨rfl, hi3, rfl⟩ := gentersAt_eq hent
  refine ⟨101 + i.val, ?_, ?_⟩
  · show codaLbl (101 + i.val) = _
    rw [codaLbl_expire (by omega) (by omega)]
    simp only [Coda.Label.expire_timer.injEq, Fin.ext_iff, and_true]; omega
  · show gclk (101 + i.val + 1) ≤ 4 + 5 • 1
    rw [show (5 • 1 : ℕ) = 5 from rfl]
    simp only [gclk]; split_ifs <;> omega

/-- **Coda's run is admissible for the bound** at `Δ = 1`, `k = 2`. -/
theorem gcrun_boundedAdmissible : Coda.BoundedAdmissible 1 2 gcrun :=
  ⟨⟨gc_delivery, gc_eager, gc_noCrash, gc_punctual, ⟨2, c_rotation⟩⟩, c_rotation, gc_bounded⟩

/-- **A view is entered before GST**: validator 0 enters Coda's view `0`
at index 50, at clock 3, and GST is 4. -/
theorem run_view_before_gst : Coda.EntersAt gcrun 0 0 50 ∧ gcrun.clk 50 < gcrun.gst := by
  refine ⟨⟨by cobs, fun k hk => by cobs; omega⟩, by decide⟩

/-! ## The premises on the run of Quantum Chorus -/

/-- **A delivery step at `max N 101`** (clock 4 or `N`'s, at or after
GST) for a message held from index `M ≤ 101` on. -/
theorem gdeliver_at (N M : Nat) (held : S → Prop) (recv : L) (hM : ∀ n, M ≤ n → held (gst' n))
    (hM' : M ≤ 101) : DeliveryStep 1 grun N held recv (max N 101) := by
  refine ⟨le_max_left _ _, ?_, ?_, Or.inl (hM _ (le_trans hM' (le_max_right _ _)))⟩
  · rw [ref_grun, clk_grun]; simp only [gclk, mclk]; split_ifs <;> omega
  · rw [ref_grun, clk_grun]; simp only [gclk, mclk]; split_ifs <;> omega

/-- **(N-delivery)** at `Δ = 1`, measured from `max(τ, GST)`. -/
theorem grun_delivery : NDelivery 1 grun where
  chunk _ p _ _ hp := absurd hp (pnode_byz p)
  vote N s e i _ hi hs := by
    rw [correct_iff] at hi
    simp only [SentVote, grun, gst', mst, decide_eq_true_eq] at hs
    refine ⟨_, gdeliver_at N 15 _ _ (fun n hn => Or.inl ?_) (by omega)⟩
    simp only [HoldsVote, gst', mst, decide_eq_true_eq]; grind
  pathvote N s f i _ hi hs := by
    rw [correct_iff] at hi
    simp only [SentPathVote, grun, gst', mst, decide_eq_true_eq] at hs
    refine ⟨_, gdeliver_at N 35 _ _ (fun n hn => Or.inl ?_) (by omega)⟩
    simp only [HoldsPathVote, gst', mst, decide_eq_true_eq]; grind
  finalized N s x i _ hi hs := by
    rw [correct_iff] at hi
    simp only [SentFinalized, grun, gst', mst, decide_eq_true_eq] at hs
    refine ⟨_, gdeliver_at N 97 _ _ (fun n hn => ?_) (by omega)⟩
    simp only [HoldsFinalized, gst', mst, decide_eq_true_eq]; grind

/-- From index 100 on no rule of a correct validator is enabled: each needs
its actor active, and every correct validator has halted. -/
theorem grule_disabled_tail {n : Nat} (hn : 100 ≤ n) {l : L} {i : Fin 4} (hi : Correct i)
    (hl : IsRule l) (ha : l.actor = some i) : ¬ Enabled sys thW (gst' n) l := by
  intro he
  have hh : Halted (gst' n) i := by
    rw [correct_iff] at hi
    simp only [Halted, gst', mst, decide_eq_true_eq]; omega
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

/-- **(L-eager)**: up to index 103 the clock does not pass GST; from 104 on
every correct validator has halted. -/
theorem grun_eager : LEager grun := by
  intro n ⟨i, l, hi, hl, ha, he⟩ hclk
  by_cases hn : n ≤ 103
  · show gclk (n + 1) ≤ 4
    simp only [gclk, mclk]; split_ifs <;> omega
  · exact absurd he (grule_disabled_tail (by omega) hi hl ha)

/-- **(S-clock)**: `now` is the clock, and the clock stops at 1, 2 and 3. -/
theorem grun_clock : SClock grun where
  clock_is_now _ := rfl
  stops_at_deadlines n d hd h := by
    simp only [System.qtheory, cfg] at hd
    rw [clk_grun] at h ⊢
    simp only [gclk, mclk] at h ⊢
    split_ifs at h ⊢ <;> omega

/-- Every correct validator participates from index 25 on (clock 3). -/
theorem gparticipating_25 (i : Fin 4) (hi : Correct i) : Participating (grun.at' 25) i := by
  rw [correct_iff] at hi
  simp only [Participating, grun, gst', mst, decide_eq_true_eq]; omega

/-- Every correct validator participates by clock 3. -/
theorem gparticipates_by (i : Fin 4) (hi : Correct i) : ParticipatesBy grun i 3 :=
  ⟨25, by rw [clk_grun]; rfl, gparticipating_25 i hi⟩

/-- Every correct validator is active by clock 1. -/
theorem gactive_by (i : Fin 4) (hi : Correct i) : ActiveBy grun i 1 := by
  rw [correct_iff] at hi
  refine ⟨7, by rw [clk_grun]; rfl, ?_⟩
  simp only [Active, Participating, Declined, grun, gst', mst, decide_eq_true_eq]; omega

/-- Synchronized participation at tolerance `3Δ`. -/
theorem grun_sync : SyncParticipationWithin 3 grun := by
  intro n _ _ _ j hj
  refine ⟨25, ?_, gparticipating_25 j hj⟩
  rw [clk_grun, show gclk 25 = 3 from rfl]; omega

/-- **The fallback part is admissible for the bound** at `k = 2`, with
(T-bounded) met by a view entered before GST: the projection of the run
onto Coda is `gcrun` (`gcrun_boundedAdmissible`). -/
theorem fbBounded :
    FbBoundedAdmissible
      (Coda.TimedBoundedAdmissible (th := System.codaTheory cfg) (1 : ℕ) 2) grun := by
  intro _
  have hs : ∀ n, _ := fun n =>
    (lift_isSub_iff (fbComponent (fb := System.fbOf cfg) thW) grun n).2 ⟨codaLbl n, coda_steps n⟩
  refine ⟨Component.Projection.ofScheduled _ _ fun N => ⟨N, le_refl _, hs N⟩, gcrun, fun n => ?_,
    fun n => ?_, rfl, gcrun_boundedAdmissible⟩
  · rw [partRun_at', entry_of_all _ hs]; rfl
  · rw [partRun_clk, entry_of_all _ hs]; rfl

/-- **The guard is met**: validator 0 has input to Coda at index 50. -/
theorem fbBounded_nonvacuous :
    ∃ n i a, Correct i ∧ fbW.hasInput (fbPart (grun.at' n)) i a := by
  have h : Coda.StartedWith (fbPart (grun.at' 50)) (0 : Fin 4) A := by
    simp +unfoldPartialApp [Coda.StartedWith, fbPart, grun, gst', mst, cst,
      Veil.FieldRepresentation.get]
  exact ⟨50, 0, A, by rw [correct_iff]; decide, h⟩

/-! ## Joint satisfiability and the claims applied -/

/-- **The premises of `QChorus.bounded_halting` and `QChorus.slot_halting`
are jointly satisfiable in the mixed case with a view of Coda entered before
GST**: those of `QChorus.WitnessMixed.premises_satisfiable`, on the run with
GST at 4, and a correct validator enters a view of Coda before GST. -/
theorem premises_satisfiable :
    (0 : ℕ) < 1 ∧ (0 : ℕ) ≤ (9 * 2 + 5) • 1 ∧ (0 : ℕ) ≤ 3 ∧ Finite (Fin 4) ∧
    @CorrectQuorumExists (Fin 4) (ByzNSet 4) System.witnessQuorums ∧
    QChorus.VectorsExist (fb := fbW) thW ∧
    QChorus.FbAcceptsInputs (nset := System.witnessQuorums) (fb := fbW) ∧
    SConfig thW 1 ∧
    fbW.BoundedDecision (Coda.TimedBoundedAdmissible (th := System.codaTheory cfg) (1 : ℕ) 2)
      ((9 * 2 + 5) • 1) ∧
    NDelivery 1 grun ∧ LEager grun ∧ SClock grun ∧
    FbBoundedAdmissible (Coda.TimedBoundedAdmissible (th := System.codaTheory cfg) (1 : ℕ) 2) grun ∧
    SyncParticipationWithin 3 grun ∧
    (∀ i, Correct i → ParticipatesBy grun i 3) ∧ (∀ i, Correct i → ActiveBy grun i 1) ∧
    (∃ n i a, Correct i ∧ fbW.hasInput (fbPart (grun.at' n)) i a) ∧
    (Coda.EntersAt gcrun 0 0 50 ∧ gcrun.clk 50 < gcrun.gst) :=
  ⟨one_pos, Nat.zero_le _, Nat.zero_le _, inferInstance, Composed.Witness.Fallback.cqe,
    System.vectorsExist _, System.fbAcceptsInputs _, sconfig,
    Composed.Witness.Fallback.codaBoundedDecision 2, grun_delivery, grun_eager, grun_clock,
    fbBounded, grun_sync, gparticipates_by, gactive_by, fbBounded_nonvacuous, run_view_before_gst⟩

/-- **Bounded halting, applied with a view entered before GST**, at `k = 2`
(`ℓ_fb = 23`): every correct validator has halted by
`max(3, GST, D) + 4Δ + ℓ_fb = 31`. -/
theorem run_bounded_halting (i : Fin 4) (hi : Correct i) : HaltedBy grun i 31 :=
  QChorus.bounded_halting thW 1 _ _ one_pos (Nat.zero_le _) inferInstance
    Composed.Witness.Fallback.cqe (System.vectorsExist _) (System.fbAcceptsInputs _) sconfig
    (Composed.Witness.Fallback.codaBoundedDecision 2) grun grun_delivery grun_eager grun_clock
    fbBounded 3 gparticipates_by i hi

/-- **Slot halting, applied with a view entered before GST**, at `k = 2`
and `d = 3`: every correct validator has halted by
`max(1, GST, D) + 2Δ + d + 4Δ + ℓ_fb = 36`. -/
theorem run_slot_halting (i : Fin 4) (hi : Correct i) : HaltedBy grun i 36 :=
  QChorus.slot_halting thW 1 _ _ 3 one_pos (Nat.zero_le _) (Nat.zero_le _) inferInstance
    Composed.Witness.Fallback.cqe (System.vectorsExist _) (System.fbAcceptsInputs _) sconfig
    (Composed.Witness.Fallback.codaBoundedDecision 2) grun grun_delivery grun_eager grun_clock
    fbBounded grun_sync 1 gactive_by i hi

end QChorus.WitnessMixed.BeforeGst

/-! ## The pinned trust base -/

/--
info: 'QChorus.WitnessMixed.BeforeGst.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.premises_satisfiable

/--
info: 'QChorus.WitnessMixed.BeforeGst.run_bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.run_bounded_halting

/--
info: 'QChorus.WitnessMixed.BeforeGst.run_slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.run_slot_halting

/--
info: 'QChorus.WitnessMixed.BeforeGst.gcrun_boundedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.gcrun_boundedAdmissible

/--
info: 'QChorus.WitnessMixed.BeforeGst.run_view_before_gst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.WitnessMixed.BeforeGst.run_view_before_gst
