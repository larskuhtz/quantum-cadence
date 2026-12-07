import QuantumCadence.QChorus.WitnessMixed.Quiet

/-! # The mixed witness, the premises

Every premise on runs of `QChorus.bounded_halting` and `QChorus.slot_halting`
([Liveness/Bounded.lean](../Liveness/Bounded.lean)) on the mixed run of
[Run.lean](Run.lean), each as its own theorem: (N-delivery), (L-eager),
(S-clock), participation by clock 3, activity by clock 1, synchronized
participation at tolerance `3Δ`, and the seam: the projection of the run
onto Coda is Coda's admissible run `mcrun` ([Coda.lean](Coda.lean)), and a
correct validator inputs to Coda.

* (N-delivery) holds through the disjunct "held": each correct validator's
  vote is held by every correct validator from index 15 (clock 1), its path
  vote from 35 (clock 3), its `Finalized` message from 97 (clock 3), each at
  most `Δ` after it was sent. The validators that have only declined receive
  validator 0's vote `E1` and path vote `F0` too, although neither is owed
  to them while they do not participate. The chunk clause is vacuous: the
  proposer's node, validator 3, is Byzantine.
* (L-eager): the clock moves at 4, 15 and 22, where no rule of a correct
  validator is enabled ([Quiet.lean](Quiet.lean)), and from 100 on, where
  every correct validator has halted. -/

namespace QChorus.WitnessMixed

open QuantumCadence QChorus QChorus.Liveness
open scoped QuantumCadence.Timed
open System.FallbackWitness

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder fbW
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ## Reading the run -/

/-- The run's clock is `mclk`. -/
theorem clk_mrun (n : Nat) : mrun.clk n = mclk n := rfl
/-- The run's states are `mst`. -/
theorem at_mrun (n : Nat) : mrun.at' n = mst n := rfl
/-- The run's labels are `mlbl`. -/
theorem lbl_mrun (n : Nat) : mrun.lbl n = mlbl n := rfl
/-- The run's GST is 0. -/
theorem gst_mrun : mrun.gst = 0 := rfl
/-- With GST 0, the reference time `max(clk N, GST)` is the clock. -/
theorem ref_mrun (N : Nat) : mrun.ref N = mclk N := by
  simp only [TLRun.ref, clk_mrun, gst_mrun]; omega

/-- **A delivery step at `max N M`** for a message held from index `M` on,
when `M`'s clock is at most `Δ = 1` past `N`'s. -/
theorem mdeliver_at (N M : Nat) (held : S → Prop) (recv : L) (hM : ∀ n, M ≤ n → held (mst n))
    (hclk : N < M → mclk M ≤ mclk N + 1) :
    DeliveryStep 1 mrun N held recv (max N M) := by
  refine ⟨le_max_left _ _, ?_, ?_, Or.inl (hM _ (le_max_right _ _))⟩
  · rw [ref_mrun, clk_mrun]; exact mclk_le (le_max_left _ _)
  · rw [ref_mrun, clk_mrun]
    rcases le_or_gt M N with h | h
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h.le]; exact hclk h

/-- A correct validator's vote, once sent, is held by every correct
validator from index 15 on. -/
theorem mvote_held {N : Nat} {s i : Fin 4} {e : System.VoteVec Unit Unit} (hi : Correct i)
    (hs : SentVote (mrun.at' N) s e) : ∀ n, 15 ≤ n → HoldsVote (mst n) i s e := by
  rw [correct_iff] at hi
  simp only [SentVote, at_mrun, mst, decide_eq_true_eq] at hs
  intro n hn
  simp only [HoldsVote, mst, decide_eq_true_eq]
  grind

/-! ## The premises on Quantum Chorus's runs -/

/-- **(N-delivery)** at `Δ = 1`. -/
theorem mrun_delivery : NDelivery 1 mrun where
  chunk _ p _ _ hp := absurd hp (pnode_byz p)
  vote N s e i _ hi hs :=
    ⟨_, mdeliver_at N 15 _ _ (fun n hn => Or.inl (mvote_held hi hs n hn)) fun _ => by
      simp only [mclk]; split_ifs <;> omega⟩
  pathvote N s f i _ hi hs := by
    rw [correct_iff] at hi
    simp only [SentPathVote, at_mrun, mst, decide_eq_true_eq] at hs
    have hN : 17 < N := by omega
    refine ⟨_, mdeliver_at N 35 _ _ (fun n hn => ?_) fun _ => ?_⟩
    · left; simp only [HoldsPathVote, mst, decide_eq_true_eq]; grind
    · simp only [mclk]; split_ifs <;> omega
  finalized N s x i _ hi hs := by
    rw [correct_iff] at hi
    simp only [SentFinalized, at_mrun, mst, decide_eq_true_eq] at hs
    have hN : 85 < N := by omega
    refine ⟨_, mdeliver_at N 97 _ _ (fun n hn => ?_) fun _ => ?_⟩
    · simp only [HoldsFinalized, mst, decide_eq_true_eq]; grind
    · simp only [mclk]; split_ifs <;> omega

/-- **(S-clock)**: `now` is the clock, and the clock stops at 1, 2 and 3. -/
theorem mrun_clock : SClock mrun where
  clock_is_now _ := rfl
  stops_at_deadlines n d hd h := by
    simp only [System.qtheory, cfg] at hd
    rw [clk_mrun] at h ⊢
    simp only [mclk] at h ⊢
    split_ifs at h ⊢ <;> omega

/-- Every correct validator participates from index 25 on (clock 3). -/
theorem mparticipating_25 (i : Fin 4) (hi : Correct i) : Participating (mrun.at' 25) i := by
  rw [correct_iff] at hi
  simp only [Participating, at_mrun, mst, decide_eq_true_eq]; omega

/-- **Every correct validator participates by clock 3** (`D + 2Δ`):
validator 0 from clock 0, validators 1 and 2 from clock 3. -/
theorem mparticipates_by (i : Fin 4) (hi : Correct i) : ParticipatesBy mrun i 3 :=
  ⟨25, by rw [clk_mrun]; rfl, mparticipating_25 i hi⟩

/-- **Every correct validator is active by clock 1** (`D`): validator 0
participates, validators 1 and 2 have declined, at index 7. -/
theorem mactive_by (i : Fin 4) (hi : Correct i) : ActiveBy mrun i 1 := by
  rw [correct_iff] at hi
  refine ⟨7, by rw [clk_mrun]; rfl, ?_⟩
  simp only [Active, Participating, Declined, at_mrun, mst, decide_eq_true_eq]; omega

/-- **Synchronized participation at tolerance `3Δ`**: every correct
validator participates by clock 3, and `3` is at most `max(u, GST) + 3` for
every `u`. -/
theorem mrun_sync : SyncParticipationWithin 3 mrun := by
  intro n _ _ _ j hj
  refine ⟨25, ?_, mparticipating_25 j hj⟩
  rw [clk_mrun, show mclk 25 = 3 from rfl]; omega

/-! ## The seam -/

/-- **The projection onto Coda is admissible** at `Δ = 1`: built from the
stutter lift, it is Coda's admissible run `mcrun`. -/
theorem mrun_codaAdmissible : System.CodaAdmissible cfg 1 mrun := by
  intro _
  have hs : ∀ n, _ := fun n =>
    (lift_isSub_iff (fbComponent (fb := System.fbOf cfg) thW) mrun n).2 ⟨codaLbl n, coda_steps n⟩
  refine ⟨Component.Projection.ofScheduled _ _ fun N => ⟨N, le_refl _, hs N⟩, mcrun, fun n => ?_,
    fun n => ?_, rfl, mcrun_admissible⟩
  · rw [partRun_at', entry_of_all _ hs]; rfl
  · rw [partRun_clk, entry_of_all _ hs]; rfl

/-- **A correct validator inputs to Coda**: validator 0, at index 50. -/
theorem mrun_inputs : ∃ n i a, Correct i ∧ Coda.StartedWith (fbPart (mrun.at' n)) i a :=
  ⟨50, 0, A, by rw [correct_iff]; decide, by
    simp +unfoldPartialApp [Coda.StartedWith, fbPart, at_mrun, mst, cst,
      Veil.FieldRepresentation.get]⟩

/-! ## (L-eager) -/

/-- From index 100 on every correct validator has halted. -/
theorem mhalted_tail {n : Nat} (hn : 100 ≤ n) {i : Fin 4} (hi : Correct i) : Halted (mst n) i := by
  rw [correct_iff] at hi
  simp only [Halted, mst, decide_eq_true_eq]; omega

/-- From index 100 on no rule of a correct validator is enabled: each needs
its actor active, and a halted validator is not. -/
theorem mrule_disabled_tail {n : Nat} (hn : 100 ≤ n) {l : L} {i : Fin 4} (hi : Correct i)
    (hl : IsRule l) (ha : l.actor = some i) : ¬ Enabled sys thW (mst n) l := by
  intro he
  have hh := mhalted_tail hn hi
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

/-- The clock moves only out of indices 4, 15, 22 and from 100 on. -/
theorem mmoves_at {n : Nat} (h : mclk n < mclk (n + 1)) : n = 4 ∨ n = 15 ∨ n = 22 ∨ 100 ≤ n := by
  simp only [mclk] at h; split_ifs at h <;> omega

/-- **(L-eager)**: wherever the clock moves, no rule of a correct validator
is enabled. -/
theorem mrun_eager : LEager mrun := by
  intro n ⟨i, l, hi, hl, ha, he⟩ hclk
  rw [clk_mrun, clk_mrun] at hclk
  rcases mmoves_at hclk with rfl | rfl | rfl | hn
  · exact absurd he (mquiet4 hi hl ha)
  · exact absurd he (mquiet15 hi hl ha)
  · exact absurd he (mquiet22 hi hl ha)
  · exact absurd he (mrule_disabled_tail hn hi hl ha)

end QChorus.WitnessMixed
