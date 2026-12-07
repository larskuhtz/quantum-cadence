import QuantumCadence.System.Witness.Quiet

/-! # The fallback witness, the premises

Every premise of `System.termination`, `System.eventual_halting` and
`System.accountability_f` ([Timed.lean](../Timed.lean)) on the composed run
of [Run.lean](Run.lean), each as its own theorem: (N-delivery), (L-eager),
(L-instant), (S-clock), (S-timely), every correct validator participating
([Schedule.lean](../../QChorus/Schedule.lean) states them), and the seam
premise `System.CodaAdmissible`, whose antecedent holds here
(`run_inputs`).

* (N-delivery) holds through the disjunct "held": each correct validator's
  vote is held by every correct validator from index 17 (clock 1), its path
  vote from 33 (clock 2), its `Finalized` message from 97 (clock 3), each at
  most `Δ` after it was sent (`deliver_at`). The chunk clause is vacuous:
  the proposer's node, validator 3, is Byzantine.
* (L-eager): the clock moves at 5, 17 and 45, where no rule of a correct
  validator is enabled ([Quiet.lean](Quiet.lean)), and from 100 on, where
  every correct validator has halted.
* (L-instant): the votes are held at 17, before the first fallback entry at
  18; the chunk clause is vacuous.
* `CodaAdmissible`: every composed step is a transition of Coda (Coda's own
  step, an input, a stop, or the stutter `crash 3`), so the lifted run of
  [PartProjection.lean](../../PartProjection.lean) labels every step as
  Coda's, its projection enters state `k` at index `k` (`entry_of_all`),
  and Coda's projected run is `crun` of [Coda.lean](Coda.lean), which is
  admissible (`crun_admissible`). -/

namespace System.FallbackWitness

open QuantumCadence QChorus QChorus.Liveness
open scoped QuantumCadence.Timed

attribute [local instance] witnessQuorums witnessCounting natViewOrder fbW
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ## Reading the run -/

/-- The run's clock is `clkAt`. -/
theorem clk_run (n : Nat) : run.clk n = clkAt n := rfl
/-- The run's states are `st`. -/
theorem at_run (n : Nat) : run.at' n = st n := rfl
/-- The run's labels are `lblAt`. -/
theorem lbl_run (n : Nat) : run.lbl n = lblAt n := rfl
/-- The run's GST is 0. -/
theorem gst_run : run.gst = 0 := rfl
/-- With GST 0, the reference time `max(clk N, GST)` is the clock. -/
theorem ref_run (N : Nat) : run.ref N = clkAt N := by
  simp only [TLRun.ref, clk_run, gst_run]; omega

/-- The clock is monotone. -/
theorem clkAt_le {a b : Nat} (h : a ≤ b) : clkAt a ≤ clkAt b := by
  simp only [clkAt]; split_ifs <;> omega

/-- The proposer's node is Byzantine. -/
theorem pnode_byz (p : Unit) : ¬ Correct (thW.pnode p) := by
  simp [Correct, thW, System.qtheory, cfg, byz_w]

/-- **A delivery step at `max N M`** for a message held from index `M` on,
when `M`'s clock is at most `Δ = 1` past `N`'s. -/
theorem deliver_at (N M : Nat) (held : S → Prop) (recv : L) (hM : ∀ n, M ≤ n → held (st n))
    (hclk : N < M → clkAt M ≤ clkAt N + 1) :
    DeliveryStep 1 run N held recv (max N M) := by
  refine ⟨le_max_left _ _, ?_, ?_, Or.inl (hM _ (le_max_right _ _))⟩
  · rw [ref_run, clk_run]; exact clkAt_le (le_max_left _ _)
  · rw [ref_run, clk_run]
    rcases le_or_gt M N with h | h
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h.le]; exact hclk h

/-- A correct validator's vote, once sent, is held by every correct
validator from index 17 on. -/
theorem vote_held {N : Nat} {s i : Fin 4} {e : VoteVec Unit Unit} (hi : Correct i)
    (hs : SentVote (run.at' N) s e) : ∀ n, 17 ≤ n → HoldsVote (st n) i s e := by
  rw [correct_iff] at hi
  simp only [SentVote, at_run, st, decide_eq_true_eq] at hs
  intro n hn
  simp only [HoldsVote, st, decide_eq_true_eq]
  grind

/-! ## The premises on Quantum Chorus's runs -/

/-- **(N-delivery)** at `Δ = 1`. -/
theorem run_delivery : NDelivery 1 run where
  chunk _ p _ _ hp := absurd hp (pnode_byz p)
  vote N s e i _ hi hs :=
    ⟨_, deliver_at N 17 _ _ (fun n hn => Or.inl (vote_held hi hs n hn)) fun _ => by
      simp only [clkAt]; split_ifs <;> omega⟩
  pathvote N s f i _ hi hs := by
    rw [correct_iff] at hi
    simp only [SentPathVote, at_run, st, decide_eq_true_eq] at hs
    refine ⟨_, deliver_at N 33 _ _ (fun n hn => ?_) fun _ => ?_⟩
    · left; simp only [HoldsPathVote, st, decide_eq_true_eq]; grind
    · simp only [clkAt]; split_ifs <;> omega
  finalized N s x i _ hi hs := by
    rw [correct_iff] at hi
    simp only [SentFinalized, at_run, st, decide_eq_true_eq] at hs
    refine ⟨_, deliver_at N 97 _ _ (fun n hn => ?_) fun _ => ?_⟩
    · simp only [HoldsFinalized, st, decide_eq_true_eq]; grind
    · simp only [clkAt]; split_ifs <;> omega

/-- The fallback entries are at indices 18–20. -/
theorem fbentry_range {i : Fin 4} {m : Nat} (h : IsFallbackEntryOf i (lblAt m)) :
    18 ≤ m ∧ m < 21 := by
  by_contra hc
  rcases Nat.lt_or_ge m 3 with a0 | b0
  · rw [lblAt_participate a0] at h; exact h
  rcases Nat.lt_or_ge m 4 with a1 | b1
  · rw [lblAt_recv_chunk b0 a1] at h; exact h
  rcases Nat.lt_or_ge m 5 with a2 | b2
  · rw [lblAt_vote0 b1 a2] at h; exact h
  rcases Nat.lt_or_ge m 6 with a3 | b3
  · rw [lblAt_tick1 b2 a3] at h; exact h
  rcases Nat.lt_or_ge m 8 with a4 | b4
  · rw [lblAt_vote12 b3 a4] at h; exact h
  rcases Nat.lt_or_ge m 17 with a5 | b5
  · rw [lblAt_recv_vote b4 a5] at h; exact h
  rcases Nat.lt_or_ge m 18 with a6 | b6
  · rw [lblAt_tick2 b5 a6] at h; exact h
  rcases Nat.lt_or_ge m 21 with a7 | b7
  · exact hc ⟨b6, a7⟩
  rcases Nat.lt_or_ge m 24 with a8 | b8
  · rw [lblAt_pathvote b7 a8] at h; exact h
  rcases Nat.lt_or_ge m 33 with a9 | b9
  · rw [lblAt_recv_pathvote b8 a9] at h; exact h
  rcases Nat.lt_or_ge m 42 with a10 | b10
  · rw [lblAt_accept b9 a10] at h; exact h
  rcases Nat.lt_or_ge m 45 with a11 | b11
  · rw [lblAt_clean b10 a11] at h; exact h
  rcases Nat.lt_or_ge m 46 with a12 | b12
  · rw [lblAt_tick3 b11 a12] at h; exact h
  rcases Nat.lt_or_ge m 49 with a13 | b13
  · rw [lblAt_adopt b12 a13] at h; exact h
  rcases Nat.lt_or_ge m 52 with a14 | b14
  · rw [lblAt_input b13 a14] at h; exact h
  rcases Nat.lt_or_ge m 85 with a15 | b15
  · rw [lblAt_coda b14 a15] at h; exact h
  rcases Nat.lt_or_ge m 88 with a16 | b16
  · rw [lblAt_finalize b15 a16] at h; exact h
  rcases Nat.lt_or_ge m 97 with a17 | b17
  · rw [lblAt_recv_finalized b16 a17] at h; exact h
  rcases Nat.lt_or_ge m 100 with a18 | b18
  · rw [lblAt_halt b17 a18] at h; exact h
  rcases Nat.lt_or_ge m 101 with a19 | b19
  · rw [lblAt_tick8 b18 a19] at h; exact h
  rcases Nat.lt_or_ge m 104 with a20 | b20
  · rw [lblAt_expire b19 a20] at h; exact h
  rw [lblAt_idle b20] at h; exact h

/-- **(L-instant)** at `Δ = 1`. -/
theorem run_instant : LInstant 1 run where
  chunk_before_vote _ p _ _ hp := absurd hp (pnode_byz p)
  vote_before_entry N s e i _ hi hs := by
    refine ⟨_, deliver_at N 17 _ _ (vote_held hi hs) fun _ => by
      simp only [clkAt]; split_ifs <;> omega, fun m hm hclk => ?_⟩
    rw [lbl_run] at hm
    have := fbentry_range hm
    rw [ref_run, clk_run] at hclk
    simp only [clkAt] at hclk
    split_ifs at hclk <;> omega

/-- **(S-clock)**: `now` is the clock, and the clock stops at 1, 2 and 3. -/
theorem run_clock : SClock run where
  clock_is_now _ := rfl
  stops_at_deadlines n d hd h := by
    simp only [System.qtheory, cfg] at hd
    rw [clk_run] at h ⊢
    simp only [clkAt] at h ⊢
    split_ifs at h ⊢ <;> omega

/-- Every correct validator participates from index 3 on (clock 0). -/
theorem participating_3 (i : Fin 4) (hi : Correct i) : Participating (run.at' 3) i := by
  rw [correct_iff] at hi
  simp only [Participating, at_run, st, decide_eq_true_eq]; omega

/-- **(S-timely)** at `Δ = 1`: the starting time is `0 = D − Δ`, GST is 0,
and every correct validator participates by clock 0. -/
theorem run_timely : STimely 1 run :=
  ⟨0, rfl, le_refl _, fun i hi => ⟨3, by rw [clk_run]; rfl, participating_3 i hi⟩⟩

/-- **Every correct validator participates.** -/
theorem run_participate : AllParticipate run := fun i hi => ⟨3, participating_3 i hi⟩

/-! ## The seam -/

open Classical in
/-- The `k`-th index satisfying an everywhere-true predicate is `k`. -/
theorem nth_of_all {P : ℕ → Prop} (h : ∀ n, P n) (k : ℕ) : Nat.nth P k = k := by
  have hc : Nat.count P k = k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.count_succ, ih, if_pos (h k)]
  have := Nat.nth_count (h k)
  rwa [hc] at this

/-- **When every step of the run is the part's, the projection enters its
`k`-th state at index `k`.** -/
theorem entry_of_all {ρ σ lbl ρ' σ' lbl' : Type} {sys : Veil.RelationalTransitionSystem ρ σ lbl}
    {th : ρ} {sub : Veil.RelationalTransitionSystem ρ' σ' lbl'} {th' : ρ'} {time : Type}
    [LinearOrder time] {C : Component sys th sub th'} {r : TLRun sys th time}
    (p : C.Projection r.toLRun) (h : ∀ n, C.isSub (r.lbl n)) (k : Nat) : p.entry k = k := by
  cases k with
  | zero => rfl
  | succ k =>
    show Nat.nth (fun n => C.isSub (r.lbl n)) k + 1 = k + 1
    rw [nth_of_all h]

/-- **The seam premise** at `Δ = 1`: the projection of the run onto Coda,
built from the stutter lift, is Coda's admissible run `crun`. -/
theorem run_codaAdmissible : System.CodaAdmissible cfg 1 run := by
  intro _
  have hs : ∀ n, _ := fun n =>
    (lift_isSub_iff (fbComponent (fb := System.fbOf cfg) thW) run n).2 ⟨codaLbl n, coda_steps n⟩
  refine ⟨Component.Projection.ofScheduled _ _ fun N => ⟨N, le_refl _, hs N⟩, crun, fun n => ?_,
    fun n => ?_, rfl, crun_admissible⟩
  · rw [partRun_at', entry_of_all _ hs]; rfl
  · rw [partRun_clk, entry_of_all _ hs]; rfl

/-- **The seam premise is not vacuous**: a correct validator (validator 0,
at index 50) has started Coda. -/
theorem run_inputs : ∃ n i a, Correct i ∧ Coda.StartedWith (fbPart (run.at' n)) i a :=
  ⟨50, 0, A, by rw [correct_iff]; decide, by
    simp +unfoldPartialApp [Coda.StartedWith, fbPart, at_run, st, cst, Veil.FieldRepresentation.get]⟩

/-! ## (L-eager) -/

/-- From index 100 on every correct validator has halted. -/
theorem halted_tail {n : Nat} (hn : 100 ≤ n) {i : Fin 4} (hi : Correct i) : Halted (st n) i := by
  rw [correct_iff] at hi
  simp only [Halted, st, decide_eq_true_eq]; omega

/-- From index 100 on no rule of a correct validator is enabled: each needs
its actor active, and a halted validator is not. -/
theorem rule_disabled_tail {n : Nat} (hn : 100 ≤ n) {l : L} {i : Fin 4} (hi : Correct i)
    (hl : IsRule l) (ha : l.actor = some i) : ¬ Enabled sys thW (st n) l := by
  intro he
  have hh := halted_tail hn hi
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

/-- The clock moves only out of indices 5, 17, 45 and from 100 on. -/
theorem moves_at {n : Nat} (h : clkAt n < clkAt (n + 1)) : n = 5 ∨ n = 17 ∨ n = 45 ∨ 100 ≤ n := by
  simp only [clkAt] at h; split_ifs at h <;> omega

/-- **(L-eager)**: wherever the clock moves, no rule of a correct validator
is enabled. -/
theorem run_eager : LEager run := by
  intro n ⟨i, l, hi, hl, ha, he⟩ hclk
  rw [clk_run, clk_run] at hclk
  rcases moves_at hclk with rfl | rfl | rfl | hn
  · exact absurd he (quiet5 hi hl ha)
  · exact absurd he (quiet17 hi hl ha)
  · exact absurd he (quiet45 hi hl ha)
  · exact absurd he (rule_disabled_tail hn hi hl ha)

end System.FallbackWitness
