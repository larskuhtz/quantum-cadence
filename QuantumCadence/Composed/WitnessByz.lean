import QuantumCadence.Composed.WitnessByz.Slots
import QuantumCadence.Composed.Witness

/-! # Composed.WitnessByz — the composed claims' premises, with a Byzantine validator that sends

[FixedSchedule.md](../../docs/FixedSchedule.md) §9, witness stage R5. The
composed witness ([Witness.lean](Witness.lean)) runs with nobody Byzantine.
This file exhibits **one run of the whole composed system — the glue at the
gate and, for every slot, Quantum Chorus over Coda — in which validator 3
is Byzantine and the correct validators receive and count its messages**,
and which meets every premise of the composed claims at once
(`Composed.WitnessByz.premises_satisfiable`, the tuple of
`Composed.Witness.premises_satisfiable` plus the Byzantine receipt). The
quorum system is `System.witnessQuorums` (`n = 4 = 3f + 1`, `f = 1`,
validator 3 Byzantine), passed explicitly as a local instance and checked to
be the one in scope.

The proven composed claims are applied to the run (`run_liveness`,
`run_totality`, `run_recovery`, `run_censorship`, `run_block_censorship`,
`run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`);
`recovery_applies` shows that the antecedent of Recovery and censorship
resistance holds from slot `32` on.

## The run

The composed witness's configuration and schedule (see
[WitnessByz/Run.lean](WitnessByz/Run.lean)): plateaus of `102` steps, one
per clock reading `t`, in which slot `t` runs Quantum Chorus's fast path —
here with the three correct validators 0, 1, 2 opening, participating,
finalizing, halting, completing and appending. **In every slot every correct
validator receives validator 3's vote `E`, its path vote `F` and its
`⟨Finalized, X⟩`**, through the disjunct `is_byz s` of the receive actions:
the model records no message of validator 3, so no other disjunct is
available (`run_byz_sends`). The correct validators count them: each forms
its fast entry, its fast-path threshold and its halt holding validator 3's
vote, path vote and `Finalized` message respectively (`run_byz_counted`).
Validator 3 takes no step; where the composed witness has it act, this run
has a stutter.

## The model

Built in [WitnessByz/](WitnessByz/): [Slot.lean](WitnessByz/Slot.lean) (one
slot's trajectory with validator 3 Byzantine), [Run.lean](WitnessByz/Run.lean)
(states and labels), [Steps.lean](WitnessByz/Steps.lean) (every step a
transition), [Orch.lean](WitnessByz/Orch.lean) (the gate's part, (G-eager),
(G-decline)) and [Slots.lean](WitnessByz/Slots.lean) (every slot's
instance), over the composed witness's generic lemmas and schedule.

What the run does not exercise is recorded in
[ByzWitnessReport.md](../../docs/dev/ByzWitnessReport.md). -/

namespace Composed.WitnessByz

open QuantumCadence QChorus
open scoped QuantumCadence.Timed
open System (Val Block Entry FbBlock)
open Composed.Witness (S L cW thO scfg leaderW nd dv TickOf StepOf nowOf loc succW lam_eq
  paramAssumption nowOf_during)

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder
  Gate.natSlotOrder fbB
attribute [local instance high] Pi.instInhabited

/-- The correct validators form a supermajority under `System.witnessQuorums`:
validators 0, 1, 2. -/
@[implicit_reducible]
def honestB : ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) System.witnessQuorums :=
  byzNodeSetFinGen_honest 4 1 (by decide) (fun i => i.val = 3) (by decide)

attribute [local instance] honestB

-- The quorum system in scope is `System.witnessQuorums` (validator 3
-- Byzantine), and nothing else.
example : (inferInstance : ByzNodeSet (Fin 4) (ByzNSet 4)) = System.witnessQuorums := rfl

/-! ## The configuration -/

/-- **(L-rotation) at `k = 2`**: within every two views validator 0, which
is correct, leads one. -/
theorem rotation : Coda.LeaderRotation 2 (System.codaTheory (cW.slotCfg default)) := by
  intro V
  refine ⟨1, V + 1, by omega, ⟨V, rfl, rfl⟩, 0, ?_, ?_⟩
  · simp [System.codaTheory, Config.slotCfg, cW, leaderW]
  · rw [System.FallbackWitness.byz_w]; decide

/-- **The configuration of the composed claims** holds, as in the composed
witness, with validator 3 Byzantine: the gate `33` slots wide, starting
times `1` apart from `0`, every slot on the schedule at `Δ = 1`, the glue's
proposer (validator 0, correct) the instances', a root that passes the check,
(L-rotation) at `k = 2`. -/
theorem configured : Configured 33 1 0 1 2 cW bthG where
  width s' s := by show decide _ = true ↔ _; simp
  width_pos := by decide
  starts s := by show s = 0 + s • 1; simp
  spacing := Nat.zero_le _
  genesis := le_refl 0
  schedule :=
    { dead := fun _ => rfl
      path := fun _ => rfl
      adopt := fun s => by show s + 3 = s + 1 + 2 • 1; simp }
  proposers i s := by
    show decide (i = 0) = true ↔ ∃ _ : Unit, (0 : Fin 4) = i
    simp [eq_comm]
  root := ⟨(), rfl⟩
  rotation := rotation

/-- **The premises on the run** hold: (G-eager), (G-decline), the gate's
timing model on its part, and every slot's instance's on its part. -/
theorem premises : Premises 1 brun :=
  ⟨bgEager, bgDecline, borchAdmissible, bslotAdmissible⟩

/-! ## Validator 3 sends, and is counted -/

/-- Slot `x`'s instance at the composed index `102x + 9 + k`, inside its
trajectory: the trajectory's state `k` at clock `x`. -/
theorem sc_traj {x k : ℕ} (hk : k ≤ 84) :
    (brun.at' (x * 102 + 9 + k)).sc_state x = (x, bst k x) := by
  show bscAt _ x = _
  simp only [bscAt]
  rw [nowOf_during (by omega) (by omega)]
  congr 2
  unfold loc; omega

/-- Slot `x`'s label at the composed index `102x + 9 + k` is the
trajectory's label `k`. -/
theorem bqlbl_traj {x k : ℕ} (hk : k < 84) : bqlbl x (x * 102 + 9 + k) = bLbl k x := by
  rw [bqlbl, if_neg (by unfold TickOf; omega)]
  congr 1 <;> omega

/-- Slot `x`'s instance steps at the composed index `102x + 9 + k`. -/
theorem step_traj {x k : ℕ} (hk : k < 84) : StepOf x (x * 102 + 9 + k) :=
  Or.inr ⟨by omega, by omega, by omega⟩

/-- **The step at index `n` is slot `x`'s instance taking a transition
labelled `l`**: the composed label is `x`'s internal step, and the
instance's states before and after are related by its transition `l`. -/
def InstanceStep (x n : ℕ) (l : L) : Prop :=
  brun.lbl n = .sc_step x ((brun.at' (n + 1)).sc_state x) ∧
    (qsys x).tr (qth x) ((brun.at' n).sc_state x).2 l ((brun.at' (n + 1)).sc_state x).2

theorem instanceStep_traj {x k : ℕ} (hk : k < 84) (h24 : 15 ≤ k) :
    InstanceStep x (x * 102 + 9 + k) (bLbl k x) := by
  refine ⟨?_, ?_⟩
  · show bglbl _ = .sc_step x (bscAt _ x)
    unfold bglbl
    dsimp only
    have h1 : (x * 102 + 9 + k) / 102 = x := by omega
    have h2 : (x * 102 + 9 + k) % 102 = 9 + k := by omega
    rw [h1, h2]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · have := bslot_tr (step_traj (x := x) hk)
    rwa [bqlbl_traj hk] at this

/-- **Validator 3 is Byzantine and sends, in every slot, to every correct
validator**: validator 3 is not correct, and the model records no vote, path
vote or `Finalized` message of it; yet at the composed index
`102x + 24 + 4i` correct validator `i` receives validator 3's vote `E` (the
instance's transition `recv_vote i 3 E`), at `102x + 52 + 4i` its path vote
`F`, at `102x + 76 + 4i` its `⟨Finalized, X⟩`, holding none of them before
and each after. Since `msg_vote 3 E`, `msg_pathvote 3 F` and
`msg_finalized 3 X` are false, each receipt is enabled by the disjunct
`is_byz 3` of its guard alone. -/
theorem run_byz_sends (x : ℕ) (i : Fin 4) (hi : Correct i) :
    ¬ Correct (3 : Fin 4) ∧
    (∀ n e, ¬ SentVote ((brun.at' n).sc_state x).2 3 e) ∧
    (∀ n f, ¬ SentPathVote ((brun.at' n).sc_state x).2 3 f) ∧
    (∀ n y, ¬ SentFinalized ((brun.at' n).sc_state x).2 3 y) ∧
    (InstanceStep x (x * 102 + 24 + 4 * i.val) (.recv_vote i 3 QChorus.Witness.E) ∧
      ¬ HoldsVote ((brun.at' (x * 102 + 24 + 4 * i.val)).sc_state x).2 i 3 QChorus.Witness.E ∧
      HoldsVote ((brun.at' (x * 102 + 24 + 4 * i.val + 1)).sc_state x).2 i 3 QChorus.Witness.E) ∧
    (InstanceStep x (x * 102 + 52 + 4 * i.val) (.recv_pathvote i 3 QChorus.Witness.F) ∧
      ¬ HoldsPathVote ((brun.at' (x * 102 + 52 + 4 * i.val)).sc_state x).2 i 3 QChorus.Witness.F ∧
      HoldsPathVote ((brun.at' (x * 102 + 52 + 4 * i.val + 1)).sc_state x).2 i 3
        QChorus.Witness.F) ∧
    (InstanceStep x (x * 102 + 76 + 4 * i.val) (.recv_finalized i 3 QChorus.Witness.X) ∧
      ¬ HoldsFinalized ((brun.at' (x * 102 + 76 + 4 * i.val)).sc_state x).2 i 3 QChorus.Witness.X ∧
      HoldsFinalized ((brun.at' (x * 102 + 76 + 4 * i.val + 1)).sc_state x).2 i 3
        QChorus.Witness.X) := by
  have hi3 := (correct_iff i).1 hi
  have hv : ∀ k, (k = 15 + 4 * i.val ∨ k = 43 + 4 * i.val ∨ k = 67 + 4 * i.val) → ¬ V3 k := by
    intro k hk; unfold V3; omega
  refine ⟨fun h => h byz3, fun n e => ?_, fun n f => ?_, fun n y => ?_, ?_, ?_, ?_⟩
  · show ¬ SentVote (bscAt n x).2 3 e; exact (byz_not_sent _ _).1 e
  · show ¬ SentPathVote (bscAt n x).2 3 f; exact (byz_not_sent _ _).2.1 f
  · show ¬ SentFinalized (bscAt n x).2 3 y; exact (byz_not_sent _ _).2.2 y
  · have e0 : x * 102 + 24 + 4 * i.val = x * 102 + 9 + (15 + 4 * i.val) := by omega
    have e1 : x * 102 + 24 + 4 * i.val + 1 = x * 102 + 9 + (15 + 4 * i.val + 1) := by omega
    rw [e1, e0, sc_traj (by omega), sc_traj (by omega)]
    refine ⟨?_, ?_, (holds_byz _ _ i hi3).1 (by omega)⟩
    · have h := instanceStep_traj (x := x) (k := 15 + 4 * i.val) (by omega) (by omega)
      rw [bLbl, if_neg (hv _ (Or.inl rfl)), QChorus.Witness.lbl_recv_vote (by omega) (by omega)] at h
      convert h using 3 <;> omega
    · simp [HoldsVote, bst]; omega
  · have e0 : x * 102 + 52 + 4 * i.val = x * 102 + 9 + (43 + 4 * i.val) := by omega
    have e1 : x * 102 + 52 + 4 * i.val + 1 = x * 102 + 9 + (43 + 4 * i.val + 1) := by omega
    rw [e1, e0, sc_traj (by omega), sc_traj (by omega)]
    refine ⟨?_, ?_, (holds_byz _ _ i hi3).2.1 (by omega)⟩
    · have h := instanceStep_traj (x := x) (k := 43 + 4 * i.val) (by omega) (by omega)
      rw [bLbl, if_neg (hv _ (Or.inr (Or.inl rfl))),
        QChorus.Witness.lbl_recv_pathvote (by omega) (by omega)] at h
      convert h using 3 <;> omega
    · simp [HoldsPathVote, bst]; omega
  · have e0 : x * 102 + 76 + 4 * i.val = x * 102 + 9 + (67 + 4 * i.val) := by omega
    have e1 : x * 102 + 76 + 4 * i.val + 1 = x * 102 + 9 + (67 + 4 * i.val + 1) := by omega
    rw [e1, e0, sc_traj (by omega), sc_traj (by omega)]
    refine ⟨?_, ?_, (holds_byz _ _ i hi3).2.2 (by omega)⟩
    · have h := instanceStep_traj (x := x) (k := 67 + 4 * i.val) (by omega) (by omega)
      rw [bLbl, if_neg (hv _ (Or.inr (Or.inr rfl))),
        QChorus.Witness.lbl_recv_finalized (by omega) (by omega)] at h
      convert h using 3 <;> omega
    · simp [HoldsFinalized, bst]; omega

/-- **The correct validators count validator 3's messages**: in every slot,
correct validator `i` computes its fast entry (the instance's transition
`entry_fast`, at index `102x + 37 + i`) holding validator 3's vote, records
the fast-path threshold (`note_fast`, at `102x + 65 + i`) holding its path
vote, and halts (`halt`, at `102x + 89 + i`) holding its `Finalized`
message. -/
theorem run_byz_counted (x : ℕ) (i : Fin 4) (hi : Correct i) :
    (InstanceStep x (x * 102 + 37 + i.val) (.entry_fast i () (some ())) ∧
      HoldsVote ((brun.at' (x * 102 + 37 + i.val)).sc_state x).2 i 3 QChorus.Witness.E) ∧
    (InstanceStep x (x * 102 + 65 + i.val) (.note_fast i () (some ())) ∧
      HoldsPathVote ((brun.at' (x * 102 + 65 + i.val)).sc_state x).2 i 3 QChorus.Witness.F) ∧
    (InstanceStep x (x * 102 + 89 + i.val) (.halt i QChorus.Witness.X) ∧
      HoldsFinalized ((brun.at' (x * 102 + 89 + i.val)).sc_state x).2 i 3 QChorus.Witness.X) := by
  have hi3 := (correct_iff i).1 hi
  have hv : ∀ k, (k = 28 + i.val ∨ k = 56 + i.val ∨ k = 80 + i.val) → ¬ V3 k := by
    intro k hk; unfold V3; omega
  refine ⟨?_, ?_, ?_⟩
  · have e0 : x * 102 + 37 + i.val = x * 102 + 9 + (28 + i.val) := by omega
    rw [e0, sc_traj (by omega)]
    refine ⟨?_, (holds_byz _ _ i hi3).1 (by omega)⟩
    have h := instanceStep_traj (x := x) (k := 28 + i.val) (by omega) (by omega)
    rw [bLbl, if_neg (hv _ (Or.inl rfl)), QChorus.Witness.lbl_entry_fast (by omega) (by omega)] at h
    convert h using 3; omega
  · have e0 : x * 102 + 65 + i.val = x * 102 + 9 + (56 + i.val) := by omega
    rw [e0, sc_traj (by omega)]
    refine ⟨?_, (holds_byz _ _ i hi3).2.1 (by omega)⟩
    have h := instanceStep_traj (x := x) (k := 56 + i.val) (by omega) (by omega)
    rw [bLbl, if_neg (hv _ (Or.inr (Or.inl rfl))),
      QChorus.Witness.lbl_note_fast (by omega) (by omega)] at h
    convert h using 3; omega
  · have e0 : x * 102 + 89 + i.val = x * 102 + 9 + (80 + i.val) := by omega
    rw [e0, sc_traj (by omega)]
    refine ⟨?_, (holds_byz _ _ i hi3).2.2 (by omega)⟩
    have h := instanceStep_traj (x := x) (k := 80 + i.val) (by omega) (by omega)
    rw [bLbl, if_neg (hv _ (Or.inr (Or.inr rfl))), QChorus.Witness.lbl_halt (by omega) (by omega)] at h
    convert h using 3; omega

/-! ## Joint satisfiability -/

/-- **The premises of the composed claims are jointly satisfiable with a
Byzantine validator that sends.** At the concrete quorum system
`System.witnessQuorums` (`n = 4 = 3f + 1`, `f = 1`, validator 3 Byzantine),
some configuration `c`, glue configuration `th` and run `r` of the composed
system meet at once, at `Δ = 1` and `τ = 1 > 0`: `0 < Δ`, the configuration
(`Configured`, with (L-rotation) at `k = 2`), the parameter assumption
`Δ + Λ ≤ B·τ`, every premise on the run (`Premises`), and (L-instant) on
every timely slot (`LInstantTimely`) — the tuple of
`Composed.Witness.premises_satisfiable` — and in that run a correct
validator holds a vote of a validator that is not correct and never sent one
in the model: it was received through the disjunct `is_byz`. -/
theorem premises_satisfiable :
    ∃ (c : Config (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ) (th : GTheory (Fin 4) (ByzNSet 4) ℕ Unit Unit ℕ ℕ)
      (r : TSysRun c th) (B : ℕ) (Δ start₀ τ : ℕ) (k : ℕ),
      0 < Δ ∧ 0 < τ ∧ Configured B Δ start₀ τ k c th ∧ Δ + Lam Δ k ≤ B • τ ∧
        Premises Δ r ∧ LInstantTimely Δ r ∧
        ∃ x n i s e, Correct i ∧ ¬ Correct s ∧ (∀ m, ¬ SentVote ((r.at' m).sc_state x).2 s e) ∧
          HoldsVote ((r.at' n).sc_state x).2 i s e := by
  refine ⟨cW, bthG, brun, 33, 1, 0, 1, 2, one_pos, one_pos, configured, paramAssumption, premises,
    blInstantTimely, 0, 0 * 102 + 24 + 4 * (0 : Fin 4).val + 1, 0, 3, QChorus.Witness.E, ?_⟩
  have h := run_byz_sends 0 0 (by rw [correct_iff]; decide)
  exact ⟨by rw [correct_iff]; decide, h.1, fun m => h.2.1 m _, h.2.2.2.2.1.2.2⟩

/-! ## The proven claims, applied -/

/-- **Recovery's antecedent holds from slot `32` on**: those slots start at
least `Λ = 32` after `GST = 0`. -/
theorem recovery_applies : ∀ s, 32 ≤ s → brun.gst + Lam 1 2 ≤ cW.gate.start_time s := by
  intro s hs
  rw [lam_eq, brun_gst]
  show 0 + 32 ≤ s
  omega

/-- `Composed.liveness` at this run: every slot is in every correct log,
and halted in, by `T_s + Λ`. -/
theorem run_liveness : ∀ s i, Correct i →
    ∃ n x, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (brun.at' n) i s x ∧ HaltedIn (brun.at' n) i s :=
  liveness 33 1 0 1 2 cW succW one_pos bthG configured brun premises

/-- `Composed.totality` at this run. -/
theorem run_totality : ∀ s,
    (∀ n i, Correct i → Gate.Opened (brun.at' n).os i s →
      ∀ j, Correct j → ∃ m, brun.clk m ≤ max (brun.clk n) brun.gst + 3 • 1 ∧
        Gate.Opened (brun.at' m).os j s) ∧
    ∀ i, Correct i → ∃ n, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
      Gate.Opened (brun.at' n).os i s :=
  totality 33 1 0 1 2 cW succW one_pos bthG configured brun premises

/-- `Composed.recovery` at this run: every slot from `32` on is opened and
participated in by every correct validator by its starting time. -/
theorem run_recovery : ∀ s, 32 ≤ s → ∀ i, Correct i → ∃ n, brun.clk n ≤ cW.gate.start_time s ∧
    Gate.Opened (brun.at' n).os i s ∧ (scOf cW).participating ((brun.at' n).sc_state s) i :=
  fun s hs => recovery 33 1 0 1 2 cW succW one_pos bthG configured paramAssumption brun premises s
    (recovery_applies s hs)

/-- `Composed.censorship` at this run. -/
theorem run_censorship : ∀ s, 32 ≤ s → ∀ p, Correct (cW.pnode s p) →
    ∃ v : Option Unit, v ≠ none ∧ (∃ n, ∀ R, SentChunk ((brun.at' n).sc_state s).2 p R v) ∧
      ∀ i, Correct i → ∃ n x, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
        Glue.AppendedIn (brun.at' n) i s x ∧ x p = v :=
  fun s hs => censorship 33 1 0 1 2 cW succW one_pos bthG configured paramAssumption brun premises
    blInstantTimely s (recovery_applies s hs)

/-- `Composed.block_censorship` at this run. -/
theorem run_block_censorship : ∀ s, 32 ≤ s → (∃ p, Correct (cW.pnode s p)) →
    ∀ i, Correct i → ∃ n x, brun.clk n ≤ max brun.gst (cW.t_dead s) + Lam 1 2 ∧
      Glue.AppendedIn (brun.at' n) i s x ∧ IsBlock x :=
  fun s hs => block_censorship 33 1 0 1 2 cW succW one_pos bthG configured paramAssumption brun
    premises blInstantTimely s (recovery_applies s hs)

/-- `Composed.boundedConcurrency` at every state of this run. -/
theorem run_boundedConcurrency (n : ℕ) (i : Fin 4) (hi : Correct i) :
    (¬ ∃ g : Fin (33 + 1) → ℕ, Function.Injective g ∧
      ∀ k, (scOf cW).participating ((brun.at' n).sc_state (g k)) i ∧
        ¬ HaltedIn (brun.at' n) i (g k)) ∧
    ∀ x, ¬ HaltedIn (brun.at' n) i x →
      (∃ a, (fbOf cW).hasInput (QChorus.fbPart ((brun.at' n).sc_state x).2) i a) →
        (scOf cW).participating ((brun.at' n).sc_state x) i :=
  boundedConcurrency 33 cW configured.width bthG _ (brun.reachable n) i hi

/-- The gate's caller condition (R-tot) at `d_tot = 3Δ`, on its part of
this run (`Composed.caller_totality`). -/
theorem run_callerTotality :
    (orchOf cW).CallerTotality (partRun (Composed.Witness.projOfAll borch_all)) (3 • 1) :=
  caller_totality one_pos succW configured premises _

/-- The gate's caller condition (R-fin) at `d = 3Δ`, `Δ` and `Λ`, on its
part of this run (`Composed.caller_finalization`). -/
theorem run_callerFinalization :
    (orchOf cW).CallerFinalization (partRun (Composed.Witness.projOfAll borch_all)) (3 • 1) 1
      (Lam 1 2) :=
  caller_finalization one_pos succW configured premises _

end Composed.WitnessByz

/-! ## The pinned trust base -/

/--
info: 'Composed.WitnessByz.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.premises_satisfiable

/--
info: 'Composed.WitnessByz.run_byz_sends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_byz_sends

/--
info: 'Composed.WitnessByz.run_byz_counted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_byz_counted

/--
info: 'Composed.WitnessByz.run_liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_liveness

/--
info: 'Composed.WitnessByz.run_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_totality

/--
info: 'Composed.WitnessByz.run_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_recovery

/--
info: 'Composed.WitnessByz.run_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_censorship

/--
info: 'Composed.WitnessByz.run_block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_block_censorship

/--
info: 'Composed.WitnessByz.run_boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_boundedConcurrency

/--
info: 'Composed.WitnessByz.run_callerTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_callerTotality

/--
info: 'Composed.WitnessByz.run_callerFinalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.run_callerFinalization

/--
info: 'Composed.WitnessByz.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.WitnessByz.recovery_applies
