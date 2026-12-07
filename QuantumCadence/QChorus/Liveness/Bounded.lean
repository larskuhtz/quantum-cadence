import QuantumCadence.QChorus.Termination
import QuantumCadence.QChorus.Liveness.Empty
import QuantumCadence.QChorus.Liveness.Timely
import Mathlib.Tactic.Abel

/-! # QChorus.Liveness.Bounded — every slot is halted in within a constant

`QChorus.bounded_halting` (`BoundedHaltingClaim`) and `QChorus.slot_halting`
(`SlotHaltingClaim`, [Claims.lean](../Claims.lean)), for every fallback
consensus that decides within a constant `ℓ` in the runs `Adm`
(`FallbackConsensusSafety.BoundedDecision`,
[Interfaces.lean](../../Interfaces.lean)). The argument is
[FixedSchedule.md](../../../docs/FixedSchedule.md) §4.3.

**Bounded halting** (`bounded_halting_of`), with `P = max(t, GST, D)` and
every correct validator participating by `t`:

* **If a correct validator halts by `P + 2Δ + ℓ`**, halting totality
  (`QChorus.halting_totality`) halts every correct validator, active since
  it participates, by `P + 4Δ + ℓ`.
* **Otherwise** no correct validator has stopped its part in the fallback
  consensus by `P + 2Δ + ℓ`, and the stages of
  [Pipeline.lean](Pipeline.lean) run on deadlines: every correct validator
  has voted by `P` (once time reaches `D ≤ P`), holds every correct vote by
  `P + Δ`, has formed its entries (once time reaches `D + Δ ≤ P + Δ`) and
  sent its path vote by `P + Δ`, holds every correct path vote by `P + 2Δ`,
  and has accepted their entries, obtained a clean set, adopted (once time
  reaches `D + 2Δ ≤ P + 2Δ`) and input to the fallback consensus by
  `P + 2Δ`. The fallback consensus's bounded decision, at `t = P + 2Δ`,
  makes it output at every correct validator by `P + 2Δ + ℓ`, which then
  finalizes; the second part of Lemma 5 (`lem:qv:eventualhalting`) halts
  every one by `P + 3Δ + ℓ`.

So `ℓ_Q = 4Δ + ℓ`, the constant of the specification; the second case alone
would give `3Δ + ℓ`, the first case needs the fourth `Δ`.

**Slot halting** (`slot_halting_of`), with `T = max(t, GST)` and every
correct validator active by `t`: if no correct validator participates
before `T + 2Δ`, every correct validator has only declined by `t` and Empty
termination (`QChorus.empty_termination`) halts every one by `T + 3Δ`
(case B). Otherwise one participates at `u < T + 2Δ`; synchronized
participation makes every correct validator participate by
`max(u, GST) + d ≤ T + 2Δ + d`, and bounded halting from there halts every
one by `max(t, GST, D) + 2Δ + d + ℓ_Q` (case A, which covers the mixed
case). -/

namespace QChorus

namespace Liveness

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical

section Bounded

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

variable {th : QTheory}

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- **A deadline at or before `P` is reached by `P`**: under (S-clock), from
an index whose clock is at most `P`, the run reaches an index whose clock is
at least the deadline `d` (`D`, `D + Δ` or `D + 2Δ`) and at most `P`. -/
theorem reach_by [NoMaxOrder time] {r : QRun th} (hS : SClock r) {n : Nat} {d P : time}
    (hd : d = th.t_dead ∨ d = th.t_path ∨ d = th.t_adopt) (hn : r.clk n ≤ P) (hdP : d ≤ P) :
    ∃ m, n ≤ m ∧ d ≤ r.clk m ∧ r.clk m ≤ P := by
  by_cases h : d ≤ r.clk n
  · exact ⟨n, le_rfl, h, hn⟩
  · obtain ⟨m, hnm, hm⟩ := reach_deadline hS hd (le_of_lt (not_le.mp h))
    exact ⟨m, hnm, hm.ge, by rw [hm]; exact hdP⟩

/-- **Bounded halting, from the model's safety facts** — the proof of the
file header: if every correct validator participates by `t`, every correct
validator has halted by `max(t, GST, D) + 4Δ + ℓ`. -/
theorem bounded_halting_of {Δ : time} {Adm : TimedRun fbstate time fb.init fb.trans → Prop}
    {ℓ : time} : BoundedHaltingClaim th Δ Adm ℓ := by
  intro hpos hℓ hfin hcq hv hacc hcfg hbd r hN hE hS hadm t hpart i hi
  haveI : NoMaxOrder time := noMaxOrder_of_pos hpos
  haveI : Finite node := hfin
  have hΔ : 0 ≤ Δ := hpos.le
  set P := max (max t r.gst) th.t_dead with hPdef
  have htP : t ≤ P := le_max_of_le_left (le_max_left _ _)
  have hgP : r.gst ≤ P := le_max_of_le_left (le_max_right _ _)
  have hDP : th.t_dead ≤ P := le_max_right _ _
  have h2 : ∀ a : time, a + Δ + Δ = a + 2 • Δ := fun a => by rw [add_assoc, two_nsmul]
  have hP01 : P ≤ P + Δ := le_add_of_nonneg_right hΔ
  have hP12 : P + Δ ≤ P + 2 • Δ := by rw [← h2]; exact le_add_of_nonneg_right hΔ
  have hP2L : P + 2 • Δ ≤ P + 2 • Δ + ℓ := le_add_of_nonneg_right hℓ
  have hPL : P ≤ P + 2 • Δ + ℓ := le_trans (le_trans hP01 hP12) hP2L
  have hgoal : P + 2 • Δ + ℓ + 2 • Δ = P + (4 • Δ + ℓ) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul]; abel
  -- a correct validator halts by `P + 2Δ + ℓ`: halting totality
  by_cases hh : ∃ m h, Correct h ∧ r.clk m ≤ P + 2 • Δ + ℓ ∧ Halted (r.at' m) h
  · obtain ⟨m, h, hh, hcm, hhm⟩ := hh
    have := QChorus.halting_totality th Δ hpos hfin hcq hacc r hN hE h (P + 2 • Δ + ℓ) hh
      ⟨m, hcm, hhm⟩ t (fun j hj => (hpart j hj).activeBy) i hi
    rwa [max_eq_right (le_trans htP hPL), max_eq_left (le_trans hgP hPL), hgoal] at this
  have hnh : NoHaltBy r (P + 2 • Δ + ℓ) := fun m j hm hj hhj => hh ⟨m, j, hj, hm, hhj⟩
  -- every correct validator participates at one index, by `t`
  have hclk0 : r.clk 0 ≤ t := by
    obtain ⟨n, hn, -⟩ := hpart i hi
    exact le_trans (r.clk_le_of_le (Nat.zero_le n)) hn
  obtain ⟨n0, -, hc0, hall0⟩ := assemble r (fun j st => Correct j → Participating st j)
    (fun j st l st' htr h hj => QChorus.local_participating.mono htr j (h hj)) hclk0
    (fun j => by
      by_cases hj : Correct j
      · obtain ⟨n, hn, hp⟩ := hpart j hj
        exact ⟨n, Nat.zero_le _, hn, fun _ => hp⟩
      · exact ⟨0, le_rfl, hclk0, fun h => absurd h hj⟩)
  have hpt : ∀ n, n0 ≤ n → ∀ j, Correct j → Participating (r.at' n) j :=
    fun n hn j hj => participating_mono r hn (hall0 j hj)
  have hg1 : r.gst ≤ P + Δ := le_trans hgP hP01
  have hg2 : r.gst ≤ P + 2 • Δ := le_trans hg1 hP12
  -- Step 2: the votes by `P`, held by `P + Δ`
  obtain ⟨n0', h00, hD0, hc0'⟩ := reach_by hS (Or.inl rfl) (le_trans hc0 htP) hDP
  obtain ⟨n1, h01, hc1, hvote⟩ := votes_by hE hc0' hgP (hnh.mono hPL) (hpt n0' h00) hv hS hD0
  have hr1 : r.ref n1 + Δ ≤ P + Δ := add_le_add_left (r.ref_le hc1 hgP) Δ
  obtain ⟨n2, h12, hc2, hvh⟩ := votes_held_by hN hΔ
    (hnh.mono (le_trans hr1 (le_trans hP12 hP2L))) (hpt n1 (by omega)) hvote
  -- Step 3: the entries and the path votes by `P + Δ`, held by `P + 2Δ`
  have hpath : th.t_path ≤ P + Δ := by rw [hcfg.1]; exact add_le_add_left hDP Δ
  obtain ⟨n2', h22, hP2, hc2'⟩ := reach_by hS (Or.inr (Or.inl rfl)) (le_trans hc2 hr1) hpath
  obtain ⟨n3, h23, hc3, hent⟩ := entries_by hE hc2' hg1 (hnh.mono (le_trans hP12 hP2L))
    (hpt n2' (by omega)) hS hcq hP2
    (fun j hj s hs => let ⟨E, hE'⟩ := hvh j hj s hs; ⟨E, holdsVote_mono r h22 hE'⟩)
  obtain ⟨n4, h34, hc4, hpv⟩ := pathvotes_by hE hc3 hg1 (hnh.mono (le_trans hP12 hP2L))
    (hpt n3 (by omega)) hv hent
  have hr4 : r.ref n4 + Δ ≤ P + 2 • Δ := by
    rw [← h2]; exact add_le_add_left (r.ref_le hc4 hg1) Δ
  obtain ⟨n5, h45, hc5, hpvh⟩ := pathvotes_held_by hN hΔ (hnh.mono (le_trans hr4 hP2L))
    (hpt n4 (by omega)) hpv
  -- Steps 4 and 5: acceptance, the clean set, adoption and the input by `P + 2Δ`
  have hc5' : r.clk n5 ≤ P + 2 • Δ := le_trans hc5 hr4
  obtain ⟨n6, h56, hc6, hac⟩ := accepted_by hE hc5' hg2 (hnh.mono hP2L) (hpt n5 (by omega))
    (fun j hj s hs => let ⟨E, hE'⟩ := hvh j hj s hs; ⟨E, holdsVote_mono r (by omega) hE'⟩) hpvh
  obtain ⟨n7, h67, hc7, hcl⟩ := clean_by hE hc6 hg2 (hnh.mono hP2L) (hpt n6 (by omega)) hcq hac
  have hadopt : th.t_adopt ≤ P + 2 • Δ := by rw [hcfg.2]; exact add_le_add_left hDP _
  obtain ⟨n7', h77, hA7, hc7'⟩ := reach_by hS (Or.inr (Or.inr rfl)) hc7 hadopt
  obtain ⟨n8, h78, hc8, had⟩ := adopted_by hE hc7' hg2 (hnh.mono hP2L) (hpt n7' (by omega)) hS
    hA7 (fun j hj p => let ⟨Q, hQ⟩ := hcl j hj p; ⟨Q, cleanSet_mono r h77 hQ⟩)
  obtain ⟨n9, h89, hc9, hin⟩ := inputs_by hE hc8 hg2 (hnh.mono hP2L) (hpt n8 (by omega)) hv
    hacc had
  -- Step 6: the fallback consensus decides by `P + 2Δ + ℓ`
  have hrec : ∀ j, Correct j → ∃ a, fb.hasInput (fbPart (r.at' n9)) j a :=
    fun j hj => inputGiven_hasInput (r.reachable n9) j hj (hin j hj)
  obtain ⟨a, ha⟩ := hrec i hi
  obtain ⟨p, hp⟩ := hadm ⟨n9, i, a, hi, ha⟩
  have hdec := hbd (partRun p) hp (P + 2 • Δ) hg2
    (fun j hj => (partRun_byTime_iff p _ _).mpr ⟨n9, hc9, hrec j hj⟩)
    (fun j hj k hk hs => by
      rw [partRun_at'] at hs
      exact hnh (p.entry k) j hk hj (stopped_halted (r.reachable _) j hj hs))
  have hfinBy : ∀ j, Correct j → FinalizedBy r j (P + 2 • Δ + ℓ) := by
    intro j hj
    obtain ⟨n, hn, y, hy⟩ := (partRun_byTime_iff p _ _).mp (hdec j hj)
    have hcmax : r.clk (max n n9) ≤ P + 2 • Δ + ℓ := by
      have := clk_max_le r hn (le_trans hc9 hP2L)
      rwa [max_self] at this
    obtain ⟨m, -, hcm, hm⟩ := finalized_of_decided hE hcmax (le_trans hgP hPL) hv hj
      (hpt _ (le_trans (by omega) (le_max_right n n9)) j hj)
      (fbDecided_mono r (le_max_left n n9) hy)
    exact ⟨m, hcm, hm⟩
  -- every correct validator halts within `Δ` more
  have := QChorus.halting_by th Δ hpos hfin hcq hacc r hN hE _ hfinBy i hi
  rw [max_eq_left (le_trans hgP hPL)] at this
  refine HaltedBy.mono r this ?_
  rw [← hgoal]
  exact add_le_add_right (by rw [two_nsmul]; exact le_add_of_nonneg_right hΔ) _

/-- **Slot halting, from the model's safety facts** — the proof of the file
header: under synchronized participation at tolerance `d`, if every correct
validator is active by `t`, every correct validator has halted by
`max(t, GST, D) + 2Δ + d + 4Δ + ℓ`. -/
theorem slot_halting_of {Δ : time} {Adm : TimedRun fbstate time fb.init fb.trans → Prop}
    {ℓ d : time} : SlotHaltingClaim th Δ Adm ℓ d := by
  intro hpos hℓ hd hfin hcq hv hacc hcfg hbd r hN hE hS hadm hsync t hact i hi
  have hΔ : 0 ≤ Δ := hpos.le
  set M := max t r.gst with hMdef
  set P := max M th.t_dead with hPdef
  have hMP : M ≤ P := le_max_left _ _
  have h2Δ : 0 ≤ 2 • Δ := by rw [two_nsmul]; exact add_nonneg hΔ hΔ
  have h3Δ : 0 ≤ 3 • Δ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; exact add_nonneg h2Δ hΔ
  by_cases hA : ∃ n j, Correct j ∧ r.clk n < M + 2 • Δ ∧ Participating (r.at' n) j
  · -- case A: a correct validator participates before `T + 2Δ`; bounded halting
    obtain ⟨n, j, hj, hcn, hpj⟩ := hA
    have := bounded_halting_of hpos hℓ hfin hcq hv hacc hcfg hbd r hN hE hS hadm
      (max (r.clk n) r.gst + d) (hsync n j hj hpj) i hi
    refine HaltedBy.mono r this (add_le_add_left ?_ _)
    have hP2d : P ≤ P + 2 • Δ + d := by
      rw [add_assoc]; exact le_add_of_nonneg_right (add_nonneg h2Δ hd)
    refine max_le (max_le (add_le_add_left (max_le ?_ ?_) d) ?_) ?_
    · exact le_trans hcn.le (add_le_add_left hMP _)
    · exact le_trans (le_trans (le_max_right t r.gst) hMP) (le_add_of_nonneg_right h2Δ)
    · exact le_trans (le_trans (le_max_right t r.gst) hMP) hP2d
    · exact le_trans (le_max_right _ _) hP2d
  · -- case B: none participates before `T + 2Δ`, so every one has only declined: Empty
    -- termination
    have hnone : NoneParticipatesBefore r (M + 2 • Δ) :=
      fun n j hj hcn hpj => hA ⟨n, j, hj, hcn, hpj⟩
    have hlt : M < M + 2 • Δ := by
      rw [two_nsmul, ← add_assoc]
      exact lt_of_lt_of_le (lt_add_of_pos_right M hpos) (le_add_of_nonneg_right hΔ)
    have hdecl : ∀ j, Correct j → DeclinedBy r j t := fun j hj => by
      obtain ⟨n, hcn, hn⟩ := hact j hj
      rcases hn with hp | hdc
      · exact absurd hp (hnone n j hj (lt_of_le_of_lt (le_trans hcn (le_max_left _ _)) hlt))
      · exact ⟨n, hcn, hdc⟩
    have := (QChorus.empty_termination th Δ hpos hfin hcq hv hacc r hN hE t hdecl hnone i hi).2
    refine HaltedBy.mono r this ?_
    have e : P + 2 • Δ + d + (4 • Δ + ℓ) = P + 3 • Δ + (3 • Δ + d + ℓ) := by
      rw [show (4 : ℕ) = 1 + 3 from rfl, show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, add_nsmul]
      abel
    rw [e]
    exact le_add_of_le_of_nonneg (add_le_add_left hMP _)
      (add_nonneg (add_nonneg h3Δ hd) hℓ)

end Bounded

end Liveness

/-! ## The results -/

section Results

open QuantumCadence
open scoped QuantumCadence.Timed

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

/-- **Bounded halting** ([FixedSchedule.md](../../../docs/FixedSchedule.md)
§3.1): for every fallback consensus that decides within `ℓ` in the runs
`Adm`, if every correct validator participates by `t`, every correct
validator has halted by `max(t, GST, D) + 4Δ + ℓ`. Premises: (N-delivery),
(L-eager), (S-clock), `FbBoundedAdmissible Adm`; the configuration of
termination, (S-config), `0 ≤ ℓ` and the fallback consensus's bounded
decision. -/
theorem bounded_halting
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time)
    (Adm : TimedRun fbstate time fb.init fb.trans → Prop) (ℓ : time) :
    BoundedHaltingClaim th Δ Adm ℓ :=
  Liveness.bounded_halting_of

/-- **Slot halting** ([FixedSchedule.md](../../../docs/FixedSchedule.md)
§3.1): under synchronized participation at tolerance `d`, if every correct
validator is active by `t`, every correct validator has halted by
`max(t, GST, D) + 2Δ + d + 4Δ + ℓ`. Premises: those of `bounded_halting` and
`0 ≤ d`. -/
theorem slot_halting
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time)
    (Adm : TimedRun fbstate time fb.init fb.trans → Prop) (ℓ d : time) :
    SlotHaltingClaim th Δ Adm ℓ d :=
  Liveness.slot_halting_of

/-- **Bounded halting, over the contract**: `bounded_halting` at the
temporal level `T` of the contract, its field `bounded_decision` for the
hypothesis. -/
theorem bounded_halting_temporal
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    BoundedHaltingTemporalClaim th Δ T :=
  fun hpos hℓ hfin hcq hv hacc hcfg =>
    bounded_halting th Δ T.BoundedAdmissible T.ℓ hpos hℓ hfin hcq hv hacc hcfg T.bounded_decision

/-- **Slot halting, over the contract**: `slot_halting` at the temporal
level `T` of the contract, its field `bounded_decision` for the
hypothesis. -/
theorem slot_halting_temporal
    (th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ)
    (d : time) : SlotHaltingTemporalClaim th Δ T d :=
  fun hpos hℓ hd hfin hcq hv hacc hcfg =>
    slot_halting th Δ T.BoundedAdmissible T.ℓ d hpos hℓ hd hfin hcq hv hacc hcfg T.bounded_decision

end Results

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.Liveness.bounded_halting_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.bounded_halting_of

/--
info: 'QChorus.bounded_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.bounded_halting

/--
info: 'QChorus.slot_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slot_halting

/--
info: 'QChorus.bounded_halting_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.bounded_halting_temporal

/--
info: 'QChorus.slot_halting_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.slot_halting_temporal
