import QuantumCadence.QChorus.Halting
import QuantumCadence.QChorus.Liveness.Pipeline

/-! # QChorus.Termination — termination and eventual halting

The two timed claims of Quantum Chorus that go through the fallback
consensus's termination ([Claims.lean](Claims.lean)), proven for every
fallback consensus that meets the contract
([Interfaces.lean](../Interfaces.lean)):

| Result | Paper |
|---|---|
| `QChorus.termination` | Lemma 4 (`lem:qv:termination`) |
| `QChorus.eventual_halting` | Lemma 5 (`lem:qv:eventualhalting`), first part |
| `QChorus.halting` | Lemma 5 (`lem:qv:eventualhalting`), both parts |

The proof of Lemma 4 is the paper's. If a correct validator halts, Claim 2
(`clm:qv:halting`, [Halting.lean](Halting.lean)) makes every correct
validator finalize. Otherwise no correct validator halts, so none stops its
part in the fallback consensus, and every correct validator passes Steps 2
to 5 of Section 4.1 (`sec:qv:description`), one stage at a time
([Liveness/Pipeline.lean](Liveness/Pipeline.lean)), and inputs to the
fallback consensus; the contract's `termination` makes it output, and the
validator finalizes the output (Algorithm 1, line 73
(`ln:qv:fallbackdecide`)). No stage is timed here: each is taken once the
clock has passed GST and the three deadlines, and (L-eager) finishes it
before the clock moves on.

Of the claims' hypotheses the proofs use all but two: finitely many
proposers (`Finite proposer`), since every stage handles every proposer at
once, and the second half of (S-clock) (`SClock.stops_at_deadlines`), since
no deadline needs to be met exactly. -/

namespace QChorus

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical
open Liveness

section Termination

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

/-- **Termination** (Lemma 4 (`lem:qv:termination`)) — "Quantum Chorus
satisfies termination: if every correct validator starts participating in the
slot, every correct validator eventually finalizes a block for the slot."

For every fallback consensus `T` whose part of the run is admissible. The
paper's proof: if some correct validator halts, Claim 2 (`clm:qv:halting`).
Otherwise every correct validator votes once time has reached `D`, holds the
votes of all correct validators, forms an entry for every proposer once time
has reached `D + Δ` and broadcasts its path vote; it accepts the entries of
all correct validators (a correct fast entry is corroborated by `f+1` correct
votes), which form a clean set for every proposer; once time has reached
`D + 2Δ` it adopts a value for each and inputs the meta-block to the fallback
consensus. No correct validator stops taking part, so the contract's
`termination` makes the fallback consensus output at every correct validator,
which finalizes the output.

Premises: (N-delivery), (L-eager), (S-clock) (its first half: the run's clock
is `now`), `FbAdmissible`; finitely many validators, a supermajority of
correct ones, the vectors, a fallback consensus that accepts its inputs,
`0 < Δ`. The hypothesis `Finite proposer` of the claim is not used. -/
theorem termination (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    TerminationClaim th Δ T := by
  intro hpos hfin _ hcq hv hacc r hN hE hS hadm hall i hi
  haveI : NoMaxOrder time := noMaxOrder_of_pos hpos
  haveI : Finite node := hfin
  have hΔ : 0 ≤ Δ := le_of_lt hpos
  -- a correct validator halts: Claim 2
  by_cases hh : ∃ n h, Correct h ∧ Halted (r.at' n) h
  · obtain ⟨nH, h, hhc, hhalt⟩ := hh
    obtain ⟨nS, hpS⟩ := hall i hi
    obtain ⟨m, -, hm⟩ := finalize_after_halt th Δ hpos hfin r hN hE h (r.clk nH) hhc
      ⟨nH, le_rfl, hhalt⟩ i (r.clk nS) hi ⟨nS, le_rfl, hpS⟩
    exact ⟨m, hm⟩
  have hnh : ∀ t, NoHaltBy r t := fun t m j _ hj hhj => hh ⟨m, j, hj, hhj⟩
  -- an index from which every correct validator participates, past GST and the deadlines
  obtain ⟨N0, -, hN0⟩ := assemble_eventually r (fun j st => Correct j → Participating st j)
    (fun j st l st' htr h hj => QChorus.local_participating.mono htr j (h hj)) (N := 0)
    (fun j => by
      by_cases hj : Correct j
      · obtain ⟨n, hn⟩ := hall j hj
        exact ⟨n, Nat.zero_le _, fun _ => hn⟩
      · exact ⟨0, le_rfl, fun h => absurd h hj⟩)
  obtain ⟨N1, hN1⟩ := r.clk_unbounded (max (max (max th.t_dead th.t_path) th.t_adopt) r.gst)
  have hpart : ∀ n, max N0 N1 ≤ n → ∀ j, Correct j → Participating (r.at' n) j :=
    fun n hn j hj => participating_mono r (le_trans (le_max_left _ _) hn) (hN0 j hj)
  have hlate : ∀ n, max N0 N1 ≤ n →
      max (max (max th.t_dead th.t_path) th.t_adopt) r.gst ≤ r.clk n :=
    fun n hn => le_trans hN1 (r.clk_le_of_le (le_trans (le_max_right _ _) hn))
  have hgN : ∀ n, max N0 N1 ≤ n → r.gst ≤ r.clk n :=
    fun n hn => le_trans (le_max_right _ _) (hlate n hn)
  have hDN : ∀ n, max N0 N1 ≤ n → th.t_dead ≤ r.clk n :=
    fun n hn => le_trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))) (hlate n hn)
  have hPN : ∀ n, max N0 N1 ≤ n → th.t_path ≤ r.clk n :=
    fun n hn => le_trans (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))) (hlate n hn)
  have hAN : ∀ n, max N0 N1 ≤ n → th.t_adopt ≤ r.clk n :=
    fun n hn => le_trans (le_max_of_le_left (le_max_right _ _)) (hlate n hn)
  -- Steps 2 to 5, one stage at a time
  obtain ⟨n1, h01, -, hvote⟩ := votes_by hE le_rfl (hgN _ le_rfl) (hnh _) (hpart _ le_rfl) hv hS
    (hDN _ le_rfl)
  obtain ⟨n2, h12, -, hvh⟩ := votes_held_by hN hΔ (hnh _) (hpart n1 h01) hvote
  obtain ⟨n3, h23, -, hent⟩ := entries_by hE le_rfl (hgN n2 (by omega)) (hnh _)
    (hpart n2 (by omega)) hS hcq (hPN n2 (by omega)) hvh
  obtain ⟨n4, h34, -, hpv⟩ := pathvotes_by hE le_rfl (hgN n3 (by omega)) (hnh _)
    (hpart n3 (by omega)) hv hent
  obtain ⟨n5, h45, -, hpvh⟩ := pathvotes_held_by hN hΔ (hnh _) (hpart n4 (by omega)) hpv
  have hvh5 : ∀ j, Correct j → ∀ s, Correct s → ∃ E, HoldsVote (r.at' n5) j s E :=
    fun j hj s hs => let ⟨E, hE'⟩ := hvh j hj s hs; ⟨E, holdsVote_mono r (by omega) hE'⟩
  obtain ⟨n6, h56, -, hac⟩ := accepted_by hE le_rfl (hgN n5 (by omega)) (hnh _)
    (hpart n5 (by omega)) hvh5 hpvh
  obtain ⟨n7, h67, -, hcl⟩ := clean_by hE le_rfl (hgN n6 (by omega)) (hnh _)
    (hpart n6 (by omega)) hcq hac
  obtain ⟨n8, h78, -, had⟩ := adopted_by hE le_rfl (hgN n7 (by omega)) (hnh _)
    (hpart n7 (by omega)) hS (hAN n7 (by omega)) hcl
  obtain ⟨n9, h89, -, hin⟩ := inputs_by hE le_rfl (hgN n8 (by omega)) (hnh _)
    (hpart n8 (by omega)) hv hacc had
  -- Step 6: the fallback consensus terminates, as no correct validator stops
  have hrec : ∀ j, Correct j → ∃ a, fb.hasInput (fbPart (r.at' n9)) j a :=
    fun j hj => inputGiven_hasInput (r.reachable n9) j hj (hin j hj)
  obtain ⟨a, ha⟩ := hrec i hi
  obtain ⟨p, hp⟩ := hadm ⟨n9, i, a, hi, ha⟩
  obtain ⟨k, y, hy⟩ := T.termination (partRun p) hp
    (fun j hj => part_hasInput_of p (let ⟨a, ha⟩ := hrec j hj; ⟨n9, a, ha⟩))
    (fun j hj => part_not_stopped_of p
      (fun n hs => hh ⟨n, j, hj, stopped_halted (r.reachable n) j hj hs⟩))
    i hi
  obtain ⟨m, -, -, hm⟩ := finalized_of_decided hE le_rfl
    (hgN (max (p.entry k) (max N0 N1)) (le_max_right _ _)) hv hi
    (hpart _ (le_max_right _ _) i hi) (fbDecided_mono r (le_max_left _ _) (part_decided p hy))
  exact ⟨m, hm⟩

/-- **Eventual halting** (Lemma 5 (`lem:qv:eventualhalting`), first part) —
"If every correct validator starts participating in the slot, every correct
validator eventually halts."

The paper's proof: by Lemma 4 (`lem:qv:termination`) every correct validator
finalizes, so there is a time `T` by which all of them have (finitely many
validators), and the second part of Lemma 5 makes every correct validator
halt by `max(T, GST) + Δ`.

Premises: those of `termination`, of which this proof adds nothing; the
hypothesis `Finite proposer` of the claim is not used. -/
theorem eventual_halting (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    EventualHaltingClaim th Δ T := by
  intro hpos hfin hfinp hcq hv hacc r hN hE hS hadm hall i hi
  haveI : Finite node := hfin
  obtain ⟨N, -, hNall⟩ := assemble_eventually r (fun j st => Correct j → HasFinalized st j)
    (fun j st l st' htr h hj => let ⟨x, hx⟩ := h hj; ⟨x, QChorus.local_finalized.mono htr j x hx⟩)
    (N := 0) (fun j => by
      by_cases hj : Correct j
      · obtain ⟨n, hn⟩ := termination th Δ T hpos hfin hfinp hcq hv hacc r hN hE hS hadm hall j hj
        exact ⟨n, Nat.zero_le _, fun _ => hn⟩
      · exact ⟨0, le_rfl, fun h => absurd h hj⟩)
  obtain ⟨m, -, hm⟩ := halting_by th Δ hpos hfin hcq hacc r hN hE (r.clk N)
    (fun j hj => ⟨N, le_rfl, hNall j hj⟩) i hi
  exact ⟨m, hm⟩

/-- **Halting** (Lemma 5 (`lem:qv:eventualhalting`)) — "If every correct
validator starts participating in the slot, every correct validator
eventually halts. Moreover, if every correct validator has finalized by time
`T`, every correct validator halts by time `max(T, GST) + Δ`." Both parts:
`eventual_halting` and `halting_by` ([Halting.lean](Halting.lean)). -/
theorem halting (th : QTheory) (Δ : time)
    (T : FallbackConsensusTemporal node proposer entry mb fbstate time (fun n => nset.is_byz n) Δ) :
    HaltingClaim th Δ T :=
  ⟨eventual_halting th Δ T, halting_by th Δ⟩

end Termination

end QChorus

/-! ## The pinned trust base -/

/--
info: 'QChorus.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.termination

/--
info: 'QChorus.eventual_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.eventual_halting

/--
info: 'QChorus.halting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.halting
