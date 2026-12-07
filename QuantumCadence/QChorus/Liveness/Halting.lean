import QuantumCadence.QChorus.Liveness.Basic

/-! # QChorus.Liveness.Halting — the halting gadget's timed claims

Claim 2 (`clm:qv:halting`), the second part of Lemma 5
(`lem:qv:eventualhalting`), the halting bound of Section 4.1
(`sec:qv:description`), "On halting", which is the two in sequence, and its
two forms for the fixed schedule ([FixedSchedule.md](../../../docs/FixedSchedule.md)
§4.2): halting totality, which reads "active" (participates or has
declined) for "participating", and slot totality, counted from any halt;
proven
from the run-level library ([Basic.lean](Basic.lean)) and **three safety facts
of the model, taken as hypotheses** (`SafetyFacts`): a `Finalized` message a
correct validator holds from a correct sender was sent (the model's invariant
`rcv_finalized_backed`), a correct validator broadcasts at most one
`Finalized` message (`one_finalized_msg`), and agreement (`agreement`). Each is
a statement about reachable states that the model's certificate proves; a
later stage discharges `SafetyFacts` from it, so this file does not import
the model's proof files.

The claims' `0 < Δ` is used for one thing: time has no last instant
(`noMaxOrder_of_pos`), without which (L-eager) forces nothing
([Basic.lean](Basic.lean)'s header).

| Theorem | Claim | Hypotheses beyond the claim's |
|---|---|---|
| `finalize_after_halt_of` | `FinalizeAfterHaltClaim` | `SafetyFacts` (backed, one message) |
| `halting_by_of` | `HaltingByClaim` | `SafetyFacts` (backed, one message, agreement) |
| `halting_totality_of` | `HaltingTotalityClaim` | the two above's |
| `halting_bound_of` | `HaltingBoundClaim` | the same; the case of `halting_totality_of` in which every validator participates |
| `slot_totality_of` | `SlotTotalityClaim` | the same |

Nothing here uses a vote, a path vote or the fallback consensus, so a
validator that has only declined is carried along exactly as one that
participates: the echo and halting rules are open to it, and (N-delivery)
owes it every `Finalized` message.

[Halting.lean](../Halting.lean) discharges `SafetyFacts` from the model's
certificate. -/

namespace QChorus

namespace Liveness

open QuantumCadence
open scoped QuantumCadence.Timed
open Classical

section Halting

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- A state of Quantum Chorus. -/
local notation "QState" => QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

set_option hygiene false in
/-- A configuration of Quantum Chorus. -/
local notation "QTheory" => QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- **The model's safety facts the halting proofs use**, each a statement
about every reachable state, as the model's certificate proves it:
`rcv_finalized_backed` (an invariant), `one_finalized_msg` and `agreement`
(safety properties of [QChorus.lean](../../QChorus.lean)). -/
structure SafetyFacts (th : QTheory) : Prop where
  /-- A `Finalized` message a correct validator holds from a correct sender
  was sent by it. -/
  rcv_finalized_backed : ∀ st, (QSys).reachable th st → ∀ i s x, Correct i → Correct s →
    HoldsFinalized st i s x → SentFinalized st s x
  /-- A correct validator broadcasts at most one `Finalized` message. -/
  one_finalized_msg : ∀ st, (QSys).reachable th st → ∀ s x x', Correct s →
    SentFinalized st s x → SentFinalized st s x' → x = x'
  /-- No two correct validators finalize different meta-blocks. -/
  agreement : ∀ st, (QSys).reachable th st → ∀ i i' x x', Correct i → Correct i' →
    FinalizedAs st i x → FinalizedAs st i' x' → x = x'

variable {th : QTheory}

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- The `Finalized` message a correct validator holds from a correct sender is
the one the sender broadcast. -/
theorem SafetyFacts.holds_eq (hsf : SafetyFacts th) {st : QState} (hr : (QSys).reachable th st)
    {i s : node} {X x : fmb} (hi : Correct i) (hs : Correct s) (hX : HoldsFinalized st i s X)
    (hx : SentFinalized st s x) : X = x :=
  hsf.one_finalized_msg st hr s X x hs (hsf.rcv_finalized_backed st hr i s X hi hs hX) hx

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] in
/-- The clock at the later of two indices is at most the later of two bounds
on their clocks. -/
theorem clk_max_le (r : QRun th) {a b : Nat} {A B : time} (ha : r.clk a ≤ A) (hb : r.clk b ≤ B) :
    r.clk (max a b) ≤ max A B := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_trans hb (le_max_right _ _)
  · rw [max_eq_left h]; exact le_trans ha (le_max_left _ _)

/-- **Claim 2 (`clm:qv:halting`), from the model's safety facts** — "If a
correct validator halts at time `H`, then every correct validator that starts
participating at time `S` finalizes by time `max(S, H, GST) + Δ`", with
"active" for "participating".

The paper's proof: the halting validator held `⟨Finalized, x⟩` from `2f+1`
validators, at least `f+1` of them correct, who sent it by `H`; from
`max(S, H, GST)` they reach the active validator within `Δ`, or it has
halted and so finalized; with `f+1` of them held, its echo rule (Algorithm 1,
line 74 (`ln:qv:echo`)), open to a validator that has declined too, is
enabled until it finalizes, and from GST on (L-eager) lets the clock pass no
time before it does. -/
theorem finalize_after_halt_of {Δ : time} (hsf : SafetyFacts th) :
    FinalizeAfterHaltClaim th Δ := by
  intro hpos hfin r hN hE h H hh ⟨nH, hcH, hhalt⟩ i S hi ⟨nS, hcS, hact⟩
  haveI : NoMaxOrder time := noMaxOrder_of_pos hpos
  -- the halting validator's supermajority, and `f+1` correct members of it
  obtain ⟨x, q, hq, hqS⟩ := halted_quorum (r.reachable nH) h hh hhalt
  obtain ⟨q', hq', hq'm⟩ := cnt.honest_third_in_supermajority q hq
  have hactN : Active (r.at' (max nH nS)) i :=
    active_mono r (le_max_right _ _) hact
  have hsentN : ∀ s, nset.member s q' = true →
      Correct s ∧ SentFinalized (r.at' (max nH nS)) s x := by
    intro s hs
    obtain ⟨hsq, hsc⟩ := hq'm s hs
    exact ⟨hsc, sentFinalized_mono r (le_max_left _ _)
      (hsf.rcv_finalized_backed _ (r.reachable nH) h s x hh hsc (hqS s hsq))⟩
  have hΔ : 0 ≤ Δ := hpos.le
  -- the window's bound is within the claim's
  have hbound : r.ref (max nH nS) + Δ ≤ max (max S H) r.gst + Δ := by
    have : r.clk (max nH nS) ≤ max S H := by
      have := clk_max_le r hcH hcS
      exact le_trans this (le_of_eq (max_comm _ _))
    unfold TLRun.ref
    gcongr
  have hg : r.gst ≤ max (max S H) r.gst + Δ :=
    le_trans (le_max_right _ _) (le_add_of_nonneg_right hΔ)
  -- the `f+1` messages arrive together, or the validator has halted
  haveI : Finite node := hfin
  obtain ⟨k, hNk, hck, hres⟩ := hN.finalized_all hi hactN hΔ (fun s => nset.member s q' = true)
    (fun _ => x) hsentN
  rcases hres with hhk | hall
  · exact ⟨k, le_trans hck hbound, halted_finalized (r.reachable k) i hi hhk⟩
  · have hholds : ∀ s, nset.member s q' = true → HoldsFinalized (r.at' k) i s x := by
      intro s hs
      obtain ⟨X, hX⟩ := hall s hs
      obtain ⟨hsc, hsent⟩ := hsentN s hs
      rwa [hsf.holds_eq (r.reachable k) hi hsc hX (sentFinalized_mono r hNk hsent)] at hX
    -- the echo rule stays enabled until `i` finalizes
    obtain ⟨m, -, hcm, hfm⟩ := LEager.establish_of_stable hE
      (C := fun st => Active st i ∧ ∀ s, nset.member s q' = true → HoldsFinalized st i s x)
      (E := fun st => HasFinalized st i)
      (fun st l st' htr hC => ⟨hC.1.elim
          (fun hp => Or.inl (QChorus.local_participating.mono htr i hp))
          (fun hd => Or.inr (QChorus.local_declined.mono htr i hd)),
        fun s hs => QChorus.rcv_finalized.mono htr i s x (hC.2 s hs)⟩)
      (fun st hr hC hnf => RuleEnabled.intro (l := .echo_finalize i x) hi trivial rfl
        (enabled_echo_finalize_iff.mpr ⟨⟨hi, hC.1, fun hh' => hnf (halted_finalized hr i hi hh')⟩,
          fun X hX => hnf ⟨X, hX⟩, q', hq', hC.2⟩))
      ⟨active_mono r hNk hactN, hholds⟩ (le_trans hck hbound) hg
    exact ⟨m, hcm, hfm⟩

/-- **Lemma 5 (`lem:qv:eventualhalting`), second part, from the model's safety
facts** — "if every correct validator has finalized by time `T`, every correct
validator halts by time `max(T, GST) + Δ`."

The paper's proof: every correct validator has finalized the same `x`
(agreement) and broadcast `⟨Finalized, x⟩` by `T`; the messages of a
supermajority of correct validators reach each correct validator within `Δ`
of `max(T, GST)`, or it has halted; its halting rule (Algorithm 1, line 76
(`ln:qv:halt`)) is then enabled, the fallback consensus accepting the stop,
until it halts, and (L-eager) lets the clock pass no time before it does. -/
theorem halting_by_of {Δ : time} (hsf : SafetyFacts th) :
    HaltingByClaim th Δ := by
  intro hpos hfin ⟨q, hq, hqc⟩ hacc r hN hE T₀ hall i hi
  haveI : NoMaxOrder time := noMaxOrder_of_pos hpos
  haveI : Finite node := hfin
  obtain ⟨ni, hci, x, hxi⟩ := hall i hi
  -- one index, by `T₀`, at which every correct validator has finalized
  obtain ⟨N, hniN, hcN, hallN⟩ := assemble r (fun j st => Correct j → HasFinalized st j)
    (fun j st l st' htr h hj => let ⟨y, hy⟩ := h hj; ⟨y, QChorus.local_finalized.mono htr j y hy⟩)
    hci (fun j => by
      by_cases hj : Correct j
      · obtain ⟨nj, hcj, hfj⟩ := hall j hj
        exact ⟨max ni nj, le_max_left _ _, le_trans (clk_max_le r hci hcj) (max_self _).le,
          fun _ => hasFinalized_mono r (le_max_right _ _) hfj⟩
      · exact ⟨ni, le_rfl, hci, fun h => absurd h hj⟩)
  have hxN := finalizedAs_mono r hniN hxi
  have hrN := r.reachable N
  have hsent : ∀ s, nset.member s q = true → Correct s ∧ SentFinalized (r.at' N) s x := by
    intro s hs
    have hsc := hqc s hs
    obtain ⟨xs, hxs⟩ := hallN s hsc
    obtain rfl := hsf.agreement _ hrN s i xs x hsc hi hxs hxN
    exact ⟨hsc, finalized_sent hrN s xs hsc hxs⟩
  have hpartN := finalized_active hrN i x hi hxN
  obtain ⟨k0, hk0, -⟩ := hN.finalized_delivered hi hi (finalized_sent hrN i x hi hxN) hpartN
  have hΔ : 0 ≤ Δ := DeliveryStep.delta_nonneg r hk0
  have hbound : r.ref N + Δ ≤ max T₀ r.gst + Δ := by
    have : r.clk N ≤ T₀ := hcN
    unfold TLRun.ref
    gcongr
  have hg : r.gst ≤ max T₀ r.gst + Δ := le_trans (le_max_right _ _) (le_add_of_nonneg_right hΔ)
  obtain ⟨k, hNk, hck, hres⟩ := hN.finalized_all hi hpartN hΔ (fun s => nset.member s q = true)
    (fun _ => x) hsent
  rcases hres with hhk | hallk
  · exact ⟨k, le_trans hck hbound, hhk⟩
  · have hholds : ∀ s, nset.member s q = true → HoldsFinalized (r.at' k) i s x := by
      intro s hs
      obtain ⟨X, hX⟩ := hallk s hs
      obtain ⟨hsc, hs'⟩ := hsent s hs
      rwa [hsf.holds_eq (r.reachable k) hi hsc hX (sentFinalized_mono r hNk hs')] at hX
    -- the halting rule stays enabled until `i` halts
    obtain ⟨m, -, hcm, hhm⟩ := LEager.establish_of_stable hE
      (C := fun st => Active st i ∧ ∀ s, nset.member s q = true → HoldsFinalized st i s x)
      (E := fun st => Halted st i)
      (fun st l st' htr hC => ⟨hC.1.elim
          (fun hp => Or.inl (QChorus.local_participating.mono htr i hp))
          (fun hd => Or.inr (QChorus.local_declined.mono htr i hd)),
        fun s hs => QChorus.rcv_finalized.mono htr i s x (hC.2 s hs)⟩)
      (fun st hr hC hnh => RuleEnabled.intro (l := .halt i x) hi trivial rfl
        ((halt_enabled_iff_of hacc hr).mpr ⟨⟨hi, hC.1, hnh⟩, q, hq, hC.2⟩))
      ⟨active_mono r hNk hpartN, hholds⟩ (le_trans hck hbound) hg
    exact ⟨m, hcm, hhm⟩

/-- **Halting totality, from the model's safety facts** — the halting bound
of Section 4.1 (`sec:qv:description`), "On halting", with "active" for
"participating" ([FixedSchedule.md](../../../docs/FixedSchedule.md) §4.2).
Claim 2 (`clm:qv:halting`), read with "active" (`finalize_after_halt_of`),
gives every correct validator finalized by `T' = max(T, H, GST) + Δ`, and the
second part of Lemma 5 (`lem:qv:eventualhalting`) at `T'` gives halted by
`max(T', GST) + Δ = max(T, H, GST) + 2Δ`. -/
theorem halting_totality_of {Δ : time} (hsf : SafetyFacts th) :
    HaltingTotalityClaim th Δ := by
  intro hpos hfin hcq hacc r hN hE h H hh hhalt T₀ hact i hi
  have hfinBy : ∀ j, Correct j → FinalizedBy r j (max (max T₀ H) r.gst + Δ) :=
    fun j hj => finalize_after_halt_of hsf hpos hfin r hN hE h H hh hhalt j T₀ hj (hact j hj)
  have := halting_by_of hsf hpos hfin hcq hacc r hN hE _ hfinBy i hi
  have hmax : max (max (max T₀ H) r.gst + Δ) r.gst = max (max T₀ H) r.gst + Δ :=
    max_eq_left (le_trans (le_max_right _ _) (le_add_of_nonneg_right hpos.le))
  rw [hmax, add_assoc, ← two_nsmul] at this
  exact this

/-- **The halting bound** (Section 4.1 (`sec:qv:description`), "On halting"),
from the model's safety facts — "if every correct validator starts
participating by time `T`, every correct validator halts by time
`max(T, H, GST) + 2Δ`". The case of `halting_totality_of` in which every
correct validator participates by `T`: one that participates is active. -/
theorem halting_bound_of {Δ : time} (hsf : SafetyFacts th) :
    HaltingBoundClaim th Δ := by
  intro hpos hfin hcq hacc r hN hE h H hh hhalt T₀ hpart i hi
  exact halting_totality_of hsf hpos hfin hcq hacc r hN hE h H hh hhalt T₀
    (fun j hj => let ⟨n, hc, hp⟩ := hpart j hj; ⟨n, hc, Or.inl hp⟩) i hi

/-- **Slot totality, from the model's safety facts**
([FixedSchedule.md](../../../docs/FixedSchedule.md) §4.2, "The form the gate
uses"). The validator that has halted by `t` is active then (it has
finalized, `finalized_active`). If it participates, `D ≤ t + Δ`
(`NoEarlyStart`); if it has only declined, `D ≤ now ≤ t` (`declined_after`,
and (S-clock): the clock is `now`). So every correct validator is active by
`max(GST, D) ≤ max(t, GST) + Δ` (`PunctualActivity`), and
`halting_totality_of` at `T = max(t, GST) + Δ`, `H = t` gives every correct
validator halted by `max(t, GST) + 3Δ`. -/
theorem slot_totality_of {Δ : time} (hsf : SafetyFacts th) :
    SlotTotalityClaim th Δ := by
  intro hpos hfin hcq hacc r hN hE hS hearly hpunct h t hh hhalt i hi
  have hΔ : 0 ≤ Δ := hpos.le
  obtain ⟨nH, hcH, hhn⟩ := hhalt
  obtain ⟨x, hx⟩ := halted_finalized (r.reachable nH) h hh hhn
  -- the deadline is at most `t + Δ`
  have hD : th.t_dead ≤ t + Δ := by
    rcases finalized_active (r.reachable nH) h x hh hx with hp | hd
    · exact le_trans (hearly nH h hh hp) (by gcongr)
    · have hle : th.t_dead ≤ Now (r.at' nH) := declined_after (r.reachable nH) h hh hd
      rw [← hS.clock_is_now nH] at hle
      exact le_trans (le_trans hle hcH) (le_add_of_nonneg_right hΔ)
  have hT : max r.gst th.t_dead ≤ max t r.gst + Δ :=
    max_le (le_trans (le_max_right _ _) (le_add_of_nonneg_right hΔ))
      (le_trans hD (by gcongr; exact le_max_left _ _))
  have hact : ∀ j, Correct j → ActiveBy r j (max t r.gst + Δ) := fun j hj =>
    let ⟨n, hc, ha⟩ := hpunct j hj
    ⟨n, le_trans hc hT, ha⟩
  have := halting_totality_of hsf hpos hfin hcq hacc r hN hE h t hh ⟨nH, hcH, hhn⟩
    (max t r.gst + Δ) hact i hi
  have hmax : max (max (max t r.gst + Δ) t) r.gst = max t r.gst + Δ := by
    have h1 : t ≤ max t r.gst + Δ := le_trans (le_max_left _ _) (le_add_of_nonneg_right hΔ)
    have h2 : r.gst ≤ max t r.gst + Δ := le_trans (le_max_right _ _) (le_add_of_nonneg_right hΔ)
    rw [max_eq_left h1, max_eq_left h2]
  have h3 : max t r.gst + Δ + 2 • Δ = max t r.gst + 3 • Δ := by
    rw [add_assoc, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, add_comm Δ]
  rwa [hmax, h3] at this

end Halting

end Liveness

end QChorus

/-! ## The pinned trust base

The claims rest on the standard trio and nothing else; the model's
safety facts they use are hypotheses (`SafetyFacts`), not axioms. -/

/--
info: 'QChorus.Liveness.finalize_after_halt_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.finalize_after_halt_of

/--
info: 'QChorus.Liveness.halting_by_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.halting_by_of

/--
info: 'QChorus.Liveness.halting_bound_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.halting_bound_of

/--
info: 'QChorus.Liveness.halting_totality_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.halting_totality_of

/--
info: 'QChorus.Liveness.slot_totality_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.Liveness.slot_totality_of
