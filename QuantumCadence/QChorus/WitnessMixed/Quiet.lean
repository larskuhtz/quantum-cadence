import QuantumCadence.QChorus.WitnessMixed.Run

/-! # The mixed witness, the quiet states

(L-eager) asks, at every step where the clock moves past GST, that no rule of
a correct validator be enabled. The clock of the mixed run
([Run.lean](Run.lean)) moves at indices 4, 15 and 22, and from 100 on, after
every correct validator has halted. This file proves the first three:
`mquiet4`, `mquiet15`, `mquiet22`. Each takes the eighteen rule actions of
Algorithm 1 (`alg:qv1`) one by one, through their enabledness lemmas in
[Liveness/Enabled.lean](../Liveness/Enabled.lean), and refutes the guard at
the state. At index 4 (clock 0) validator 0 has voted and `D` has not come;
validators 1 and 2 neither participate nor have declined. At 15 (clock 1) no
supermajority of the held votes agrees, so there is no fast entry, not even
for `⊥` at the validators that have declined, and `D + Δ` has not come. At
22 (clock 2), the state of the mixed case: validator 0 has its fallback
entry, has sent its path vote and accepted its own entry, and holds no other
path vote, so it has no clean set; validators 1 and 2 have only declined and
hold no fast entry, so no rule they may take while declined is enabled; and
`D + 2Δ` has not come.

The quorum lemmas (`sm_exists`, `gtt_exists`, `sm_pairs`) and Coda's
decisions (`cdecided`) are the fallback witness's
([System/Witness/Quiet.lean](../../System/Witness/Quiet.lean)). -/

namespace QChorus.WitnessMixed

open QuantumCadence QChorus QChorus.Liveness
open scoped QuantumCadence.Timed
open System.FallbackWitness

attribute [local instance] System.witnessQuorums System.witnessCounting natViewOrder fbW
attribute [local instance high] Pi.instInhabited

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Evaluate guards at a state `st n` in the given hypotheses and refute
them. -/
local macro "wq" "[" hs:ident,* "]" : tactic =>
  `(tactic| (
    simp (config := {decide := true}) only [Running, Listening, RunningOrDeclined, Active, Declined,
      Correct, Participating, Halted, HoldsChunk,
      HoldsVote, HoldsPathVote,
      HoldsFinalized, SentChunk, SentVote, SentPathVote, SentFinalized, FinalizedAs,
      SpecFinalized, Now, EntryFast, EntryFb, FastQuorum, AcceptedFast, AcceptedFb,
      CleanSet, Adopted, InputGiven, mst, thW, System.qtheory, cfg, decide_eq_true_eq, byz_w,
      member_w, supermajority_w, gtt_w, tle, mclk, E1_apply, E0_apply, F0_apply, Xb_apply,
      System.good, forall_const, exists_const, ↓reduceIte, sm_exists, gtt_exists,
      false_and, and_false, true_and, and_true, false_or, or_false, not_false_eq_true,
      not_true_eq_false, exists_false, unit_forall, unit_exists, Fin.isValue, and_assoc,
      exists_and_left, exists_eq_left, exists_eq_right] at $(hs.getElems)*
    all_goals grind [E1_apply, E0_apply, F0_apply, Xb_apply]))

/-- At index 4 no rule of a correct validator is enabled. -/
theorem mquiet4 {l : L} {i : Fin 4} (hi : Correct i) (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (mst 4) l := by
  rw [correct_iff] at hi
  intro he
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote =>
    have h := enabled_vote_iff.mp he
    have a := h.2.1 E1; have b := h.2.1 E0
    wq [h, a, b]
  case entry_fast => have h := enabled_entry_fast_iff.mp he; wq [h]
  case entry_fb_root => have h := enabled_entry_fb_root_iff.mp he; wq [h]
  case entry_fb_bot => have h := enabled_entry_fb_bot_iff.mp he; wq [h]
  case pathvote => have h := enabled_pathvote_iff.mp he; wq [h]
  case speculate => have h := enabled_speculate_iff.mp he; wq [h]
  case note_fast => have h := enabled_note_fast_iff.mp he; wq [h]
  case fast_finalize => have h := enabled_fast_finalize_iff.mp he; wq [h]
  case accept_fast => have h := enabled_accept_fast_iff.mp he; wq [h]
  case accept_fb => have h := enabled_accept_fb_iff.mp he; wq [h]
  case fix_clean =>
    have h := enabled_fix_clean_iff.mp he
    obtain ⟨_, _, _, _, _, _⟩ := sm_pairs _ ((supermajority_w _).mp h.2.2.1)
    have h0 := h.2.2.2.1 0; have h1 := h.2.2.2.1 1; have h2 := h.2.2.2.1 2
    have h3 := h.2.2.2.1 3
    wq [h, h0, h1, h2, h3]
  case adopt_fast => have h := enabled_adopt_fast_iff.mp he; wq [h]
  case adopt_fb_root => have h := enabled_adopt_fb_root_iff.mp he; wq [h]
  case adopt_fb_bot => have h := enabled_adopt_fb_bot_iff.mp he; wq [h]
  case fb_input => have h := enabled_fb_input_iff.mp he; wq [h]
  case fallback_finalize =>
    have h := enabled_fallback_finalize_iff.mp he
    have hd := (cdecided _ _ _).mp h.2.2.1
    wq [h, hd]
  case echo_finalize => have h := enabled_echo_finalize_iff.mp he; wq [h]
  case halt => have h := enabled_halt_iff.mp he; wq [h]

/-- At index 15 no rule of a correct validator is enabled. -/
theorem mquiet15 {l : L} {i : Fin 4} (hi : Correct i) (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (mst 15) l := by
  rw [correct_iff] at hi
  intro he
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote =>
    have h := enabled_vote_iff.mp he
    have a := h.2.1 E1; have b := h.2.1 E0
    wq [h, a, b]
  case entry_fast => have h := enabled_entry_fast_iff.mp he; wq [h]
  case entry_fb_root => have h := enabled_entry_fb_root_iff.mp he; wq [h]
  case entry_fb_bot => have h := enabled_entry_fb_bot_iff.mp he; wq [h]
  case pathvote => have h := enabled_pathvote_iff.mp he; wq [h]
  case speculate => have h := enabled_speculate_iff.mp he; wq [h]
  case note_fast => have h := enabled_note_fast_iff.mp he; wq [h]
  case fast_finalize => have h := enabled_fast_finalize_iff.mp he; wq [h]
  case accept_fast => have h := enabled_accept_fast_iff.mp he; wq [h]
  case accept_fb => have h := enabled_accept_fb_iff.mp he; wq [h]
  case fix_clean =>
    have h := enabled_fix_clean_iff.mp he
    obtain ⟨_, _, _, _, _, _⟩ := sm_pairs _ ((supermajority_w _).mp h.2.2.1)
    have h0 := h.2.2.2.1 0; have h1 := h.2.2.2.1 1; have h2 := h.2.2.2.1 2
    have h3 := h.2.2.2.1 3
    wq [h, h0, h1, h2, h3]
  case adopt_fast => have h := enabled_adopt_fast_iff.mp he; wq [h]
  case adopt_fb_root => have h := enabled_adopt_fb_root_iff.mp he; wq [h]
  case adopt_fb_bot => have h := enabled_adopt_fb_bot_iff.mp he; wq [h]
  case fb_input => have h := enabled_fb_input_iff.mp he; wq [h]
  case fallback_finalize =>
    have h := enabled_fallback_finalize_iff.mp he
    have hd := (cdecided _ _ _).mp h.2.2.1
    wq [h, hd]
  case echo_finalize => have h := enabled_echo_finalize_iff.mp he; wq [h]
  case halt => have h := enabled_halt_iff.mp he; wq [h]

/-- At index 22 no rule of a correct validator is enabled. -/
theorem mquiet22 {l : L} {i : Fin 4} (hi : Correct i) (hl : IsRule l) (ha : l.actor = some i) :
    ¬ Enabled sys thW (mst 22) l := by
  rw [correct_iff] at hi
  intro he
  cases l <;> simp only [IsRule] at hl <;> simp only [Label.actor, Option.some.injEq] at ha <;>
    subst ha
  case vote =>
    have h := enabled_vote_iff.mp he
    have a := h.2.1 E1; have b := h.2.1 E0
    wq [h, a, b]
  case entry_fast => have h := enabled_entry_fast_iff.mp he; wq [h]
  case entry_fb_root => have h := enabled_entry_fb_root_iff.mp he; wq [h]
  case entry_fb_bot => have h := enabled_entry_fb_bot_iff.mp he; wq [h]
  case pathvote => have h := enabled_pathvote_iff.mp he; wq [h]
  case speculate => have h := enabled_speculate_iff.mp he; wq [h]
  case note_fast => have h := enabled_note_fast_iff.mp he; wq [h]
  case fast_finalize => have h := enabled_fast_finalize_iff.mp he; wq [h]
  case accept_fast => have h := enabled_accept_fast_iff.mp he; wq [h]
  case accept_fb => have h := enabled_accept_fb_iff.mp he; wq [h]
  case fix_clean =>
    have h := enabled_fix_clean_iff.mp he
    obtain ⟨_, _, _, _, _, _⟩ := sm_pairs _ ((supermajority_w _).mp h.2.2.1)
    have h0 := h.2.2.2.1 0; have h1 := h.2.2.2.1 1; have h2 := h.2.2.2.1 2
    have h3 := h.2.2.2.1 3
    wq [h, h0, h1, h2, h3]
  case adopt_fast => have h := enabled_adopt_fast_iff.mp he; wq [h]
  case adopt_fb_root => have h := enabled_adopt_fb_root_iff.mp he; wq [h]
  case adopt_fb_bot => have h := enabled_adopt_fb_bot_iff.mp he; wq [h]
  case fb_input => have h := enabled_fb_input_iff.mp he; wq [h]
  case fallback_finalize =>
    have h := enabled_fallback_finalize_iff.mp he
    have hd := (cdecided _ _ _).mp h.2.2.1
    wq [h, hd]
  case echo_finalize => have h := enabled_echo_finalize_iff.mp he; wq [h]
  case halt => have h := enabled_halt_iff.mp he; wq [h]

end QChorus.WitnessMixed
