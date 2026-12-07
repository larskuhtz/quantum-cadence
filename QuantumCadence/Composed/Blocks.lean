import QuantumCadence.Composed.Censorship
import QuantumCadence.Blocks

/-! # Composed.Blocks — a timely slot with a correct proposer is a block

[FixedSchedule.md](../../docs/FixedSchedule.md) §2.5, §3. A block is a log
entry with an entry that is not `⊥` (`Composed.IsBlock`,
[Blocks.lean](../Blocks.lean)). Censorship resistance
(`Composed.censorship`) puts a correct proposer's root, which is not `⊥`,
into every correct log's entry of a slot that starts at or after `GST + Λ`,
so that entry is a block. There is no liveness claim for blocks: a slot
every correct validator declines is empty by design. -/

open QuantumCadence
open scoped QuantumCadence.Timed

set_option linter.unusedSectionVars false

namespace Composed

open Classical

attribute [local instance] Gate.natSlotOrder

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [vord : TotalOrderWithMinimum view]

/-- **Block censorship resistance, the claim** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3): over the premises of `CensorshipClaim`, every slot `s` that starts at
or after `GST + Λ` and has a correct proposer is a block in every correct
log by `T_s + Λ`. -/
def BlockCensorshipClaim (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) : Prop :=
  0 < Δ → ∀ th, Configured B Δ start₀ τ k c th → Δ + Lam Δ k ≤ B • τ →
  ∀ r : TSysRun c th, Premises Δ r → LInstantTimely Δ r →
    ∀ s, r.gst + Lam Δ k ≤ c.gate.start_time s → (∃ p, QChorus.Correct (c.pnode s p)) →
      ∀ i, QChorus.Correct i → ∃ n x, r.clk n ≤ max r.gst (c.t_dead s) + Lam Δ k ∧
        Glue.AppendedIn (r.at' n) i s x ∧ IsBlock x

/-- **Block censorship resistance** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3): `Composed.censorship`, whose root is not `⊥`. -/
theorem block_censorship [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]
    (B : ℕ) (Δ start₀ τ : time) (k : ℕ) (c : Config node nodeset ℕ proposer root time view)
    (hsucc : Coda.ViewsHaveSuccessors view) : BlockCensorshipClaim B Δ start₀ τ k c := by
  intro hΔ th cf hparam r hp hli s hs ⟨p, hpc⟩ i hi
  obtain ⟨v, hv, -, hlog⟩ := censorship B Δ start₀ τ k c hsucc hΔ th cf hparam r hp hli s hs p hpc
  obtain ⟨n, x, hn, happ, hxp⟩ := hlog i hi
  exact ⟨n, x, hn, happ, p, by rw [hxp]; exact hv⟩

end Composed

/-! ## The pinned trust base -/

/--
info: 'Composed.block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.block_censorship
