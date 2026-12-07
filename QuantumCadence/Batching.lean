import Mathlib.Order.MinMax

/-! # Batching — range messages, and the batching lemma

[FixedSchedule.md](../docs/FixedSchedule.md) §2.4. A validator sends the
messages of the empty outcome of consecutive slots under one signature:
`RangeVote(a, b)` stands for the decline votes of the slots `a ≤ s < b`,
`RangePathVote(a, b)` for their path votes fast for `⊥`, `RangeFinalized(a, b)`
for their `Finalized` messages of the empty meta-block. A receiver treats a
range message as the per-slot messages it stands for. The models have the
per-slot messages only. This file is what stands behind that encoding, for
one message type of one sender and one receiver, in the network model of
the paper as [Design.md](../docs/Design.md) §7.1 states it ((N-alive),
(N-delivery)):

* **a message is received at instants, while it is retransmitted.** The
  paper's network delivers a message that is *alive* — retransmitted —
  throughout `[τ, max(τ, GST) + Δ]` during `[max(τ, GST), max(τ, GST) + Δ]`,
  for every time `τ`. A message of Quantum Chorus is alive from its send on
  ("never abandons a broadcast"), so it is received again in every such
  window. `Network` says this of the messages on the wire, the per-slot
  ones and the ranges alike, and that a receiver receives only what is on
  the wire;
* **the encoding** (`Encodes`): every wire message stands only for
  per-slot messages the model has already sent (`sound`), and every
  per-slot message, from the time the model sends it, is covered in every
  delivery window by one wire message alive throughout the window
  (`covered`);
* **the receiver's view** (`Received`): it receives slot `s`'s per-slot
  message at `t` when a wire message covering `s` arrives at `t`.

**The batching lemma** (`batching`): under these, a receiver receives a
per-slot message only after the model has sent it, and, for every time `τ`
from its send on, during `[max(τ, GST), max(τ, GST) + Δ]`: the network
model of (N-delivery) for a per-slot message alive from its send on, which
is what the models assume of every message. Whether the receiver keeps it
(holds it, or its receive action for it is disabled) is the model's, and
does not depend on how the message travelled.

**The extension rule of §2.4** (`Extending`): a validator extends its range
as deadlines pass, a range may repeat slots, and, as every message of
Algorithm 1, a range once sent is retransmitted (`AliveFromSend`). It is an
encoding (`encodes_of_extending`). An implementation that stops
retransmitting a superseded range meets `Encodes` only if the slots of the
range stay covered by one wire message through every window; that cadence
is below the model ([FixedSchedule.md](../docs/FixedSchedule.md) §8), and
`Encodes.covered` is the condition it has to meet. `premises_satisfiable`
is one model of the premises.

The lemma is stated for any per-slot message, so it covers the three range
types alike. Slots are numbered from `0` by `ℕ`, as in the composed
system. -/

namespace Batching

/-- A range of slots `[lo, hi)`: `RangeVote(a, b)` covers the slots
`a ≤ s < b` ([FixedSchedule.md](../docs/FixedSchedule.md) §2.4). -/
structure SlotRange where
  /-- The first slot covered. -/
  lo : ℕ
  /-- The first slot past the range. -/
  hi : ℕ

/-- Slot `s` lies in the range: a range message counts for slot `s` only
when `a ≤ s < b`. -/
def SlotRange.covers (R : SlotRange) (s : ℕ) : Prop := R.lo ≤ s ∧ s < R.hi

/-- A message on the wire, for one message type of one sender: one slot's
message, or a range of them. A range is signed over its own type tag and
the range, with tags distinct from every per-slot type's
([FixedSchedule.md](../docs/FixedSchedule.md) §2.4), so the two kinds are
distinct messages. -/
inductive Wire where
  /-- The per-slot message of slot `s`. -/
  | slot (s : ℕ)
  /-- A range message, standing for the per-slot messages of the slots it covers. -/
  | range (R : SlotRange)

/-- The slots a wire message stands for. -/
def Wire.covers : Wire → ℕ → Prop
  | .slot s', s => s' = s
  | .range R, s => R.covers s

variable {time : Type} [LinearOrder time] [Add time]

/-- **The encoding conditions**, for a network with global stabilisation
time `gst` and delivery bound `Δ`. `due s t`: the model sends the sender's
per-slot message of slot `s` at `t`. `alive w t`: the sender has `w` on the
wire at `t`, sent and not abandoned. -/
structure Encodes (gst Δ : time) (due : ℕ → time → Prop) (alive : Wire → time → Prop) : Prop where
  /-- A wire message stands only for per-slot messages the model has
  already sent: what safety needs. -/
  sound : ∀ w t s, alive w t → w.covers s → ∃ t', t' ≤ t ∧ due s t'
  /-- A per-slot message is alive from its send on, as every message of
  Quantum Chorus: for every time `τ` from its send on, one wire message
  covering it is alive throughout the window `[τ, max(τ, GST) + Δ]`. -/
  covered : ∀ s t τ, due s t → t ≤ τ →
    ∃ w, w.covers s ∧ ∀ u, τ ≤ u → u ≤ max τ gst + Δ → alive w u

/-- **The receiver's view**: it receives slot `s`'s per-slot message at `t`
when a wire message covering `s` arrives at `t`. A message two ranges carry
is one message: the receiver keeps at most one per sender and slot. -/
def Received (delivered : Wire → time → Prop) (s : ℕ) (t : time) : Prop :=
  ∃ w, delivered w t ∧ w.covers s

/-- **The network between one sender and one receiver**, with global
stabilisation time `gst` and delivery bound `Δ`: (N-delivery) of
[Design.md](../docs/Design.md) §7.1, for the messages on the wire.
`delivered w t`: `w` arrives at the receiver at `t`. -/
structure Network (gst Δ : time) (alive delivered : Wire → time → Prop) : Prop where
  /-- The receiver receives a wire message only once it is on the wire:
  signatures are unforgeable, and the range types are signed objects of
  their own. -/
  causal : ∀ w t, delivered w t → ∃ t', t' ≤ t ∧ alive w t'
  /-- "After GST, message delays are bounded by the known `Δ`: for every
  time `τ`, a message … that remains alive throughout `[τ, max(τ, GST) + Δ]`
  is received … during `[max(τ, GST), max(τ, GST) + Δ]`" (Section 3
  (`sec:model`)). -/
  timely : ∀ w τ, (∀ u, τ ≤ u → u ≤ max τ gst + Δ → alive w u) →
    ∃ t, max τ gst ≤ t ∧ t ≤ max τ gst + Δ ∧ delivered w t

/-- **The batching lemma.** Under an encoding and a network as above, a
receiver receives a per-slot message only after the model has sent it, and,
for every time `τ` from its send on, during `[max(τ, GST), max(τ, GST) + Δ]`:
the network model of (N-delivery) for a per-slot message that is alive from
its send on, whether it travels alone or in a range. -/
theorem batching {gst Δ : time} {due : ℕ → time → Prop} {alive delivered : Wire → time → Prop}
    (henc : Encodes gst Δ due alive) (hnet : Network gst Δ alive delivered) :
    (∀ s t, Received delivered s t → ∃ t', t' ≤ t ∧ due s t') ∧
    (∀ s t τ, due s t → t ≤ τ →
      ∃ t', max τ gst ≤ t' ∧ t' ≤ max τ gst + Δ ∧ Received delivered s t') := by
  refine ⟨fun s t ⟨w, hd, hc⟩ => ?_, fun s t τ hdue hτ => ?_⟩
  · obtain ⟨t₁, h₁, ha⟩ := hnet.causal w t hd
    obtain ⟨t₂, h₂, hdue⟩ := henc.sound w t₁ s ha hc
    exact ⟨t₂, le_trans h₂ h₁, hdue⟩
  · obtain ⟨w, hc, ha⟩ := henc.covered s t τ hdue hτ
    obtain ⟨t', h₁, h₂, hd⟩ := hnet.timely w τ ha
    exact ⟨t', h₁, h₂, w, hd, hc⟩

/-- A wire message is **alive from its send on**: (N-alive) of
[Design.md](../docs/Design.md) §7.1 for a message of Quantum Chorus, which
"never abandons a broadcast". -/
def AliveFromSend (sent : Wire → time → Prop) (w : Wire) (u : time) : Prop :=
  ∃ t, t ≤ u ∧ sent w t

/-- **The extension rule of §2.4**: every wire message is a range
`[a, s + 1)` whose slots the model has all sent by then, and when slot `s`
becomes due a range ending at `s` goes out. Successive ranges may repeat
slots. -/
def Extending (due : ℕ → time → Prop) (sent : Wire → time → Prop) : Prop :=
  (∀ w t, sent w t → ∃ a s, w = .range ⟨a, s + 1⟩ ∧
      ∀ s', a ≤ s' → s' ≤ s → ∃ t', t' ≤ t ∧ due s' t') ∧
  (∀ s t, due s t → ∃ a, a ≤ s ∧ sent (.range ⟨a, s + 1⟩) t)

/-- **The extension rule is an encoding**, with every range alive from its
send on. -/
theorem encodes_of_extending {gst Δ : time} {due : ℕ → time → Prop} {sent : Wire → time → Prop}
    (h : Extending due sent) : Encodes gst Δ due (AliveFromSend sent) where
  sound w u s ha hc := by
    obtain ⟨t, htu, hs⟩ := ha
    obtain ⟨a, s₀, rfl, hall⟩ := h.1 w t hs
    obtain ⟨t', ht', hdue⟩ := hall s hc.1 (Nat.lt_succ_iff.1 hc.2)
    exact ⟨t', le_trans ht' htu, hdue⟩
  covered s t τ hdue hτ := by
    obtain ⟨a, ha, hs⟩ := h.2 s t hdue
    exact ⟨.range ⟨a, s + 1⟩, ⟨ha, Nat.lt_succ_self s⟩, fun u hu _ => ⟨t, le_trans hτ hu, hs⟩⟩

/-- **The premises are jointly satisfiable**: with time `ℕ`, every slot due
at its own number, every sender's range starting at slot `0`, and every
wire message received at every instant it is alive, the extension rule and
the network hold together, at every `GST` and `Δ`. -/
theorem premises_satisfiable (gst Δ : ℕ) :
    ∃ (due : ℕ → ℕ → Prop) (sent delivered : Wire → ℕ → Prop),
      (∀ s, due s s) ∧ Extending due sent ∧ Network gst Δ (AliveFromSend sent) delivered := by
  refine ⟨fun s t => t = s, fun w t => w = .range ⟨0, t + 1⟩, AliveFromSend fun w t => w = .range ⟨0, t + 1⟩,
    fun _ => rfl, ⟨fun w t hw => ⟨0, t, hw, fun s' _ hs' => ⟨s', hs', rfl⟩⟩,
      fun s t hdue => ⟨0, Nat.zero_le s, by rw [hdue]⟩⟩,
    ⟨fun w t hd => ⟨t, le_rfl, hd⟩, fun w τ ha => ⟨max τ gst, le_rfl, Nat.le_add_right _ _,
      ha _ (le_max_left _ _) (Nat.le_add_right _ _)⟩⟩⟩

end Batching

/-! ## The pinned trust base -/

/--
info: 'Batching.batching' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Batching.batching

/--
info: 'Batching.encodes_of_extending' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Batching.encodes_of_extending

/--
info: 'Batching.premises_satisfiable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Batching.premises_satisfiable
