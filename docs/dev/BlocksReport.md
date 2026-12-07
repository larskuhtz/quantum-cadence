# Stage report: batching, blocks and the certificate (stage X5 of the fixed-schedule port)

Working note, not part of the audit surface. It records what stage X5
added, where it differs from the Cadence verification project's X5, and
what is left for X2 and X4. The censorship part of X5
(`Composed/Blocks.lean`, `Composed.block_censorship`) needs X2's
`Composed.censorship` and is not here.

## 1. What is new

| File | Content |
|---|---|
| [Batching.lean](../../QuantumCadence/Batching.lean) | `Batching.batching`, `Batching.encodes_of_extending`, `Batching.premises_satisfiable`; the wire (`Wire`, `SlotRange`), `Encodes`, `Network`, `Received`, `AliveFromSend`, `Extending`. |
| [Composed/Batching.lean](../../QuantumCadence/Composed/Batching.lean) | `Glue.declined_step` (glue over any contracts), `Composed.run_declined_step`: the step that records a correct validator's decline of `s` is its own `on_deadline` for `s`, taken while it had not opened `s` and the instance's deadline had passed. |
| [Blocks.lean](../../QuantumCadence/Blocks.lean) | `Composed.IsBlock`, `Composed.blocks`, `Composed.isBlock_iff_fent`, `Composed.mem_blocks`; `Composed.system_positional_block_safety`, `Composed.block_number_agree`; the run forms over two indices `Composed.system_run_positional_log_safety`, `Composed.system_run_positional_block_safety`, `Composed.run_block_number_agree`; their glue-level forms for any filter (`Glue.positional_filter_safety`, `Glue.run_positional_log_safety`, `Glue.run_positional_filter_safety`, `Glue.filter_index_agree`). |
| [QChorus/Certificate.lean](../../QuantumCadence/QChorus/Certificate.lean) | Claims `FinalizedQuorumSoundClaim`, `HeldQuorumSoundClaim`, `HaltedCertificateClaim`; theorems `QChorus.finalized_quorum_sound`, `QChorus.held_quorum_sound`, `QChorus.halted_certificate`. |

Every pin is the standard trio or fewer (`Batching.*`: `[propext]`;
`Composed.isBlock_iff_fent`: none). No model file changed.

## 2. The batching lemma: how it differs from Cadence's

Cadence's lemma is stated over a network in which a wire message sent at
`t` is held by `max(t, GST) + Δ`, and the receiver's view is cumulative
("holds by `t`"). That does not match this project's network model.
(N-delivery) ([Design.md](../Design.md) §7.1) is the paper's sentence: for
every time `τ`, a message *alive* throughout `[τ, max(τ, GST) + Δ]` is
received during `[max(τ, GST), max(τ, GST) + Δ]`, and the model's premise
then says the recipient holds it or its receive action for it is disabled
at a state in that window. The window's lower end matters here: a
recipient that is not active yet does not keep the message, and is owed it
again in a later window (retransmission). A cumulative "held by" loses
exactly that.

So the lemma here is stated with arrival events and liveness of wire
messages:

* `Network`: a wire message alive throughout `[τ, max(τ, GST) + Δ]`
  arrives during `[max(τ, GST), max(τ, GST) + Δ]` (`timely`), and only
  what was alive arrives (`causal`);
* `Encodes`: a live wire message stands only for per-slot messages already
  sent (`sound`); and for every `τ` from a per-slot message's send on, one
  wire message covering it is alive throughout the window (`covered`);
* `batching`: a per-slot message arrives (`Received`) only after it is
  sent, and in every window `[max(τ, GST), max(τ, GST) + Δ]` for `τ` from
  its send on: the network shape of (N-delivery) for a message alive from
  its send on, which is (N-alive) for Quantum Chorus.

Whether the recipient keeps the message (holds it, or its receive action
is disabled) is the model's, and the same for a per-slot message however it
travelled; the lemma stops at arrival.

`encodes_of_extending` assumes, as the paper does of every message of
Algorithm 1, that a range once sent stays alive (`AliveFromSend`). An
implementation that stops retransmitting superseded ranges has to meet
`Encodes.covered` instead: each slot covered by one live wire message
through every window. A single range alive throughout a window is needed,
not a succession of ranges that together cover the window; that is what
(N-delivery) delivers. This is the place [FixedSchedule.md](../FixedSchedule.md)
§8 leaves below the model, now with the condition named.

## 3. Blocks

The contract `SlotConsensusSafety` has no `includes` field (X1: no hiding
fields), so Cadence's `IsBlock sc v := ∃ j P, sc.includes v j P` has no
counterpart. A block is defined at the composed system's meta-blocks,
`IsBlock x := ∃ p, x p ≠ none`, and `isBlock_iff_fent` says it is
`fent x p ≠ bot` at every slot's configuration (`Iff.rfl`), as §2.5 states.
The glue-level theorems are stated for any filter of the log, so they do
not depend on the definition. The run forms use the glue's
`local_appended.mono` and the two log invariants at their own indices, as
in Cadence.

## 4. The certificate

`finalized_quorum_sound` is stated with `f+1` (`greater_than_third`), the
weaker hypothesis; §7 says `f+1` are enough. Proof: a correct member exists
(`greater_than_third_one_honest`), it has finalized what it sent
(`finalized_msg_backed`), and `agreement`. `held_quorum_sound` reads it
from a correct holder (`rcv_finalized_backed`), and `halted_certificate`
combines it with `halted_holds_quorum`.

## 5. Deferred to X2, with the reason

`Composed.decline_window` (the decline of `s` is sent at a time in
`[D_s, max(GST, D_s)]`) and `Composed.decline_votes_delivered` (the
batching lemma at those declines). Both are timed statements about a
composed execution: the lower end needs the clock of `s`'s instance (whose
`deadline_passed` is `t_dead ≤ now` of the instance) tied to the
execution's clock, and the upper end needs (G-decline); both are X2's
timed composed setting (GlueReport.md §3, choice 9). The untimed core,
`Composed.run_declined_step`, is here; with X2's setting `decline_window`
follows from it as in Cadence (`run_declined_step` plus the decline row of
the premises), and `decline_votes_delivered` from `decline_window` and
`Batching.batching`, in the window form above: for every `τ ≥ t_decl`,
arrival in `[max(τ, GST), max(τ, GST) + Δ]`, so with `τ = t_decl ≤ max(GST, D_s)`
by `max(GST, D_s) + Δ`.

## 6. Findings

None. No premise was introduced, and no rule of FixedSchedule.md turned
out wrong. One reading to note for X4: §2.4's sentence "a receiver holds a
correct sender's per-slot message … within `Δ` of the later of that time
and GST" is the cumulative form; the lemma proves the window form of
(N-delivery), which implies it for a recipient that keeps the message.

## 7. For X4

Index page rows and pins for `Batching.batching`,
`Batching.encodes_of_extending`, `Composed.system_positional_block_safety`,
`Composed.block_number_agree`, the run forms, and
`QChorus.finalized_quorum_sound`; Design §8 (the row "Range messages" can
name `Encodes.covered` as the condition on retransmission); the guide's
claims box if blocks and the certificate are listed there.
