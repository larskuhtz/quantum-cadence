# Stage report: the stall witness (witness stage W1 of the fixed-schedule port)

Working note, not part of the audit surface. It records what stage W1
added: a run of the composed system with a stall before GST in which every
correct validator declines a slot, the premises and claims it instantiates,
what it exercises that the composed witness
([ComposedWitnessReport.md](ComposedWitnessReport.md)) does not, what it
still does not exercise, and the rows the documentation stage needs.

## 1. What is new

| File | Content |
|---|---|
| [Composed/WitnessStall.lean](../../QuantumCadence/Composed/WitnessStall.lean) | `Composed.Witness.Stall.premises_satisfiable`; `premisesS` (`Premises 1 srun`); `run_stall` (what the run exercises); the composed claims applied: `run_liveness`, `run_totality`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`; `recovery_appliesS` (Recovery's antecedent from slot 34). |
| [WitnessStall/Slot0.lean](../../QuantumCadence/Composed/WitnessStall/Slot0.lean) | Slot 0's trajectory at `scfg 0`, its clock a parameter: `dst k t`, `dlbl k`, `step_dslot`, `step_dtick`; no rule enabled before it or from step 72 on; no input to Coda. |
| [WitnessStall/Run.lean](../../QuantumCadence/Composed/WitnessStall/Run.lean) | The timeline; the clock `sclk`; slot 0's schedule (`Tick0`, `Step0`, `now0`, `loc0`), every slot's (`StepS`); the states `sgate`, `scS`, `sgs`; the labels `sclbl`, `qlblS`, `sglbl`. |
| [WitnessStall/Steps.lean](../../QuantumCadence/Composed/WitnessStall/Steps.lean) | `tr_on_deadline` (the glue's `on_deadline` by its effect); `sgate_tr`, `slot_trS`, `ssteps`; the run `srun`, GST `2`. |
| [WitnessStall/Orch.lean](../../QuantumCadence/Composed/WitnessStall/Orch.lean) | `orchAdmissibleS` (the gate's run `sgrun`: (O-eager), (S-clock)), `gEagerS`, `gDeclineS`. |
| [WitnessStall/Slots.lean](../../QuantumCadence/Composed/WitnessStall/Slots.lean) | `slotAdmissibleS`, `lInstantTimelyS`: every slot's labelled run `qrunS x`, slot 0's included, and its (N-delivery), (L-eager), (S-clock), fallback part, (L-instant). |

No existing file changed. The composed witness's configuration (`cW`,
`thG`, `configured`, `paramAssumption`), its slot trajectory
([Witness/Slot.lean](../../QuantumCadence/Composed/Witness/Slot.lean)), its
schedule of the regular slots (`StepOf`, `TickOf`, `nowOf`, `loc`, `scAt`)
and its generic lemmas ([Witness/Periodic.lean](../../QuantumCadence/Composed/Witness/Periodic.lean),
[Witness/Actions.lean](../../QuantumCadence/Composed/Witness/Actions.lean))
are reused as they are. Every pin is `[propext, Classical.choice,
Quot.sound]`.

## 2. The run

* **Configuration**: the composed witness's. `Fin 4` at the concrete
  quorum system `QChorus.Witness.nsetW` (`f = 1`, nobody Byzantine), passed
  as a local instance and checked by an `example`; validator 0 the one
  proposer of every slot; `Δ = τ = 1`; slot `s` starts at `s`,
  `D_s = s + 1`; `B = 33`, `k = 2`, `Λ = 32`, `Δ + Λ = B·τ`. **GST = 2.**
* **Clock**: `0` at index 0, `1` on indices 1–203, `t` on plateau `t ≥ 2`
  (indices `102t … 102t + 101`).
* **Index 0, clock 0 — the stall.** Every validator's opening of slot 0 is
  enabled (`stall_enabled`); the gate ticks to `1` instead.
* **Indices 1–101, clock 1 — the decline and the catch-up.** Slot 0's
  instance ticks to its deadline `1` (1); each validator's `on_deadline`
  declines slot 0 (2–5); the empty outcome: decline votes received, fast
  entries and path votes for `⊥`, the empty meta-block finalized on the
  fast path, `Finalized` messages received, every validator halts while it
  has only declined (6–73); the gate opens slot 0 at each validator
  (74–77); `on_propose` (78) and `on_open` (79–81) give the halted instance
  a late `propose` and `participate`; `on_halt` completes slot 0 (82–85);
  each validator appends the empty meta-block (86–89); ticks in place
  (90–101).
* **From index 102 on** the composed witness's run, index for index, with
  slot 0's state replaced by the declined trajectory's final state (its
  ticks at its deadlines 2, 3 and at the dovetail move only its clock).

**Why this shape.** The declined slot and the catch-up fit into one block
at clock 1 in front of the composed witness's plateau 1, so every index
from 102 on is that witness's and every regular slot reuses its
trajectory, schedule and lemmas unchanged; the new proof work is one
second trajectory (76 steps) and one block of special steps. The shape the
brief sketches first — slots beyond the gate's width declined behind a
stalled slot 1 — needs `B = 33` stalled slots, a different plateau layout
for the backlog (the gate opening and completing dozens of halted slots in
one plateau) and a case split on the stalled slots through every proof:
the same rules exercised at many times the size. GST = 2 rather than 1 so
that the declines (at `D_0 = 1`) are strictly before GST and the
messages sent then are owed delivery from `max(τ, GST) = 2 > τ`.

## 3. What it instantiates

* `premises_satisfiable`: the tuple of `Composed.Witness.premises_satisfiable`
  — `0 < Δ`, `0 < τ`, `Configured 33 1 0 1 2`, `Δ + Λ ≤ B·τ`,
  `Premises 1 r`, `LInstantTimely 1 r` — plus `0 < r.gst` and a correct
  validator's `on_deadline` at an index whose clock is before GST.
* Applied: `Composed.liveness`, `totality`, `recovery`, `censorship`,
  `block_censorship`, `boundedConcurrency`, `caller_totality`,
  `caller_finalization` (the brief's list: liveness, recovery, totality,
  censorship, boundedConcurrency). Recovery and censorship apply from slot
  `34 = GST + Λ` on (`recovery_appliesS`), so neither is vacuous.

## 4. What the run exercises that the composed witness does not

* **`on_deadline` fires**: four times, slot 0, at `D_0 = 1 < GST`
  (`lbl_decline`, `run_stall`); `tr_on_deadline` is the one glue handler
  the composed witness never took.
* **(G-decline) by its "declined" disjunct** for slot 0 (`gDeclineS`).
* **Halting while only declined, and the late `participate`/`propose`**:
  every validator halts in slot 0 having only declined, is then opened by
  the gate, and participates (the proposer proposes; its chunks are
  recorded by nobody, everybody having halted); `on_halt` completes a slot
  halted in while declined (`run_stall`).
* **An empty meta-block in every correct log**, and the logs' gaplessness
  across it (slot 1's `append` needs slot 0 appended).
* **GST > 0, a gate stall before it**: the gate's (O-eager) is met at the
  clock move `0 → 1` with slot 0's opening enabled, through its clause
  "the clock does not move past GST".
* **(N-delivery) measured from `max(τ, GST)` with `τ < GST`**: the messages
  of slots 0 and 1 sent at clock `1` are owed a delivery step in `[2, 3]`;
  it is each instance's tick in plateau 2 (`deliverS`).
* **(S-clock) at the declined slot's deadlines**: slot 0's instance steps at
  `D_0 = 1` (its tick at index 1, before which no rule is enabled) and at
  `2`, `3`.
* **A run whose clock is not the plateau index**: the parts' clocks are
  read at their own entry indices under a clock with a short first plateau
  and a long second one.

## 5. What it still does not exercise

* **A glue handler pending while the clock moves before GST.** At the two
  clock moves before or at GST (`0 → 1`, `1 → 2`) no handler of the glue
  and no rule of an instance is enabled; only the gate's opening is. So
  the "before GST" clauses of (G-eager) and (L-eager) hold here without
  being needed. A run that, say, leaves an `on_deadline` or an `append`
  pending across a clock move before GST would use them.
* **A stall over the gate's width**: no slot is held behind the gate
  (`behind`), no backlog of opened-and-halted slots is opened in one
  plateau, (G-decline) is used for one slot only.
* **(N-delivery) and (L-instant) by a delivery**: every message is still
  "delivered" at a step at which its recipient has halted (the disjunct
  "receipt disabled"); `VoteNotOwed`/`PathVoteNotOwed` are not used.
  (L-instant) is asked only of timely slots (from slot 2 on, starting at or
  after GST), where every message is sent at or after GST.
* **A mixed slot**: some correct validators decline and others participate;
  a validator that declines and participates before halting.
* **Coda receives no input**; the fallback part of every instance is
  admissible vacuously. Nobody is Byzantine.
* G-decline is met for slot 0 at clock 1 by both disjuncts eventually (the
  late opening is at clock `1 ≤ max(GST, D_0)` too); the proof picks the
  "declined" one, at index 6, before any opening. Before GST the premise
  does not force a decline: it is the run that declines.

## 6. Findings

None. Every premise of the composed claims holds as stated on a run with
GST > 0, a gate stall and declining correct validators; no premise was
added or changed, no statement weakened.

## 7. For the documentation stage

Index page rows (all pinned `[propext, Classical.choice, Quot.sound]` in
[Composed/WitnessStall.lean](../../QuantumCadence/Composed/WitnessStall.lean)):

| Declaration | Statement |
|---|---|
| `Composed.Witness.Stall.premises_satisfiable` | The composed premises (`Configured`, `Δ + Λ ≤ B·τ`, `Premises`, `LInstantTimely`, `0 < Δ`, `0 < τ`) hold jointly on a run with `0 < GST` in which a correct validator declines a slot through `on_deadline` before GST. |
| `Composed.Witness.Stall.run_stall` | On that run: slot 0's opening is enabled at its starting time and the clock passes it; every correct validator declines slot 0 through `on_deadline` at `D_0 < GST`, halts in it while only declined, appends the empty meta-block, and later opens and participates in it. |
| `Composed.Witness.Stall.run_liveness` | `Composed.liveness` applied: every slot, slot 0 included, in every correct log and halted in by `T_s + Λ`. |
| `Composed.Witness.Stall.run_totality` | `Composed.totality` applied. |
| `Composed.Witness.Stall.run_recovery` | `Composed.recovery` applied, from slot 34 (`= GST + Λ`) on. |
| `Composed.Witness.Stall.run_censorship` | `Composed.censorship` applied, from slot 34 on. |
| `Composed.Witness.Stall.run_block_censorship` | `Composed.block_censorship` applied, from slot 34 on. |
| `Composed.Witness.Stall.run_boundedConcurrency` | `Composed.boundedConcurrency` at every state of the run. |
| `Composed.Witness.Stall.run_callerTotality`, `run_callerFinalization` | The gate's caller conditions (R-tot), (R-fin) on its part of the run. |
| `Composed.Witness.Stall.recovery_appliesS` | Recovery's antecedent holds from slot 34 on. |

The root module does not import `QuantumCadence.Composed.WitnessStall`
(the library glob builds it). Status: the stall run of
[ComposedWitnessReport.md](ComposedWitnessReport.md) §5 (b) closed in the
shape of §2; the reading's G6 ("no laggard, no stall") closed in part (a
gate stall of one slot before GST). §5 above is the remaining list for
Premises.md and the guide's "What is not proven, and what was found".

## 8. Build

`scripts/container.sh build` (the library glob) green, no warning:
✅ 2883, ♻ 554, ❌ 0, 💥 0, ⏱ 0. `scripts/links.py`: no broken link. No
model file changed, so the locality check, the explorer and the guide are
unaffected; the new files make no solver call.
