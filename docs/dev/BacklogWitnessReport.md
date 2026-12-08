# Stage report: the backlog witness (witness stage R1 of the fixed-schedule port)

Working note, not part of the audit surface. It records what stage R1
added: a run of the composed system in which the gate stalls before GST
over its full width, so that slots beyond it are declined and opened in a
catch-up at GST; the premises and claims it instantiates; why it has this
shape; what it still does not exercise; and the rows the documentation
stage needs. It builds on the stall witness
([StallWitnessReport.md](StallWitnessReport.md), whose §5 lists what a
backlog run needs) and the composed witness
([ComposedWitnessReport.md](ComposedWitnessReport.md)).

## 1. What is new

| File | Content |
|---|---|
| [Composed/WitnessBacklog.lean](../../QuantumCadence/Composed/WitnessBacklog.lean) | `Composed.Witness.Backlog.premises_satisfiable`; `premisesB` (`Premises 1 brun`); the exhibits `width_blocks`, `run_stalled`, `run_declined`, `declined_before_gst`, `declined_empty`, `run_catch_up`; the composed claims applied: `run_liveness`, `run_totality`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`; `recovery_appliesB` (Recovery's antecedent from slot 68). |
| [WitnessBacklog/Trajectories.lean](../../QuantumCadence/Composed/WitnessBacklog/Trajectories.lean) | `step_late`: the composed witness's fast path (`qst`) resumed after its step 63 is a transition at every clock reading; `step_dslotX`, `drule_disabled_startX`, `drule_disabled_endX`: the stall witness's declined trajectory (`dst`) at every slot `x`, not only slot 0. |
| [WitnessBacklog/Run.lean](../../QuantumCadence/Composed/WitnessBacklog/Run.lean) | The timeline; the clock `bclk` (irreducible, read through `bclk_pre`/`bclk_mid`/`bclk_reg`); the schedule of the stalled and declined slots (`TickSp`, `TrajSp`, `StepS`, `nowSp`, `locSt`, `locDc`); the states `bgate`, `scB`, `bgs`; the labels `bclbl`, `qlblB`, `bglbl`. |
| [WitnessBacklog/Steps.lean](../../QuantumCadence/Composed/WitnessBacklog/Steps.lean) | `bgate_tr`, `slot_trB`, `steps_pre`/`steps_mid`/`steps_reg`, `bsteps`; the run `brun`, GST `36`. |
| [WitnessBacklog/Orch.lean](../../QuantumCadence/Composed/WitnessBacklog/Orch.lean) | `orchAdmissibleB` (the gate's run `bgrun`: (O-eager), (S-clock)), `gEagerB`, `gDeclineB`. |
| [WitnessBacklog/Slots.lean](../../QuantumCadence/Composed/WitnessBacklog/Slots.lean) | `slotAdmissibleB`, `lInstantTimelyB`: every slot's labelled run `qrunB x` and its (N-delivery), (L-eager), (S-clock), fallback part, (L-instant). |

No existing file changed. The composed witness's configuration (`cW`,
`thG`, `configured`, `paramAssumption`), its slot trajectory, its schedule
of the regular slots (`StepOf`, `TickOf`, `nowOf`, `loc`, `scAt`,
`slot_tr`, `exists_step_before`) and its generic lemmas are reused; so are
the stall witness's declined trajectory (`dst`, `dlbl`) and
`tr_on_deadline`. Every pin is `[propext, Classical.choice, Quot.sound]`.

## 2. The run

* **Configuration**: the composed witness's. `Fin 4` at the concrete
  quorum system `QChorus.Witness.nsetW` (`f = 1`, nobody Byzantine), passed
  as a local instance and checked by an `example`; validator 0 the one
  proposer of every slot; `Δ = τ = 1`; slot `s` starts at `s`,
  `D_s = s + 1`; `B = 33`, `k = 2`, `Λ = 32`, `Δ + Λ = B·τ`. **GST = 36.**
* **Indices**: blocks of 102. The clock reads `b` on block `b ≤ 35`, `36`
  on blocks 36–69, `b − 34` on block `b ≥ 69`.
* **Blocks 0–32, clocks 0–32 — the stalled slots.** Block `y`: slot `y` is
  opened by every validator at its starting time (positions 4–7), its
  instance ticks to `y` (8) and runs the composed witness's fast path up to
  its step 63 (9–72: proposal and participation through the handlers,
  chunks, votes, fast entries, path votes, speculation, fast finalization
  of `X` with every `Finalized` message sent); every validator appends `X`
  (97–100). Positions 0–2 tick the slots whose deadline the clock reaches.
  No `Finalized` message is received before GST: nobody halts, nobody
  completes.
* **Block 33, clock 33 — the gate blocks.** Slot 33 starts; every
  validator has 33 opened, uncompleted slots in which it participates and
  has not halted, and slot 0 is behind slot 33 (`0 + 33 ≤ 33`): the
  opening is disabled (`width_blocks`).
* **Blocks 34–36, clocks 34–36 — the declines.** Block `s + 1` for
  `s ∈ {33, 34, 35}`: each validator's `on_deadline` declines `s` (4–7),
  the instance runs the declined trajectory's empty outcome (8–75: decline
  votes, fast path for `⊥`, `Finalized`, every validator halts having only
  declined), each validator appends the empty meta-block (97–100). Slots 33
  and 34 are declined at `34`, `35 < GST`; slot 35 at `36 = GST`.
* **Blocks 37–69, clock 36 — the catch-up.** Block `37 + y`: the stalled
  slot `y` ticks to 36 (0), every validator receives the `Finalized`
  messages and halts (1–20), and completes `y` (21–24). In blocks 37–39 the
  slot `s = y + 33` is then no longer held: each validator opens it
  (25–28), the halted declined instance gets its late `propose` (29) and
  `participate`s (30–32), each validator completes it (33–36).
* **From block 70 on** the composed witness's run at index `n − 3468`
  (its plateau `t ≥ 36` in block `t + 34`): slot `t` is opened at its
  starting time and finalized on the fast path within it; the stalled and
  declined slots only tick (at their remaining deadlines 37, 38 and at the
  dovetail).

## 3. Why this shape

**`B = 33`, `τ = 1`, not a small `B`.** The configuration facts force
`B·τ ≥ Δ + Λ = 33Δ` (`Λ = 9Δ + (9k + 5)Δ` with `k ≥ 2`, since Coda's first
view has no leader). A small `B` therefore needs `τ ≥ 33/B` time units per
slot, i.e. new slot configurations (`D_s = sτ + 1`), a new instance
trajectory parametric in them, a new schedule of the regular slots and new
proofs of (S-clock) and (N-delivery) for it: every file of the composed
witness redone. At `τ = 1` everything of the composed witness is reused,
and the 33 stalled slots cost nothing extra, because the stalled
trajectory, its schedule and every proof about it are parametric in the
slot (`locSt y n`, `TickSp y n`, `TrajSp y n`). The only price is size of
indices (literals up to 7140), which shows in one place: unification
unfolding the clock on such literals, hence `bclk` irreducible.

**The stall is the network, not the caller.** The stalled slots finalize
on the fast path before GST and stop just short of halting: the
`Finalized` messages, sent before GST, are owed delivery only from
`max(τ, GST) = 36` on ((N-delivery)), and the run delivers them exactly
then. So "some opened slot cannot complete" is a consequence of message
delay before GST, which the premises allow, rather than of a handler left
pending; and the 33 open instances reach `run_boundedConcurrency`'s bound.
The resumed steps (receipts of `Finalized`, `halt`) read no deadline, so
the composed witness's trajectory is reused as it is (`step_late`). While
interrupted the instance ticks at its deadlines; rules may be enabled then
(none is checked), and (L-eager) allows the clock to move because it moves
only up to GST: the interrupted instance's next step is its catch-up tick
at clock 36.

**Shifting the composed witness's run.** The catch-up needs 33 blocks at
clock 36 before the composed witness's plateau 36 can start (opening slot
36 needs slot 3 completed). Rather than aligning indices (W1's choice),
the composed witness's run is shifted by 34 blocks; a regular slot's state
is `scAt (n − 3468) y`, so its lemmas apply at the shifted index unchanged.

**GST = 36 and three declines.** Slot `s ≥ 33` waits for slot `s − 33`,
which completes only at GST, so every slot from 33 to GST − 1 is declined;
slot GST − 1 has its deadline at GST. GST = 36 is the least GST with two
declines strictly before it (slots 33, 34); slot 35 is declined at GST.

## 4. What it instantiates

* `premises_satisfiable`: the tuple of `Composed.Witness.premises_satisfiable`
  and `Composed.Witness.Stall.premises_satisfiable` — `0 < Δ`, `0 < τ`,
  `Configured 33 1 0 1 2`, `Δ + Λ ≤ B·τ`, `Premises 1 r`,
  `LInstantTimely 1 r` — plus, before GST, an index at a slot's starting
  time at which every correct validator has opened every smaller slot and
  still cannot open it, and two different slots declined by every correct
  validator through `on_deadline`.
* Applied: `Composed.liveness`, `totality`, `recovery`, `censorship`,
  `block_censorship`, `boundedConcurrency`, `caller_totality`,
  `caller_finalization`. Recovery and censorship apply from slot
  `68 = GST + Λ` on (`recovery_appliesB`), so neither is vacuous.
* The exhibits: `width_blocks` (the width blocks slot 33 at its starting
  time; 33 open instances, the bound of bounded concurrency; slot 33 not
  opened by its deadline), `run_stalled` (each stalled slot opened at its
  start, finalized and appended then, neither halted in nor completed
  before GST, both at GST), `run_declined` and `declined_before_gst`
  (`on_deadline` at `D_s` with the slot unopened, for slots 33–35, two of
  them before GST; halted while only declined with the empty meta-block
  finalized), `declined_empty` (every correct log holds the empty
  meta-block for them, appended at `D_s`, before the slot is opened),
  `run_catch_up` (each opened by a step at clock GST, halted then; later
  participated in and completed at GST).

## 5. What the run exercises that the earlier witnesses do not

* **The gate's width blocking** an opening at a starting time, in the
  composed system (the gate alone: `Gate.WitnessStall`), and
  `run_boundedConcurrency` at its bound: 33 open instances.
* **(G-decline) for several slots** by its "declined" disjunct, one of
  them at `D_s = GST`.
* **A backlog opened in one clock reading**: 33 completions and three
  late openings at GST, each with its late `propose`/`participate` into a
  halted instance, before the next slot can open.
* **(N-delivery) with a delivery that is a receipt**: the stalled slots'
  `Finalized` messages, sent before GST, are received at GST (the "held"
  disjunct is what holds at the receipt; the premise is still discharged at
  the step after the last halt, by the "receipt disabled" disjunct).
* **(L-eager) with an interrupted instance**: the clock moves between two
  steps of an instance in the middle of its trajectory, before GST. The
  proof discharges (L-eager) there by its clause "the clock moves at most
  up to GST", without deciding whether a rule is enabled at the
  interrupted state.
* **Halting at GST** rather than within the slot's own clock reading:
  `run_liveness` meets `T_s + Λ` for the stalled slots through the
  catch-up.

## 6. What it still does not exercise

* **A glue handler pending while the clock moves before GST.** The
  stalled slots' completions are never enabled before GST (nobody halts),
  and every other handler fires in the clock reading it becomes enabled
  in, so (G-eager)'s "before GST" clause is still not needed. (L-eager)'s
  is used by the proof (§5), but that it is needed — a rule of the
  interrupted instance actually enabled while the clock moves — is not
  established.
* **A mixed slot**, Byzantine validators, Coda receiving an input in the
  composed system: as in [StallWitnessReport.md](StallWitnessReport.md) §5.
* **(L-instant) by a delivery before a vote**: every message of a timely
  slot is delivered at a step at which its recipient has halted, as in the
  composed witness.
* **A stall that is not the network's**: an instance that cannot finalize
  before GST (and so needs Coda) is not built; the stalled slots finalize
  on the fast path and only their halting waits for GST.

## 7. Findings

None. Every premise of the composed claims holds as stated on a run with a
stall over the gate's full width before GST, several declined slots and a
catch-up at GST; no premise was added or changed, no statement weakened.

## 8. For the documentation stage

Index page rows (all pinned `[propext, Classical.choice, Quot.sound]` in
[Composed/WitnessBacklog.lean](../../QuantumCadence/Composed/WitnessBacklog.lean)):

| Declaration | Statement |
|---|---|
| `Composed.Witness.Backlog.premises_satisfiable` | The composed premises (`Configured`, `Δ + Λ ≤ B·τ`, `Premises`, `LInstantTimely`, `0 < Δ`, `0 < τ`) hold jointly on a run in which, before GST, the gate's width blocks an opening at a slot's starting time and two different slots are declined through `on_deadline` by every correct validator. |
| `Composed.Witness.Backlog.width_blocks` | At slot 33's starting time, before GST, every correct validator has 33 = `B` opened, uncompleted slots in which it participates and has not halted; slot 0 is behind slot 33; the opening of slot 33 is disabled, and slot 33 is not opened by its deadline. |
| `Composed.Witness.Backlog.run_stalled` | Each of slots 0–32 is opened at its starting time and finalized and appended then; no correct validator halts in it or completes it before GST; all do at GST. |
| `Composed.Witness.Backlog.run_declined` | Each of slots 33–35 is declined by every correct validator through `on_deadline` at its deadline `D_s ≤ GST`, unopened; every correct validator then halts in it having only declined, with the empty meta-block finalized, still unopened. |
| `Composed.Witness.Backlog.declined_before_gst` | Slots 33 and 34 have their deadlines before GST. |
| `Composed.Witness.Backlog.declined_empty` | Whatever a correct validator appends for slots 33–35 is the empty meta-block; every correct validator appends it at the slot's deadline, before opening the slot. |
| `Composed.Witness.Backlog.run_catch_up` | Every correct validator opens each of slots 33–35 by a step at clock GST, halted in it; later at GST it participates in it and has completed it. |
| `Composed.Witness.Backlog.run_liveness` | `Composed.liveness` applied: every slot, the stalled and declined ones included, in every correct log and halted in by `T_s + Λ`. |
| `Composed.Witness.Backlog.run_totality` | `Composed.totality` applied. |
| `Composed.Witness.Backlog.run_recovery` | `Composed.recovery` applied, from slot 68 (`= GST + Λ`) on. |
| `Composed.Witness.Backlog.run_censorship` | `Composed.censorship` applied, from slot 68 on. |
| `Composed.Witness.Backlog.run_block_censorship` | `Composed.block_censorship` applied, from slot 68 on. |
| `Composed.Witness.Backlog.run_boundedConcurrency` | `Composed.boundedConcurrency` at every state of the run (reached with equality at slot 33's starting time). |
| `Composed.Witness.Backlog.run_callerTotality`, `run_callerFinalization` | The gate's caller conditions (R-tot), (R-fin) on its part of the run. |
| `Composed.Witness.Backlog.recovery_appliesB` | Recovery's antecedent holds from slot 68 on. |

The root module does not import `QuantumCadence.Composed.WitnessBacklog`
(the library glob builds it). Status: the backlog run of
[StallWitnessReport.md](StallWitnessReport.md) §5 ("a stall over the
gate's width") closed; the reading's G6 ("no laggard, no stall") closed
further (a stall over the width, in the composed system). §6 above is the
remaining list for Premises.md and the guide's "What is not proven, and
what was found".

## 9. Build

`scripts/container.sh build` (the library glob) green, no warning:
✅ 2883, ♻ 554, ❌ 0, 💥 0, ⏱ 0 (the new files make no solver call).
`scripts/links.py`: no broken link. No model file changed, so the locality
check, the explorer and the guide are unaffected.

Build cost: [WitnessBacklog/Orch.lean](../../QuantumCadence/Composed/WitnessBacklog/Orch.lean)
takes about four and a half minutes on 5 cores, the other new files under
half a minute each. Orch needs `maxHeartbeats 4000000`: the kernel's check
of `bgrun_contract` (the gate's run is the gate's part of the composed
run) reads the clock through the runs' structures. The clock and the two
label functions are `@[irreducible]`: with indices up to 7140, unification
that unfolds them evaluates comparisons such as `102·x + 3774 < 3774` by
peeling successors and exceeds the recursion limit; they are read through
their lemmas (`bclk_pre`, `bclk_mid`, `bclk_reg`) and by `unfold` in
proofs.
