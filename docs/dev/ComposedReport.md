# Stage report: the composed timed claims (stage X2 of the fixed-schedule port)

Working note, not part of the audit surface. It records what stage X2
added, the one design choice the plan flagged as its risk (one clock for the
gate and every instance), the constants proven, where the statements differ
from [FixedSchedule.md](../FixedSchedule.md), and what X3 and X4 need.

## 1. What is new

| File | Content |
|---|---|
| [SlotInterfaces.lean](../../QuantumCadence/SlotInterfaces.lean) | `SlotConsensusSafety.halted_finalized` (first-order, in the safety fragment). `SlotConsensusTemporal` (`Admissible`, `deadline`, `d_tot`, `slot_totality`, `d_sync`, `ℓ_slot`, `slot_halting`), the caller conditions as definitions over the contract's observables (`NoEarlyStart`, `PunctualActivity`, `SyncParticipationWithin`), `SlotConsensus`, the join `slotConsensus_of_temporal` and its `_toSafety` `rfl` lemma. |
| [QChorus/Compose.lean](../../QuantumCadence/QChorus/Compose.lean) | `halted_finalized` from `safety [halted_holds_quorum]`. |
| [QChorus/SlotTemporal.lean](../../QuantumCadence/QChorus/SlotTemporal.lean) | `QChorus.contractRun`, `SlotRunPremises`, `SlotAdmissible`; `QChorus.slotConsensusTemporal` (from `QChorus.slot_totality` and `QChorus.slot_halting`), `QChorus.slotConsensusFull` built only through the join, `slotConsensusFull_toSafety`. |
| [Composed/Schedule.lean](../../QuantumCadence/Composed/Schedule.lean) | The glue's two kinds of part as components (`Glue.orchComponent`, `Glue.slotComponent`), the handlers (`Glue.IsHandler`, enumerated); the composed run `TSysRun`, `slotRun`; configuration `OnSchedule`, `ProposersAgree`, `RootAvailable`, `Configured`, `Lam`; premises `GEager`, `GDecline`, `OrchAdmissible`, `CodaBounded`, `SlotAdmissible`, `Premises`, `LInstantTimely`; claims `LivenessClaim`, `RecoveryClaim`, `CensorshipClaim`, `BoundedConcurrencyClaim`. Committed before any proof. |
| [Composed/Basic.lean](../../QuantumCadence/Composed/Basic.lean) | The run-level library: reachable-state facts at every index and their monotonicity, the one clock (`os_clock_le`, `start_le_of_opened`), (G-eager) as a bound (`geager_by`) and its uses (`participates_by`, `completes_by`, `appends_by`), the instances' runs, `scT` (the contract's timed level at the composed configuration) and `slot_admissible`; one fact of Quantum Chorus its model does not state (`chunk_participating`). |
| [Composed/Relies.lean](../../QuantumCadence/Composed/Relies.lean) | `Composed.caller_totality`, `Composed.caller_finalization`: the gate's (R-tot) and (R-fin) on its part of every composed run, from the contract fields `slot_totality` and `slot_halting`. |
| [Composed/Liveness.lean](../../QuantumCadence/Composed/Liveness.lean) | `Composed.liveness`, `Composed.recovery`. |
| [Composed/Concurrency.lean](../../QuantumCadence/Composed/Concurrency.lean) | `Composed.boundedConcurrency`. |
| [Composed/Censorship.lean](../../QuantumCadence/Composed/Censorship.lean) | `Composed.censorship`. |
| [Composed/Batching.lean](../../QuantumCadence/Composed/Batching.lean) | X5's deferred `Composed.decline_window`, `Composed.decline_votes_delivered` (`DeclineSent`). |
| [Composed/Blocks.lean](../../QuantumCadence/Composed/Blocks.lean) | X5's deferred `Composed.block_censorship` (`BlockCensorshipClaim`). |
| [Glue/Log.lean](../../QuantumCadence/Glue/Log.lean), [Composed/System.lean](../../QuantumCadence/Composed/System.lean) | `Glue.exists_log`, `Composed.system_exists_log`: a log exists at every reachable state (reading G3). |

Every pin is `[propext, Classical.choice, Quot.sound]`. No model file
changed.

## 2. One clock: the design

A composed run has one clock, the run's (`TSysRun`, a `TLRun` of the glue).
The gate and every instance of Quantum Chorus keep their own `now`; each
part is read as a run of its own contract, with the run's clock, and its
(S-clock) — part of its timing model — makes its `now` the run's clock.

* **The gate is read at every index** (the stutter lift of
  [PartProjection.lean](../../QuantumCadence/PartProjection.lean)):
  a step that does not move the gate is a gate stutter (`tick` to the same
  time). The gate's (S-clock) then makes the gate's `now` the run's clock at
  every index, and stops the run's clock at every starting time.
* **An instance is read at its own steps** (the plain projection of
  [Fairness.lean](../../QuantumCadence/Fairness.lean) with
  [Timed.lean](../../QuantumCadence/Timed.lean)'s entry clock). The stutter
  lift would read it at every index too (Quantum Chorus's `tick` to the same
  time is also a stutter), and then its (S-clock) would ask every started
  instance's `now` to follow the run's clock at every index: one step of the
  glue moves at most one instance, so no run with two started instances and
  a moving clock could meet it. Read at its own steps, an instance may lag
  while it does nothing; its (S-clock) asks that it has the run's clock
  whenever it steps (a `tick` to the current time first), and that the run's
  clock does not pass one of its three deadlines between two of its steps;
  its (L-eager) that the run's clock does not move past GST while one of its
  rules is enabled and it has not stepped. A started instance is stepped
  infinitely often (`Component.Projection.scheduled`; a `tick` to its own
  time is always enabled).
* **What ties the two**: `os_clock_le` (the gate's clock is never ahead of
  the run's) gives *no start before `D − Δ`* on the run's clock; an
  instance's state at index `m` was entered at a clock at most `clk m`
  (`slotRun_cover`), which gives the decline window's lower end.

The per-slot configuration (`OnSchedule`): slot `s`'s instance has
`D_s = start(s) + Δ`, `t_path = D_s + Δ`, `t_adopt = D_s + 2Δ`. The glue's
`is_proposer` agrees with the instances' `pnode` (`ProposersAgree`, as
[GlueReport.md](GlueReport.md) §3 item 3 asked). Coda's leader schedule is
shared by every slot (GlueReport §3 item 2); (L-rotation) at `k` is a
condition on it (`Configured.rotation`).

## 3. The constants proven

| | Proven | §3 |
|---|---|---|
| `d_tot` (contract field at Quantum Chorus) | `3Δ` | `3Δ` |
| `ℓ_slot` (contract field, tolerance `d`) | `2Δ + d + (4Δ + ℓ_fb)` | `2Δ + d + ℓ_Q` |
| tolerance of the composition | `d = 3Δ` | `d_tot = 3Δ` |
| `Λ` (`Composed.Lam`) | `9Δ + (9k + 5)Δ` | `9Δ + ℓ_fb`, `ℓ_fb = (9k + 5)Δ` |
| parameter assumption (Recovery, Censorship) | `Δ + Λ ≤ B·τ` | the same |

`Composed.liveness`: every slot in every correct log and halted in by
`T_s + Λ`, no parameter assumption. `Composed.recovery`: every slot with
`start(s) ≥ GST + Λ` opened and participated in by every correct validator
by `start(s)`. `Composed.censorship`, `Composed.block_censorship`: by
`T_s + Λ`.

## 4. Where the statements differ from FixedSchedule.md

* **F-X2-1, a configuration condition: a root passes the check
  (`RootAvailable`).** A correct proposer participates only through
  `propose`, which needs a root that passes the decode/re-encode check. If
  none does, a proposer that opens a slot before its deadline never
  participates and cannot decline (it has opened), so it is never active and
  Liveness fails. §5.2 lists "proposing at the opening" as a premise of
  censorship only; Liveness needs the proposer to come to participate too.
  X2 takes the configuration condition instead of a premise on runs, and
  derives proposing at the opening from (G-eager) (`participates_by`); so
  §5.2's row "Proposing at the opening" is a theorem, not a premise. A
  condition on the configuration, like `VectorsExist`, not about runs; the
  reading after C4 (G2) named it.
* **"A halted validator has finalized"** is a field of
  `SlotConsensusSafety` (`halted_finalized`), proven for Quantum Chorus;
  Liveness uses it through the contract. The glue model re-checks against
  the extended class (see the build section).
* **The decline is stated by its effect** ((G-decline) as in §5.2), as in
  the Cadence formalization; (G-eager) covers the other four handlers and
  `on_deadline` too.
* **(T-bounded) and (L-rotation) at `k` are named** (reading G5): the
  per-slot premise asks Coda's part to be admissible with (T-bounded)
  (`CodaBounded`), and (L-rotation) at `k` is `Configured.rotation`; the
  contract's `BoundedAdmissible` is reached through them (`slot_admissible`),
  not assumed.
* **(L-instant) only on timely slots** (reading G4): `LInstantTimely` asks
  a labelling of a slot's instance that meets (L-instant) only once the slot
  is timely (starts at or after GST and every correct validator participates
  by its start). The labelling may differ from the one of `SlotAdmissible`;
  both see the same states and clock, so (S-clock) carries over.
* **`SlotConsensusTemporal` has no `admissible_exists`.** Non-vacuity of
  the composed premises is X3's (`Composed.Witness.premises_satisfiable`);
  `FallbackConsensusTemporal` has none either.
* **`NoMaxOrder time`** is derived from `0 < Δ` (`noMaxOrder_of_pos`), not
  assumed.
* **Bounded concurrency** is stated, as the spec says, for instances a
  correct validator participates in and has not halted in, and for fallback
  inputs only in instances it participates in.

No premise on runs beyond §5 was needed. The premises of the composed claims
are exactly: (G-eager), (G-decline), the gate's (O-eager) and (S-clock), per
started slot (N-delivery), (L-eager), (S-clock), Coda's admissibility with
(T-bounded); for censorship (L-instant) on timely slots; the configuration
of `Configured` and `0 < Δ`, finitely many validators and proposers, a
correct supermajority (`ByzNodeSetHonestQuorum`), every view with a
successor.

## 5. The readings after C4 (G2–G5, W1)

| | Done |
|---|---|
| G2 | `OnSchedule` (`D_s = start(s) + Δ` and (S-config) per slot), `ProposersAgree`, `RootAvailable`, one clock (§2), all fields of `Configured`; each instantiable. `Composed.witnessConfig` (pnode `id`, `is_proposer` false) does not meet `ProposersAgree`; X3 builds its own. |
| G3 | `Glue.exists_log`, `Composed.system_exists_log`. |
| G4 | `LInstantTimely`. |
| G5 | `CodaBounded`, `Configured.rotation`. |
| W1 | FixedSchedule.md §3.1: F-C4-1, and the gate's (S-clock), sign conditions, `1 ≤ B`, `NoMaxOrder`. |

## 6. For X3

The witness instantiates `Configured` (with `τ > 0`: under (G-decline) a
run with infinitely many slots at one starting time declines infinitely many
slots by one time), `Premises` and `LInstantTimely` at one run. What the
one-clock design asks of the run's scheduler: the gate ticks the run's
clock and the run stops at every starting time and at every started slot's
three deadlines; a started instance ticks to the run's clock before each of
its steps and takes a step at each of its deadlines; every started instance
is stepped infinitely often; no clock move after GST while a rule of a
started instance, an opening or a handler is enabled.

## 7. For X4

Index rows and pins for `Composed.liveness`, `Composed.recovery`,
`Composed.censorship`, `Composed.boundedConcurrency`,
`Composed.caller_totality`, `Composed.caller_finalization`,
`Composed.decline_window`, `Composed.decline_votes_delivered`,
`Composed.block_censorship`, `Composed.system_exists_log`,
`QChorus.slotConsensusTemporal`, `QChorus.slotConsensusFull_toSafety`;
Design §4 (the slot consensus contract's temporal level and
`halted_finalized`), §7.1 (the composed premises of §4 above, F-X2-1);
Premises.md; Status (F-X2-1); FixedSchedule.md §5.2's row "Proposing at the
opening" (now a theorem under `RootAvailable`).
