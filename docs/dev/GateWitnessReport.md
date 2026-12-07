# Stage report: the gate's stall witness (witness stage W4)

Working note, not part of the audit surface. It records the run that
closes gap G6 of [ReadingAfterC4.md](ReadingAfterC4.md) ("the gate's
witness is the eager run"): what the run is, which premises and claims it
instantiates, what it shows that the eager run does not, what it still does
not exercise, and the rows the documentation stage needs.

## 1. What is new

| File | Content |
|---|---|
| [Gate/WitnessStall.lean](../../QuantumCadence/Gate/WitnessStall.lean) | The run `Gate.WitnessStall.run`; `premises_satisfiable`; the claims applied: `run_boundedness`, `run_totality`, `run_completion`, `run_recovery`; what the run exercises: `stall_blocks`, `stall_delays`, `slow_before_gst`, `laggard`; `recovery_applies`. |

No existing file changed. Every pin is `[propext, Classical.choice,
Quot.sound]`.

## 2. The run

**Configuration**: that of [Gate/Witness.lean](../../QuantumCadence/Gate/Witness.lean),
reused (`nsetW`, `thW`, `gateWidth`, `startTimes`, `startsMonotone`,
`genesisBeforeStart`, the initial state `st₀`): `Fin 4`, validator 3
Byzantine, passed explicitly with the `inferInstance` guard; time `ℕ`;
`B = 2`; slot `s` (model numbering) starts at `5s`; genesis `0`. The same
constants: `d = 1`, `Δ = 1`, `Λ = 9`, `start₀ = 0`, `τ = 5`
(`Δ + Λ = 10 = B·τ`). **GST = 12.** Validator 2 is the laggard.

**Timeline**: a 23-step prefix (`steps`, as data), then the eager run of
[EagerRun.lean](../../QuantumCadence/Gate/EagerRun.lean) from its block 3
on (`eager_step` reused; the prefix ends in its block-3 description,
`desc_three`).

| clock | what happens |
|---|---|
| 0 | validators 0, 1, 2 open slot 0 |
| 5 | 0 and 1 open slot 1; 2's opening is enabled and not taken |
| 10 | 2 opens slot 1 (5 late). Slot 2 starts: every correct validator has 2 = B opened, uncompleted slots, and the gate blocks slot 2 |
| 12 = GST | 0 and 1 complete slot 0, open slot 2 (2 late), complete slots 1 and 2. 2 completes nothing |
| 13 = GST + d | 2 completes slot 0, opens slot 2, completes slots 1 and 2 |
| 15, 20, … | slot `s ≥ 3`: everyone opens and completes it at its starting time (the eager blocks) |

The caller withholds every completion before GST. (R-fin) still holds:
slots 0–2 are completed by 13, before `GST + Λ = 21`.

## 3. What it instantiates

`premises_satisfiable` is the conjunction of every premise of the four
claims at this run: `GateWidth 2`, `1 ≤ 2`, the sign conditions,
`StartTimes 0 5`, `StartsMonotone`, `GenesisBeforeStart`, `Δ + Λ ≤ B • τ`,
`Sync run` ((L-eager), (S-clock)), (R-tot) at `d = 1`, (R-fin) at
`d = 1, Δ = 1, Λ = 9`. The relies are proven unconditionally, without
their antecedent (synchronized openings). The four proven theorems
(`Gate.boundedness`, `Gate.totality`, `Gate.completion`, `Gate.recovery`)
are applied to `run` with exactly these arguments.

## 4. What it exercises that the eager run does not

* **The gate blocks** (`stall_blocks`): at index 8, clock 10 = start of
  slot 2, every correct validator has opened slots 0 and 1, completed
  neither, has not opened slot 2, and `open_slot i 2` is not enabled
  because slot 0 is behind slot 2 (`thW.behind 0 2`) and not completed. The
  next step moves the clock to 12. Boundedness is tight here: slot 0 has
  `B − 1 = 1` opened slot above it.
* **The stall delays openings** (`stall_delays`): no correct validator
  has opened slot 2 by its starting time. Recovery does not cover slot 2
  (`recovery_applies`: its start 10 < GST + Λ = 21); it covers slots ≥ 5.
* **(L-eager)'s pre-GST clause** (`slow_before_gst`): at index 6 the
  laggard's opening of slot 1 is enabled and the clock moves 5 → 10
  without it, which is allowed because 10 ≤ GST. In the eager run the
  clock never moves while an opening is enabled.
* **The laggard** (`laggard`): at clock 12 validators 0 and 1 have
  completed slot 0 and opened slot 2, validator 2 has done neither and
  does not complete slot 0 by 12 (`¬ byTime 12`); at clock 13 it has.
  (R-tot)'s bound `max(c, GST) + d` is met with equality, and the
  openings of slot 2 (12 and 13) are not simultaneous, so `run_totality`
  is not trivially true at slot 2.
* **(R-fin) waits**: completions of slots 0–2 come at 12–13, after the
  openings, within `max(c, T_s + Λ)`.

## 5. What it still does not exercise

* Lag after the prefix: from slot 3 on the run is the eager run, so every
  slot ≥ 3 is opened and completed at its starting time by everyone, and
  Recovery's conclusion holds with no slack to measure.
* (R-tot) and (R-fin) with their antecedent in use: both are proven for
  every slot without it. Under the run premises and (R-tot) the antecedent
  always holds (that is Totality), so no admissible run can show it
  failing.
* A run reaching (R-fin)'s bound `T_s + Λ` exactly: the latest completion
  is at 13, the bound for slots 0–2 at 21.
* Any Byzantine behaviour: the gate has none to model (validator 3 takes
  no step).

## 6. Findings

None. The relies, as stated, are met by a non-eager run: before GST
(R-tot) measures from `max(c, GST)`, so completions withheld before GST
cost nothing as long as they come by `GST + d` after the first one, and
(R-fin)'s bound `max(GST, D_s) + Λ` leaves room for a stall of up to `Λ`
past GST. No premise or claim statement changed.

## 7. Rows for the index page (for the documentation stage)

| Declaration | Statement | Pin |
|---|---|---|
| `Gate.WitnessStall.premises_satisfiable` | Every premise of the gate's four timed claims, at `B = 2, d = 1, Δ = 1, Λ = 9, τ = 5`, holds in a run with a pre-GST stall, a blocking gate and a laggard. | `[propext, Classical.choice, Quot.sound]` |
| `Gate.WitnessStall.stall_blocks` | At slot 2's starting time every correct validator has B = 2 opened, uncompleted slots and `open_slot i 2` is disabled by the gate condition. | same |
| `Gate.WitnessStall.stall_delays` | No correct validator opens slot 2 by its starting time. | same |
| `Gate.WitnessStall.slow_before_gst` | Before GST the clock moves while a correct validator's opening is enabled. | same |
| `Gate.WitnessStall.laggard` | Validator 2 completes slot 0 and opens slot 2 at `GST + d`, after the others (at GST). | same |
| `Gate.WitnessStall.run_boundedness`, `run_totality`, `run_completion`, `run_recovery` | The four gate claims applied to the stall run. | same |
| `Gate.WitnessStall.recovery_applies` | Recovery's antecedent holds from slot 5 on; slot 2 starts before `GST + Λ`. | same |

G6 of [ReadingAfterC4.md](ReadingAfterC4.md) can be marked closed by this
run.

## 8. Build

Full library build (`scripts/container.sh build`, 2070 jobs): green, no
warning; ✅ 2883, ❌ 0, 💥 0, ⏱ 0, ♻ 554 (most modules replayed from the
volume). `scripts/links.py`: 0 broken.
