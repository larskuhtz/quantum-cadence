# Stage report: the composed witness (stage X3 of the fixed-schedule port)

Working note, not part of the audit surface. It records what stage X3
added, how the run meets what the one-clock design asks of a scheduler
([ComposedReport.md](ComposedReport.md) §2, §6), what the run does and does
not exercise, the stretch goals, and what X4 needs.

## 1. What is new

| File | Content |
|---|---|
| [Composed/Witness.lean](../../QuantumCadence/Composed/Witness.lean) | `Composed.Witness.premises_satisfiable`; `configured` (`Configured 33 1 0 1 2`), `paramAssumption` (`Δ + Λ ≤ B·τ`, `33 ≤ 33`), `premises` (`Premises 1 run`); the composed claims applied: `run_liveness`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`; `recovery_applies` (Recovery's antecedent from slot 32 on). |
| [Witness/Periodic.lean](../../QuantumCadence/Composed/Witness/Periodic.lean) | Generic: `plateauRun`; aligned parts of the stutter lift (`partRun_at'_of_all`); parts read at their own steps (`cover_entry`, `idx_le_of_isSub`). |
| [Witness/Actions.lean](../../QuantumCadence/Composed/Witness/Actions.lean) | Generic: the glue's and the gate's actions by their effects (`tr_<action>`), and the guards of an enabled handler (`<action>_guards`). |
| [Witness/Slot.lean](../../QuantumCadence/Composed/Witness/Slot.lean) | One slot's Quantum Chorus over Coda, parametric in the slot `x` (`scfg x`) and its clock: `qst k t`, `step_slot`, `step_tick`, no rule enabled before or after the trajectory, no receipt after it. |
| [Witness/Run.lean](../../QuantumCadence/Composed/Witness/Run.lean) | The configuration `cW`, `thG`; the schedule (`TickOf`, `StepOf`, the dovetail `dv`, `nowOf`, `loc`); the states `gs`, `gate`, `scAt`; the labels `glbl`, `clbl`, `qlbl`. |
| [Witness/Steps.lean](../../QuantumCadence/Composed/Witness/Steps.lean) | `gate_tr`, `slot_tr`, `steps`; the run `run`. |
| [Witness/Orch.lean](../../QuantumCadence/Composed/Witness/Orch.lean) | `orchAdmissible`, `gEager`, `gDecline`. |
| [Witness/Slots.lean](../../QuantumCadence/Composed/Witness/Slots.lean) | `slotAdmissible`, `lInstantTimely`: every slot's labelled run `qrun x` and its (N-delivery), (L-eager), (S-clock), fallback part, (L-instant). |
| [Witness/Fallback.lean](../../QuantumCadence/Composed/Witness/Fallback.lean) | Stretch goal (a): `Composed.Witness.Fallback.premises_satisfiable`, `run_bounded_halting`. |

No existing file changed. Every pin is `[propext, Classical.choice,
Quot.sound]`.

## 2. The model

* **Configuration.** `Fin 4` at the concrete quorum system
  `QChorus.Witness.nsetW` (`Concrete.allCorrect 1`, `n = 3f + 1`, `f = 1`,
  nobody Byzantine), passed as a local instance and checked by an
  `example` to be the one in scope. Validator 0 is the one proposer of
  every slot (`ProposersAgree`); roots `Unit`, every root good
  (`RootAvailable`); time, slots, views `ℕ`. `Δ = τ = 1`, `start₀ = 0`,
  slot `s` starts at `s`, `D_s = s + 1`, `t_path = s + 2`, `t_adopt = s + 3`
  (`OnSchedule`). Coda's view 0 has no leader, validator 0 leads every later
  view: (L-rotation) at `k = 2`, `Λ = 9Δ + (9k + 5)Δ = 32`. The gate is
  `B = 33` slots wide, the least width with `Δ + Λ ≤ B·τ`.
* **The run.** GST `0`; each clock reading `t` is a plateau of 102 steps;
  the clock moves only at the last one, by the gate's `tick`. In plateau
  `t`: slots `t − 3`, `t − 2`, `t − 1` tick to `t` (each instance takes a
  step at each of its deadlines `D`, `D + Δ`, `D + 2Δ`); the dovetailed slot
  `dv t = (Nat.unpair t).1` ticks (if `dv t + 4 ≤ t`); the four validators
  open slot `t` at the gate; slot `t`'s instance ticks to `t` and runs the
  Quantum Chorus witness's fast path (84 steps: proposal, participation,
  chunks, votes, fast entries, path votes, speculation, fast finalization,
  `Finalized` messages, halting), the handlers giving `propose` and
  `participate`; each validator completes `t` at the gate and appends `X`.

## 3. What the one-clock design asks of the scheduler, met

[ComposedReport.md](ComposedReport.md) §6 lists it; each item and where it
is discharged:

| Asked | Met by |
|---|---|
| the gate ticks the run's clock; the run stops at every starting time | the clock is the gate's `now` (`grun_clock`); starting times are whole numbers and the clock moves by one |
| the run stops at every started slot's three deadlines | the clock moves by one; each instance takes a step at each deadline (`exists_step_before`, `qrun_clock`) |
| a started instance ticks to the run's clock before each of its steps | `nowOf_after_step`: after every step of an instance, its `now` is the plateau |
| every started instance is stepped infinitely often | the dovetail: slot `x` ticks at position 3 of every plateau `t ≥ x + 4` with `dv t = x`, infinitely many (`dv_infinite`, `sched`) |
| no clock move after GST while a rule, an opening or a handler is enabled | `qrun_eager` (the clock moves between two steps of an instance only before its trajectory or after it, where no rule is enabled), `grun_eager`, `gEager` |

The plain projection of an instance needs the instance **stepped forever**:
a run that only steps an instance while it has something to do is not one
whose part has a `Projection`. A scheduler that keeps ticking every
instance needs unboundedly many steps per clock reading, or a dovetail as
here. Not a defect of the premises (the stutter lift would read the instance
at every index, and then its (S-clock) would ask every instance to follow
the clock at every index, which no run with two started instances meets;
[ComposedReport.md](ComposedReport.md) §2), but a property of the one-clock
reading worth knowing: the composed witness's instances take infinitely
many idle `tick`s.

## 4. What the run exercises, and what it does not

* **Exercised**: every handler but `on_deadline`; the gate's openings at the
  starting times and completions at halting; the instances' own clocks
  lagging between their steps; Recovery's and censorship's antecedents
  (slots `≥ 32`), so `run_recovery`, `run_censorship` and
  `run_block_censorship` are not vacuous; bounded concurrency at every state.
* **Not exercised**:
  * **no decline**: every slot is opened before its deadline, so
    `on_deadline` never fires and (G-decline) holds by its "opened"
    disjunct (stretch goal (b), §5);
  * **GST is `0`**: nothing happens before GST; (L-eager), (G-eager),
    (O-eager) are met with the clock never moving while anything is enabled;
  * **Coda never receives an input**: the fallback part of every instance
    is admissible vacuously (`qrun_fallback`); stretch goal (a) gives the
    non-vacuous case on a single instance (§5);
  * **(N-delivery) and (L-instant)** are met at a step at which the
    recipient has halted (receipt disabled), at most `Δ` after the send,
    as in the Quantum Chorus witness;
  * **nobody is Byzantine**.

## 5. Stretch goals

* **(a) Done** — the reading's G1
  ([Witness/Fallback.lean](../../QuantumCadence/Composed/Witness/Fallback.lean)).
  On the fallback witness's run (System/Witness.lean: no root gathers
  `f + 1` votes, every correct validator inputs to Coda at `D + 2Δ`, Coda
  decides, every correct validator finalizes the empty meta-block through
  the fallback and halts), `FbBoundedAdmissible (Coda.TimedBoundedAdmissible
  1 2)` holds with its guard met (`fbBounded`, `fbBounded_nonvacuous`), every
  premise of `QChorus.bounded_halting` holds, and the theorem is applied
  (`run_bounded_halting`, bound 28 with `ℓ_fb = 23`; the run halts at 3).
  (T-bounded) holds there because GST is `0`; a run with a view entered
  before GST and Coda's input is still only Coda's own witness
  (`Coda.LatencyWitness`), not one under Quantum Chorus. The run is a single
  instance of Quantum Chorus over Coda, not the composed system.
* **(b) Open** — a composed run with a stall before GST in which correct
  validators decline. What it needs, on the structure of this witness:
  1. a second trajectory for a slot every correct validator declines: the
     empty outcome of `QChorus.WitnessDecline` (decline, `⊥` votes, empty
     fast entries and path votes, empty fast finalization, halting while
     declined), made parametric in the slot and the clock as
     [Slot.lean](../../QuantumCadence/Composed/Witness/Slot.lean) does for
     the fast path, with the late `participate`/`propose` after halting that
     the gate's catch-up gives it;
  2. a GST `> 0` and a stall: the clock passes the starting times of the
     first slots with no opening (allowed before GST by (O-eager) and
     (G-eager)), each correct validator declines those slots at their
     deadlines, and at GST the gate opens the backlog in one plateau
     (opened, participated in, completed at once, since each is already
     halted), so the first plateaus have their own layout;
  3. (N-delivery) and (L-instant) measured from `max(τ, GST)` for the
     messages sent before GST, (S-clock) at the declined slots' deadlines,
     and (G-decline) by its "declined" disjunct.
  The proof architecture carries over (closed-form states per slot kind,
  one step lemma per position, the instance's premises from the trajectory
  facts); the cost is a second trajectory and a case split on the stalled
  slots throughout `steps`, `gEager` and the instance premises, of the order
  of this stage's work again.

## 6. Findings

None. The premises of the composed claims are jointly satisfiable as X2
states them; no premise was added or changed, no statement weakened. The
observation of §3 (an instance stepped forever, by a dovetail) is a
property of the one-clock reading, not a conflict.

## 7. For X4

* The index page: rows and pins for `Composed.Witness.premises_satisfiable`
  and the applied claims (`run_liveness`, `run_recovery`, `run_censorship`,
  `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`,
  `run_callerFinalization`, `recovery_applies`), and for
  `Composed.Witness.Fallback.premises_satisfiable`,
  `Composed.Witness.Fallback.run_bounded_halting`; the root module importing
  `QuantumCadence.Composed.Witness` and
  `QuantumCadence.Composed.Witness.Fallback` (they are built by the library
  glob, not yet by `+QuantumCadence`).
* Status: the reading's G1 closed by (a); G2's "witness at a configuration
  where nobody can participate" superseded by this witness; the stall run
  (b) open with §5's list.
* Premises.md and the guide's "What is not proven, and what was found": the
  composed premises' joint satisfiability, what §4 lists as not exercised.

## 8. Build

`scripts/container.sh build` (the library glob) green, no warning: ✅ 2892,
♻ 545, ❌ 0, 💥 0, ⏱ 0. No model file changed, so the locality check, the
explorer and the guide are unaffected.
