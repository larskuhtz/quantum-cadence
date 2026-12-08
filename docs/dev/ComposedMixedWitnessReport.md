# Stage report: the mixed slot in the composed system (witness stage R2)

Working note, not part of the audit surface. It records what stage R2
added: a run of the whole composed system in which one slot is mixed (some
correct validators decline it, others participate, the slot ends through
Coda), the premises and claims it instantiates, what it exercises that the
earlier witnesses do not, what it still does not exercise, and the rows the
documentation stage needs. The secondary goal (a Byzantine validator that
sends, in a composed run) is not done; §6 says why and what it needs.

## 1. What is new

| File | Content |
|---|---|
| [Composed/WitnessMixed.lean](../../QuantumCadence/Composed/WitnessMixed.lean) | `Composed.Witness.Mixed.premises_satisfiable`; `premisesM` (`Premises 1 mrun`); what the run does: `run_participants`, `run_declines`, `run_mixed_votes`, `run_fallback_entries`, `run_late_openings`, `run_inputs`, `run_decided`, `run_halts_appends`; the composed claims applied: `run_liveness`, `run_totality`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization`; `recovery_appliesM` (Recovery's antecedent from slot 36). |
| [WitnessMixed/Coda.lean](../../QuantumCadence/Composed/WitnessMixed/Coda.lean) | Coda inside the mixed slot with four correct validators: the states `xc p`, one lemma per kind of Coda step, the labels `xcl`, the stutters `xstl` (`crash 0` before any receipt, `expire_timer 0 0` after validator 0's expiry), `xc_steps`. |
| [WitnessMixed/Slot0.lean](../../QuantumCadence/Composed/WitnessMixed/Slot0.lean) | The mixed slot's trajectory at `scfg 0`, its clock a parameter: `xst k t` (142 steps), one lemma per kind of step, `xlbl`, `step_xslot` under the clock guards `XOk`, `step_xtick`; no rule enabled before it or from step 142 on. |
| [WitnessMixed/Run.lean](../../QuantumCadence/Composed/WitnessMixed/Run.lean) | The clock `mclk`, the index maps `xm`/`sh` to and from the composed witness's run, slot 0's schedule (`Tick0`, `Traj0`, `now0`, `loc0`), every slot's (`StepM`); the states `mgate`, `scM`, `mgs`; the labels `mclbl`, `qlblM`, `mglbl`. |
| [WitnessMixed/Steps.lean](../../QuantumCadence/Composed/WitnessMixed/Steps.lean) | `mgate_tr`, `slot_trM`, `msteps`; the run `mrun`, GST `4`. |
| [WitnessMixed/Orch.lean](../../QuantumCadence/Composed/WitnessMixed/Orch.lean) | `orchAdmissibleM` (the gate's run `mgrun`: (O-eager), (S-clock)), `gEagerM`, `gDeclineM`. |
| [WitnessMixed/Slots.lean](../../QuantumCadence/Composed/WitnessMixed/Slots.lean) | Every slot's labelled run `qrunM x`: (S-clock), (L-eager), (N-delivery), (L-instant), the fallback part of slots `x ≠ 0`; `lInstantTimelyM`. |
| [WitnessMixed/Fallback.lean](../../QuantumCadence/Composed/WitnessMixed/Fallback.lean) | Coda's part of slot 0: the labelled Coda run `cR` over the stutter lift of slot 0's run, `cR_admissible` (`Coda.Admissible 1` with (L-rotation) at `k = 2`), `c_bounded` ((T-bounded)), `qrunM_fallback0` (`FbBoundedAdmissible (CodaBounded 1)`, non-vacuous: `slot0_input`); `slotAdmissibleM`. |

No existing file changed. The composed witness's configuration (`cW`,
`thG`, `configured`, `paramAssumption`, `rotation`), its regular slot
trajectory, its schedule of the regular slots (`StepOf`, `TickOf`, `nowOf`,
`loc`, `scAt`) and its generic lemmas are reused as they are, as is W1's
`tr_on_deadline` and the vectors `A`, `E0`, `E1`, `F0`, `Xb`, `Q3` of the
fallback witness. Every pin is `[propext, Classical.choice, Quot.sound]`.
The new modules make no solver call.

## 2. The run

* **Configuration**: the composed witness's. `Fin 4` at the concrete
  quorum system `QChorus.Witness.nsetW` (`f = 1`, nobody Byzantine), passed
  as a local instance and checked by `example : (inferInstance : …) =
  QChorus.Concrete.allCorrect 1 := rfl`; validator 0 the one proposer of
  every slot; `Δ = τ = 1`; slot `s` starts at `s`, `D_s = s + 1`;
  `B = 33`, `k = 2`, `Λ = 32`. **GST = 4.**
* **Clock**: `0` on indices 0–8, `1` on 9–203, `2` on 204–305, `3` on
  306–509, and the composed witness's plateau of index `n − 204` from 510
  on.
* **Block A (indices 0–101, clocks 0, 1).** The gate opens slot 0 at
  validators 0 and 3 only (0, 1); validator 0's `on_propose` (2) and
  validator 3's `on_open` (3); both receive the chunk and vote `E1` (4–7);
  the clock moves to 1 with the openings at 1 and 2 enabled (8, a stall
  before GST); slot 0 ticks to `D_0 = 1` (9); validators 1 and 2's
  `on_deadline`: they decline, voting `E0 = ⊥` (10, 11); the gate opens
  slot 0 at them (12, 13); their `on_open` (14, 15); vote receipts (16–27):
  validators 0, 1, 2 receive the votes of 0, 1, 2, validator 3 those of 1,
  2, 3 — each holds `2f = 2` votes `⊥` and one positive vote.
* **Indices 102–305 (clocks 1, 2)**: the composed witness's plateaus 1 and
  2 index for index, without the appends: slot 1's append waits for slot
  0's (the logs are gapless). Slot 0 ticks at 104 and 205.
* **Block C (indices 306–509, clock 3)**: slot 0 ticks to `D_0 + 2Δ = 3`
  (306); its steps 22–141 (307–426): every validator forms the fallback
  entry `⊥`, path-votes `F0`, receives the path votes of 0, 1, 2, accepts
  their entries, fixes the clean set `{0, 1, 2}`, adopts `⊥`, inputs `A` to
  Coda; Coda's view 0 (`VOTE1`, lock, `VOTE2`, accept, decide `A`); the
  view timers expire; every validator finalizes `Xb` through the fallback,
  receives three `Finalized` messages and halts, stopping Coda; each
  validator completes slot 0 at the gate (427–430) and appends `Xb` for
  slot 0, then `X` for slots 1 and 2 (431–442); ticks in place.
* **From index 510 on**: the composed witness's run at index `n − 204`,
  slot 0's instance in its final state (it ticks, at its deadline 3 and at
  the dovetail).

**Why this shape.** The gate opens slots in order (`open_slot` requires
every smaller slot opened), so the decliners' late opening of slot 0 must
come before the composed witness's plateau 1 opens slot 1: they participate
at clock 1, right after declining. Adoption needs `D_0 + 2Δ = 3`, so slot
0's fallback part needs a clock-3 block inserted before the composed
witness's plateau 3 (block C, 204 indices: from there on that run shifted
by 204); with the fallback entries in the same block (at clock 3, not at
`D_0 + Δ = 2`) one insertion suffices. GST = 4 puts Coda's view (entered at
clock 3) before GST, so (T-bounded) has an instance, and lets messages sent
before GST be owed delivery at clock 4, where slot 0 is stepped (plateau 4's
dovetail is slot 0: `Nat.unpair 4 = (0, 2)`). With four correct validators
a fallback slot needs two participants: one participant and three
decliners would give three `⊥` votes, a supermajority, and the fast path
for `⊥`.

## 3. What it instantiates

* `premises_satisfiable`: the tuple of `Composed.Witness.premises_satisfiable`
  — `0 < Δ`, `0 < τ`, `Configured 33 1 0 1 2`, `Δ + Λ ≤ B·τ`,
  `Premises 1 r`, `LInstantTimely 1 r` — plus a mixed slot `s`: a correct
  validator's `on_deadline` for `s`, a correct validator's `on_open` for `s`
  while it has not declined `s`, and every correct validator's input to
  Coda in `s`.
* `Premises` with the fallback part non-vacuous: slot 0's
  `FbBoundedAdmissible (CodaBounded 1)` holds through a real labelled Coda
  run (`cR`) meeting (N-delivery), (L-eager), (C-none), (T-punctual),
  (L-rotation) at `k = 2`, and (T-bounded).
* Applied: `Composed.liveness`, `totality`, `recovery`, `censorship`,
  `block_censorship`, `boundedConcurrency`, `caller_totality`,
  `caller_finalization`. Recovery and censorship apply from slot
  `36 = GST + Λ` on (`recovery_appliesM`).

## 4. What it exercises that the earlier witnesses do not

* **A mixed slot in the composed system** (FixedSchedule.md §4.3): declines
  through `on_deadline` and participations through `on_open`/`on_propose`
  in one slot; the participant holds `2f` `⊥` votes and one positive vote
  (`run_mixed_votes`); every validator's fallback entry `⊥`, no fast entry
  (`run_fallback_entries`); the decliners' participation after the gate's
  late opening (`run_late_openings`).
* **Coda receiving inputs inside the composed system**: every correct
  validator inputs, Coda decides (`run_inputs`, `run_decided`); the fallback
  part of `SlotAdmissible` holds non-vacuously; the only earlier
  non-vacuous instances were single instances of Quantum Chorus
  (Composed/Witness/Fallback.lean, QChorus/WitnessMixed*).
* **(T-bounded) with an instance in the composed system**: Coda's view is
  entered at clock 3, before GST 4; its timers expire at clock 3.
* **The pre-GST clause of (L-eager)** (by inspection; no lemma pins it):
  slot 0's `entry_fb_bot` is enabled for validator 0 from its clock 2 (its
  tick at index 205) and fires only at clock 3; the clock move 2 → 3 with a
  rule enabled is allowed by `r.clk (n+1) ≤ GST`. W1 noted this clause
  unused.
* **Appends held back by a slow slot**: slots 1 and 2 halt and complete at
  the gate at clocks 1 and 2 but are appended only at clock 3, after slot
  0's empty meta-block.
* **A run whose regular part is shifted**: the composed witness's parts are
  read through an index map (`xm`, `sh`) rather than index for index.

## 5. What it still does not exercise

* **Nobody is Byzantine** (§6).
* **The gate's width**: the decliners' gate is stalled before GST (as in
  W1), not held `behind` a slot 33 earlier; the late opening is at clock
  `1 = D_0`.
* **The fallback entry at `D + Δ`**: the entries are formed at clock 3; at
  clock 2 the rule is enabled but waits (allowed before GST).
* **A decliner that halts while only declined in a mixed slot**, a fallback
  entry for a root (`entry_fb_root`), adoption of a root, Coda's view
  changes and leader rotation (Coda decides in view 0).
* **(N-delivery) and (L-instant) by a delivery** for Quantum Chorus
  messages: every validator receives only three of the four votes, path
  votes and `Finalized` messages; the fourth is owed at clock 4, when the
  recipient has halted (the disjunct "receipt disabled"). (L-instant) is
  asked only of timely slots (from slot 4 on); slot 0 is not timely.
  Coda's messages, in contrast, are all held: Coda's receive actions stay
  enabled after a stop, so its (N-delivery) needs real receipts.
* **(G-eager)'s pre-GST clause**: no glue handler is enabled at a clock
  move before GST (the openings at 1 and 2 at index 8 are the gate's, used
  by (O-eager)'s clause).

## 6. The secondary goal: a Byzantine validator that sends

Not done. A composed run at `System.witnessQuorums` (validator 3
Byzantine) cannot reuse the composed witness's regular slots: their
trajectory has all four validators participate, and `participate`,
`propose` and the gate's `open_slot` require a correct actor. It needs:

1. a regular fast-path slot trajectory with three correct validators at the
   composed configuration (the analogue of
   [Witness/Slot.lean](../../QuantumCadence/Composed/Witness/Slot.lean),
   about 54 steps), with the correct validators also receiving a vote of
   validator 3 (`recv_vote i 3 e`, by the `is_byz` disjunct): the Byzantine
   validator that sends;
2. the composed witness's schedule, states, steps, gate part and slot parts
   re-done for three correct validators (the analogues of `Witness/Run`,
   `Steps`, `Orch`, `Slots`, about 1100 lines: positions, `nd`, the gate
   rows of validator 3, (N-delivery) owed to correct recipients only);
3. `premises_satisfiable` and the claims applied at `witnessQuorums`, with
   the `example … = System.witnessQuorums := rfl` guard.

The mixed slot of this stage would then fit at `witnessQuorums` with the
fallback witness's Coda column (`System.FallbackWitness.cst`, three
correct validators, `crash 3` as the stutter) and W2's trajectory
(`QChorus.WitnessMixed`, a Byzantine proposer's chunk), re-clocked as here.
No premise stands in the way; it is size.

## 7. Findings

None against the premises: every premise of the composed claims holds as
stated on a run with a mixed slot, Coda running inside it and GST 4; no
premise was added or changed, no statement weakened. Observations:

* With nobody Byzantine, the stutter steps of Coda's part (where Quantum
  Chorus moves and Coda does not) cannot be `crash` of a Byzantine
  validator as in the fallback witness; `crash 0` before any receipt (a
  correct validator, before GST, allowed by (C-none)) and a repeated
  `expire_timer 0 0` after the first serve. The model lets a timer expire
  any number of times (`expire_timer` has no guard), and (T-punctual) and
  (T-bounded) constrain only some expiry of a view entered; harmless, but
  worth knowing when reading Coda's labelled runs.
* The positions of slot 0's late openings are forced by the gate's
  in-order opening, not chosen: a validator cannot be opened for slot 1
  while slot 0 is unopened at it.

## 8. For the documentation stage

Index page rows (all pinned `[propext, Classical.choice, Quot.sound]` in
[Composed/WitnessMixed.lean](../../QuantumCadence/Composed/WitnessMixed.lean),
except `cR_admissible`, `slotAdmissibleM` in
[WitnessMixed/Fallback.lean](../../QuantumCadence/Composed/WitnessMixed/Fallback.lean)):

| Declaration | Statement |
|---|---|
| `Composed.Witness.Mixed.premises_satisfiable` | The composed premises (`Configured`, `Δ + Λ ≤ B·τ`, `Premises`, `LInstantTimely`, `0 < Δ`, `0 < τ`) hold jointly on a run with a mixed slot: a correct validator declines it through `on_deadline`, a correct validator that has not declined it participates through `on_open`, every correct validator inputs to Coda in it. |
| `Composed.Witness.Mixed.run_participants`, `run_declines`, `run_mixed_votes`, `run_fallback_entries`, `run_late_openings`, `run_inputs`, `run_decided`, `run_halts_appends` | On that run, slot 0: validators 0 and 3 open and participate at clock 0; validators 1 and 2, not opened, decline at `D_0 < GST`; validator 0 holds two `⊥` votes and one positive; every validator forms the fallback entry `⊥`, none a fast entry; the gate opens slot 0 at 1 and 2 late and they participate; every validator inputs `A` to Coda, Coda decides `A`; every validator halts and appends the empty meta-block. |
| `Composed.Witness.Mixed.run_liveness`, `run_totality`, `run_recovery`, `run_censorship`, `run_block_censorship`, `run_boundedConcurrency`, `run_callerTotality`, `run_callerFinalization` | The composed claims applied to the run (Recovery and censorship from slot 36). |
| `Composed.Witness.Mixed.cR_admissible`, `slotAdmissibleM` | Coda's part of the mixed slot is admissible (`Coda.Admissible 1`, (L-rotation) at `k = 2`) with (T-bounded), and every slot meets `SlotAdmissible`, slot 0 non-vacuously. |
| `Composed.Witness.Mixed.recovery_appliesM` | Recovery's antecedent holds from slot 36 on. |

The root module does not import `QuantumCadence.Composed.WitnessMixed`
(the library glob builds it). Status: the reading's G1 "mixed case" closed
in the composed system; [StallWitnessReport.md](StallWitnessReport.md) §5's
"a mixed slot" and "Coda receives no input" closed; §5 above is the
remaining list for Premises.md and the guide's "What is not proven, and
what was found"; §6 is open.

## 9. Build

`scripts/container.sh build` (the library glob) green, no warning:
✅ 2883, ♻ 554, ❌ 0, 💥 0, ⏱ 0 (the new modules make no solver call, so
the counts are the previous stages'). `scripts/links.py`: no broken link.
No model file changed, so the locality check, the explorer and the guide
are unaffected.
