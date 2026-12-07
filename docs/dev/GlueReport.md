# Stage report: the glue and system safety (stage X1 of the fixed-schedule port)

Working note, not part of the audit surface. It records what stage X1 added,
how it follows the Cadence verification project's X1, the choices
[FixedSchedule.md](../FixedSchedule.md) §2.3 does not settle, and what is
left for X2 and X4.

## 1. What is new

| File | Content |
|---|---|
| [SlotInterfaces.lean](../../QuantumCadence/SlotInterfaces.lean) | `SlotConsensusSafety`: inputs `participate`, `propose`, `decline`; records `participating`, `declined`, `proposed`; outputs `finalized`, `halted`; `deadline_passed`; `tag`, `tag_frame`; monotonicity, effects, frames, initial values; `agreement`, `finalize_once`. No `abandon`, no hiding fields; every field first-order. |
| [QChorus/Compose.lean](../../QuantumCadence/QChorus/Compose.lean) | `QChorus.slotConsensusSafety th`, for every fallback consensus and every assignment `th : slot → QChorus.Theory …` of a configuration to each slot. |
| [Glue.lean](../../QuantumCadence/Glue.lean), [Glue/Proofs](../../QuantumCadence/Glue/Proofs), [Glue/Certify.lean](../../QuantumCadence/Glue/Certify.lean) | The glue of §2.3 over `OrchestratorSafety` and `SlotConsensusSafety`: `log_agreement`, `log_gapless`, `bounded_concurrency_interval`, seven invariants; `#veil_status Glue: 88/88 real`; three `sat trace`s. |
| [Glue/Log.lean](../../QuantumCadence/Glue/Log.lean) | `Glue.positional_log_safety` (logs as lists agree position by position), from `sorted_prefix_agreement`, ported from Cadence's `Composition.lean`. |
| [Composed/System.lean](../../QuantumCadence/Composed/System.lean) | The glue at `Gate.orchestratorSafety` and `QChorus.slotConsensusSafety` over Coda: `system_positional_log_safety`, `system_log_gapless`, `bounded_concurrency_state`, `bounded_concurrency_state_nat`; `exists_reachable`, `witness_reachable`. No contract hypothesis; the only hypothesis is reachability. |
| [scripts/locality.py](../../scripts/locality.py) | A table `CONTRACTS` of the three contract classes (inputs, observations, global observations, step, pure fields) and `SUBPROTOCOL_STATES` / `SUBPROTOCOL_STEPS` (`fb_st`, `os`, `sc_state`). `Glue.lean`: 7 actions, 0 findings. A new spike, `Bad_L1_SlotOtherInstance.lean`. CI runs the check on `Glue.lean`. |

## 2. How it follows Cadence's X1

Cadence's glue (`Cadence/Cadence.lean` at `origin/fixed-schedule-x1`) is
verified against its two contracts as class constraints, with abstract
state types held as glue state (`os`, `sc_state s`) and read through the
contracts' observables; the contracts' properties are never restated as
guards. The same here. Differences:

* **Proofs.** One file per action and `#gen_composition` (this project's
  layout), instead of Cadence's in-file sweep and `#gen_theorems`.
* **Fault pattern.** The quorum system's `is_byz`, shared by the gate,
  Quantum Chorus and Coda, instead of Cadence's `FaultModel`. So no
  transport between fault patterns is needed in the composition (Cadence's
  `castByz` and its hypothesis `hbyz` have no counterpart).
* **Handlers.** §2.3's rules: `on_halt` completes the slot at the gate when
  the instance has halted (Cadence: `on_finalize`, which also abandoned the
  instance and buffered the vector); `append` appends a finalization
  directly, opened or not (Cadence buffered it in `delivered` and appended
  only for opened slots). No `abandon`, no `resolved` or `delivered` rows.
* **No inclusion, hiding or availability fields.** §9 X1 lists none; Lemma 3
  (`lem:qv:censorship`) reaches the composed system in X2
  (`Composed.censorship`), not as a contract field.

## 3. Choices §2.3 does not settle

Each is the simplest choice consistent with §2.3; none affects a safety
claim, and each is named where X2 has to know it.

1. **One configuration of Quantum Chorus per slot.** The instance takes
   `th : slot → QChorus.Theory …`: each slot has its own proposers
   (`pnode`) and its own deadline `D` and times `D + Δ`, `D + 2Δ`.
   `Composed.Config` has `pnode`, `t_dead`, `t_path`, `t_adopt` per slot,
   and `goodRoot` shared.
2. **One fallback-consensus instance for all slots.** The fallback
   consensus is a class constraint of the Quantum Chorus model, one
   instance, so Coda's configuration — its leader schedule — is the same
   for every slot (`Composed.Config.leader`). Each slot's instance has its
   own Coda *state*. §2.5 lists "Coda's leader rotation" among what slot
   numbers keep; a rotation that depends on the slot is not expressible
   without making the fallback state per-slot data of the configuration.
   Safety does not depend on it (Coda's safety holds for every schedule);
   X2's constant `ℓ_fb` is per view window and does not either, as far as
   stated in §6.
3. **Who is a proposer, for the glue.** The glue reads an immutable
   relation `is_proposer i s` (Cadence's form); the instance's own
   proposers are its configuration's `pnode`. `on_open` calls `participate`
   for `¬ is_proposer i s`, `on_propose` calls `propose` for
   `is_proposer i s`. Quantum Chorus's `participate` requires that `i` is
   no proposer and `propose` that it is, so if the two disagree the
   instance accepts no input from the handler (no successor state): safety
   is unaffected, and X2 needs the configuration condition
   `is_proposer i s ↔ ∃ p, (c.slotCfg s).pnode p = i`.
4. **`propose` starts participation.** In Quantum Chorus a proposer
   participates only through `propose` (§2.2), so the contract's `propose`
   sets `participating` too (`propose_participates`), and its frames say it
   changes no other validator's participation
   (`propose_participating_frame`). In Cadence `participate` and `propose`
   were two separate inputs of one validator.
5. **The record of `propose`.** `proposed st i v` is "`i` is a proposer `p`
   of the slot and has sent a chunk under `v`" (`QChorus.Proposed`): only
   `propose` writes `msg_chunk`.
6. **Once-guards.** `on_open` and `on_propose`: `¬ participating i s`;
   `on_deadline`: `¬ declined i s`; `on_halt`: `¬ completed i s`; `append`:
   nothing appended for `s`. The append guard reads "every smaller slot is
   appended" directly (`∀ S0 < s, ∃ X, local_appended i S0 X`), without
   Cadence's materialised `resolved` row; every cell closed at once.
7. **`deadline_passed` is a global observation.** It has no validator
   index: for Quantum Chorus it is `t_dead ≤ now`, a reading of the clock.
   The locality check lists it in `CONTRACTS` as the one global
   observation, allowed in a handler like `now`.
8. **The tag.** The glue assumes the instance it holds for slot `s` is
   tagged `s` (`sc_tag_init`) and keeps it as an invariant (`sc_tagged`).
   No X1 claim uses it; it is what makes "the instance for `s`" a stated
   fact. `Composed.exists_reachable` discharges it.
9. **Clocks.** The gate and each instance keep their own clock `now`,
   advanced by their own internal steps. Safety needs no relation between
   them; X2 has to tie them to one clock ("one Quantum Chorus
   configuration per slot over one clock", the risk named in §9).
10. **`bounded_concurrency_state`** is stated with the gate's relation
    `behind` (generic slots), and with `s0 + B ≤ s` at `slot := ℕ` under
    `Gate.GateWidth B` (`bounded_concurrency_state_nat`).

## 4. Not in the contract, possibly wanted by X2

* **"A halted validator has finalized."** True of Quantum Chorus (`halt`
  finalizes if it has not), not a field of `SlotConsensusSafety` (§9 X1
  does not list it). `Composed.liveness` ("its meta-block is in every
  correct log, and it has halted in it") will need it or derive it from the
  instance. By CLAUDE.md, if the composition needs it, it becomes a field,
  proven for Quantum Chorus.
* **`deadline_passed` has no axiom.** Nothing in the contract says it is
  monotone or that `decline` is enabled once it holds; liveness of the
  decline rule is X2's, through the timed premises.

## 5. Findings

None. No premise was introduced; every new statement is a named `safety`,
`invariant` or theorem with its pin.

## 6. For X4

The index page rows and pins for `Composed.system_positional_log_safety`,
`Composed.system_log_gapless`, `Composed.bounded_concurrency_state`,
`Composed.witness_reachable` and `#veil_status Glue`; Design §2, §3.2
(the locality check's contract table now has three classes and two new
sub-protocol states, and one global observation), §4 (the slot consensus
contract); the explorer's `MODELS` and `explorerPage` for `Glue.lean`.
