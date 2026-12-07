import QuantumCadence.Run

/-! # The module contract: fallback consensus

This file states the interface between Quantum Chorus and its fallback
consensus as Lean type classes. The paper defines the primitive in Step 6 of
Section 4.1 (`sec:qv:description`): "Byzantine agreement with per-proposer
strong unanimity". Section 5.2 (`sec:coda:model`) restates it for Coda,
which implements it. The design of the classes is
[Design.md](../docs/Design.md) §4.

## The shape: two levels and a join

* **`TransitionSystemSafety`** — what every contract has because it *is* a
  transition system: initial states, internal steps, all transitions, an
  over-approximated set of reachable states, and the three closure facts.
* **`FallbackConsensusSafety`** — the *state-level* fragment: the
  primitive's operations, its records and output, how the operations change
  them, and the three safety properties (agreement, strong unanimity,
  obligation) for reachable states. Every field is first-order, because a
  Veil model consumes this class as a constraint (`instantiate`), and Veil
  hands every field to the solver.
* **`FallbackConsensusTemporal`** — the timed properties (termination,
  the two-delay decision of the leaderless view, and the decision within the
  latency constant `ℓ` in the runs admissible for the bound), stated over
  timed runs ([Run.lean](Run.lean)) of exactly the transition system the
  fragment fixes. This level is consumed in plain Lean only.
* **`FallbackConsensus`** — both together. An instance is built only by
  `fallbackConsensus_of_temporal`, as `{ safetyInstance, temporalInstance
  with }`, and `fallbackConsensus_of_temporal_toSafety` says that it hands
  back exactly the fragment that was proven.

## Conventions

* **Correctness is a parameter.** Every class takes the fault pattern
  `byz : party → Prop`; a party `p` is correct when `¬ byz p`. Every
  property speaks of correct parties only; what Byzantine parties input or
  output is unconstrained.
* **Inputs are transitions, outputs are observations.** The paper's input
  "`p` inputs `x`" is a relation `input st p x st'`: the consumer gives the
  input by moving to a state `st'` it relates to. Each input leaves a record
  in the state (`hasInput`, `stopped`). The paper's output "`p` outputs `x`"
  is a predicate `decided st p x` the consumer reads. All other transitions
  of an implementation are its internal steps (`step`).
* **Records and outputs only ever become true**, and internal steps do not
  change a correct party's input records: an input can only be given by the
  consumer.
* **Properties hold in every reachable state.** In particular they hold with
  any set of parties stopped, which is the paper's "Agreement, strong
  unanimity, and obligation hold even if some correct validators stop
  taking part in the primitive, possibly before inputting".
* **Meta-blocks are opaque.** `mb` is the type of meta-blocks and
  `ent x j` is the entry of meta-block `x` for proposer `j`, of type
  `entry`; `allsafe` is the special entry `ALLSAFE`, "the primitive's own
  way of outputting nothing for a proposer". The contract does not restrict
  what is input. -/

/-- **The transition-system skeleton.**

`step` is the module's *internal* (module-driven) transitions; `trans` is
any transition, internal steps and the consumer's inputs alike, and is what
runs are sequences of. `reachable` is an over-approximation: an
implementation supplies its true reachable set, a consumer needs only that
it is closed under `init` and `trans`. -/
class TransitionSystemSafety (state : Type) where
  /-- The module's initial states. -/
  init : state → Prop
  /-- Internal (module-driven) transitions. -/
  step : state → state → Prop
  /-- Any transition — internal steps and the consumer's inputs. -/
  trans : state → state → Prop
  /-- The over-approximated reachable states. -/
  reachable : state → Prop
  /-- Every internal step is a transition. -/
  step_trans : ∀ st st', step st st' → trans st st'
  /-- Every initial state is reachable. -/
  reachable_init : ∀ st, init st → reachable st
  /-- A transition from a reachable state reaches a reachable state. -/
  reachable_trans : ∀ st st', reachable st → trans st st' → reachable st'

/-- **The state-level fragment of the fallback consensus.** Parties
(`party`) input and decide meta-blocks (`mb`); a meta-block has one entry
(`entry`) per proposer (`proposer`). `byz p` says that party `p` is
Byzantine. -/
class FallbackConsensusSafety (party proposer entry mb state : Type)
    (byz : party → Prop) extends TransitionSystemSafety state where
  /-- `ent x j`: the entry of meta-block `x` for proposer `j`. -/
  ent : mb → proposer → entry
  /-- The entry `ALLSAFE`: "the primitive's own way of outputting nothing
      for a proposer". -/
  allsafe : entry

  /-- Input: party `p` inputs meta-block `x` ("**input** `a` to the fallback
      consensus", Algorithm 1, line 70 (`ln:qv:input`)). It also starts the
      primitive at `p`. -/
  input : state → party → mb → state → Prop
  /-- Input: party `p` stops taking part ("A correct validator may also stop
      taking part in Coda", Section 5.1 (`sec:coda:description`)). -/
  stop : state → party → state → Prop
  /-- Giving an input is a transition of the module. -/
  input_trans : ∀ st p x st', input st p x st' → trans st st'
  /-- Stopping is a transition of the module. -/
  stop_trans : ∀ st p st', stop st p st' → trans st st'

  /-- Input record: `p` has input `x`. -/
  hasInput : state → party → mb → Prop
  /-- Input record: `p` has stopped taking part. -/
  stopped : state → party → Prop
  /-- Output: `p` has output (decided) meta-block `x`. -/
  decided : state → party → mb → Prop

  /-- A decision, once made, stays. -/
  decided_mono : ∀ st st' p x, trans st st' → decided st p x → decided st' p x
  /-- An input record, once made, stays. -/
  hasInput_mono : ∀ st st' p x, trans st st' → hasInput st p x → hasInput st' p x
  /-- A stop record, once made, stays. -/
  stopped_mono : ∀ st st' p, trans st st' → stopped st p → stopped st' p

  /-- When `p` inputs `x`, the state records that `p` has input `x`. -/
  input_effect : ∀ st p x st', input st p x st' → hasInput st' p x
  /-- When `p` stops, the state records that `p` has stopped. -/
  stop_effect : ∀ st p st', stop st p st' → stopped st' p

  /-- An internal step does not change which meta-blocks a correct party has
      input. -/
  hasInput_step_frame : ∀ st st' p x, step st st' → ¬ byz p →
    (hasInput st' p x ↔ hasInput st p x)
  /-- An internal step does not change whether a correct party has
      stopped. -/
  stopped_step_frame : ∀ st st' p, step st st' → ¬ byz p →
    (stopped st' p ↔ stopped st p)
  /-- Stopping does not change which meta-blocks a correct party has
      input. -/
  hasInput_stop_frame : ∀ st q st' p x, stop st q st' → ¬ byz p →
    (hasInput st' p x ↔ hasInput st p x)
  /-- When `p` inputs `x`, the only input record that can appear for a
      correct party is that `p` has input `x`. -/
  hasInput_input_frame : ∀ st p x st' q y, input st p x st' → ¬ byz q →
    hasInput st' q y → hasInput st q y ∨ (q = p ∧ y = x)
  /-- Inputting a meta-block does not change whether a correct party has
      stopped. -/
  stopped_input_frame : ∀ st p x st' q, input st p x st' → ¬ byz q →
    (stopped st' q ↔ stopped st q)
  /-- When `p` stops, the only stop record that can appear for a correct
      party is `p`'s own. -/
  stopped_stop_frame : ∀ st p st' q, stop st p st' → ¬ byz q →
    stopped st' q → stopped st q ∨ q = p

  /-- Initially, no party has decided. -/
  init_decided : ∀ st p x, init st → ¬ decided st p x
  /-- Initially, no party has input. -/
  init_hasInput : ∀ st p x, init st → ¬ hasInput st p x
  /-- Initially, no party has stopped. -/
  init_stopped : ∀ st p, init st → ¬ stopped st p

  /-- **Agreement** — "No two correct validators output different
      meta-blocks." -/
  agreement : ∀ st, reachable st → ∀ p q x y, ¬ byz p → ¬ byz q →
    decided st p x → decided st q y → x = y
  /-- **Strong unanimity (per proposer)** — "If all correct validators that
      input a meta-block input the same value for proposer `j`, a root or
      `⊥`, then no correct validator outputs `ALLSAFE` for `j`." Stated over
      the inputs made so far: if every meta-block a correct party has input
      by now has the entry `v ≠ ALLSAFE` for `j`, then every meta-block a
      correct party has decided by now has an entry other than `ALLSAFE`
      for `j`. -/
  strong_unanimity : ∀ st, reachable st → ∀ j v, v ≠ allsafe →
    (∀ w x, ¬ byz w → hasInput st w x → ent x j = v) →
    ∀ p y, ¬ byz p → decided st p y → ent y j ≠ allsafe
  /-- **Obligation (per proposer)** — "If a correct validator outputs a value
      `v ≠ ALLSAFE` for proposer `j`, then some correct validator input `v`
      for `j`." The input has been made by the state of the decision. -/
  obligation : ∀ st, reachable st → ∀ p y j, ¬ byz p → decided st p y →
    ent y j ≠ allsafe →
    ∃ w x, ¬ byz w ∧ hasInput st w x ∧ ent x j = ent y j

/-- **Bounded decision** ([FixedSchedule.md](../docs/FixedSchedule.md) §6):
in a run admissible for the bound (`Adm`), if every correct party has input
by `t ≥ GST` and none has stopped by `t + ℓ`, every correct party has
decided by `t + ℓ`. `ℓ` is the fallback consensus's latency constant
`ℓ_fb`. The condition on stopping covers only the interval the bound
covers: in Quantum Chorus validators do stop (they halt). -/
def FallbackConsensusSafety.BoundedDecision {party proposer entry mb state time : Type}
    [TotalOrder time] [Add time] {byz : party → Prop}
    (S : FallbackConsensusSafety party proposer entry mb state byz)
    (Adm : TimedRun state time S.init S.trans → Prop) (ℓ : time) : Prop :=
  ∀ r, Adm r → ∀ t, TotalOrder.le r.gst t →
    (∀ p, ¬ byz p → r.byTime t (fun st => ∃ x, S.hasInput st p x)) →
    (∀ p, ¬ byz p → ∀ n, TotalOrder.le (r.clk n) (t + ℓ) → ¬ S.stopped (r.at' n) p) →
    ∀ p, ¬ byz p → r.byTime (t + ℓ) (fun st => ∃ y, S.decided st p y)

/-- **The temporal level of the fallback consensus**, over a safety instance
`S`, at the network delay bound `Δ`.

`Admissible` is the set of executions under which the timed properties are
promised. Each implementation defines it from its own premises (for Coda:
message delivery after GST, timers, no crashes after GST, eager rules,
leader rotation, over Coda's own actions). What the consumer must do — give
inputs, not stop — is not part of `Admissible`: it is written into each
property as an antecedent. -/
class FallbackConsensusTemporal (party proposer entry mb state time : Type)
    [TotalOrder time] [Add time] (byz : party → Prop) (Δ : time)
    [S : FallbackConsensusSafety party proposer entry mb state byz] where
  /-- The admissible timed runs, defined by the implementation. -/
  Admissible : TimedRun state time S.init S.trans → Prop

  /-- **Termination** — "If every correct validator inputs, every correct
      validator eventually outputs", in an admissible run, required "only
      when no correct validator stops taking part". -/
  termination : ∀ r : TimedRun state time S.init S.trans, Admissible r →
    (∀ p, ¬ byz p → ∃ n x, S.hasInput (r.at' n) p x) →
    (∀ p, ¬ byz p → ∀ n, ¬ S.stopped (r.at' n) p) →
    ∀ p, ¬ byz p → ∃ n x, S.decided (r.at' n) p x

  /-- **Two-delay decision when the inputs are unanimous** — "When all
      correct validators start Coda at the same time, after GST, with the
      same meta-block, this view decides within two message delays"
      (Section 5 (`sec:fallback-implementation`), the leaderless view), with
      the condition on stopping that the proof of Lemma 8 (`lem:qv:acc-f`)
      supplies. In an admissible run: if every correct party inputs the same
      meta-block `x` at time `t ≥ GST` (it has input `x` by `t`, and has
      input nothing at any earlier time), and no correct party has stopped
      by `t + Δ`, then every correct party has decided or stopped by
      `t + 2Δ`. -/
  unanimous_fast : ∀ r : TimedRun state time S.init S.trans, Admissible r →
    ∀ (x : mb) (t : time), TotalOrder.le r.gst t →
    (∀ p, ¬ byz p → r.byTime t (fun st => S.hasInput st p x)) →
    (∀ p, ¬ byz p → ∀ n y, ¬ TotalOrder.le t (r.clk n) → ¬ S.hasInput (r.at' n) p y) →
    (∀ p, ¬ byz p → ∀ n, TotalOrder.le (r.clk n) (t + Δ) → ¬ S.stopped (r.at' n) p) →
    ∀ p, ¬ byz p →
      r.byTime (t + Δ + Δ) (fun st => (∃ y, S.decided st p y) ∨ S.stopped st p)

  /-- **The latency constant** `ℓ_fb` ([FixedSchedule.md](../docs/FixedSchedule.md)
      §6): the bound on the decision after the last input. -/
  ℓ : time
  /-- The runs under which the bound is promised: admissible runs with what
      the bound needs beyond `Admissible` (for Coda: a named rotation window
      and (T-bounded)). A predicate of its own, so that `termination` and
      `unanimous_fast` keep `Admissible`. -/
  BoundedAdmissible : TimedRun state time S.init S.trans → Prop
  /-- A run admissible for the bound is admissible. -/
  boundedAdmissible_admissible : ∀ r, BoundedAdmissible r → Admissible r
  /-- **Bounded decision** — in a run admissible for the bound, if every
      correct party has input by `t ≥ GST` and none has stopped by `t + ℓ`,
      every correct party has decided by `t + ℓ`
      (`FallbackConsensusSafety.BoundedDecision`). -/
  bounded_decision : S.BoundedDecision BoundedAdmissible ℓ

/-- **The fallback consensus in full**: a safety fragment together with a
temporal level about it. -/
class FallbackConsensus (party proposer entry mb state time : Type)
    [TotalOrder time] [Add time] (byz : party → Prop) (Δ : time) extends
    FallbackConsensusSafety party proposer entry mb state byz,
    FallbackConsensusTemporal party proposer entry mb state time byz Δ

/-- **The join**: a proven safety fragment and a temporal level about it
give the full contract. Nothing is restated: the instance is
`{ safetyInstance, temporalInstance with }`. -/
@[implicit_reducible]
def fallbackConsensus_of_temporal {party proposer entry mb state time : Type}
    [TotalOrder time] [Add time] {byz : party → Prop} {Δ : time}
    (S : FallbackConsensusSafety party proposer entry mb state byz)
    (T : @FallbackConsensusTemporal party proposer entry mb state time _ _ byz Δ S) :
    FallbackConsensus party proposer entry mb state time byz Δ :=
  { S, T with }

/-- The join hands back exactly the safety fragment it was given. -/
theorem fallbackConsensus_of_temporal_toSafety {party proposer entry mb state time : Type}
    [TotalOrder time] [Add time] {byz : party → Prop} {Δ : time}
    (S : FallbackConsensusSafety party proposer entry mb state byz)
    (T : @FallbackConsensusTemporal party proposer entry mb state time _ _ byz Δ S) :
    (fallbackConsensus_of_temporal S T).toFallbackConsensusSafety = S := rfl
