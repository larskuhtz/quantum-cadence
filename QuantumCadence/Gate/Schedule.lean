import QuantumCadence.Gate.Actions
import QuantumCadence.Timed
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-! # Gate.Schedule — the gate's timing model, and its timed claims stated

This file states, apart from any proof, **what is assumed of a timed run**
of the gate ([Gate.lean](../Gate.lean)) and **what is claimed of it**: every
premise and every claim is a named `Prop`, so none can become a hypothesis
because a proof needs it. The proofs are [Boundedness.lean](Boundedness.lean),
[Induction.lean](Induction.lean) and [EagerRun.lean](EagerRun.lean);
[Witness.lean](Witness.lean) meets every premise at once.

`grep -nE '^(def|structure|abbrev|noncomputable def) ' QuantumCadence/Gate/Schedule.lean`
prints the whole list.

## What is assumed of the configuration

* **Slots are numbers** (`natSlotOrder`): `slot := ℕ`, where `s : ℕ` is the
  slot `s + 1`.
* **The gate is `B` slots wide** (`GateWidth`): the model's `behind s' s` is
  `s' + B ≤ s`. The claims that induct on the slot number take `1 ≤ B`, the
  rule's range of its one parameter.
* **The starting times** do not decrease with the slot number
  (`StartsMonotone`); for Recovery they are `τ ≥ 0` apart from slot 1's
  (`StartTimes`).
* **The run does not begin after slot 1 starts** (`GenesisBeforeStart`).
* **Time** is linearly ordered with an ordered addition, and has no last
  instant (`NoMaxOrder`): without a later time (L-eager) forces nothing,
  since a run could rest at the last instant forever with an opening
  enabled. The two consensus models get the same from `0 < Δ` (Design §7.1).
* **The constants** `d`, `Δ` and `Λ` are parameters of the claims, none
  negative. For Recovery, the one parameter assumption `Δ + Λ ≤ B • τ`.

## What is assumed of a run

* **The rule action and the receptions** (`IsRule`, `IsReception`), written
  out as enumerations: `open_slot` is the gate's one rule action, and the
  gate has no reception. `complete_slot` is the caller's input, governed by
  the caller's conditions; `tick` by (S-clock).
* **(L-eager)** `LEager`: the clock does not move past GST while the
  opening of a correct validator is enabled — the form of the consensus
  models' (L-eager) (Design §7.1). Before GST nothing is promised: a correct
  validator may be crashed.
* **(S-clock)** `SClock`: the run's clock is the model's `now`, and it
  stops at every slot's starting time.

`Sync` is the two together, and `Admissible` is the orchestrator contract's
reading of it. The gate has no message, so nothing is assumed of a
network: the only channel between validators is the caller.

## What is assumed of the caller

The two rely conditions of [SlotInterfaces.lean](../SlotInterfaces.lean),
(R-tot) `OrchestratorSafety.CallerTotality` and (R-fin)
`OrchestratorSafety.CallerFinalization`, over the contract's own
observables. They are antecedents of the claims, not part of `Admissible`.

## What this file does not do

Prove anything about the protocol. Its theorems are about its own
definitions: (R-fin) written with `max` (`callerFinalization_iff`), the
τ-spaced starting times being monotone (`StartTimes.monotone`), and the
label classes having actors. -/

open QuantumCadence
open scoped QuantumCadence.Timed

/-! ## (R-fin) over a linear order -/

namespace OrchestratorSafety

section
variable {time : Type} [LinearOrder time]

/-- Over a linear order, the later of two times is their `max`. -/
theorem isLater_iff {a b u : time} : IsLater a b u ↔ u = max a b :=
  gstLub_iff

end

section
variable {validator slot state time : Type} {ord : TotalOrder slot} [LinearOrder time]
  [Add time] {byz : validator → Prop}

/-- **(R-fin) with `max`**: over a linearly ordered time, a correct
validator that has opened `s` at index `n` has completed it by
`max (clk n) (max GST (start_time s + Δ) + Λ)`. -/
theorem callerFinalization_iff (S : OrchestratorSafety validator slot state time byz)
    (r : TimedRun state time S.init S.trans) (d Δ Λ : time) :
    S.CallerFinalization r d Δ Λ ↔
      ∀ s, S.OpeningsSyncWithin r s d →
        ∀ n i, ¬ byz i → S.opened (r.at' n) i s →
          r.byTime (max (r.clk n) (max r.gst (S.start_time s + Δ) + Λ))
            (fun st => S.completed st i s) := by
  constructor
  · intro h s hs n i hi hop
    obtain ⟨T, u, hT, hu, hb⟩ := h s hs n i hi hop
    rw [isLater_iff.1 hT] at hu
    rwa [isLater_iff.1 hu] at hb
  · intro h s hs n i hi hop
    exact ⟨_, _, isLater_iff.2 rfl, isLater_iff.2 rfl, h s hs n i hi hop⟩

end

end OrchestratorSafety

namespace Gate

/-! ## The label classes -/

section Labels

variable {node nodeset slot time : Type}

/-- **The rule actions** (the eager class): the one action a correct
validator takes "at the first time at which all three hold", `open_slot`.
Written out; an action not listed here is not a rule action. -/
def IsRule : Gate.Label node nodeset slot time → Prop
  | .open_slot .. => True
  | _ => False

/-- **The receptions**: none. The gate has no message; written out as an
enumeration, so that an action added to the model is in neither class
until someone puts it there. -/
def IsReception : Gate.Label node nodeset slot time → Prop
  | _ => False

/-- The validator whose action a label is, if any: the first parameter of
every handler. The environment's `tick` belongs to no validator. -/
def Label.actor : Gate.Label node nodeset slot time → Option node
  | .tick _ => none
  | .open_slot i _ => some i
  | .complete_slot i _ => some i

/-- Every rule action is some validator's. -/
theorem IsRule.actor_isSome {l : Gate.Label node nodeset slot time} (h : IsRule l) :
    ∃ i, l.actor = some i := by
  cases l <;> simp_all [IsRule, Label.actor]

/-- No label is both a rule action and a reception. -/
theorem not_isRule_and_isReception (l : Gate.Label node nodeset slot time) :
    ¬ (IsRule l ∧ IsReception l) := by
  cases l <;> simp [IsRule, IsReception]

end Labels

/-! ## Every rule action disables itself -/

section FiresOnce

open Classical

variable {node nodeset slot time : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited time]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]

variable (node nodeset slot time) in
/-- **Every rule action disables itself** (CLAUDE.md, "Every rule action
disables itself"): after a step of a rule action (`IsRule`), the same
action, with the same parameters, is not enabled. `open_slot i s` opens `s`
at most once. Without it (L-eager) would hold the clock still forever after
an opening, and no run could satisfy both (L-eager) and an unbounded clock.
A statement about the model's transitions, for every state, reachable or
not. -/
def EagerFiresOnceClaim : Prop :=
  ∀ (th : Gate.Theory node nodeset slot time)
    (st st' : Gate.State (Gate.FieldAbstractType node nodeset slot time))
    (l : Gate.Label node nodeset slot time),
    IsRule l → (Gate.relationalTransitionSystem node nodeset slot time).tr th st l st' →
      ¬ Enabled (Gate.relationalTransitionSystem node nodeset slot time) th st' l

end FiresOnce

/-! ## Slots are numbers -/

/-- **Slots are numbers**, `ℕ` with its order: `s : ℕ` is the slot `s + 1`,
so the model's least slot is the first slot, and "the slot `B` below" is
`- B`. -/
@[implicit_reducible]
def natSlotOrder : TotalOrder ℕ := QuantumCadence.totalOrderOfLinearOrder ℕ

attribute [local instance] natSlotOrder

/-! ## The configuration -/

section Configuration

variable {node nodeset time : Type}

/-- **The gate is `B` slots wide**: the model's gate relation `behind s' s`
is `s' + B ≤ s`, so a validator opens `s` only once it has completed every
slot up to `s − B`. The model assumes nothing about the relation; this
fixes it to the reading its declaration names. -/
def GateWidth (B : ℕ) (th : Gate.Theory node nodeset ℕ time) : Prop :=
  ∀ s' s, th.behind s' s = true ↔ s' + B ≤ s

/-- **The slots' starting times are `τ` apart from slot 1's**: the model's
`start_time s` is `start₀ + s • τ`. -/
def StartTimes [AddMonoid time] (start₀ τ : time) (th : Gate.Theory node nodeset ℕ time) : Prop :=
  ∀ s, th.start_time s = start₀ + s • τ

/-- **The starting times do not decrease with the slot number.** Weaker
than `StartTimes`, which gives it when `0 ≤ τ` (`StartTimes.monotone`). -/
def StartsMonotone [LE time] (th : Gate.Theory node nodeset ℕ time) : Prop :=
  ∀ s s', s ≤ s' → th.start_time s ≤ th.start_time s'

/-- **The run does not begin after slot 1 starts**: the configured genesis
time, which the clock reads initially, is at most slot 1's starting time. A
run that began later would begin with a backlog of overdue slots that no
premise about GST accounts for. -/
def GenesisBeforeStart [LE time] (th : Gate.Theory node nodeset ℕ time) : Prop :=
  th.genesis_time ≤ th.start_time 0

/-- **The starting times are unbounded**: whatever the time, some slot has
not started before it. No claim takes it; it makes the clock of the run
that opens every slot at its starting time unbounded
([EagerRun.lean](EagerRun.lean)). -/
def StartsUnbounded [LE time] (th : Gate.Theory node nodeset ℕ time) : Prop :=
  ∀ t, ∃ s, t ≤ th.start_time s

/-- τ-spaced starting times with `0 ≤ τ` do not decrease. -/
theorem StartTimes.monotone [LinearOrder time] [AddCommMonoid time] [IsOrderedAddMonoid time]
    {start₀ τ : time} {th : Gate.Theory node nodeset ℕ time}
    (h : StartTimes start₀ τ th) (hτ : 0 ≤ τ) : StartsMonotone th := by
  intro s s' hle
  rw [h s, h s']
  exact add_le_add_right (nsmul_le_nsmul_left hτ hle) _

end Configuration

/-! ## Timed runs of the gate -/

section Runs

open Classical

variable {node nodeset : Type} [Inhabited node] [Inhabited nodeset] [nset : ByzNodeSet node nodeset]
  {time : Type} [LinearOrder time] [Inhabited time]

/-- A state of the gate with numbered slots. -/
abbrev GState (node nodeset time : Type) :=
  Gate.State (Gate.FieldAbstractType node nodeset ℕ time)

/-- A label of the gate with numbered slots. -/
abbrev GLabel (node nodeset time : Type) :=
  Gate.Label node nodeset ℕ time

/-- A labelled **timed** run of the gate with numbered slots
([Timed.lean](../Timed.lean)): states, the action that fired at each step,
a clock reading at each step, and the run's GST. -/
abbrev TGateRun (th : Gate.Theory node nodeset ℕ time) :=
  TLRun (Gate.relationalTransitionSystem node nodeset ℕ time) th time

/-- The orchestrator contract's fragment at the gate with numbered slots
and a linearly ordered time: `Gate.orchestratorSafety th`
([Compose.lean](Compose.lean)), under this file's instances. -/
noncomputable abbrev gateSafety (th : Gate.Theory node nodeset ℕ time) :
    OrchestratorSafety node ℕ (GState node nodeset time) time (fun n => nset.is_byz n) :=
  orchestratorSafety th

variable {th : Gate.Theory node nodeset ℕ time}

/-- The run as a run of the orchestrator contract at the gate's fragment
(`gateSafety th`): its states and clock, the labels forgotten. The caller's
conditions and the claims' conclusions are read on it in the contract's own
vocabulary. -/
noncomputable def contractRun (r : TGateRun th) :
    TimedRun (GState node nodeset time) time (gateSafety th).init (gateSafety th).trans :=
  r.toTimedRun _ _ ⟨r.holds, r.starts⟩ (fun n => ⟨r.lbl n, r.steps n⟩)

/-- **The local conditions of the rule for opening `s`** at validator `i`:
`i` has opened every smaller slot, and it has completed every slot behind
`s`. Both read `i`'s own state only. The rule's first condition, that `s`
has started, is the clock's. -/
def GateOpen (th : Gate.Theory node nodeset ℕ time) (st : GState node nodeset time) (i : node)
    (s : ℕ) : Prop :=
  (∀ s', s' < s → Opened st i s') ∧ ∀ s', th.behind s' s = true → Completed st i s'

/-! ### The premises -/

/-- **(L-eager)** — a correct validator opens a slot "at the first time at
which all three hold" (the rule, [Gate.lean](../Gate.lean)); "Local
computation is instantaneous" (Section 3 (`sec:model`)); and "all correct
validators are continuously online from GST onward" (Section 3
(`sec:model`)).

At a step from which the opening of a correct validator (`IsRule`) is
enabled, for some slot, the clock does not move to a time after GST: before
GST it may advance up to GST, and from GST on it stands still until no
opening of a correct validator is enabled. Before GST nothing else is
promised, since a correct validator may be crashed. The premise is
satisfiable only because every opening disables itself
(`EagerFiresOnceClaim`). The form of the consensus models' (L-eager)
(Design §7.1). -/
def LEager (r : TGateRun th) : Prop :=
  ∀ n, (∃ i l, ¬ nset.is_byz i ∧ IsRule l ∧ l.actor = some i ∧
      Enabled (Gate.relationalTransitionSystem node nodeset ℕ time) th (r.at' n) l) →
    r.clk n < r.clk (n + 1) → r.clk (n + 1) ≤ r.gst

/-- **(S-clock)** — "validators have synchronized clocks" (Section 3
(`sec:model`)), and the rule's first condition, "the time is at least the
slot's starting time": the run's clock is the model's `now`, and no `tick`
jumps over a slot's starting time. The form of Quantum Chorus's (S-clock),
which stops the clock at the slot's three deadlines (Design §7.1). -/
structure SClock (r : TGateRun th) : Prop where
  /-- One clock: the run's clock is the model's `now`.
  `OrchestratorTemporal.clock_agrees` asks it of every admissible run. -/
  clock_is_now : ∀ n, r.clk n = Clock (r.at' n)
  /-- The clock stops at each starting time. -/
  stops_at_starts : ∀ n s, r.clk n < th.start_time s → r.clk (n + 1) ≤ th.start_time s

/-- **The whole of what is assumed of a run**: (L-eager) and (S-clock). -/
def Sync (r : TGateRun th) : Prop :=
  LEager r ∧ SClock r

/-- **`OrchestratorTemporal.Admissible`**, as the gate defines it: the run
is the contract's reading (`contractRun`) of a labelled timed run of the
gate that satisfies the claims' run premises, `Sync`. The labels are the
witness of how the run was scheduled, which a `TimedRun` does not
carry. -/
def Admissible (th : Gate.Theory node nodeset ℕ time)
    (r : TimedRun (GState node nodeset time) time (gateSafety th).init (gateSafety th).trans) :
    Prop :=
  ∃ r' : TGateRun th, contractRun r' = r ∧ Sync r'

end Runs

/-! ## The targets, stated

Four `Prop`-valued definitions besides `EagerFiresOnceClaim`, asserted
nowhere. Each conclusion is read at the gate's fragment (`gateSafety th`) in
the contract's vocabulary: Boundedness is `OrchestratorTemporal.boundedness`
at `bound := B`, Totality is `OrchestratorWithTotality.totality` at `d`, and
Recovery's conclusion is `OrchestratorTemporal.recovery`'s at
`recovery_time := Λ` ([Temporal.lean](Temporal.lean) instantiates the
three). Completion on the schedule is stronger than any field of the
contract and stays a theorem of its own. -/

section Claims

open Classical

variable {node nodeset : Type} [Inhabited node] [Inhabited nodeset] [nset : ByzNodeSet node nodeset]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time]

/-- **`B`-Boundedness, the target.** With a gate `B` slots wide: at every
reachable state, an opened, uncompleted slot of a correct validator has
fewer than `B` opened slots above it. Section 6 (`sec:conductor`) expects of
the Conductor that "the number of open slots would stay bounded at all
times". A state property: it holds of the gate alone, with no run premise
and no caller condition. Proven in [Boundedness.lean](Boundedness.lean)
(`Gate.boundedness`). -/
def BoundednessClaim (B : ℕ) (th : Gate.Theory node nodeset ℕ time) : Prop :=
  GateWidth B th →
  ∀ st, (gateSafety th).reachable st → ∀ i s, ¬ nset.is_byz i →
    Opened st i s → ¬ Completed st i s →
    ¬ ∃ g : Fin B → ℕ, Function.Injective g ∧ ∀ k, Opened st i (g k) ∧ s ≤ g k ∧ s ≠ g k

/-- **`d`-synchronized openings, the target.** Section 6 (`sec:conductor`)
expects that "correct validators would open each slot within a constant
time of one another after GST". Over an ordered time without a last
instant, with a gate `B ≥ 1` slots wide and `0 ≤ d`, in a run that meets
(L-eager) and (S-clock), if the caller's completions are total ((R-tot) at
`d`): for every slot, once a correct validator has opened it at clock `c`,
every correct validator opens it by `max(c, GST) + d`. Proven in
[Induction.lean](Induction.lean) (`Gate.totality`), by induction on the slot
number. -/
def TotalityClaim [IsOrderedAddMonoid time] [NoMaxOrder time] (B : ℕ) (d : time)
    (th : Gate.Theory node nodeset ℕ time) : Prop :=
  GateWidth B th → 1 ≤ B → 0 ≤ d →
  ∀ r : TGateRun th, Sync r →
    (gateSafety th).CallerTotality (contractRun r) d →
    ∀ s, (gateSafety th).OpeningsSyncWithin (contractRun r) s d

/-- **Completion on the schedule, the target.** Over an ordered time without
a last instant, with a gate `B ≥ 1` slots wide, starting times that do not
decrease, a run that does not begin after slot 1 starts, and `d`, `Δ`, `Λ`
not negative, in a run that meets (L-eager) and (S-clock), if the caller's
completions are total ((R-tot) at `d`) and on the schedule ((R-fin) at `d`,
`Δ` and `Λ`): every correct validator has opened and completed every slot
`s` by `T_s + Λ`, with `T_s = max(GST, start(s) + Δ)`. The parameter
assumption `Δ + Λ ≤ B • τ` is not a premise. Proven in
[Induction.lean](Induction.lean) (`Gate.completion`). -/
def CompletionClaim [IsOrderedAddMonoid time] [NoMaxOrder time] (B : ℕ) (d Δ Λ : time)
    (th : Gate.Theory node nodeset ℕ time) : Prop :=
  GateWidth B th → 1 ≤ B → 0 ≤ d → 0 ≤ Δ → 0 ≤ Λ → StartsMonotone th → GenesisBeforeStart th →
  ∀ r : TGateRun th, Sync r →
    (gateSafety th).CallerTotality (contractRun r) d →
    (gateSafety th).CallerFinalization (contractRun r) d Δ Λ →
    ∀ s i, ¬ nset.is_byz i →
      (contractRun r).byTime (max r.gst (th.start_time s + Δ) + Λ)
        (fun st => Opened st i s ∧ Completed st i s)

/-- **`Λ`-Recovery, the target.** Section 6 (`sec:conductor`) expects that
"for a constant grace period `𝒢`, every slot whose starting time is at least
`GST + 𝒢` would be timely"; here `𝒢 = Λ`, and the opening is the
orchestrator's part of timeliness. Over an ordered time without a last
instant, with a gate `B ≥ 1` slots wide, starting times `τ ≥ 0` apart, a run
that does not begin after slot 1 starts, `d` and `Λ` not negative, and the
one parameter assumption `Δ + Λ ≤ B • τ`, in a run that meets (L-eager) and
(S-clock), if the caller's completions are total ((R-tot) at `d`) and on the
schedule ((R-fin) at `d`, `Δ` and `Λ`): every slot whose starting time is
at least `GST + Λ` is opened by every correct validator by its starting
time — with `safety [opened_after_start]`, exactly then. Proven in
[Induction.lean](Induction.lean) (`Gate.recovery`). -/
def RecoveryClaim [IsOrderedAddMonoid time] [NoMaxOrder time] (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : Gate.Theory node nodeset ℕ time) : Prop :=
  GateWidth B th → 1 ≤ B → 0 ≤ d → 0 ≤ Λ → 0 ≤ τ → StartTimes start₀ τ th →
  GenesisBeforeStart th → Δ + Λ ≤ B • τ →
  ∀ r : TGateRun th, Sync r →
    (gateSafety th).CallerTotality (contractRun r) d →
    (gateSafety th).CallerFinalization (contractRun r) d Δ Λ →
    ∀ s, r.gst + Λ ≤ th.start_time s →
      ∀ i, ¬ nset.is_byz i → (contractRun r).byTime (th.start_time s) (fun st => Opened st i s)

end Claims

end Gate

/-! ## The pinned trust base

The targets are definitions, so nothing here asserts a bound. -/

/-- info: 'OrchestratorSafety.callerFinalization_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OrchestratorSafety.callerFinalization_iff

/--
info: 'Gate.StartTimes.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.StartTimes.monotone
