import QuantumCadence.Composed.System
import QuantumCadence.QChorus.SlotTemporal
import QuantumCadence.Coda.Temporal
import QuantumCadence.Gate.Temporal
import QuantumCadence.PartProjection

/-! # Composed.Schedule — the composed system's timing model, and its timed claims stated

[FixedSchedule.md](../../docs/FixedSchedule.md) §3.1, §5, stage X2. The
glue ([Glue.lean](../Glue.lean)) at the gate and at one Quantum Chorus over
Coda per slot ([System.lean](System.lean)), with slots the numbers `ℕ`, run
on **one clock**. This file states, apart from any proof, **what is assumed
of a timed run of the composed system** and of its configuration, and **the
composed claims**, every one a named `Prop`.

`grep -nE '^(def|structure|abbrev|noncomputable (def|abbrev)) ' QuantumCadence/Composed/Schedule.lean`
prints the whole list.

## One clock

A composed run (`TSysRun`) has one clock, the run's. The gate and every
slot's instance keep a clock of their own (`now`), and their timing models
say that their clock is the run's: each part of the run is read as a run of
its own contract with the run's clock, and the part's premises are stated on
that run.

* **The gate** (`orchC`) is read at every index of the run: a step that
  does not move the gate is a stutter of the gate (`tick` to the same time),
  so the gate's part is the stutter lift of
  [PartProjection.lean](../PartProjection.lean). Its (S-clock) makes the
  gate's `now` the run's clock at every index.
* **A slot's instance** (`slotC x`) is read **at its own steps only**: the
  plain projection of [Fairness.lean](../Fairness.lean), with the clock of
  the index at which the instance entered each state
  ([Timed.lean](../Timed.lean)). Its (S-clock) makes the instance's `now`
  the run's clock whenever the instance takes a step, and stops the run's
  clock at the instance's deadlines until the instance has taken a step
  there. Between its steps an instance's clock may lag: one step of the run
  moves at most one instance, so no premise could ask every instance's
  `now` to follow the run's clock at every index.
* **Every started instance is stepped infinitely often** (`SlotScheduled`).
  This is assumed, not derived: it is part of per-slot admissibility,
  since an instance's part is read at its own steps and a run of the part
  is infinite. A `tick` of an instance to the run's clock is always
  enabled, so a scheduler meets it by interleaving idle ticks of every
  started instance; and every conclusion is read at indices of the
  composed run, so the instances' own step counts appear in none.

[dev/ComposedReport.md](../../docs/dev/ComposedReport.md) records the
choice.

## What is assumed of the configuration (`Configured`)

`n = 3f + 1` is carried by the quorum system; besides it: the gate `B ≥ 1`
slots wide; starting times `τ` apart from slot 1's, `0 ≤ τ` (at `τ = 0` no
run meets the premises, so the timed claims are vacuous there; the doc
comment of `Configured` says why); the run begins no later than
`start(1)`; **each slot on the schedule** (`OnSchedule`: its `D`
is `start(s) + Δ`, and its `D + Δ`, `D + 2Δ` are (S-config)); **the glue's
proposers are the instances'** (`ProposersAgree`); **a root passes the
check** (`RootAvailable`), so that a correct proposer has something to
propose; and **(L-rotation) at the window `k`** of Coda's leader schedule,
which every slot shares.

## What is assumed of a run (`Premises`)

* **(G-eager)** `GEager`: while a handler of the glue is enabled at a
  correct validator, time does not pass beyond `max(now, GST)`.
* **(G-decline)** `GDecline`: by `max(GST, D_s)` every correct validator has
  opened `s` or declined it.
* **The gate's part** `OrchAdmissible`: admissible for the gate
  (`Gate.Admissible`: (O-eager) and the gate's (S-clock)).
* **Every started slot's instance** `SlotAdmissible`: once a correct
  validator is active in slot `x`, the instance is stepped infinitely often
  (`SlotScheduled`, above), and its part is admissible for the slot
  consensus's timing model (`QChorus.SlotAdmissible`: (N-delivery),
  (L-eager), (S-clock)), with Coda's part admissible and (T-bounded)
  (`CodaBounded`).

Censorship resistance takes one premise more, (L-instant) on the instance of
every timely slot (`LInstantTimely`).

The caller conditions of the slot consensus (no start before `D − Δ`,
punctual activity, synchronized participation) and of the gate ((R-tot),
(R-fin)) are **not** premises: [Relies.lean](Relies.lean) discharges them.

## The claims

* `TotalityClaim` — the openings of every slot by correct validators are
  within `d_tot = 3Δ` of one another after GST, and every correct validator
  opens every slot `s`, by `T_s + Λ`: no slot is skipped;
* `LivenessClaim` — every slot is in every correct log, and halted in, by
  `T_s + Λ`;
* `RecoveryClaim` — under `Δ + Λ ≤ B·τ`, every slot starting at or after
  `GST + Λ` is opened and participated in by every correct validator at its
  starting time: it is timely;
* `CensorshipClaim` — under the same, such a slot has every correct
  proposer's root in every correct log by `T_s + Λ`;
* `BoundedConcurrencyClaim` — a state property: a correct validator
  participates in at most `B` instances it has not halted in, and has given
  the fallback consensus an input only in instances it participates in.

`Λ = 9Δ + ℓ_fb` (`Lam`), with Coda's `ℓ_fb = (9k + 5)Δ`. -/

open QuantumCadence
open scoped QuantumCadence.Timed

/-! ## The glue's transitions, read on its two kinds of part -/

namespace Glue

open Classical

section Parts

variable {node nodeset slot proposal mb time ostate scstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [orch : OrchestratorSafety node slot ostate time (fun n => nset.is_byz n)]
  [sc : SlotConsensusSafety slot node proposal mb scstate (fun n => nset.is_byz n)]
  {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
  {st st' : Glue.State (Glue.FieldAbstractType node nodeset slot proposal mb time ostate scstate)}

set_option hygiene false in
/-- The transition system of the glue. -/
local notation "GSys" => Glue.relationalTransitionSystem node nodeset slot proposal mb time ostate scstate

set_option hygiene false in
/-- A label of the glue. -/
local notation "GLabel" => Glue.Label node nodeset slot proposal mb time ostate scstate

/-- Expose one glue action's transition body. -/
local macro "glue_tr" h:ident : tactic =>
  `(tactic| (simp only [Glue.relationalTransitionSystem, Glue.Next, Glue.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "glue_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

set_option maxHeartbeats 2000000 in
/-- The orchestrator's internal step is a step of its contract, and sets `os`. -/
theorem orch_step_os {a : ostate} (htr : (GSys).tr th st (.orch_step a) st') :
    orch.step st.os a ∧ st'.os = a := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  assumption

set_option maxHeartbeats 2000000 in
/-- `on_halt` gives the orchestrator `complete(s)`, and sets `os`. -/
theorem on_halt_os {i : node} {x : slot} {a : ostate} (htr : (GSys).tr th st (.on_halt i x a) st') :
    orch.complete st.os i x a ∧ st'.os = a := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  assumption

set_option maxHeartbeats 2000000 in
/-- Slot `y`'s internal step is a step of its contract, and sets `sc_state y`. -/
theorem sc_step_sc {y : slot} {a : scstate} (htr : (GSys).tr th st (.sc_step y a) st') :
    sc.step (st.sc_state y) a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_open` gives slot `y`'s instance `participate()`. -/
theorem on_open_sc {j : node} {y : slot} {a : scstate} (htr : (GSys).tr th st (.on_open j y a) st') :
    sc.participate (st.sc_state y) j a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_propose` gives slot `y`'s instance `propose(p)`. -/
theorem on_propose_sc {j : node} {y : slot} {p : proposal} {a : scstate}
    (htr : (GSys).tr th st (.on_propose j y p a) st') :
    sc.propose (st.sc_state y) j p a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_deadline` gives slot `y`'s instance `decline()`. -/
theorem on_deadline_sc {j : node} {y : slot} {a : scstate}
    (htr : (GSys).tr th st (.on_deadline j y a) st') :
    sc.decline (st.sc_state y) j a ∧ ∀ z, st'.sc_state z = if z = y then a else st.sc_state z := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun z => by rcases eq_or_ne z y with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- The glue starts its parts in the configured initial states. -/
theorem glue_init (hi : (GSys).init th st) :
    st.os = th.orch_init_state ∧ st.sc_state = th.sc_init_state := by
  simp only [Glue.relationalTransitionSystem, Glue.Init, Glue.initializer.ext.tr] at hi
  subst_vars
  glue_field_simp

/-- The glue's assumptions on its configuration, read out. -/
theorem glue_assumptions (ha : (GSys).assumptions th) :
    orch.init th.orch_init_state ∧ (∀ s, sc.init (th.sc_init_state s)) ∧
      ∀ s, sc.tag (th.sc_init_state s) = s := by
  simp only [Glue.relationalTransitionSystem, Glue.Assumptions, Glue.orch_init, Glue.sc_init,
    Glue.sc_tag_init, instIsSubReaderOfRefl.readFrom_id] at ha
  exact ha

/-- The glue's labels that move the orchestrator: its internal step, and the
`complete(s)` input of `on_halt`. -/
def OrchLabel : GLabel → Prop
  | .orch_step _ => True
  | .on_halt _ _ _ => True
  | _ => False

/-- **The orchestrator is a component of the glue**: its state is `os`; the
internal step and `complete(s)` are its transitions, and every other step
of the glue leaves it alone. -/
noncomputable def orchComponent (th : Glue.Theory node nodeset slot proposal mb time ostate scstate) :
    Component GSys th (contractRTS orch.toTransitionSystemSafety) () where
  proj st := st.os
  isSub := OrchLabel
  init s ha hi := ⟨trivial, by rw [(glue_init hi).1]; exact (glue_assumptions ha).1⟩
  frame s l s' htr hl := by
    cases l with
    | orch_step => exact absurd trivial hl
    | on_halt => exact absurd trivial hl
    | sc_step => exact Glue.sc_step.frame_os htr
    | on_open => exact Glue.on_open.frame_os htr
    | on_propose => exact Glue.on_propose.frame_os htr
    | on_deadline => exact Glue.on_deadline.frame_os htr
    | append => exact Glue.append.frame_os htr
  step s l s' htr hl := by
    cases l with
    | orch_step a =>
      obtain ⟨h, he⟩ := orch_step_os htr
      exact ⟨(), by show orch.trans s.os s'.os; rw [he]; exact orch.step_trans _ _ h⟩
    | on_halt i x a =>
      obtain ⟨h, he⟩ := on_halt_os htr
      exact ⟨(), by show orch.trans s.os s'.os; rw [he]; exact orch.complete_trans _ _ _ _ h⟩
    | _ => exact absurd hl id

/-- The glue's labels that move slot `x`'s instance: its internal step, and
the three inputs the handlers give it. -/
def SlotLabel (x : slot) : GLabel → Prop
  | .sc_step y _ => y = x
  | .on_open _ y _ => y = x
  | .on_propose _ y _ _ => y = x
  | .on_deadline _ y _ => y = x
  | _ => False

/-- **Slot `x`'s instance is a component of the glue**: its state is
`sc_state x`; its internal step and the three inputs at `x` are its
transitions, and every other step of the glue leaves it alone. -/
noncomputable def slotComponent (th : Glue.Theory node nodeset slot proposal mb time ostate scstate)
    (x : slot) : Component GSys th (contractRTS sc.toTransitionSystemSafety) () where
  proj st := st.sc_state x
  isSub := SlotLabel x
  init s ha hi := ⟨trivial, by rw [(glue_init hi).2]; exact (glue_assumptions ha).2.1 x⟩
  frame s l s' htr hl := by
    cases l with
    | orch_step => exact congrFun (Glue.orch_step.frame_sc_state htr) x
    | on_halt => exact congrFun (Glue.on_halt.frame_sc_state htr) x
    | append => exact congrFun (Glue.append.frame_sc_state htr) x
    | sc_step y a => rw [(sc_step_sc htr).2 x, if_neg (Ne.symm hl)]
    | on_open i y a => rw [(on_open_sc htr).2 x, if_neg (Ne.symm hl)]
    | on_propose i y p a => rw [(on_propose_sc htr).2 x, if_neg (Ne.symm hl)]
    | on_deadline i y a => rw [(on_deadline_sc htr).2 x, if_neg (Ne.symm hl)]
  step s l s' htr hl := by
    cases l with
    | sc_step y a =>
      cases hl
      obtain ⟨h, he⟩ := sc_step_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.step_trans _ _ h⟩
    | on_open i y a =>
      cases hl
      obtain ⟨h, he⟩ := on_open_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.participate_trans _ _ _ h⟩
    | on_propose i y p a =>
      cases hl
      obtain ⟨h, he⟩ := on_propose_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.propose_trans _ _ _ _ h⟩
    | on_deadline i y a =>
      cases hl
      obtain ⟨h, he⟩ := on_deadline_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.decline_trans _ _ _ h⟩
    | _ => exact absurd hl id

/-- **The handlers** (the eager class of the glue): `on_open`, `on_propose`,
`on_deadline`, `on_halt` and `append`, written out. The two internal steps
are not handlers. -/
def IsHandler : GLabel → Prop
  | .on_open .. => True
  | .on_propose .. => True
  | .on_deadline .. => True
  | .on_halt .. => True
  | .append .. => True
  | _ => False

/-- The validator a handler belongs to: its first parameter. The internal
steps belong to no validator. -/
def Label.actor : GLabel → Option node
  | .on_open i _ _ => some i
  | .on_propose i _ _ _ => some i
  | .on_deadline i _ _ => some i
  | .on_halt i _ _ => some i
  | .append i _ _ => some i
  | _ => none

end Parts

end Glue

namespace Composed

open Classical

attribute [local instance] Gate.natSlotOrder

/-! ## The composed run and its parts -/

section Run

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [vord : TotalOrderWithMinimum view]

/-- **A timed run of the composed system** at configuration `c` and glue
configuration `th`, slots the numbers `ℕ`: states, the action at each
step, the run's clock and its GST. Every premise below is about such a
run. -/
abbrev TSysRun (c : Config node nodeset ℕ proposer root time view)
    (th : GTheory node nodeset ℕ proposer root time view) :=
  TLRun (rts c) th time

/-- The gate, as a component of the composed system. -/
noncomputable abbrev orchC (c : Config node nodeset ℕ proposer root time view)
    (th : GTheory node nodeset ℕ proposer root time view) :=
  Glue.orchComponent (orch := orchOf c) (sc := scOf c) th

/-- Slot `x`'s instance, as a component of the composed system. -/
noncomputable abbrev slotC (c : Config node nodeset ℕ proposer root time view)
    (th : GTheory node nodeset ℕ proposer root time view) (x : ℕ) :=
  Glue.slotComponent (orch := orchOf c) (sc := scOf c) th x

variable {c : Config node nodeset ℕ proposer root time view}
  {th : GTheory node nodeset ℕ proposer root time view}

/-- **Slot `x`'s run**: the instance's part of the composed run, read at the
instance's own steps, as a run of the slot-consensus contract. Its `k`-th
state is the instance's state after its `k`-th step (its initial state for
`k = 0`), at the clock of the index at which it entered that state; its
GST is the run's. -/
noncomputable def slotRun {r : TSysRun c th} {x : ℕ} (p : (slotC c th x).Projection r.toLRun) :
    TimedRun (SCState node nodeset ℕ proposer root time view) time (scOf c).init (scOf c).trans :=
  p.timed.toTimedRun _ _ p.timed.starts (fun k => p.timed.steps k)

/-- A correct validator has been active (participated or declined) in slot
`x` at some index of the run: the instance has been started. -/
def Touched (r : TSysRun c th) (x : ℕ) : Prop :=
  ∃ n i, QChorus.Correct i ∧ ((scOf c).participating ((r.at' n).sc_state x) i ∨
    (scOf c).declined ((r.at' n).sc_state x) i)

end Run

/-! ## The configuration -/

section Configuration

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [vord : TotalOrderWithMinimum view]

/-- **Every slot is on the schedule** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§5.2, configuration): slot `s`'s instance of Quantum Chorus has the deadline
`D_s = start(s) + Δ`, the gate's starting time of `s` plus `Δ`, and its
`t_path`, `t_adopt` are `D_s + Δ`, `D_s + 2Δ` ((S-config) at every slot). -/
structure OnSchedule (Δ : time) (c : Config node nodeset ℕ proposer root time view) : Prop where
  /-- `D_s = start(s) + Δ`. -/
  dead : ∀ s, c.t_dead s = c.gate.start_time s + Δ
  /-- `t_path = D_s + Δ`. -/
  path : ∀ s, c.t_path s = c.t_dead s + Δ
  /-- `t_adopt = D_s + 2Δ`. -/
  adopt : ∀ s, c.t_adopt s = c.t_dead s + 2 • Δ

/-- **The glue's proposers are the instances'**: `i` is a proposer of slot
`s` for the glue (`is_proposer`, which picks `propose` over `participate`)
exactly when it is a proposer of `s`'s instance of Quantum Chorus. -/
def ProposersAgree (c : Config node nodeset ℕ proposer root time view)
    (th : GTheory node nodeset ℕ proposer root time view) : Prop :=
  ∀ i s, th.is_proposer i s = true ↔ ∃ p, c.pnode s p = i

/-- **A root passes the check**: some Merkle root passes the
decode/re-encode check, so a correct proposer has a proposal to propose
(`propose` requires a root that passes it). -/
def RootAvailable (c : Config node nodeset ℕ proposer root time view) : Prop :=
  ∃ v, c.goodRoot v = true

/-- **The configuration of the composed claims**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2): a gate `B ≥ 1`
slots wide, starting times `τ` apart from slot 1's (`start₀`), `0 ≤ τ`, a run
that begins no later than slot 1's start, every slot on the schedule, the
glue's proposers the instances', a root that passes the check, and
(L-rotation) at the window `k` of Coda's leader schedule (shared by every
slot). `τ = 0` is admitted, but no run then meets `Premises`: (G-decline)
would have a correct validator open or decline every slot by one time, and
since the clock is unbounded only finitely many steps come before it. The
timed claims are vacuous at `τ = 0`; Recovery and Censorship resistance
also by their parameter assumption, as `Δ + Λ ≤ B·0` fails for `0 < Δ`. -/
structure Configured (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view)
    (th : GTheory node nodeset ℕ proposer root time view) : Prop where
  /-- The gate is `B` slots wide. -/
  width : Gate.GateWidth B c.gate
  /-- `1 ≤ B`. -/
  width_pos : 1 ≤ B
  /-- The starting times are `τ` apart from slot 1's. -/
  starts : Gate.StartTimes start₀ τ c.gate
  /-- `0 ≤ τ`. -/
  spacing : 0 ≤ τ
  /-- The run does not begin after slot 1 starts. -/
  genesis : Gate.GenesisBeforeStart c.gate
  /-- Every slot is on the schedule. -/
  schedule : OnSchedule Δ c
  /-- The glue's proposers are the instances'. -/
  proposers : ProposersAgree c th
  /-- A root passes the check. -/
  root : RootAvailable c
  /-- **(L-rotation) at `k`**: every `k` consecutive views of Coda contain
      one with a correct leader. -/
  rotation : Coda.LeaderRotation k (System.codaTheory (c.slotCfg default))

/-- **`Λ = 9Δ + ℓ_fb`**, the composed latency
([FixedSchedule.md](../../docs/FixedSchedule.md) §3): `2Δ + d_tot + ℓ_Q`
with `d_tot = 3Δ`, `ℓ_Q = 4Δ + ℓ_fb` and Coda's `ℓ_fb = (9k + 5)Δ` at the
rotation window `k`. -/
def Lam (Δ : time) (k : ℕ) : time := 9 • Δ + (9 * k + 5) • Δ

end Configuration

/-! ## The premises on runs -/

section Premises

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset ℕ proposer root time view}
  {th : GTheory node nodeset ℕ proposer root time view}

/-- **(G-eager)** ([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2) —
"every rule fires as soon as its condition holds"; "local computation is
instantaneous" (Section 4.1 (`sec:qv:description`), Section 3
(`sec:model`)). At a step from which a handler of the glue (`IsHandler`:
`on_open`, `on_propose`, `on_deadline`, `on_halt`, `append`) of a correct
validator is enabled, for some choice of its parameters, the clock does not
move to a time after GST. The form of (L-eager), over the glue's labels. -/
def GEager (r : TSysRun c th) : Prop :=
  ∀ n, (∃ i l, QChorus.Correct i ∧ Glue.IsHandler l ∧ Glue.Label.actor l = some i ∧
      Enabled (rts c) th (r.at' n) l) →
    r.clk n < r.clk (n + 1) → r.clk (n + 1) ≤ r.gst

/-- **(G-decline), punctual declining**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2) — by
`max(GST, D_s)` every correct validator has opened slot `s` or declined it.
The glue's rule "when `D_s` passes and `s` is not opened, call
`S[s].decline()`" on synchronized clocks; stated by its effect. -/
def GDecline (r : TSysRun c th) : Prop :=
  ∀ s i, QChorus.Correct i → ∃ n, r.clk n ≤ max r.gst (c.t_dead s) ∧
    (Gate.Opened (r.at' n).os i s ∨ (scOf c).declined ((r.at' n).sc_state s) i)

/-- **The gate meets its timing model** — the gate's part of the run is
admissible for the gate (`Gate.Admissible`: a labelling by the gate's
actions under which (O-eager) and the gate's (S-clock) hold). The part is
the stutter lift of [PartProjection.lean](../PartProjection.lean): the
run's states read at `os`, every index, the run's clock and GST. With the
gate's (S-clock), the run's clock is the gate's `now`. -/
def OrchAdmissible (r : TSysRun c th) : Prop :=
  ∃ p : (stutterComp (orchC c th)).Projection (liftRun (orchC c th) r).toLRun,
    Gate.Admissible c.gate (partRun p)

/-- **The fallback part admissible for the bound, with (T-bounded)** — Coda's
part of an instance's run has a labelling by Coda's actions under which
Coda's premises (`Coda.Admissible`: (N-delivery), (L-eager), (C-none),
(T-punctual), (L-rotation) for some window) and **(T-bounded)**
(`Coda.TimerBounded`: a view timer of a correct validator that entered its
view before GST has expired by `GST + 5Δ`) hold. With (L-rotation) at `k`
of the configuration this is `Coda.TimedBoundedAdmissible Δ k`. -/
def CodaBounded (Δ : time)
    (tr : Coda.TimedCodaRun (System.codaTheory (c.slotCfg default)) time) : Prop :=
  ∃ r : Coda.TCodaRun (System.codaTheory (c.slotCfg default)) time,
    (∀ n, tr.at' n = r.at' n) ∧ (∀ n, tr.clk n = r.clk n) ∧ tr.gst = r.gst ∧
      Coda.Admissible Δ r ∧ Coda.TimerBounded Δ r

/-- **Every started instance is stepped infinitely often**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2, per-slot
admissibility) — once a correct validator is active in slot `x`, for every
index of the run some later step of the run is a step of `x`'s instance
(its internal step, or one of the three inputs the glue gives it). A
condition on the run's scheduler, not on the protocol: a `tick` of the
instance to the run's clock is always enabled, so a run meets it by
interleaving idle ticks, which change no row but the instance's clock.
It is part of `SlotAdmissible` (`Composed.SlotAdmissible.scheduled`),
which reads an instance's part at its own steps, and a run of the part is
infinite. -/
def SlotScheduled (r : TSysRun c th) : Prop :=
  ∀ x, Touched r x → (slotC c th x).Scheduled r.toLRun

/-- **Every started slot's instance meets its timing model**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2, per-slot
admissibility) — once a correct validator is active in slot `x`, the
instance's part of the run (`slotRun`, at the instance's own steps) is
admissible for the slot consensus (`QChorus.SlotAdmissible`: a labelling by
Quantum Chorus's actions under which (N-delivery), (L-eager) and (S-clock)
hold), with Coda's part `CodaBounded`. The part is a `Projection`, which
includes that the instance is stepped infinitely often: `SlotScheduled` is
part of this premise. "Active", not "participates": a declined instance
takes steps. -/
def SlotAdmissible (Δ : time) (r : TSysRun c th) : Prop :=
  ∀ x, Touched r x →
    ∃ p : (slotC c th x).Projection r.toLRun,
      QChorus.SlotAdmissible (fb := fbOf c) (fun s => System.qtheory (c.slotCfg s)) Δ
        (CodaBounded (c := c) Δ) (slotRun p)

/-- **The whole of what is assumed of a composed run**
([FixedSchedule.md](../../docs/FixedSchedule.md) §5.2). -/
structure Premises (Δ : time) (r : TSysRun c th) : Prop where
  /-- (G-eager). -/
  eager : GEager r
  /-- (G-decline). -/
  decline : GDecline r
  /-- The gate's part: (O-eager), the gate's (S-clock). -/
  orch : OrchAdmissible r
  /-- Every started slot's instance. -/
  slots : SlotAdmissible Δ r

/-- **(L-instant) on every timely slot** — if slot `s` is timely (its
starting time is at or after GST and every correct validator participates
by it; Section 3 (`sec:model`)), its instance's part of the run has a
labelling by Quantum Chorus's actions that meets (L-instant)
(`QChorus.LInstant`). Asked of timely slots only: there it is the premise
Lemma 3 (`lem:qv:censorship`) takes. Used only by censorship resistance.
The labelling is a `Projection`, and so includes that the instance is
stepped infinitely often, as `SlotAdmissible` already asks of it. -/
def LInstantTimely (Δ : time) (r : TSysRun c th) : Prop :=
  ∀ s, r.gst ≤ c.gate.start_time s →
    (∀ i, QChorus.Correct i → ∃ n, r.clk n ≤ c.gate.start_time s ∧
      (scOf c).participating ((r.at' n).sc_state s) i) →
    ∃ (p : (slotC c th s).Projection r.toLRun) (x : ℕ)
      (r' : QChorus.QRun (fb := fbOf c) (System.qtheory (c.slotCfg x))),
      QChorus.contractRun (fb := fbOf c) (fun y => System.qtheory (c.slotCfg y)) x r' = slotRun p ∧
        QChorus.LInstant (fb := fbOf c) Δ r'

end Premises

/-! ## The composed claims, stated

Five `Prop`-valued definitions, asserted nowhere. `T_s = max(GST, D_s)`. -/

section Claims

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [vord : TotalOrderWithMinimum view]

/-- **Totality, the claim** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3; Section 6 (`sec:conductor`) expects that correct validators "open each
slot within a constant time of one another after GST") — with `0 < Δ`, in
every composed run of a configured system that meets the premises, for
every slot `s`: once a correct validator has opened `s` at index `n`, every
correct validator opens `s` by `max(clk n, GST) + d_tot` with
`d_tot = 3Δ`; and every correct validator opens `s` by `T_s + Λ`, so no
slot is skipped. The gate's Totality and Completion with their relies
discharged. No parameter assumption. -/
def TotalityClaim (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) : Prop :=
  0 < Δ → ∀ th, Configured B Δ start₀ τ k c th →
  ∀ r : TSysRun c th, Premises Δ r →
    ∀ s, (∀ n i, QChorus.Correct i → Gate.Opened (r.at' n).os i s →
        ∀ j, QChorus.Correct j →
          ∃ m, r.clk m ≤ max (r.clk n) r.gst + 3 • Δ ∧ Gate.Opened (r.at' m).os j s) ∧
      ∀ i, QChorus.Correct i →
        ∃ n, r.clk n ≤ max r.gst (c.t_dead s) + Lam Δ k ∧ Gate.Opened (r.at' n).os i s

/-- **Liveness, the claim** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3) — with `0 < Δ`, in every composed run of a configured system that meets
the premises: every slot `s` has its meta-block in every correct
validator's log, and every correct validator has halted in it, by
`T_s + Λ`. No parameter assumption. -/
def LivenessClaim (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) : Prop :=
  0 < Δ → ∀ th, Configured B Δ start₀ τ k c th →
  ∀ r : TSysRun c th, Premises Δ r →
    ∀ s i, QChorus.Correct i →
      ∃ n x, r.clk n ≤ max r.gst (c.t_dead s) + Lam Δ k ∧
        Glue.AppendedIn (r.at' n) i s x ∧ HaltedIn (r.at' n) i s

/-- **Recovery, the claim** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3, §4.4; Section 6 (`sec:conductor`) expects a grace period) — over the
premises of `LivenessClaim` and the parameter assumption `Δ + Λ ≤ B·τ`:
every slot whose starting time is at least `GST + Λ` is opened, and its
instance participated in, by every correct validator by its starting time.
With `GST ≤ start(s)` that is the paper's timely slot (Section 3
(`sec:model`)). -/
def RecoveryClaim (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) : Prop :=
  0 < Δ → ∀ th, Configured B Δ start₀ τ k c th → Δ + Lam Δ k ≤ B • τ →
  ∀ r : TSysRun c th, Premises Δ r →
    ∀ s, r.gst + Lam Δ k ≤ c.gate.start_time s →
      ∀ i, QChorus.Correct i → ∃ n, r.clk n ≤ c.gate.start_time s ∧
        Gate.Opened (r.at' n).os i s ∧ (scOf c).participating ((r.at' n).sc_state s) i

/-- **Censorship resistance, the claim**
([FixedSchedule.md](../../docs/FixedSchedule.md) §3) — over the premises of
`RecoveryClaim` and (L-instant) on every timely slot: for every slot `s`
whose starting time is at least `GST + Λ` and every correct proposer `p` of
it, `p` has sent its chunks under a root `v` (not `⊥`), and every correct
validator's log has, by `T_s + Λ`, the entry of `s` with `v` at `p`. -/
def CensorshipClaim (B : ℕ) (Δ start₀ τ : time) (k : ℕ)
    (c : Config node nodeset ℕ proposer root time view) : Prop :=
  0 < Δ → ∀ th, Configured B Δ start₀ τ k c th → Δ + Lam Δ k ≤ B • τ →
  ∀ r : TSysRun c th, Premises Δ r → LInstantTimely Δ r →
    ∀ s, r.gst + Lam Δ k ≤ c.gate.start_time s →
      ∀ p, QChorus.Correct (c.pnode s p) →
        ∃ v : Option root, v ≠ none ∧
          (∃ n, ∀ R, QChorus.SentChunk ((r.at' n).sc_state s).2 p R v) ∧
          ∀ i, QChorus.Correct i → ∃ n x, r.clk n ≤ max r.gst (c.t_dead s) + Lam Δ k ∧
            Glue.AppendedIn (r.at' n) i s x ∧ x p = v

/-- **Bounded concurrency, the claim**
([FixedSchedule.md](../../docs/FixedSchedule.md) §3, §4.6) — with a gate
`B` slots wide, at every reachable state of the composed system, a correct
validator participates in no `B + 1` distinct instances it has not halted
in, and has given the fallback consensus an input in an instance it has not
halted in only if it participates in it. A state property: no run premise. -/
def BoundedConcurrencyClaim (B : ℕ) (c : Config node nodeset ℕ proposer root time view) : Prop :=
  Gate.GateWidth B c.gate →
  ∀ th st, Reachable c th st → ∀ i, QChorus.Correct i →
    (¬ ∃ g : Fin (B + 1) → ℕ, Function.Injective g ∧
      ∀ k, (scOf c).participating (st.sc_state (g k)) i ∧ ¬ HaltedIn st i (g k)) ∧
    ∀ x, ¬ HaltedIn st i x → (∃ a, (fbOf c).hasInput (QChorus.fbPart (st.sc_state x).2) i a) →
      (scOf c).participating (st.sc_state x) i

end Claims

end Composed

/-! ## The pinned trust base -/

/--
info: 'Glue.orchComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.orchComponent

/--
info: 'Glue.slotComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.slotComponent
