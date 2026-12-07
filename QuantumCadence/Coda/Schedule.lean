import QuantumCadence.Coda
import QuantumCadence.Timed

/-! # Coda.Schedule — Coda's timing model, and its timed claims stated

The premises under which Coda terminates and decides fast, each a named
`Prop` about a timed run of the model ([Coda.lean](../Coda.lean)), and the
claims as `Prop`-valued definitions, apart from their proofs. The design is
[Design.md](../../docs/Design.md) §7: §7.1 lists the premises, sentence by
sentence from Section 3 (`sec:model`), and §7.2 the claims. Nothing here is
asserted: a claim is a definition, and the only two theorems are the
enabledness of Coda's two inputs.

## How to read a run

A run is a `TLRun` ([Timed.lean](../Timed.lean)): a sequence of states of
the model, the label of the action taken between consecutive states, and a
clock reading at every state, monotone and unbounded. The clock belongs to
the run; Coda's model has none. **State `n` is at time `r.clk n`, and the
step from state `n` to state `n + 1` happens at time `r.clk (n + 1)`**, the
time of its post-state: the clock may advance between two states, and the
step that ends that wait happens when the new state begins. `r.gst` is the
run's GST, and `r.ref n` is `max (r.clk n) r.gst`, the paper's
`max(τ, GST)` at the time of state `n`.

The observables (`Entered`, `StartedWith`, `HasDecided`, …) read one row of
the model's state each, at the field representation, in the style of
[Compose.lean](Compose.lean). `StartedWith`, `HasStopped` and `HasDecided`
are the same terms as that file's `HasInput`, `Stopped` and `Decided`, the
contract's observables; they carry other names so that both files can be
imported together.

## What is assumed of a run

`Admissible` bundles five premises, all about environment events (a
reception, a timer, a crash, the clock) or the leader schedule, all binding
correct validators only. Nothing is assumed about Byzantine validators.

* **(N-alive)** is a definition, `Alive`: a message of view `W` sent by `s`
  is alive while `s` has entered no view above `W + 1`.
* **(N-delivery)** `Delivery`: a message of a correct sender that stays
  alive is held by every correct recipient within `Δ` of GST or of the
  given time, unless its receive action is disabled.
* **(L-eager)** `Eager`: from GST on, the clock does not advance while a
  rule action of a correct validator is enabled.
* **(L-finite)** is the run type's own `TLRun.clk_unbounded`, not a
  separate premise.
* **(C-none)** `NoCrashAfterGst`.
* **(T-punctual)** `TimerPunctual`: a view timer expires exactly `5Δ` after
  an entry at or after GST, and eventually after an entry before GST.
* **(L-rotation)** `LeaderRotation`: some window length `k` such that every
  `k` consecutive views contain one with a correct leader.

`BoundedAdmissible k` adds, for the latency constant only, a named window
`k` for (L-rotation) and one premise more:

* **(T-bounded)** `TimerBounded`: a view timer started before GST has
  expired by `GST + 5Δ`. A finding about the paper
  ([FixedSchedule.md](../../docs/FixedSchedule.md) §6): without it Coda has
  no latency constant.

Which actions the premises force is decided by two enumerations of labels,
`Label.IsRule` (the eager class) and `Label.IsReception`. They are written
as lists of constructors, never as complements: an action added to the
model is in neither until someone puts it there.

## The claims

* `TerminationClaim` — Lemma 12 (`lem:coda:termination`) in the late-start
  form of the remark after it: if every correct validator starts by
  `T₀ ≥ GST` and none stops, every correct validator decides by
  `τ(V*) + 5Δ`.
* `TerminationGstClaim` — the lemma as the paper states it, `T₀ = GST`.
* `BoundedDecisionClaim` — the decision with a constant: if every correct
  validator starts by `t ≥ GST` and none stops by `t + ℓ`, every correct
  validator decides by `t + ℓ`. The constant `ℓ` is a parameter; the
  theorem `Coda.bounded_decision` ([Latency.lean](Latency.lean)) fixes it.
* `UnanimousFastClaim` — the contract's field `unanimous_fast`
  ([Interfaces.lean](../Interfaces.lean)) over Coda's runs.
* `EagerFiresOnceClaim` — every rule action disables itself, which is what
  makes (L-eager) satisfiable.

`TimedAdmissible` is `Admissible` read on the contract's runs, which carry
no labels: the run has a labelling that is admissible. It is the form the
contract's field `FallbackConsensusTemporal.Admissible` takes;
`TimedBoundedAdmissible` is `BoundedAdmissible` read the same way. -/

namespace Coda

open Classical
open QuantumCadence
-- Veil's `TotalOrder` on the clock is the scoped bridge from its linear
-- order ([Timed.lean](../Timed.lean)); the contract's `TimedRun` needs it.
open scoped QuantumCadence.Timed

section Vocabulary

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]

/-- The abstract field representation of the Coda state at the canonical
`Classical` instances, as in [Compose.lean](Compose.lean). -/
local macro "afr%" f:ident : term =>
  `(@Coda.instAbstractFieldRepresentation node nodeset proposer entry mb view
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    $f)

/-- A state of the Coda model. -/
abbrev ModelState (node nodeset proposer entry mb view : Type) :=
  Coda.State (Coda.FieldAbstractType node nodeset proposer entry mb view)

/-! ## Observables of a state -/

/-- `i` has entered view `V` (`local_entered`). -/
noncomputable abbrev Entered (st : ModelState node nodeset proposer entry mb view) (i : node)
    (V : view) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.local_entered) st.local_entered i V = true

/-- `i` has started Coda: it has entered some view (Algorithm 2, line 28
(`ln:core:init_enter_view1`)). -/
def Started (st : ModelState node nodeset proposer entry mb view) (i : node) : Prop :=
  ∃ V, Entered st i V

/-- `V` is `i`'s current view, `view_i` (Algorithm 2, line 6
(`ln:core:ps_view`)): the greatest view it has entered. -/
def InView (st : ModelState node nodeset proposer entry mb view) (i : node) (V : view) : Prop :=
  Entered st i V ∧ ∀ W, Entered st i W → vord.le W V

/-- `i` entered view `V` with guard `x` (`local_guard`). -/
noncomputable abbrev GuardIs (st : ModelState node nodeset proposer entry mb view) (i : node)
    (V : view) (x : mb) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.local_guard) st.local_guard i V x = true

/-- `5Δ` have elapsed on `i`'s clock since it entered `V` (`env_timer`). -/
noncomputable abbrev TimerExpired (st : ModelState node nodeset proposer entry mb view) (i : node)
    (V : view) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.env_timer) st.env_timer i V = true

/-- `i` started Coda with input `x`: the input record `aux_input`, which is
the contract's `hasInput` ([Compose.lean](Compose.lean), `HasInput`). -/
noncomputable abbrev StartedWith (st : ModelState node nodeset proposer entry mb view) (i : node)
    (x : mb) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.aux_input) st.aux_input i x = true

/-- `i` has stopped taking part in Coda (`local_stopped`): the contract's
`stopped`. -/
noncomputable abbrev HasStopped (st : ModelState node nodeset proposer entry mb view) (i : node) :
    Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.local_stopped) st.local_stopped i = true

/-- `i` has decided `x` (`local_decided`): the contract's `decided`. -/
noncomputable abbrev HasDecided (st : ModelState node nodeset proposer entry mb view) (i : node)
    (x : mb) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.local_decided) st.local_decided i x = true

/-! ## Messages

One type for the five kinds of Coda message, so that a premise about
messages is one statement. Each kind has its sent row (`msg_*`), its
receipt row (`rcv_*`) and its receive action (`recv_*`) in the model. -/

/-- A Coda message, without its sender. -/
inductive Msg (proposer entry mb view : Type) where
  /-- `⟨PREPARE, V, x⟩`. -/
  | prepare (V : view) (x : mb)
  /-- `⟨VOTE1, V, x⟩`. -/
  | vote1 (V : view) (x : mb)
  /-- `⟨VOTE2, V, x, g⟩`: lock `x`, guard `g`. -/
  | vote2Lock (V : view) (x g : mb)
  /-- `⟨VOTE2, V, NONE, g⟩`: no lock, guard `g`. -/
  | vote2None (V : view) (g : mb)
  /-- `⟨ECHO, V, j, e⟩`. -/
  | echo (V : view) (p : proposer) (e : entry)

/-- The view a message belongs to. -/
def Msg.viewOf : Msg proposer entry mb view → view
  | .prepare V _ => V
  | .vote1 V _ => V
  | .vote2Lock V _ _ => V
  | .vote2None V _ => V
  | .echo V _ _ => V

/-- The receive action of `i` for the message `msg` from `s`. -/
def Msg.recv (i s : node) :
    Msg proposer entry mb view → Coda.Label node nodeset proposer entry mb view
  | .prepare V x => .recv_prepare i s V x
  | .vote1 V x => .recv_vote1 i s V x
  | .vote2Lock V x g => .recv_vote2_lock i s V x g
  | .vote2None V g => .recv_vote2_none i s V g
  | .echo V p e => .recv_echo i s V p e

/-- The correct validator `s` has broadcast `msg` (its `msg_*` row). -/
noncomputable def Sent (st : ModelState node nodeset proposer entry mb view) (s : node) :
    Msg proposer entry mb view → Prop
  | .prepare V x =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.msg_prepare) st.msg_prepare s V x = true
  | .vote1 V x =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.msg_vote1) st.msg_vote1 s V x = true
  | .vote2Lock V x g =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.msg_vote2_lock) st.msg_vote2_lock
      s V x g = true
  | .vote2None V g =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.msg_vote2_none) st.msg_vote2_none
      s V g = true
  | .echo V p e =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.msg_echo) st.msg_echo s V p e = true

/-- `i` holds the message `msg` from `s` (its `rcv_*` row). -/
noncomputable def Holds (st : ModelState node nodeset proposer entry mb view) (i s : node) :
    Msg proposer entry mb view → Prop
  | .prepare V x =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.rcv_prepare) st.rcv_prepare
      i s V x = true
  | .vote1 V x =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.rcv_vote1) st.rcv_vote1 i s V x = true
  | .vote2Lock V x g =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.rcv_vote2_lock) st.rcv_vote2_lock
      i s V x g = true
  | .vote2None V g =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.rcv_vote2_none) st.rcv_vote2_none
      i s V g = true
  | .echo V p e =>
    @Veil.FieldRepresentation.get _ _ _ (afr% Coda.State.Label.rcv_echo) st.rcv_echo
      i s V p e = true

/-- **(N-alive)** — the message `msg` of `s` is *alive*: `s` has broadcast
it, and has entered no view above `W + 1`, where `W` is the message's view.

"A message is *alive* at time `τ` if its broadcast or point-to-point send
has been initiated, but not abandoned, by time `τ`" (Section 3
(`sec:model`)), and a validator abandons its broadcasts only on entering a
view: "Upon entering view `V`, abandon all ongoing broadcasts of Coda
messages from views smaller than `V − 1`" (Algorithm 2, line 15
(`ln:rule_abandon`)). A message of view `W` is abandoned by an entry into
a view `V` with `W < V − 1`, that is, `V` above `W + 1`. A crash or a stop
abandons nothing ("a crash does not abandon the validator's ongoing
broadcasts"; a stopped validator's "broadcasts remain alive", Section 5.1
(`sec:coda:description`)). -/
def Alive (st : ModelState node nodeset proposer entry mb view) (s : node)
    (msg : Msg proposer entry mb view) : Prop :=
  Sent st s msg ∧ ∀ U V, vord.next msg.viewOf U → Entered st s V → vord.le V U

/-! ## Labels: the actor, the eager class, the receptions -/

/-- The validator a label belongs to: the one that takes the step, or, for
the environment's `expire_timer` and `crash`, the one it happens to. -/
def Label.actor : Coda.Label node nodeset proposer entry mb view → node
  | .expire_timer i _ => i
  | .crash i => i
  | .start i _ => i
  | .stop i => i
  | .recv_prepare i _ _ _ => i
  | .recv_vote1 i _ _ _ => i
  | .recv_vote2_lock i _ _ _ _ => i
  | .recv_vote2_none i _ _ _ => i
  | .recv_echo i _ _ _ _ => i
  | .vote1 i _ _ => i
  | .lock i _ _ _ => i
  | .timeout i _ _ => i
  | .decide i _ _ => i
  | .accept_lock i _ _ _ _ => i
  | .accept_none i _ _ _ => i
  | .vc_lock i _ _ _ _ => i
  | .vc_guard i _ _ _ _ => i
  | .vc_allsafe i _ _ _ => i
  | .amplify i _ _ _ => i
  | .enter_next i _ _ _ => i
  | .catch_up i _ _ => i

/-- **The rule actions**, the eager class of Design §7.1: the twelve
handlers of Algorithm 2 (`alg:fallback`) that fire on a condition of the
validator's own state ("every rule fires as soon as its condition holds").
Listed one by one; every other label, including any added to the model
later, is not a rule action. -/
def Label.IsRule : Coda.Label node nodeset proposer entry mb view → Prop
  | .vote1 .. => True
  | .lock .. => True
  | .timeout .. => True
  | .decide .. => True
  | .accept_lock .. => True
  | .accept_none .. => True
  | .vc_lock .. => True
  | .vc_guard .. => True
  | .vc_allsafe .. => True
  | .amplify .. => True
  | .enter_next .. => True
  | .catch_up .. => True
  | _ => False

/-- **The receptions**: the five receive actions, one per kind of message.
Listed one by one, like `Label.IsRule`. -/
def Label.IsReception : Coda.Label node nodeset proposer entry mb view → Prop
  | .recv_prepare .. => True
  | .recv_vote1 .. => True
  | .recv_vote2_lock .. => True
  | .recv_vote2_none .. => True
  | .recv_echo .. => True
  | _ => False

end Vocabulary

/-! ## Timed runs -/

section Runs

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}
  {time : Type} [LinearOrder time]

/-- **A timed run of Coda**: a labelled run of the model at the theory `th`
(the entry map, `ALLSAFE` and the leader schedule), with a clock in the run.
Every premise and claim below is about such a run. -/
abbrev TCodaRun (th : Coda.Theory node nodeset proposer entry mb view) (time : Type)
    [LinearOrder time] :=
  TLRun (Coda.relationalTransitionSystem node nodeset proposer entry mb view) th time

/-- A **run of Coda as the contract sees it**: the model's states and a
clock, without labels, starting in an initial state of a theory the model
admits. These are the `TimedRun`s that `FallbackConsensusTemporal`
([Interfaces.lean](../Interfaces.lean)) quantifies over at
`Coda.fallbackConsensusSafety th` ([Compose.lean](Compose.lean)): its
`init` and `trans` are, by definition, the two relations written here. -/
abbrev TimedCodaRun (th : Coda.Theory node nodeset proposer entry mb view) (time : Type)
    [LinearOrder time] :=
  TimedRun (ModelState node nodeset proposer entry mb view) time
    (fun st => (Coda.relationalTransitionSystem node nodeset proposer entry mb view).assumptions th ∧
      (Coda.relationalTransitionSystem node nodeset proposer entry mb view).init th st)
    ((Coda.relationalTransitionSystem node nodeset proposer entry mb view).next th)

/-- `i` enters view `V` at state `m`: it has entered `V` there and at no
earlier state. The entry happens at time `r.clk m`. -/
def EntersAt (r : TCodaRun th time) (i : node) (V : view) (m : Nat) : Prop :=
  Entered (r.at' m) i V ∧ ∀ k, k < m → ¬ Entered (r.at' k) i V

/-- State `m` is the first at which some correct validator has entered view
`V`, so `r.clk m` is the paper's `τ(V)`, "the earliest time at which a
correct validator enters view `V`" (Appendix B (`app:coda`), before
Claim 14 (`clm:coda:view_floor`)). -/
def FirstCorrectEntryAt (r : TCodaRun th time) (V : view) (m : Nat) : Prop :=
  (∃ i, ¬ nset.is_byz i = true ∧ Entered (r.at' m) i V) ∧
    ∀ k, k < m → ∀ i, ¬ nset.is_byz i = true → ¬ Entered (r.at' k) i V

/-- Some correct validator enters view `V` before time `T`: it has entered
`V` at a state whose clock is below `T`. -/
def EnteredBefore (r : TCodaRun th time) (T : time) (V : view) : Prop :=
  ∃ n i, ¬ nset.is_byz i = true ∧ r.clk n < T ∧ Entered (r.at' n) i V

/-- View `V` has a correct leader. -/
def CorrectLeader (th : Coda.Theory node nodeset proposer entry mb view) (V : view) : Prop :=
  ∃ L, th.leader V L = true ∧ ¬ nset.is_byz L = true

/-- `V` is a candidate for the paper's `V*` at time `T`: a view above view 1
that no correct validator enters before `T`, and whose leader is correct. -/
def VStarCandidate (r : TCodaRun th time) (T : time) (V : view) : Prop :=
  vord.lt vord.zero V ∧ ¬ EnteredBefore r T V ∧ CorrectLeader th V

/-- **`V` is the paper's `V*` at time `T`**: "the first view greater than 1
that no correct validator enters before `T₀` and whose leader is correct"
(Appendix B (`app:coda`), the remark after Lemma 12
(`lem:coda:termination`)); at `T = GST`, "the first post-GST view greater
than 1 whose leader is correct" (Lemma 12 (`lem:coda:termination`)). -/
def IsVStar (r : TCodaRun th time) (T : time) (V : view) : Prop :=
  VStarCandidate r T V ∧ ∀ W, VStarCandidate r T W → vord.le V W

/-! ## The premises, one named `Prop` each -/

section Premises

variable [AddCommMonoid time]

/-- **(N-delivery)** — a message of a correct sender that stays alive is
received within `Δ` of GST, or of the time it is considered at.

"After GST, message delays are bounded by the known `Δ`: for every time
`τ`, a message of a correct validator that remains alive throughout
`[τ, max(τ, GST) + Δ]` is received by every correct recipient during
`[max(τ, GST), max(τ, GST) + Δ]`. This applies to broadcasts and
point-to-point sends, including messages received and lost before `τ`."
(Section 3 (`sec:model`).)

For every state `m` of the run (time `τ = r.clk m`), every correct sender
`s`, every correct recipient `i` and every message `msg` that stays alive at
every state from `m` whose clock is at most `max(τ, GST) + Δ`, there is a
state from `m` on, with its clock in `[max(τ, GST), max(τ, GST) + Δ]`, at
which `i` holds `msg` from `s` **or its receive action for `msg` is
disabled**. The second disjunct is Design §7.1's existence form: whether a
received message is kept is decided by the recipient's rules at the time
of reception ("From the time it starts Coda, a validator keeps the Coda
messages it receives for its previous view and later views", Section 5.1
(`sec:coda:description`)); a recipient that has not started, or has
entered a view above the message's view plus one (it keeps the messages of
its previous view, `keeps`), is not owed it. The time `τ` is any time at which
the message is alive, not only its send time, which is what delivers again
a message lost in a crash. -/
def Delivery (Δ : time) (r : TCodaRun th time) : Prop :=
  ∀ (s i : node) (msg : Msg proposer entry mb view) (m : Nat),
    ¬ nset.is_byz s = true → ¬ nset.is_byz i = true →
    (∀ n, m ≤ n → r.clk n ≤ r.ref m + Δ → Alive (r.at' n) s msg) →
    ∃ n, m ≤ n ∧ r.ref m ≤ r.clk n ∧ r.clk n ≤ r.ref m + Δ ∧
      (Holds (r.at' n) i s msg ∨
        ¬ Enabled (Coda.relationalTransitionSystem node nodeset proposer entry mb view) th
          (r.at' n) (msg.recv i s))

/-- **(L-eager)** — from GST on, the clock does not advance while a rule
action of a correct validator is enabled.

"Local computation is instantaneous" (Section 3 (`sec:model`)), and every
rule of Algorithm 2 fires as soon as its condition holds ("The conventions
of Section 4.1 on firing rules, time guards, and counting messages apply to
Algorithm 2 as well", Section 5.1 (`sec:coda:description`)).

At every state `n` at which some rule action (`Label.IsRule`) of a correct
validator is enabled, for some choice of its parameters, the next step
happens at a time no later than `max(r.clk n, GST)`. At or after GST that
is `r.clk n`: the clock stands still until no rule action is enabled. Before
GST the clock may advance up to GST and no further: a validator may be
crashed before GST and fire nothing, and "all correct validators are
continuously online from GST onward" (Section 3 (`sec:model`)). The
premise is about the
clock, not about which label fires: a rule whose condition stops holding at
the same instant need not fire. -/
def Eager (r : TCodaRun th time) : Prop :=
  ∀ n, (∃ l : Coda.Label node nodeset proposer entry mb view, l.IsRule ∧
      ¬ nset.is_byz l.actor = true ∧
      Enabled (Coda.relationalTransitionSystem node nodeset proposer entry mb view) th (r.at' n) l) →
    r.clk (n + 1) ≤ r.ref n

/-- **(C-none)** — no correct validator crashes at or after GST.

"The adversary crashes correct validators only before GST, and every
crashed validator recovers before GST, so that all correct validators are
continuously online from GST onward." (Section 3 (`sec:model`).) Every
`crash i` of a correct `i` happens at a time before GST. -/
def NoCrashAfterGst (r : TCodaRun th time) : Prop :=
  ∀ n i, ¬ nset.is_byz i = true → r.lbl n = .crash i → r.clk (n + 1) < r.gst

/-- **(T-punctual)** — a correct validator's view timer, for a view
entered at or after GST, expires exactly `5Δ` after the entry; for a view
entered before GST it expires eventually, with no bound on when.

"Its proofs allow arbitrary drift of the local clocks before GST and
require only drift-free clocks after GST" (Section 5.1
(`sec:coda:description`)); the timer is "upon `5Δ` time has elapsed since
entering view `view_i`" (Algorithm 2, line 43 (`ln:core:on_timer_header`)),
and a crash leaves "the validator's persistent memory intact, timers
included" (Section 3 (`sec:model`)). The model's `expire_timer i V` reads
nothing, so the three parts say when it happens, for a correct `i`. A
timer started before GST may run fast or slow until GST, and the paper does
not say that a local clock never runs backwards before GST, so nothing
bounds its expiry from either side: "its clock advances at the rate of
real time from GST onward, so the timer of line 43 eventually reaches `5Δ`"
(proof of Claim 13 (`clm:coda:all_enter`)), and that is all the before-GST
part asks. That a timer does not expire before its view is entered is not
asked: no result needs it.

The premise is about the timer, which belongs to the environment, and it
does not except a validator that has stopped Coda in the meantime: its
timer expires all the same. That event has no consequence, since every rule
requires that the validator has not stopped, but a run that meets the
premise contains it (the composed witness,
[System/Witness.lean](../System/Witness.lean), has three such steps after
every correct validator has halted). -/
structure TimerPunctual (Δ : time) (r : TCodaRun th time) : Prop where
  /-- **Not early, after GST.** If `i` enters `V` at time `e ≥ GST`,
  `expire_timer i V` happens at no time before `e + 5Δ`. -/
  notEarly : ∀ (m : Nat) (i : node) (V : view), ¬ nset.is_byz i = true → EntersAt r i V m →
    r.gst ≤ r.clk m →
      ∀ n, r.lbl n = .expire_timer i V → r.clk m + 5 • Δ ≤ r.clk (n + 1)
  /-- **On time, after GST.** If `i` enters `V` at time `e ≥ GST`,
  `expire_timer i V` happens at time `e + 5Δ`. -/
  onTime : ∀ (m : Nat) (i : node) (V : view), ¬ nset.is_byz i = true → EntersAt r i V m →
    r.gst ≤ r.clk m →
      ∃ n, r.lbl n = .expire_timer i V ∧ r.clk (n + 1) = r.clk m + 5 • Δ
  /-- **Before GST, eventually.** If `i` enters `V` at a time before GST,
  `expire_timer i V` happens at some step. -/
  beforeGst : ∀ (m : Nat) (i : node) (V : view), ¬ nset.is_byz i = true → EntersAt r i V m →
    r.clk m < r.gst →
      ∃ n, r.lbl n = .expire_timer i V

/-- **(T-bounded)** — a correct validator's view timer, for a view entered
before GST, has expired by `GST + 5Δ`.

(T-punctual) asks of such a timer only that it expires at some time, and
that leaves Coda without a latency constant: a view with a Byzantine leader,
entered by every correct validator before GST, holds every correct validator
until its timers expire, at a time nothing bounds
([FixedSchedule.md](../../docs/FixedSchedule.md) §6). This premise bounds
it. It follows from "drift-free clocks after GST" (Section 5.1
(`sec:coda:description`)) if a timer running at GST shows a non-negative
elapsed time then, which the paper does not say: it is a finding about the
paper, and only the latency constant takes it.

If `i` enters `V` at a time before GST, `expire_timer i V` happens at some
step whose time is at most `GST + 5Δ`. -/
def TimerBounded (Δ : time) (r : TCodaRun th time) : Prop :=
  ∀ (m : Nat) (i : node) (V : view), ¬ nset.is_byz i = true → EntersAt r i V m →
    r.clk m < r.gst →
      ∃ n, r.lbl n = .expire_timer i V ∧ r.clk (n + 1) ≤ r.gst + 5 • Δ

end Premises

/-- `W` is the view `j` places above `V`, `V + j`, through the immediate
successor relation `vord.next`. -/
def ViewPlus : view → Nat → view → Prop
  | V, 0, W => W = V
  | V, j + 1, W => ∃ U, ViewPlus V j U ∧ vord.next U W

/-- **(L-rotation)** — among every `k` consecutive views, one has a correct
leader.

"Every later view `V` has a leader, `leader(V)`, which rotates round-robin
among the validators" (Section 5.1 (`sec:coda:description`)): with `n`
validators of which at least `2f+1` are correct, every `n` consecutive
views contain a correct leader. The premise is about the theory's leader
schedule, not about the run. -/
def LeaderRotation (k : Nat) (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ V : view, ∃ (j : Nat) (W : view), j < k ∧ ViewPlus V j W ∧ CorrectLeader th W

/-! ## Admissibility -/

/-- **The admissible runs of Coda** at the delay bound `Δ`: the premises of
Design §7.1 over Coda's labels.

(L-finite), "each validator executes only finitely many handlers in any
finite time interval" (Section 3 (`sec:model`)), is not a field: every
`TLRun` has an unbounded clock (`TLRun.clk_unbounded`), so only finitely
many steps happen before any given time. What the consumer does (give
inputs, not stop) is not here either: the claims carry it as antecedents. -/
structure Admissible [AddCommMonoid time] (Δ : time) (r : TCodaRun th time) : Prop where
  /-- (N-delivery). -/
  delivery : Delivery Δ r
  /-- (L-eager). -/
  eager : Eager r
  /-- (C-none). -/
  noCrash : NoCrashAfterGst r
  /-- (T-punctual). -/
  punctual : TimerPunctual Δ r
  /-- (L-rotation), for some window length. -/
  rotation : ∃ k, LeaderRotation k th

/-- **The runs under which Coda's decision has a constant** at the delay
bound `Δ` and the rotation window `k`: the admissible runs, with
(L-rotation) at the named window `k`, since the constant contains it, and
(T-bounded). A separate predicate, not a stronger `Admissible`: the
eventual termination and the two-delay decision do not need either, and
their consumers keep the weaker premise
([FixedSchedule.md](../../docs/FixedSchedule.md) §6). -/
structure BoundedAdmissible [AddCommMonoid time] (Δ : time) (k : Nat) (r : TCodaRun th time) :
    Prop where
  /-- The premises of `Admissible`. -/
  admissible : Admissible Δ r
  /-- (L-rotation), at the window `k`. -/
  rotation : LeaderRotation k th
  /-- (T-bounded). -/
  bounded : TimerBounded Δ r

/-- **`Admissible` on the contract's runs**: the run has a labelling, a
`TCodaRun` with the same states, clock and GST, that is admissible. The
labels are the witness of how the run was scheduled, which a `TimedRun`
does not carry. This is the form the contract's field
`FallbackConsensusTemporal.Admissible` takes. -/
def TimedAdmissible [AddCommMonoid time] (Δ : time) (tr : TimedCodaRun th time) : Prop :=
  ∃ r : TCodaRun th time,
    (∀ n, tr.at' n = r.at' n) ∧ (∀ n, tr.clk n = r.clk n) ∧ tr.gst = r.gst ∧ Admissible Δ r

/-- **`BoundedAdmissible` on the contract's runs**: the run has a
labelling, a `TCodaRun` with the same states, clock and GST, that is
`BoundedAdmissible`, as `TimedAdmissible` reads `Admissible`. -/
def TimedBoundedAdmissible [AddCommMonoid time] (Δ : time) (k : Nat) (tr : TimedCodaRun th time) :
    Prop :=
  ∃ r : TCodaRun th time,
    (∀ n, tr.at' n = r.at' n) ∧ (∀ n, tr.clk n = r.clk n) ∧ tr.gst = r.gst ∧
      BoundedAdmissible Δ k r

end Runs

/-! ## The claims, stated

`Prop`-valued definitions, asserted nowhere. -/

section Claims

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {time : Type} [LinearOrder time] [AddCommMonoid time]

/-- **Termination with a late start** — Lemma 12 (`lem:coda:termination`)
in the form of the remark that follows it (Appendix B (`app:coda`)).

"Suppose that every correct validator starts Coda and none stops taking
part, and let `T₀ = max(GST, T_start)`, where `T_start` is the time at
which the last correct validator starts. […] The termination proofs thus
hold with `T₀` in place of GST: every correct validator decides by time
`τ(V*) + 5Δ`, where `V*` is the first view greater than 1 that no correct
validator enters before `T₀` and whose leader is correct."

In an admissible run: if `T₀ ≥ GST`, every correct validator has started
with some input by `T₀`, and no correct validator ever stops, then `V*`
exists, some correct validator enters it first at a state `m`, and every
correct validator has decided by `r.clk m + 5Δ`, that is, by
`τ(V*) + 5Δ`. -/
def TerminationClaim (Δ : time) (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ r : TCodaRun th time, Admissible Δ r →
    ∀ T₀ : time, r.gst ≤ T₀ →
      (∀ i, ¬ nset.is_byz i = true → ∃ n x, r.clk n ≤ T₀ ∧ StartedWith (r.at' n) i x) →
      (∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i) →
      ∃ (V : view) (m : Nat), IsVStar r T₀ V ∧ FirstCorrectEntryAt r V m ∧
        ∀ i, ¬ nset.is_byz i = true →
          ∃ n x, r.clk n ≤ r.clk m + 5 • Δ ∧ HasDecided (r.at' n) i x

/-- **Termination** — Lemma 12 (`lem:coda:termination`) as the paper states
it.

"Assume that every correct validator starts Coda by GST and that no correct
validator stops taking part. Coda (Algorithm 2) satisfies termination.
Moreover, every correct validator decides by time `τ(V*) + 5Δ`, where `V*`
is the first post-GST view greater than 1 whose leader is correct."

`TerminationClaim` at `T₀ = GST`, written out. -/
def TerminationGstClaim (Δ : time) (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ r : TCodaRun th time, Admissible Δ r →
    (∀ i, ¬ nset.is_byz i = true → ∃ n x, r.clk n ≤ r.gst ∧ StartedWith (r.at' n) i x) →
    (∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ HasStopped (r.at' n) i) →
    ∃ (V : view) (m : Nat), IsVStar r r.gst V ∧ FirstCorrectEntryAt r V m ∧
      ∀ i, ¬ nset.is_byz i = true →
        ∃ n x, r.clk n ≤ r.clk m + 5 • Δ ∧ HasDecided (r.at' n) i x

/-- **The decision with a constant** — Coda's latency bound `ℓ`, the
statement `BoundedDecision` of [FixedSchedule.md](../../docs/FixedSchedule.md)
§6 over Coda's runs.

The paper expects a constant grace period after GST (Section 3
(`sec:model`)); Lemma 12 (`lem:coda:termination`) and the remark after it
bound the decision by `τ(V*) + 5Δ`, which is not a constant, since how long
after `T₀` the view `V*` is entered depends on the run. This claim asks for
a constant, from the time of the last input.

In a run admissible for the bound at the rotation window `k`: if `t ≥ GST`,
every correct validator has started with some input by `t`, and no correct
validator has stopped at any state up to `t + ℓ`, then every correct
validator has decided by `t + ℓ`. The condition on stopping covers only the
interval the bound covers: in Quantum Chorus validators do stop. -/
def BoundedDecisionClaim (Δ : time) (k : Nat) (ℓ : time)
    (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ r : TCodaRun th time, BoundedAdmissible Δ k r →
    ∀ t : time, r.gst ≤ t →
      (∀ i, ¬ nset.is_byz i = true → ∃ n x, r.clk n ≤ t ∧ StartedWith (r.at' n) i x) →
      (∀ i, ¬ nset.is_byz i = true → ∀ n, r.clk n ≤ t + ℓ → ¬ HasStopped (r.at' n) i) →
      ∀ i, ¬ nset.is_byz i = true →
        ∃ n x, r.clk n ≤ t + ℓ ∧ HasDecided (r.at' n) i x

/-- **The two-delay decision of the leaderless view** — the contract's
field `unanimous_fast` ([Interfaces.lean](../Interfaces.lean)) over Coda's
runs, antecedent for antecedent.

"When all correct validators start Coda at the same time, after GST, with
the same meta-block, this view decides within two message delays" (Section 5
(`sec:fallback-implementation`), the leaderless view), with the condition on
stopping that the proof of Lemma 8 (`lem:qv:acc-f`) supplies.

In an admissible run: if every correct validator has started with the same
input `x` by a time `t ≥ GST` and with no input at any state before `t`,
and no correct validator has stopped by `t + Δ`, then every correct
validator has decided or stopped by `t + 2Δ`. -/
def UnanimousFastClaim (Δ : time) (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ r : TCodaRun th time, Admissible Δ r →
    ∀ (x : mb) (t : time), r.gst ≤ t →
      (∀ p, ¬ nset.is_byz p = true → ∃ n, r.clk n ≤ t ∧ StartedWith (r.at' n) p x) →
      (∀ p, ¬ nset.is_byz p = true → ∀ n y, ¬ t ≤ r.clk n → ¬ StartedWith (r.at' n) p y) →
      (∀ p, ¬ nset.is_byz p = true → ∀ n, r.clk n ≤ t + Δ → ¬ HasStopped (r.at' n) p) →
      ∀ p, ¬ nset.is_byz p = true →
        ∃ n, r.clk n ≤ t + Δ + Δ ∧
          ((∃ y, HasDecided (r.at' n) p y) ∨ HasStopped (r.at' n) p)

/-- **Every rule action disables itself.** After a rule action fires, the
same action with the same parameters is not enabled in the state it
produced. Without this (L-eager) could not be met: a rule that stayed
enabled would stop the clock for good.

Each rule's guard has a "not yet" condition that its own effect makes false
(the votes and the decision: "if `vote1_i[view_i] = NONE`", "if
`vote2_i[view_i] = NONE`", "if `p_i` has not decided yet"; the echo
function's "if `⟨ECHO, V, j, v⟩ ∉ echoes_i[V]`", Algorithm 2, line 22
(`ln:vc:fn_echo_if`); one accepted `VOTE2` per sender and view, Algorithm 2,
line 19 (`ln:vc:rule_one_vote2_per_sender`)), or, for the two view entries,
a bound on the current view that the entry moves past. -/
def EagerFiresOnceClaim (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ (st st' : ModelState node nodeset proposer entry mb view)
    (l : Coda.Label node nodeset proposer entry mb view),
    l.IsRule →
    (Coda.relationalTransitionSystem node nodeset proposer entry mb view).tr th st l st' →
    ¬ Enabled (Coda.relationalTransitionSystem node nodeset proposer entry mb view) th st' l

end Claims

/-! ## The two inputs are always accepted

The enabledness of Coda's inputs (Design §4.2, `input_enabled` and
`stop_enabled`): the model takes `start` and `stop` wherever the paper
lets a validator start or stop. The two proofs below are the only theorems
of this file. -/

section Enabledness

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]

/-- **`start` is enabled.** In every state, a correct validator that has not
started and has not stopped can start Coda with any input `x`. -/
theorem start_enabled (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) {i : node}
    (hi : ¬ nset.is_byz i = true) (hns : ¬ Started st i) (hnstop : ¬ HasStopped st i) (x : mb) :
    Enabled (Coda.relationalTransitionSystem node nodeset proposer entry mb view) th st
      (.start i x) := by
  simp only [Enabled, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp]
  refine ⟨_, hi, ?_, ?_, rfl⟩
  · simpa [instIsSubStateOfRefl.getFrom_id] using hnstop
  · intro V hV
    exact hns ⟨V, by simpa [instIsSubStateOfRefl.getFrom_id] using hV⟩

/-- **`stop` is enabled.** In every state, a correct validator that has not
stopped can stop taking part. -/
theorem stop_enabled (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) {i : node}
    (hi : ¬ nset.is_byz i = true) (hnstop : ¬ HasStopped st i) :
    Enabled (Coda.relationalTransitionSystem node nodeset proposer entry mb view) th st
      (.stop i) := by
  simp only [Enabled, Coda.relationalTransitionSystem, Coda.Next, Coda.NextAct, trSimp]
  exact ⟨_, hi, by simpa [instIsSubStateOfRefl.getFrom_id] using hnstop, rfl⟩

end Enabledness

end Coda

/-! ## The pinned trust base

The two enabledness theorems rest on the standard trio and nothing else.
Everything else in this file is a definition. -/

/--
info: 'Coda.start_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.start_enabled

/--
info: 'Coda.stop_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.stop_enabled
