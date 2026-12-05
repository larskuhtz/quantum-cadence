import Veil

/-! # Runs and timed runs of an abstract transition system

`Run` and `TimedRun`: infinite sequences of states of a transition system
given by an initial-state predicate and a transition relation, the second
with a clock and a global stabilisation time. The contracts' temporal levels
([Interfaces.lean](Interfaces.lean)) quantify over these; the labelled runs
of [Fairness.lean](Fairness.lean) and [Timed.lean](Timed.lean) forget their
labels into them. Carried over from the Cadence verification project (commit
`0d69ef5`), where these declarations sit in the contract file; here they
are a base file of their own, so that the fairness vocabulary does not
depend on the contracts.

The declarations are in the root namespace, as they are in Cadence.

**The clock belongs to the run, not to the state.** A module whose state has
no clock is timed without adding one. The clock is monotone and unbounded
(no Zeno runs), and nothing else is said about it: it may stand still over
any finite number of steps and may jump by any amount in one step. What
holds after `gst` is said by each implementation's admissibility predicate,
not here.

**Time.** A timed run takes a `time` type with Veil's `TotalOrder`; the
paper's `max(t, GST) + d` is written as `TimedRun.byGstBound` — "by `u + d`
for the least `u` above both `t` and `gst`" — so no decidability of the
order is needed. At a linear order this is `max t gst + d`
(`TimedRun.byGstBound_iff`, [Timed.lean](Timed.lean)). -/

/-- A run of a module: an infinite sequence of states, starting in an initial
state, each consecutive pair a transition. The temporal obligations of the
module contracts quantify over these. -/
structure Run (state : Type) (init : state → Prop) (trans : state → state → Prop) where
  /-- The state at each index. -/
  at' : Nat → state
  /-- The run starts in an initial state. -/
  starts : init (at' 0)
  /-- Each consecutive pair of states is a transition. -/
  steps : ∀ n, trans (at' n) (at' (n + 1))

namespace Run
variable {state : Type} {init : state → Prop} {trans : state → state → Prop}

/-- `P` holds at some point of the run. -/
def eventually (r : Run state init trans) (P : state → Prop) : Prop := ∃ n, P (r.at' n)

end Run

/-- A timed run: a run with a clock reading `clk n` at every index (the
paper's synchronized clocks), monotone and unbounded (no Zeno runs), and the
run's global stabilisation time `gst`. The clock belongs to the run, so a
module whose state has no clock is timed without adding one to its state. -/
structure TimedRun (state time : Type) [TotalOrder time]
    (init : state → Prop) (trans : state → state → Prop)
    extends Run state init trans where
  /-- The clock reading at each index. -/
  clk : Nat → time
  /-- The clock never runs backwards. -/
  clock_mono : ∀ n, TotalOrder.le (clk n) (clk (n + 1))
  /-- The clock passes every time: the run is not Zeno. -/
  clock_unbounded : ∀ t, ∃ n, TotalOrder.le t (clk n)
  /-- The run's global stabilisation time (GST); each implementation's
      `Admissible` says what holds after it. -/
  gst : time

namespace TimedRun
variable {state time : Type} [TotalOrder time]
  {init : state → Prop} {trans : state → state → Prop}

/-- `P` holds at some point of the run whose clock reads at most `t`
("by time `t`"). -/
def byTime (r : TimedRun state time init trans) (t : time) (P : state → Prop) : Prop :=
  ∃ n, TotalOrder.le (r.clk n) t ∧ P (r.at' n)

/-- The paper's "by time `max(t, GST) + d`", without `max`: `P` holds by
`u + d` where `u` is the least time above both `t` and the run's `gst`. -/
def byGstBound [Add time] (r : TimedRun state time init trans) (t d : time)
    (P : state → Prop) : Prop :=
  ∃ u, TotalOrder.le t u ∧ TotalOrder.le r.gst u ∧
    (∀ u', TotalOrder.le t u' → TotalOrder.le r.gst u' → TotalOrder.le u u') ∧
    r.byTime (u + d) P

end TimedRun
