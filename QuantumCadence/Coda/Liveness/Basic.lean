import QuantumCadence.Coda.Liveness.Steps
import QuantumCadence.Coda.Compose

/-! # Coda.Liveness.Basic — the run-level lemma library for Coda

What a timed proof about Coda ([Schedule.lean](../Schedule.lean)) needs
about runs, collected once: the step-level facts of
[Steps.lean](Steps.lean) carried along a run, the premises of `Admissible`
read in the form a proof consumes them, and the reachable-state facts about
inputs that neither the model's invariants nor the contract instance state.
`Coda.unanimous_fast` ([UnanimousFast.lean](../UnanimousFast.lean)) is the
first user; Coda's termination is the next.

## Contents, by purpose

* **Generic run facts.** `first_change` (a row false at the start and true
  later was set by some step), `mono_from` (a fact preserved from some index
  on holds ever after), `exists_common_from` (finitely many "from some index
  on, by time `T`" facts hold together from one index on).
* **Monotone observables along a run** (`sent_run`, `entered_run`,
  `guard_run`, `timer_run`, `startedWith_run`, `stopped_run`,
  `decided_run`), and **received rows from GST on** under (C-none)
  (`holds_run`, `accLock_run`, `accNone_run`).
* **First events.** `exists_entersAt` (the first state at which a view is
  entered), `start_of_startedWith` (the start step behind an input record,
  with what it leaves true), `expire_of_timer` (the expiry behind an
  expired timer), `step_of_first` (the step that sets a row for the first
  time, with the row's setter lemma from [Steps.lean](Steps.lean)).
* **(T-punctual)**: `timer_not_before` (an entry at or after GST has no
  expired timer before `5Δ` later) and `timer_expires` (every entry's timer
  eventually expires).
* **(L-eager)**: `Quiescent` (no rule action of a correct validator is
  enabled) and `exists_quiescent` (from every state, a quiescent state
  follows before the clock passes `max(now, GST)`; from GST on, at the same
  clock value), with `settles` (an enabled rule fires or is disabled before
  the clock advances, in the form a proof uses) and `settles_ref` (the
  same from any index, before the clock passes `max(now, GST)`).
* **(N-delivery)**: `delivered` (a correct recipient that keeps the view of
  an alive message of a correct sender holds it by `max(τ, GST) + Δ`, and
  from then on).
* **Quorums**: `correct_of_gtt`, `correct_of_supermajority`.
* **Inputs**: `entered_startedWith` (a validator that has entered a view has
  an input record), `startedWith_entered`, `startedWith_unique`, and the
  contract's two enabledness fields in the form of Design §4.2,
  `input_enabled` and `stop_enabled'`. -/

namespace Coda

open Classical
open QuantumCadence

section Library

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]
  {th : Coda.Theory node nodeset proposer entry mb view}

/-- The Coda transition system, at the six sorts in scope. -/
local notation "CodaSys" => Coda.relationalTransitionSystem node nodeset proposer entry mb view

/-- A Boolean row cannot be both. -/
theorem false_of_true_false {b : Bool} (h₁ : b = true) (h₂ : b = false) : False := by
  rw [h₁] at h₂; exact Bool.noConfusion h₂

/-! ## Quorums -/

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] cnt vord in
/-- A set of `f+1` validators has a correct member. -/
theorem correct_of_gtt {Q : nodeset} (h : nset.greater_than_third Q) :
    ∃ S, nset.member S Q = true ∧ ¬ nset.is_byz S = true :=
  nset.greater_than_third_one_honest Q h

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] cnt vord in
/-- A supermajority has a correct member. -/
theorem correct_of_supermajority {Q : nodeset} (h : nset.supermajority Q) :
    ∃ S, nset.member S Q = true ∧ ¬ nset.is_byz S = true :=
  correct_of_gtt (nset.supermajority_greater_than_third Q h)

/-! ## Inputs, at reachable states

Three facts about the input record `aux_input` (`StartedWith`) that the
model's invariants do not state, by one induction over reachable states:
only `start` writes the record, it requires that no view is entered, and it
enters view 1; the other two entries require a current view. -/

/-- The three input facts, together: they are proved by one induction. -/
def InputFacts (st : ModelState node nodeset proposer entry mb view) : Prop :=
  (∀ i x, StartedWith st i x → Entered st i vord.zero) ∧
  (∀ i V, Entered st i V → ∃ x, StartedWith st i x) ∧
  (∀ i x y, StartedWith st i x → StartedWith st i y → x = y)

/-- The input facts hold in every reachable state. -/
theorem inputFacts {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) : InputFacts st := by
  induction hr with
  | init st _ hinit =>
    refine ⟨fun i x h => ?_, fun i V h => ?_, fun i x y h => ?_⟩ <;>
      first
      | exact (false_of_true_false h (Coda.aux_input.init hinit i x)).elim
      | exact (false_of_true_false h (Coda.local_entered.init hinit i V)).elim
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    obtain ⟨ha, hb, hc⟩ := ih
    refine ⟨fun i x h => ?_, fun i V h => ?_, fun i x y hx hy => ?_⟩
    · by_cases h0 : StartedWith st i x
      · exact entered_step htr (ha i x h0)
      · have hl := startedWith_set htr h0 h
        subst hl
        exact (start_effect htr).2.2.1
    · by_cases h0 : Entered st i V
      · obtain ⟨x, hx⟩ := hb i V h0
        exact ⟨x, startedWith_step htr hx⟩
      · rcases entered_set htr h0 h with ⟨x, rfl, -⟩ | ⟨v, x, rfl⟩ | ⟨x, rfl⟩
        · exact ⟨x, (start_effect htr).2.1⟩
        · obtain ⟨-, -, ⟨C, ⟨hC, -⟩, -⟩, -⟩ := (enter_next_enabled_iff st i v V x).mp ⟨st', htr⟩
          obtain ⟨y, hy⟩ := hb i C hC
          exact ⟨y, startedWith_step htr hy⟩
        · obtain ⟨-, -, ⟨C, ⟨hC, -⟩, -⟩, -⟩ := (catch_up_enabled_iff st i V x).mp ⟨st', htr⟩
          obtain ⟨y, hy⟩ := hb i C hC
          exact ⟨y, startedWith_step htr hy⟩
    · by_cases hx0 : StartedWith st i x <;> by_cases hy0 : StartedWith st i y
      · exact hc i x y hx0 hy0
      · have hl := startedWith_set htr hy0 hy
        subst hl
        exact absurd (ha i x hx0) ((start_effect htr).1 _)
      · have hl := startedWith_set htr hx0 hx
        subst hl
        exact absurd (ha i y hy0) ((start_effect htr).1 _)
      · have hlx := startedWith_set htr hx0 hx
        have hly := startedWith_set htr hy0 hy
        rw [hlx] at hly
        injection hly

/-- **A validator that has entered a view has an input record** (in every
reachable state): views are entered only after `start`, which records the
input. -/
theorem entered_startedWith {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) {i : node} {V : view} (h : Entered st i V) :
    ∃ x, StartedWith st i x :=
  (inputFacts hr).2.1 i V h

/-- A validator with an input record has entered view 1. -/
theorem startedWith_entered {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) {i : node} {x : mb} (h : StartedWith st i x) :
    Entered st i vord.zero :=
  (inputFacts hr).1 i x h

/-- A validator inputs at most one meta-block. -/
theorem startedWith_unique {st : ModelState node nodeset proposer entry mb view}
    (hr : (CodaSys).reachable th st) {i : node} {x y : mb} (hx : StartedWith st i x)
    (hy : StartedWith st i y) : x = y :=
  (inputFacts hr).2.2 i x y hx hy

/-- **The contract's `input_enabled`** (Design §4.2), for Coda: in a
reachable state, a correct party that has not stopped and has no input yet
can input any meta-block — the contract's `input` (Coda's `start`) has a
successor state. -/
theorem input_enabled (th : Coda.Theory node nodeset proposer entry mb view)
    {st : ModelState node nodeset proposer entry mb view}
    (hr : (Coda.fallbackConsensusSafety th).reachable st) {p : node}
    (hp : ¬ nset.is_byz p = true) (hns : ¬ (Coda.fallbackConsensusSafety th).stopped st p)
    (hnin : ∀ y, ¬ (Coda.fallbackConsensusSafety th).hasInput st p y) (x : mb) :
    ∃ st', (Coda.fallbackConsensusSafety th).input st p x st' :=
  start_enabled th st hp (fun ⟨_, hV⟩ => by
    obtain ⟨y, hy⟩ := entered_startedWith (th := th) hr hV
    exact hnin y hy) hns x

/-- **The contract's `stop_enabled`** (Design §4.2), for Coda: in a reachable
state, a correct party that has not stopped can stop — the contract's
`stop` (Coda's `stop`) has a successor state. The primed name keeps it apart
from [Schedule.lean](../Schedule.lean)'s `stop_enabled`, which it rests on
and which holds at every state. -/
theorem stop_enabled' (th : Coda.Theory node nodeset proposer entry mb view)
    {st : ModelState node nodeset proposer entry mb view}
    (_hr : (Coda.fallbackConsensusSafety th).reachable st) {p : node}
    (hp : ¬ nset.is_byz p = true) (hns : ¬ (Coda.fallbackConsensusSafety th).stopped st p) :
    ∃ st', (Coda.fallbackConsensusSafety th).stop st p st' :=
  stop_enabled th st hp hns

/-! ## Runs -/

variable {time : Type} [LinearOrder time]

/-- **The step that sets a row.** A state predicate false at the start of a
run and true at index `n` turns true at some step `k < n`. -/
theorem first_change (r : TCodaRun th time) (P : ModelState node nodeset proposer entry mb view → Prop)
    (h0 : ¬ P (r.at' 0)) {n : Nat} (hn : P (r.at' n)) :
    ∃ k, k < n ∧ ¬ P (r.at' k) ∧ P (r.at' (k + 1)) := by
  induction n with
  | zero => exact absurd hn h0
  | succ n ih =>
    by_cases hp : P (r.at' n)
    · obtain ⟨k, hk, h1, h2⟩ := ih hp
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, hp, hn⟩

/-- **Preserved from `m` on, so true from `m` on.** -/
theorem mono_from (r : TCodaRun th time) {P : ModelState node nodeset proposer entry mb view → Prop}
    {m : Nat} (hstep : ∀ k, m ≤ k → P (r.at' k) → P (r.at' (k + 1))) (hm : P (r.at' m)) :
    ∀ n, m ≤ n → P (r.at' n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n hmn ih => exact hstep n hmn ih

/-- **Finitely many facts that each hold from some index on, by time `T`,
hold together from one index on, by time `T`.** The index-predicate form of
`TLRun.withinFrom_forall` ([Timed.lean](../../Timed.lean)): "from `n` on" is
monotone in `n` by itself, so no monotonicity of a state predicate is
needed, which is what received rows (cleared by a crash) require. -/
theorem exists_common_from (r : TCodaRun th time) {α : Type} (P : α → Nat → Prop) (N : Nat)
    (T : time) (hN : r.clk N ≤ T) :
    ∀ xs : List α, (∀ a ∈ xs, ∃ n, N ≤ n ∧ r.clk n ≤ T ∧ ∀ k, n ≤ k → P a k) →
      ∃ n, N ≤ n ∧ r.clk n ≤ T ∧ ∀ a ∈ xs, ∀ k, n ≤ k → P a k
  | [], _ => ⟨N, le_rfl, hN, by simp⟩
  | a :: xs, h => by
    obtain ⟨na, hna, hca, hPa⟩ := h a (by simp)
    obtain ⟨nx, hnx, hcx, hPx⟩ := exists_common_from r P N T hN xs (fun b hb => h b (by simp [hb]))
    refine ⟨max na nx, le_trans hna (le_max_left _ _), ?_, fun b hb k hk => ?_⟩
    · rcases le_total na nx with hle | hle
      · rw [max_eq_right hle]; exact hcx
      · rw [max_eq_left hle]; exact hca
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hPa k (le_trans (le_max_left _ _) hk)
      · exact hPx b hb' k (le_trans (le_max_right _ _) hk)

/-- `exists_common_from` over a finite type, for the members satisfying `C`. -/
theorem exists_common_from_fintype (r : TCodaRun th time) {α : Type} [Fintype α] (C : α → Prop)
    (P : α → Nat → Prop) (N : Nat) (T : time) (hN : r.clk N ≤ T)
    (h : ∀ a, C a → ∃ n, N ≤ n ∧ r.clk n ≤ T ∧ ∀ k, n ≤ k → P a k) :
    ∃ n, N ≤ n ∧ r.clk n ≤ T ∧ ∀ a, C a → ∀ k, n ≤ k → P a k := by
  obtain ⟨n, hNn, hc, hP⟩ := exists_common_from r (fun a k => C a → P a k) N T hN
    (Finset.univ : Finset α).toList (fun a _ => by
      by_cases ha : C a
      · obtain ⟨n, h1, h2, h3⟩ := h a ha
        exact ⟨n, h1, h2, fun k hk _ => h3 k hk⟩
      · exact ⟨N, le_rfl, hN, fun _ _ hC => absurd hC ha⟩)
  exact ⟨n, hNn, hc, fun a ha k hk => hP a (by simp) k hk ha⟩

/-! ### Monotone observables along a run -/

/-- A sent message stays sent along the run. -/
theorem sent_run (r : TCodaRun th time) {s : node} {msg : Msg proposer entry mb view} {m n : Nat}
    (h : Sent (r.at' m) s msg) (hmn : m ≤ n) : Sent (r.at' n) s msg :=
  r.mono (P := fun st => Sent st s msg) (fun k hk => sent_step (r.steps k) hk) h n hmn

/-- An entered view stays entered along the run. -/
theorem entered_run (r : TCodaRun th time) {i : node} {V : view} {m n : Nat}
    (h : Entered (r.at' m) i V) (hmn : m ≤ n) : Entered (r.at' n) i V :=
  r.mono (P := fun st => Entered st i V) (fun k hk => entered_step (r.steps k) hk) h n hmn

/-- A guard stays along the run. -/
theorem guard_run (r : TCodaRun th time) {i : node} {V : view} {x : mb} {m n : Nat}
    (h : GuardIs (r.at' m) i V x) (hmn : m ≤ n) : GuardIs (r.at' n) i V x :=
  r.mono (P := fun st => GuardIs st i V x) (fun k hk => guard_step (r.steps k) hk) h n hmn

/-- An expired timer stays expired along the run. -/
theorem timer_run (r : TCodaRun th time) {i : node} {V : view} {m n : Nat}
    (h : TimerExpired (r.at' m) i V) (hmn : m ≤ n) : TimerExpired (r.at' n) i V :=
  r.mono (P := fun st => TimerExpired st i V) (fun k hk => timer_step (r.steps k) hk) h n hmn

/-- The input record stays along the run. -/
theorem startedWith_run (r : TCodaRun th time) {i : node} {x : mb} {m n : Nat}
    (h : StartedWith (r.at' m) i x) (hmn : m ≤ n) : StartedWith (r.at' n) i x :=
  r.mono (P := fun st => StartedWith st i x) (fun k hk => startedWith_step (r.steps k) hk) h n hmn

/-- A stop stays along the run. -/
theorem stopped_run (r : TCodaRun th time) {i : node} {m n : Nat}
    (h : HasStopped (r.at' m) i) (hmn : m ≤ n) : HasStopped (r.at' n) i :=
  r.mono (P := fun st => HasStopped st i) (fun k hk => stopped_step (r.steps k) hk) h n hmn

/-- A decision stays along the run. -/
theorem decided_run (r : TCodaRun th time) {i : node} {x : mb} {m n : Nat}
    (h : HasDecided (r.at' m) i x) (hmn : m ≤ n) : HasDecided (r.at' n) i x :=
  r.mono (P := fun st => HasDecided st i x) (fun k hk => decided_step (r.steps k) hk) h n hmn

/-! ### Received rows, from GST on

A received row is cleared only by its owner's `crash`, and under (C-none)
a correct validator does not crash at or after GST. -/

/-- Under (C-none), no step at or after GST is a crash of a correct
validator. -/
theorem not_crash_of_gst_le (r : TCodaRun th time) (hnc : NoCrashAfterGst r) {i : node}
    (hi : ¬ nset.is_byz i = true) {m k : Nat} (hm : r.gst ≤ r.clk m) (hmk : m ≤ k) :
    r.lbl k ≠ .crash i := fun hl =>
  absurd (hnc k i hi hl) (not_lt.mpr (le_trans hm (r.clk_le_of_le (Nat.le_succ_of_le hmk))))

/-- **A held message stays held from GST on** (C-none). -/
theorem holds_run (r : TCodaRun th time) (hnc : NoCrashAfterGst r) {i s : node}
    (hi : ¬ nset.is_byz i = true) {msg : Msg proposer entry mb view} {m n : Nat}
    (hm : r.gst ≤ r.clk m) (h : Holds (r.at' m) i s msg) (hmn : m ≤ n) : Holds (r.at' n) i s msg :=
  mono_from r (P := fun st => Holds st i s msg)
    (fun k hk hh => holds_step (r.steps k) (not_crash_of_gst_le r hnc hi hm hk) hh) h n hmn

/-- An accepted `VOTE2` with a lock stays accepted from GST on (C-none). -/
theorem accLock_run (r : TCodaRun th time) (hnc : NoCrashAfterGst r) {i s : node}
    (hi : ¬ nset.is_byz i = true) {V : view} {x g : mb} {m n : Nat}
    (hm : r.gst ≤ r.clk m) (h : AccLock (r.at' m) i s V x g) (hmn : m ≤ n) :
    AccLock (r.at' n) i s V x g :=
  mono_from r (P := fun st => AccLock st i s V x g)
    (fun k hk hh => accLock_step (r.steps k) (not_crash_of_gst_le r hnc hi hm hk) hh) h n hmn

/-- An accepted `VOTE2` without a lock stays accepted from GST on (C-none). -/
theorem accNone_run (r : TCodaRun th time) (hnc : NoCrashAfterGst r) {i s : node}
    (hi : ¬ nset.is_byz i = true) {V : view} {g : mb} {m n : Nat}
    (hm : r.gst ≤ r.clk m) (h : AccNone (r.at' m) i s V g) (hmn : m ≤ n) :
    AccNone (r.at' n) i s V g :=
  mono_from r (P := fun st => AccNone st i s V g)
    (fun k hk hh => accNone_step (r.steps k) (not_crash_of_gst_le r hnc hi hm hk) hh) h n hmn

/-! ### First events -/

/-- **The first state at which a view is entered.** -/
theorem exists_entersAt (r : TCodaRun th time) {i : node} {V : view} {n : Nat}
    (h : Entered (r.at' n) i V) : ∃ m, m ≤ n ∧ EntersAt r i V m := by
  refine ⟨Nat.find (p := fun m => Entered (r.at' m) i V) ⟨n, h⟩, Nat.find_min' _ h,
    Nat.find_spec (p := fun m => Entered (r.at' m) i V) ⟨n, h⟩, fun k hk => ?_⟩
  exact Nat.find_min (p := fun m => Entered (r.at' m) i V) ⟨n, h⟩ hk

/-- **The start behind an input record.** If `i` has input `x` at index `n`,
then some step `k < n` is `start i x`: before it `i` had entered no view,
and after it `i` has input `x`, has entered view 1 for the first time (at
index `k + 1`), with guard `x`, and has broadcast `VOTE1(1, x)`. -/
theorem start_of_startedWith (r : TCodaRun th time) {i : node} {x : mb} {n : Nat}
    (h : StartedWith (r.at' n) i x) :
    ∃ k, k < n ∧ r.lbl k = .start i x ∧ (∀ V, ¬ Entered (r.at' k) i V) ∧
      EntersAt r i vord.zero (k + 1) ∧ StartedWith (r.at' (k + 1)) i x ∧
      GuardIs (r.at' (k + 1)) i vord.zero x ∧ Sent (r.at' (k + 1)) i (.vote1 vord.zero x) := by
  obtain ⟨k, hk, h0, h1⟩ := first_change r (fun st => StartedWith st i x)
    (fun h => false_of_true_false h (Coda.aux_input.init r.starts i x)) h
  have hl := startedWith_set (r.steps k) h0 h1
  have htr := r.steps k
  rw [hl] at htr
  obtain ⟨hne, hsw, hent, hg, hv⟩ := start_effect htr
  refine ⟨k, hk, hl, hne, ⟨hent, fun j hj hj' => ?_⟩, hsw, hg, hv⟩
  exact hne _ (entered_run r hj' (Nat.le_of_lt_succ hj))

/-- **The expiry behind an expired timer.** -/
theorem expire_of_timer (r : TCodaRun th time) {i : node} {V : view} {n : Nat}
    (h : TimerExpired (r.at' n) i V) : ∃ k, k < n ∧ r.lbl k = .expire_timer i V := by
  obtain ⟨k, hk, h0, h1⟩ := first_change r (fun st => TimerExpired st i V)
    (fun h => false_of_true_false h (Coda.env_timer.init r.starts i V)) h
  exact ⟨k, hk, timer_set (r.steps k) h0 h1⟩

/-- **The step that first sets a row**, for a row false initially: the step
`k` that turns it true, with its pre- and post-state, so that a setter lemma
of [Steps.lean](Steps.lean) names the action. -/
theorem step_of_first (r : TCodaRun th time) {P : ModelState node nodeset proposer entry mb view → Prop}
    (hinit : ¬ P (r.at' 0)) {n : Nat} (h : P (r.at' n)) :
    ∃ k, k < n ∧ ¬ P (r.at' k) ∧ P (r.at' (k + 1)) ∧
      (CodaSys).tr th (r.at' k) (r.lbl k) (r.at' (k + 1)) := by
  obtain ⟨k, hk, h0, h1⟩ := first_change r P hinit h
  exact ⟨k, hk, h0, h1, r.steps k⟩

/-! ### (T-punctual) -/

section Punctual

variable [AddCommMonoid time]

/-- **No expired timer before `5Δ` after an entry at or after GST.** -/
theorem timer_not_before {Δ : time} (r : TCodaRun th time) (hp : TimerPunctual Δ r) {i : node}
    (hi : ¬ nset.is_byz i = true) {V : view} {m : Nat} (hm : EntersAt r i V m)
    (hg : r.gst ≤ r.clk m) {n : Nat} (h : TimerExpired (r.at' n) i V) :
    r.clk m + 5 • Δ ≤ r.clk n := by
  obtain ⟨k, hk, hl⟩ := expire_of_timer r h
  exact le_trans (hp.notEarly m i V hi hm hg k hl) (r.clk_le_of_le hk)

/-- **Every entry's timer eventually expires**: at `5Δ` after the entry if
it is at or after GST (`onTime`), at some time otherwise (`beforeGst`). -/
theorem timer_expires {Δ : time} (r : TCodaRun th time) (hp : TimerPunctual Δ r) {i : node}
    (hi : ¬ nset.is_byz i = true) {V : view} {m : Nat} (hm : EntersAt r i V m) :
    ∃ n, TimerExpired (r.at' n) i V := by
  obtain ⟨n, hl⟩ : ∃ n, r.lbl n = .expire_timer i V := by
    by_cases hg : r.gst ≤ r.clk m
    · obtain ⟨n, hl, -⟩ := hp.onTime m i V hi hm hg
      exact ⟨n, hl⟩
    · exact hp.beforeGst m i V hi hm (lt_of_not_ge hg)
  have htr := r.steps n
  rw [hl] at htr
  exact ⟨n + 1, expire_timer_effect htr⟩

end Punctual

/-! ### (L-eager) -/

/-- No rule action of a correct validator is enabled at `st`: the state in
which the clock may advance. -/
def Quiescent (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) : Prop :=
  ∀ l : Coda.Label node nodeset proposer entry mb view, l.IsRule → ¬ nset.is_byz l.actor = true →
    ¬ Enabled (CodaSys) th st l

/-- **From every state a quiescent state follows, before the clock passes
`max(now, GST)`** (L-eager). If no index from `n` on with clock at most
`ref n` were quiescent, (L-eager) would keep the clock at most `ref n` for
ever, against the unbounded clock — provided some time lies above `ref n`.
-/
theorem exists_quiescent (r : TCodaRun th time) (he : Eager r) (n : Nat)
    (hT : ∃ T, r.ref n < T) :
    ∃ j, n ≤ j ∧ r.clk j ≤ r.ref n ∧ Quiescent th (r.at' j) := by
  by_contra hcon
  push Not at hcon
  have hstay : ∀ j, n ≤ j → r.clk j ≤ r.ref n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact r.clk_le_ref n
    | succ j hnj ih =>
      have hq := hcon j hnj ih
      simp only [Quiescent, not_forall, not_not] at hq
      obtain ⟨l, hrule, hact, hen⟩ := hq
      exact le_trans (he j ⟨l, hrule, hact, hen⟩) (max_le ih (r.gst_le_ref n))
  obtain ⟨T, hT⟩ := hT
  obtain ⟨k, hk⟩ := r.clk_unbounded T
  exact absurd (lt_of_lt_of_le hT hk) (not_lt.mpr (hstay (max n k) (le_max_left _ _) |>.trans'
    (r.clk_le_of_le (le_max_right _ _))))

/-- **From GST on, a quiescent state follows at the same clock value.** -/
theorem exists_quiescent_of_gst_le (r : TCodaRun th time) (he : Eager r) {n : Nat}
    (hg : r.gst ≤ r.clk n) (hT : ∃ T, r.clk n < T) :
    ∃ j, n ≤ j ∧ r.clk j = r.clk n ∧ Quiescent th (r.at' j) := by
  rw [← r.ref_eq_of_gst_le hg] at hT
  obtain ⟨j, hnj, hc, hq⟩ := exists_quiescent r he n hT
  rw [r.ref_eq_of_gst_le hg] at hc
  exact ⟨j, hnj, le_antisymm hc (r.clk_le_of_le hnj), hq⟩

/-- **An enabled rule fires or is disabled before the clock advances**
(L-eager), in the form a proof uses. Let `l` be a rule action of a correct
validator and `G` a goal. If at every index from `n` on whose clock is still
`r.clk n` (at or after GST), `G` holds or `l` is enabled, then `G` holds at
one of them. Typically `G` is the rule's effect (or something that disables
it), and the hypothesis is the rule's enabledness lemma with its guards
discharged where `G` fails. -/
theorem settles (r : TCodaRun th time) (he : Eager r) {n : Nat} (hg : r.gst ≤ r.clk n)
    (hT : ∃ T, r.clk n < T) {l : Coda.Label node nodeset proposer entry mb view} (hrule : l.IsRule)
    (hact : ¬ nset.is_byz l.actor = true) {G : ModelState node nodeset proposer entry mb view → Prop}
    (h : ∀ j, n ≤ j → r.clk j = r.clk n → G (r.at' j) ∨ Enabled (CodaSys) th (r.at' j) l) :
    ∃ j, n ≤ j ∧ r.clk j = r.clk n ∧ G (r.at' j) := by
  obtain ⟨j, hnj, hc, hq⟩ := exists_quiescent_of_gst_le r he hg hT
  rcases h j hnj hc with hG | hen
  · exact ⟨j, hnj, hc, hG⟩
  · exact absurd hen (hq l hrule hact)

/-- **An enabled rule fires or is disabled before the clock passes
`max(now, GST)`** (L-eager): `settles` from any index, before GST too. If at
every index from `n` on whose clock is at most `max(r.clk n, GST)`, `G`
holds or `l` is enabled, then `G` holds at one of them. -/
theorem settles_ref (r : TCodaRun th time) (he : Eager r) (n : Nat) (hT : ∃ T, r.ref n < T)
    {l : Coda.Label node nodeset proposer entry mb view} (hrule : l.IsRule)
    (hact : ¬ nset.is_byz l.actor = true) {G : ModelState node nodeset proposer entry mb view → Prop}
    (h : ∀ j, n ≤ j → r.clk j ≤ r.ref n → G (r.at' j) ∨ Enabled (CodaSys) th (r.at' j) l) :
    ∃ j, n ≤ j ∧ r.clk j ≤ r.ref n ∧ G (r.at' j) := by
  obtain ⟨j, hnj, hc, hq⟩ := exists_quiescent r he n hT
  rcases h j hnj hc with hG | hen
  · exact ⟨j, hnj, hc, hG⟩
  · exact absurd hen (hq l hrule hact)

/-! ### (N-delivery) -/

/-- **Delivery, in usable form** (N-delivery, C-none). Let `s` and `i` be
correct and `m` an index. If `s`'s message `msg` stays alive, and `i` keeps
its view, at every index from `m` whose clock is at most `max(τ, GST) + Δ`
(`τ = r.clk m`), then `i` holds `msg` from some index `n ≥ m` with clock at
most `max(τ, GST) + Δ`, and from then on. The receive action cannot be
disabled while `i` keeps the view, so the premise's escape clause does not
apply; and the clock at `n` is at least GST, from which a held message is
not lost. -/
theorem delivered [AddCommMonoid time] {Δ : time} (r : TCodaRun th time) (hd : Delivery Δ r)
    (hnc : NoCrashAfterGst r) {s i : node} (hs : ¬ nset.is_byz s = true)
    (hi : ¬ nset.is_byz i = true) {msg : Msg proposer entry mb view} {m : Nat}
    (halive : ∀ n, m ≤ n → r.clk n ≤ r.ref m + Δ → Alive (r.at' n) s msg)
    (hkeeps : ∀ n, m ≤ n → r.clk n ≤ r.ref m + Δ → Keeps (r.at' n) i msg.viewOf) :
    ∃ n, m ≤ n ∧ r.clk n ≤ r.ref m + Δ ∧ ∀ k, n ≤ k → Holds (r.at' k) i s msg := by
  obtain ⟨n, hmn, hlo, hhi, hh⟩ := hd s i msg m hs hi halive
  have hheld : Holds (r.at' n) i s msg := by
    rcases hh with hh | hdis
    · exact hh
    · exact absurd ((recv_enabled_iff (th := th) _ i s msg).mpr
        ⟨hi, Or.inr (halive n hmn hhi).1, hkeeps n hmn hhi⟩) hdis
  exact ⟨n, hmn, hhi, fun k hk =>
    holds_run r hnc hi (le_trans (r.gst_le_ref m) hlo) hheld hk⟩

end Library

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.entered_startedWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.entered_startedWith

/--
info: 'Coda.input_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.input_enabled

/--
info: 'Coda.stop_enabled'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.stop_enabled'

/--
info: 'Coda.exists_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.exists_quiescent

/--
info: 'Coda.settles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.settles

/--
info: 'Coda.delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.delivered

/--
info: 'Coda.timer_expires' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.timer_expires
