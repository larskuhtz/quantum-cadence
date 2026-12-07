import QuantumCadence.Composed.Schedule
import QuantumCadence.Gate.Induction
import QuantumCadence.System.Timed

/-! # Composed.Basic — the run-level library of the composed system

Facts about timed runs of the composed system
([Schedule.lean](Schedule.lean)) that the composed claims share. Nothing
here is assumed: every lemma is proven from the models, the contracts and
the premises it names.

* **States along a run**: the reachable-state facts read at every index
  (the instance held for `s` is tagged `s`, an instance a correct validator
  participates in is opened, a completed slot is halted in and opened, an
  appended meta-block is finalized, a halted validator has finalized), and
  their monotonicity.
* **The one clock**: under the gate's admissibility the gate's clock is the
  run's (`os_clock_le`), so a correct validator participates in a slot only
  once the slot has started (`start_le_of_participating`).
* **(G-eager)** as a bound (`geager_by`): a handler that stays enabled while
  its effect is missing brings the effect by `max(clk, GST)`; and its three
  uses: participation upon an opening (`participates_by`), completion upon a
  halt (`completes_by`), and the append (`appends_by`).
* **The instances' runs**: `slotRun` read back on the composed run, and the
  contract's admissibility of a started instance (`slot_admissible`).

`Quantum Chorus` facts used here that its model does not state as a
property: a chunk of proposer `p` is sent only once `p`'s validator
participates (`chunk_participating`). -/

open QuantumCadence
open scoped QuantumCadence.Timed

set_option linter.unusedSectionVars false

namespace Composed

open Classical

attribute [local instance] Gate.natSlotOrder

/-! ## A fact about Quantum Chorus: a chunk is sent by a participant -/

section Chunk

variable {node nodeset proposer val vvec pvec fmb entry mb time fbstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited val] [Inhabited vvec]
  [Inhabited pvec] [Inhabited fmb] [Inhabited entry] [Inhabited mb] [Inhabited time]
  [Inhabited fbstate]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [time_ord : TotalOrder time]
  [fb : FallbackConsensusSafety node proposer entry mb fbstate (fun n => nset.is_byz n)]

set_option hygiene false in
/-- The transition system of Quantum Chorus. -/
local notation "QSys" => QChorus.relationalTransitionSystem node nodeset proposer val vvec pvec fmb entry mb time fbstate

/-- **A chunk of proposer `p` is sent only once `p`'s validator
participates**: only `propose` sends one, and it starts participation. -/
theorem chunk_participating {th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate}
    {st : QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)}
    (hr : (QSys).reachable th st) :
    ∀ p R w, st.msg_chunk p R w = true → st.local_participating (th.pnode p) = true := by
  induction hr with
  | init st _ hi =>
    intro p R w h
    simp [QChorus.msg_chunk.init hi p R w] at h
  | step st st' _ hn ih =>
    obtain ⟨l, htr⟩ := hn
    intro p R w h
    by_cases hin : QChorus.Label.isInput l
    · cases l with
      | participate i =>
        rw [QChorus.participate.frame_msg_chunk htr] at h
        exact QChorus.local_participating.mono htr _ (ih p R w h)
      | decline i e =>
        rw [QChorus.decline.frame_msg_chunk htr] at h
        exact QChorus.local_participating.mono htr _ (ih p R w h)
      | propose i q v =>
        by_cases hq : p = q ∧ w = v
        · obtain ⟨rfl, -⟩ := hq
          rw [(QChorus.propose_chunk_tr htr).1]
          exact QChorus.propose_participates_tr htr
        · have hne : p ≠ q ∨ w ≠ v := by tauto
          rw [QChorus.propose_chunk_frame_tr htr p R w hne] at h
          exact QChorus.local_participating.mono htr _ (ih p R w h)
      | _ => exact absurd hin id
    · rw [QChorus.msg_chunk_internal hin htr] at h
      exact QChorus.local_participating.mono htr _ (ih p R w h)

/-- Turn an enabledness goal of Quantum Chorus into the action's guards. -/
local macro "qchorus_enabled" : tactic =>
  `(tactic| (simp only [Enabled, QChorus.relationalTransitionSystem, QChorus.Next, QChorus.NextAct]
             simp only [trSimp]
             simp +unfoldPartialApp [
               Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
               Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
               Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
               instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
               instIsSubReaderOfRefl.readFrom_id, and_assoc]))

set_option maxHeartbeats 4000000 in
/-- `participate i` is enabled for a correct validator that is no proposer
and does not participate. -/
theorem enabled_participate
    {th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate}
    {st : QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)}
    {i : node} (hi : ¬ nset.is_byz i = true) (hp : ∀ P, th.pnode P ≠ i)
    (hn : ¬ st.local_participating i = true) :
    Enabled (QSys) th st (.participate i) := by
  qchorus_enabled
  simp only [Bool.not_eq_true] at *
  exact ⟨hi, hp, hn⟩

set_option maxHeartbeats 4000000 in
/-- `propose i p v` is enabled for the correct validator of proposer `p`
that does not participate, has sent no chunk of `p`, with a root `v` that
passes the check. -/
theorem enabled_propose
    {th : QChorus.Theory node nodeset proposer val vvec pvec fmb entry mb time fbstate}
    {st : QChorus.State (QChorus.FieldAbstractType node nodeset proposer val vvec pvec fmb entry mb time fbstate)}
    {i : node} {p : proposer} {v : val} (hi : ¬ nset.is_byz i = true) (hp : th.pnode p = i)
    (hn : ¬ st.local_participating i = true) (hc : ∀ R w, ¬ st.msg_chunk p R w = true)
    (hg : th.good v = true) (hb : v ≠ th.bot) :
    Enabled (QSys) th st (.propose i p v) := by
  qchorus_enabled
  simp only [Bool.not_eq_true] at *
  exact ⟨hi, hp, hn, hc, hg, hb⟩

end Chunk

/-! ## Enabledness of the glue's handlers -/

section GlueEnabled

variable {node nodeset slot proposal mb time ostate scstate : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited slot] [Inhabited proposal] [Inhabited mb]
  [Inhabited time] [Inhabited ostate] [Inhabited scstate]
  [nset : ByzNodeSet node nodeset] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [orch : OrchestratorSafety node slot ostate time (fun n => nset.is_byz n)]
  [sc : SlotConsensusSafety slot node proposal mb scstate (fun n => nset.is_byz n)]
  {th : Glue.Theory node nodeset slot proposal mb time ostate scstate}
  {st : Glue.State (Glue.FieldAbstractType node nodeset slot proposal mb time ostate scstate)}

set_option hygiene false in
/-- The transition system of the glue. -/
local notation "GSys" => Glue.relationalTransitionSystem node nodeset slot proposal mb time ostate scstate

/-- Turn an enabledness goal of the glue into the action's guards. -/
local macro "glue_enabled" : tactic =>
  `(tactic| (simp only [Enabled, Glue.relationalTransitionSystem, Glue.Next, Glue.NextAct]
             simp only [trSimp]
             simp +unfoldPartialApp [
               Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
               Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
               Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
               instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
               instIsSubReaderOfRefl.readFrom_id, and_assoc]))

set_option maxHeartbeats 4000000 in
/-- `on_open i s n` is enabled once its guards hold. -/
theorem enabled_on_open {i : node} {s : slot} {n : scstate} (h1 : ¬ nset.is_byz i = true)
    (h2 : orch.opened st.os i s) (h3 : ¬ th.is_proposer i s = true)
    (h4 : ¬ sc.participating (st.sc_state s) i) (h5 : sc.participate (st.sc_state s) i n) :
    Enabled (GSys) th st (.on_open i s n) := by
  glue_enabled
  simp only [Bool.not_eq_true] at *
  exact ⟨h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 4000000 in
/-- `on_propose i s p n` is enabled once its guards hold. -/
theorem enabled_on_propose {i : node} {s : slot} {p : proposal} {n : scstate}
    (h1 : ¬ nset.is_byz i = true) (h2 : orch.opened st.os i s) (h3 : th.is_proposer i s = true)
    (h4 : ¬ sc.participating (st.sc_state s) i) (h5 : sc.propose (st.sc_state s) i p n) :
    Enabled (GSys) th st (.on_propose i s p n) := by
  glue_enabled
  simp only [Bool.not_eq_true] at *
  exact ⟨h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 4000000 in
/-- `on_halt i s n` is enabled once its guards hold. -/
theorem enabled_on_halt {i : node} {s : slot} {n : ostate} (h1 : ¬ nset.is_byz i = true)
    (h2 : orch.opened st.os i s) (h3 : sc.halted (st.sc_state s) i)
    (h4 : ¬ orch.completed st.os i s) (h5 : orch.complete st.os i s n) :
    Enabled (GSys) th st (.on_halt i s n) := by
  glue_enabled
  simp only [Bool.not_eq_true] at *
  exact ⟨h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 4000000 in
/-- `append i s x` is enabled once its guards hold. -/
theorem enabled_append {i : node} {s : slot} {x : mb} (h1 : ¬ nset.is_byz i = true)
    (h2 : sc.finalized (st.sc_state s) i x) (h3 : ∀ X, ¬ st.local_appended i s X = true)
    (h4 : ∀ S0, TotalOrder.le S0 s ∧ S0 ≠ s → ∃ X, st.local_appended i S0 X = true) :
    Enabled (GSys) th st (.append i s x) := by
  glue_enabled
  simp only [Bool.not_eq_true] at *
  exact ⟨h1, h2, h3, fun S0 a b => h4 S0 ⟨a, b⟩⟩

end GlueEnabled

/-! ## Along a composed run -/

section Run

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [vord : TotalOrderWithMinimum view]
  {c : Config node nodeset ℕ proposer root time view}
  {th : GTheory node nodeset ℕ proposer root time view} {r : TSysRun c th}

/-- `0 < Δ` gives a time after every time. -/
theorem noMaxOrder_of_pos {Δ : time} (hΔ : 0 < Δ) : NoMaxOrder time :=
  ⟨fun t => ⟨t + Δ, lt_add_of_pos_right t hΔ⟩⟩

/-! ### Reachable-state facts at every index -/

/-- The instance held for slot `x` is tagged `x`. -/
theorem tagged (n x : ℕ) : ((r.at' n).sc_state x).1 = x :=
  Glue.reachable_sc_tagged (orch := orchOf c) (sc := scOf c) (r.reachable n) x

/-- Slot `x`'s instance state is a reachable state of Quantum Chorus at the
slot's configuration. -/
theorem sc_reachable (n x : ℕ) :
    (System.rts (c.slotCfg x)).reachable (System.qtheory (c.slotCfg x)) ((r.at' n).sc_state x).2 := by
  have h : (scOf c).reachable ((r.at' n).sc_state x) :=
    Glue.reachable_sc_reachable (orch := orchOf c) (sc := scOf c) (r.reachable n) x
  have ht : ((r.at' n).sc_state x).1 = x := tagged n x
  generalize (r.at' n).sc_state x = q at h ht ⊢
  obtain ⟨y, q⟩ := q
  cases ht
  exact h

/-- A correct validator participates in a slot's instance only once it has
opened the slot. -/
theorem opened_of_participating {n : ℕ} {i : node} {s : ℕ} (hi : QChorus.Correct i)
    (h : (scOf c).participating ((r.at' n).sc_state s) i) : Gate.Opened (r.at' n).os i s :=
  Glue.reachable_participating_opened (orch := orchOf c) (sc := scOf c) (r.reachable n) i s ⟨hi, h⟩

/-- A correct validator completes only slots it has halted in. -/
theorem halted_of_completed {n : ℕ} {i : node} {s : ℕ} (hi : QChorus.Correct i)
    (h : Gate.Completed (r.at' n).os i s) : HaltedIn (r.at' n) i s :=
  Glue.reachable_completed_halted (orch := orchOf c) (sc := scOf c) (r.reachable n) i s ⟨hi, h⟩

/-- An appended meta-block is finalized by the slot's instance. -/
theorem finalized_of_appended {n : ℕ} {i : node} {s : ℕ} {x : System.Block proposer root}
    (hi : QChorus.Correct i) (h : Glue.AppendedIn (r.at' n) i s x) :
    (scOf c).finalized ((r.at' n).sc_state s) i x :=
  Glue.reachable_appended_finalized (orch := orchOf c) (sc := scOf c) (r.reachable n) i s x ⟨hi, h⟩

/-- A halted correct validator has finalized: the contract's
`halted_finalized`. -/
theorem finalized_of_halted {n : ℕ} {i : node} {s : ℕ} (hi : QChorus.Correct i)
    (h : HaltedIn (r.at' n) i s) : ∃ x, (scOf c).finalized ((r.at' n).sc_state s) i x :=
  (scOf c).halted_finalized _
    (Glue.reachable_sc_reachable (orch := orchOf c) (sc := scOf c) (r.reachable n) s) i hi h

/-! ### Monotonicity -/

/-- A property of the gate's state preserved by its transitions holds ever
after. -/
theorem orch_mono {Q : OState node nodeset ℕ time → Prop}
    (hQ : ∀ s s', (orchOf c).trans s s' → Q s → Q s') {m n : ℕ} (hmn : m ≤ n)
    (h : Q (r.at' m).os) : Q (r.at' n).os :=
  r.mono (P := fun st => Q st.os) (fun k hk => by
    by_cases hs : (orchC c th).isSub (r.lbl k)
    · obtain ⟨_, ht⟩ := (orchC c th).step _ _ _ (r.steps k) hs
      exact hQ _ _ ht hk
    · show Q ((orchC c th).proj (r.at' (k + 1)))
      rw [(orchC c th).frame _ _ _ (r.steps k) hs]
      exact hk) h n hmn

/-- A property of slot `x`'s instance preserved by its transitions holds
ever after. -/
theorem slot_mono {x : ℕ} {Q : SCState node nodeset ℕ proposer root time view → Prop}
    (hQ : ∀ s s', (scOf c).trans s s' → Q s → Q s') {m n : ℕ} (hmn : m ≤ n)
    (h : Q ((r.at' m).sc_state x)) : Q ((r.at' n).sc_state x) :=
  r.mono (P := fun st => Q (st.sc_state x)) (fun k hk => by
    by_cases hs : (slotC c th x).isSub (r.lbl k)
    · obtain ⟨_, ht⟩ := (slotC c th x).step _ _ _ (r.steps k) hs
      exact hQ _ _ ht hk
    · show Q ((slotC c th x).proj (r.at' (k + 1)))
      rw [(slotC c th x).frame _ _ _ (r.steps k) hs]
      exact hk) h n hmn

theorem opened_mono {i : node} {s : ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : Gate.Opened (r.at' m).os i s) : Gate.Opened (r.at' n).os i s :=
  orch_mono (Q := fun st => Gate.Opened st i s)
    (fun _ _ ht hq => by obtain ⟨_, htr⟩ := ht; exact Gate.opened_mono_tr htr i s hq) hmn h

theorem completed_mono {i : node} {s : ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : Gate.Completed (r.at' m).os i s) : Gate.Completed (r.at' n).os i s :=
  orch_mono (Q := fun st => Gate.Completed st i s)
    (fun _ _ ht hq => by obtain ⟨_, htr⟩ := ht; exact Gate.completed_mono_tr htr i s hq) hmn h

theorem participating_mono {i : node} {s : ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : (scOf c).participating ((r.at' m).sc_state s) i) :
    (scOf c).participating ((r.at' n).sc_state s) i :=
  slot_mono (Q := fun st => (scOf c).participating st i)
    (fun _ _ ht hq => (scOf c).participating_mono _ _ i ht hq) hmn h

theorem declined_mono {i : node} {s : ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : (scOf c).declined ((r.at' m).sc_state s) i) :
    (scOf c).declined ((r.at' n).sc_state s) i :=
  slot_mono (Q := fun st => (scOf c).declined st i)
    (fun _ _ ht hq => (scOf c).declined_mono _ _ i ht hq) hmn h

theorem halted_mono {i : node} {s : ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : HaltedIn (r.at' m) i s) : HaltedIn (r.at' n) i s :=
  slot_mono (Q := fun st => (scOf c).halted st i)
    (fun _ _ ht hq => (scOf c).halted_mono _ _ i ht hq) hmn h

theorem finalized_mono {i : node} {s : ℕ} {x : System.Block proposer root} {m n : ℕ} (hmn : m ≤ n)
    (h : (scOf c).finalized ((r.at' m).sc_state s) i x) :
    (scOf c).finalized ((r.at' n).sc_state s) i x :=
  slot_mono (Q := fun st => (scOf c).finalized st i x)
    (fun _ _ ht hq => (scOf c).finalized_mono _ _ i x ht hq) hmn h

theorem appended_mono {i : node} {s : ℕ} {x : System.Block proposer root} {m n : ℕ} (hmn : m ≤ n)
    (h : Glue.AppendedIn (r.at' m) i s x) : Glue.AppendedIn (r.at' n) i s x :=
  r.mono (P := fun st => Glue.AppendedIn st i s x)
    (fun k hk => Glue.local_appended.mono (orch := orchOf c) (sc := scOf c) (r.steps k) i s x hk)
    h n hmn

/-! ### The one clock -/

/-- **The gate's clock is never ahead of the run's**: under the gate's
admissibility, its (S-clock) makes the gate's `now` the run's clock at the
gate's index covering `m`, which was entered no later than `m`. -/
theorem os_clock_le (h : OrchAdmissible r) (m : ℕ) : Gate.Clock (r.at' m).os ≤ r.clk m := by
  obtain ⟨p, rg, he, hs⟩ := h
  have h1 : (partRun p).at' ((stutterComp (orchC c th)).cover (liftRun (orchC c th) r).toLRun m) =
      (r.at' m).os := partRun_at'_cover p m
  have h2 : (partRun p).clk ((stutterComp (orchC c th)).cover (liftRun (orchC c th) r).toLRun m) ≤
      r.clk m := by
    rw [partRun_clk]
    exact r.clk_le_of_le (p.entry_cover_le m)
  have h3 := hs.2.clock_is_now ((stutterComp (orchC c th)).cover (liftRun (orchC c th) r).toLRun m)
  have h4 := congrArg (fun R => R.at' ((stutterComp (orchC c th)).cover
    (liftRun (orchC c th) r).toLRun m)) he
  have h5 := congrArg (fun R => R.clk ((stutterComp (orchC c th)).cover
    (liftRun (orchC c th) r).toLRun m)) he
  rw [← h1, ← h4]
  change Gate.Clock (rg.at' _) ≤ r.clk m
  rw [← h3]
  change (Gate.contractRun rg).clk _ ≤ r.clk m
  rw [h5]
  exact h2

/-- **No opening before the starting time, on the run's clock**: a correct
validator that has opened `s` at index `m` has `start(s) ≤ clk m`. -/
theorem start_le_of_opened (h : OrchAdmissible r) {m : ℕ} {i : node} {s : ℕ}
    (hi : QChorus.Correct i) (hop : Gate.Opened (r.at' m).os i s) :
    c.gate.start_time s ≤ r.clk m :=
  le_trans (Gate.reachable_opened_after_start
    (Glue.reachable_orch_reachable (orch := orchOf c) (sc := scOf c) (r.reachable m)) i s
    ⟨hi, hop⟩) (os_clock_le h m)

/-! ### (G-eager) -/

/-- **(G-eager) as a bound**: if from index `m` on a handler of correct `i`
is enabled whenever `P` fails, `P` holds by `max(clk m, GST)`. -/
theorem geager_by [NoMaxOrder time] (hge : GEager r) {m : ℕ} {i : node} (hi : QChorus.Correct i)
    {P : State node nodeset ℕ proposer root time view → Prop}
    (hen : ∀ n, m ≤ n → ¬ P (r.at' n) →
      ∃ l, Glue.IsHandler l ∧ Glue.Label.actor l = some i ∧ Enabled (rts c) th (r.at' n) l) :
    ∃ n, m ≤ n ∧ r.clk n ≤ max (r.clk m) r.gst ∧ P (r.at' n) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t', ht'⟩ := exists_gt (max (r.clk m) r.gst)
  obtain ⟨N, hN⟩ := r.clk_unbounded t'
  have hex : ∃ n, m ≤ n ∧ max (r.clk m) r.gst < r.clk n :=
    ⟨max m N, le_max_left _ _, lt_of_lt_of_le ht' (le_trans hN (r.clk_le_of_le (le_max_right _ _)))⟩
  let N1 := Nat.find hex
  have hN1 : m ≤ N1 ∧ max (r.clk m) r.gst < r.clk N1 := Nat.find_spec hex
  have hpos : m < N1 := by
    rcases Nat.lt_or_eq_of_le hN1.1 with h | h
    · exact h
    · exact absurd (h ▸ hN1.2) (not_lt.mpr (le_max_left _ _))
  obtain ⟨n, hn⟩ : ∃ n, N1 = n + 1 := ⟨N1 - 1, by omega⟩
  have hmn : m ≤ n := by omega
  have hcn : r.clk n ≤ max (r.clk m) r.gst := by
    by_contra hlt
    exact Nat.find_min hex (show n < N1 by omega) ⟨hmn, not_le.mp hlt⟩
  rw [hn] at hN1
  obtain ⟨l, hl, ha, hen'⟩ := hen n hmn (hcon n hmn hcn)
  have := hge n ⟨i, l, hi, hl, ha, hen'⟩ (lt_of_le_of_lt hcn hN1.2)
  exact absurd (lt_of_lt_of_le hN1.2 (le_trans this (le_max_right _ _))) (lt_irrefl _)

/-- **Participation upon an opening**: under (G-eager), a correct validator
that has opened `s` at index `m` participates in `s` by `max(clk m, GST)`,
through `on_open` or, for a proposer, `on_propose`. -/
theorem participates_by [NoMaxOrder time] (hpa : ProposersAgree c th) (hroot : RootAvailable c)
    (hge : GEager r) {m : ℕ} {i : node} {s : ℕ} (hi : QChorus.Correct i)
    (hop : Gate.Opened (r.at' m).os i s) :
    ∃ n, m ≤ n ∧ r.clk n ≤ max (r.clk m) r.gst ∧ (scOf c).participating ((r.at' n).sc_state s) i := by
  refine geager_by (P := fun st => (scOf c).participating (st.sc_state s) i) hge hi ?_
  intro n hmn hnp
  have hop' := opened_mono hmn hop
  have ht := tagged (r := r) n s
  have hreach := sc_reachable (r := r) n s
  rcases hq : (r.at' n).sc_state s with ⟨y, q⟩
  rw [hq] at ht hreach hnp
  simp only at ht
  subst ht
  by_cases hprop : th.is_proposer i y = true
  · obtain ⟨p, hp⟩ := (hpa i y).mp hprop
    obtain ⟨v, hv⟩ := hroot
    obtain ⟨q', htr⟩ := enabled_propose (fb := fbOf c) (th := System.qtheory (c.slotCfg y)) (st := q) (p := p)
      (v := some v) hi hp hnp
      (fun R w hc => hnp (by
        have := chunk_participating (fb := fbOf c) hreach p R w hc
        rw [show (System.qtheory (c.slotCfg y)).pnode p = i from hp] at this
        exact this))
      (by simpa [System.qtheory, System.good, Config.slotCfg] using hv) (by simp [System.qtheory])
    refine ⟨.on_propose i y (some v) (y, q'), trivial, rfl, ?_⟩
    exact enabled_on_propose (orch := orchOf c) (sc := scOf c) hi hop' hprop (by rw [hq]; exact hnp) (by rw [hq]; exact ⟨rfl, p, htr⟩)
  · obtain ⟨q', htr⟩ := enabled_participate (fb := fbOf c) (th := System.qtheory (c.slotCfg y)) (st := q) hi
      (fun P hP => hprop ((hpa i y).mpr ⟨P, hP⟩)) hnp
    refine ⟨.on_open i y (y, q'), trivial, rfl, ?_⟩
    exact enabled_on_open (orch := orchOf c) (sc := scOf c) hi hop' hprop (by rw [hq]; exact hnp) (by rw [hq]; exact ⟨rfl, htr⟩)

/-- **Completion upon a halt**: under (G-eager), a correct validator that
has opened `s` and halted in it at index `m` completes `s` by
`max(clk m, GST)`. -/
theorem completes_by [NoMaxOrder time] (hge : GEager r) {m : ℕ} {i : node} {s : ℕ}
    (hi : QChorus.Correct i) (hop : Gate.Opened (r.at' m).os i s) (hh : HaltedIn (r.at' m) i s) :
    ∃ n, m ≤ n ∧ r.clk n ≤ max (r.clk m) r.gst ∧ Gate.Completed (r.at' n).os i s := by
  refine geager_by (P := fun st => Gate.Completed st.os i s) hge hi ?_
  intro n hmn hnc
  obtain ⟨o', htr⟩ := Gate.enabled_complete_slot (th := c.gate) hi (opened_mono hmn hop) hnc
  exact ⟨.on_halt i s o', trivial, rfl,
    enabled_on_halt (orch := orchOf c) (sc := scOf c) hi (opened_mono hmn hop) (halted_mono hmn hh) hnc htr⟩

/-- **The append**: under (G-eager), a correct validator that has finalized
`x` in `s` at index `m`, with every smaller slot appended, has appended a
meta-block for `s` by `max(clk m, GST)`. -/
theorem appends_by [NoMaxOrder time] (hge : GEager r) {m : ℕ} {i : node} {s : ℕ}
    {x : System.Block proposer root} (hi : QChorus.Correct i)
    (hfin : (scOf c).finalized ((r.at' m).sc_state s) i x)
    (hpre : ∀ s' < s, ∃ X, Glue.AppendedIn (r.at' m) i s' X) :
    ∃ n, m ≤ n ∧ r.clk n ≤ max (r.clk m) r.gst ∧ ∃ X, Glue.AppendedIn (r.at' n) i s X := by
  refine geager_by (P := fun st => ∃ X, Glue.AppendedIn st i s X) hge hi ?_
  intro n hmn hna
  refine ⟨.append i s x, trivial, rfl, enabled_append (orch := orchOf c) (sc := scOf c) hi (finalized_mono hmn hfin)
    (fun X hX => hna ⟨X, hX⟩) (fun S0 hS0 => ?_)⟩
  obtain ⟨X, hX⟩ := hpre S0 (lt_of_le_of_ne hS0.1 hS0.2)
  exact ⟨X, appended_mono hmn hX⟩

/-! ### The instances' runs -/

/-- Slot `x`'s run at its `k`-th state: the instance's state at the index
it entered it. -/
theorem slotRun_at' {x : ℕ} (p : (slotC c th x).Projection r.toLRun) (k : ℕ) :
    (slotRun p).at' k = (r.at' (p.entry k)).sc_state x :=
  p.run_at'_entry k

theorem slotRun_clk {x : ℕ} (p : (slotC c th x).Projection r.toLRun) (k : ℕ) :
    (slotRun p).clk k = r.clk (p.entry k) := rfl

theorem slotRun_gst {x : ℕ} (p : (slotC c th x).Projection r.toLRun) :
    (slotRun p).gst = r.gst := rfl

/-- **"By time `t`" on slot `x`'s run is "by time `t`" on the composed run**,
reading the instance's state. -/
theorem slotRun_byTime_iff {x : ℕ} (p : (slotC c th x).Projection r.toLRun) (t : time)
    (P : SCState node nodeset ℕ proposer root time view → Prop) :
    (slotRun p).byTime t P ↔ ∃ m, r.clk m ≤ t ∧ P ((r.at' m).sc_state x) :=
  ⟨fun ⟨_, hk, hP⟩ => p.timed_back hk hP, fun ⟨_, hm, hP⟩ => p.timed_forward hm hP⟩

/-- The same for "by `max(t, GST) + d`". -/
theorem slotRun_byGstBound_iff {x : ℕ} (p : (slotC c th x).Projection r.toLRun) (t d : time)
    (P : SCState node nodeset ℕ proposer root time view → Prop) :
    (slotRun p).byGstBound t d P ↔ ∃ m, r.clk m ≤ max t r.gst + d ∧ P ((r.at' m).sc_state x) := by
  rw [TimedRun.byGstBound_iff, slotRun_byTime_iff]
  rfl

/-- The slot run's state covering composed index `m` is the instance's
state at `m`, entered no later. -/
theorem slotRun_cover {x : ℕ} (p : (slotC c th x).Projection r.toLRun) (m : ℕ) :
    (slotRun p).at' ((slotC c th x).cover r.toLRun m) = (r.at' m).sc_state x ∧
      (slotRun p).clk ((slotC c th x).cover r.toLRun m) ≤ r.clk m :=
  ⟨(p.proj_eq_run_cover m).symm, r.clk_le_of_le (p.entry_cover_le m)⟩

/-- Two labellings of a slot's run see the same states. -/
theorem slotRun_at'_eq {x : ℕ} (p p' : (slotC c th x).Projection r.toLRun) (k : ℕ) :
    (slotRun p).at' k = (slotRun p').at' k := rfl

/-- Two labellings of a slot's run see the same clock. -/
theorem slotRun_clk_eq {x : ℕ} (p p' : (slotC c th x).Projection r.toLRun) (k : ℕ) :
    (slotRun p).clk k = (slotRun p').clk k := rfl

end Run

/-! ## The slot consensus's timed level at the composed configuration -/

section Instance

variable {node nodeset proposer root time view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited time] [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : ByzNodeSetCounting node nodeset nset]
  [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [vord : TotalOrderWithMinimum view]
  [Fintype node] [Fintype proposer] [ByzNodeSetHonestQuorum node nodeset nset]

/-- **Coda's timed level** at the composed configuration's leader schedule,
at the rotation window `k`: `Coda.fallbackConsensusTemporal`, with
`ℓ_fb = (9k + 5)Δ`. -/
noncomputable abbrev codaT (c : Config node nodeset ℕ proposer root time view) {Δ : time}
    (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view) (k : ℕ) :=
  Coda.fallbackConsensusTemporal (System.codaTheory (c.slotCfg default)) hΔ
    (System.entryVectorsAreMetaBlocks _) hsucc k

/-- **Quantum Chorus's timed level of the slot-consensus contract** at the
composed configuration: `QChorus.slotConsensusTemporal` over Coda's timed
level, at the tolerance `d_sync = 3Δ`. So `d_tot = 3Δ` and
`ℓ_slot = 2Δ + 3Δ + (4Δ + (9k + 5)Δ) = Λ`. -/
noncomputable abbrev scT (c : Config node nodeset ℕ proposer root time view) {Δ : time}
    (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view) (k : ℕ) (hsch : OnSchedule Δ c) :=
  QChorus.slotConsensusTemporal (fb := fbOf c) (fun s => System.qtheory (c.slotCfg s)) Δ
    (codaT c hΔ hsucc k) (3 • Δ) hΔ (show (0 : time) ≤ (9 * k + 5) • Δ from nsmul_nonneg hΔ.le _)
    (nsmul_nonneg hΔ.le _) inferInstance
    ((QChorus.correctQuorumExists_iff_honestQuorum nset).mpr ⟨inferInstance⟩)
    (fun x => System.vectorsExist (c.slotCfg x)) (System.fbAcceptsInputs (c.slotCfg default))
    (fun x => ⟨hsch.path x, hsch.adopt x⟩)

/-- `ℓ_slot` at the composed configuration is `Λ`. -/
theorem scT_ℓ_slot (c : Config node nodeset ℕ proposer root time view) {Δ : time}
    (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view) (k : ℕ) (hsch : OnSchedule Δ c) :
    (scT c hΔ hsucc k hsch).ℓ_slot = Lam Δ k := by
  show 2 • Δ + 3 • Δ + (4 • Δ + (9 * k + 5) • Δ) = 9 • Δ + (9 * k + 5) • Δ
  rw [← add_assoc, ← add_nsmul, ← add_nsmul]

variable {c : Config node nodeset ℕ proposer root time view}
  {th : GTheory node nodeset ℕ proposer root time view} {r : TSysRun c th} {Δ : time}

/-- **A started instance is admissible for the slot consensus's timed
level**: `SlotAdmissible` with (L-rotation) at `k` gives the contract's
`Admissible` at Coda's window `k`. -/
theorem slot_admissible (hΔ : 0 < Δ) (hsucc : Coda.ViewsHaveSuccessors view) (k : ℕ)
    (hsch : OnSchedule Δ c) (hrot : Coda.LeaderRotation k (System.codaTheory (c.slotCfg default)))
    (hs : SlotAdmissible Δ r) {x : ℕ} (ht : Touched r x) :
    ∃ p : (slotC c th x).Projection r.toLRun, (scT c hΔ hsucc k hsch).Admissible (slotRun p) := by
  obtain ⟨p, hp⟩ := hs x ht
  refine ⟨p, QChorus.SlotAdmissible.mono (fb := fbOf c) (fun tr htr => ?_) hp⟩
  obtain ⟨r0, h1, h2, h3, hadm, htb⟩ := htr
  exact ⟨r0, h1, h2, h3, ⟨hadm, hrot, htb⟩⟩

end Instance

end Composed
