# Quantum Chorus witness: the premises of the timed results are jointly satisfiable

Working note on [QuantumCadence/QChorus/Witness.lean](../../QuantumCadence/QChorus/Witness.lean)
(namespace `QChorus.Witness`). It builds with no warnings
(`scripts/container.sh build QuantumCadence.QChorus.Witness`; no
`QChorus/Proofs/*` or `Coda/Proofs/*` module was re-solved). Every result of
the list below is pinned with `#guard_msgs` at
`[propext, Classical.choice, Quot.sound]`. There is no `sorry`, no `axiom`
and no `native_decide`. The file imports only `System`, `QChorus.Halting`
and `QChorus.ConcreteQuorum`.

## What is proven

Premises on runs, one theorem each, at `Δ = 1`:

* `run_delivery : NDelivery 1 run`
* `run_eager : LEager run`
* `run_instant : LInstant 1 run`
* `run_clock : SClock run`
* `run_timely : STimely 1 run`
* `run_participate : AllParticipate run`
* `run_fbAdmissible : ∀ {Δ} (T : FallbackConsensusTemporal … Δ), FbAdmissible T run`

Configuration hypotheses: `cfg_valid : cfg.Valid` (the model's
`assumption`s, which also give `run.holds`), `cqe : CorrectQuorumExists`,
`qc : QuorumCounts 1`, `ff : FewFaults 1`, `sconfig : SConfig thW 1`. The
vectors existing and the fallback accepting inputs are `System.vectorsExist cfg`
and `System.fbAcceptsInputs cfg`. The quorum system is passed explicitly
(`@… nsetW`) wherever it appears in a statement.

`premises_satisfiable` is the conjunction of all of them: `cfg.Valid`,
`0 < 1`, `Finite (Fin 4)`, `Finite Unit`, `CorrectQuorumExists`,
`VectorsExist`, `FbAcceptsInputs`, `SConfig`, `QuorumCounts 1`,
`FewFaults 1`, and the seven premises on runs.

Sanity corollaries, obtained by applying the library theorems to this run:

* `run_finalize_after_halt i : FinalizedBy run i 1`, from
  `QChorus.finalize_after_halt` (validator 0 halted by 0, `i` participates
  by 0);
* `run_halting_by i : HaltedBy run i 1`, from `QChorus.halting_by` (every
  validator finalized by 0);
* `run_halting_bound i : HaltedBy run i 2`, from `QChorus.halting_bound`.

Direct statements:

* `run_finalizes i (hi : Correct i)`: `run.lbl (60 + i) = .fast_finalize i X`,
  its clock is `≤ 2`, and `FinalizedAs (run.at' (61 + i)) i X`;
* `run_halts i (hi : Correct i)`: `run.lbl (80 + i) = .halt i X`, its clock is
  `≤ 2`, and `i` has halted at `80 + i + 1`;
* `run_fast_only` (unpinned): no `local_input`, no `aux_fin_fb`, at any
  index.

## The model as built

* **Quorum system.** `nsetW := Concrete.allCorrect 1`: `Fin 4`, `f = 1`,
  nobody Byzantine. Supermajority is `≥ 3` members and "more than a third"
  is `≥ 2` (`supermajority_w`, `gtt_w`). Its counting facts are `cntW`
  (`byzNodeSetFinGen_counting`). An `example` checks that instance search
  finds exactly `nsetW`.
* **Configuration `cfg`.** It has one proposer (`proposer := Unit`,
  `pnode () = 0`) and `root := Unit`, with every root good. Time and views
  are `ℕ` (`natViewOrder`). The deadlines are `t_dead = 1`, `t_path = 2`,
  `t_adopt = 3`, so `SConfig` holds at `Δ = 1`. The leader schedule is
  `System.witnessConfig`'s: view 0 is leaderless and validator 0 leads
  every later view.
* **Vectors.** `E` is the vote, `F` the path vote `(true, some ())` and `X`
  the meta-block. Each maps the proposer to `some ()`.
* **The run.** `st n` is a closed formula in `n`, and so is `lblAt n`. In
  the table, `i, s` range over `Fin 4`:

  | indices | label | Algorithm 1 |
  |---|---|---|
  | 0 | `propose 0 () (some ())` | line 36 |
  | 1–3 | `participate i` | |
  | 4–7 | `recv_chunk i` | |
  | 8–11 | `vote i E` | line 46 |
  | 12–27 | `recv_vote i s E` (index `12 + 4i + s`) | |
  | 28–31 | `entry_fast i () (some ())` | line 49 |
  | 32–35 | `pathvote i F` | line 58 |
  | 36–39 | `speculate i X` | line 62 |
  | 40–55 | `recv_pathvote i s F` | |
  | 56–59 | `note_fast i () (some ())` | |
  | 60–63 | `fast_finalize i X` | line 65 |
  | 64–79 | `recv_finalized i s X` | |
  | 80–83 | `halt i X` (Coda `stop i` inside) | line 76 |
  | ≥ 84 | `tick (n − 83)` | |

  The clock is `clk n = now = n − 84`, so it reads 0 for indices 0–84 and
  then rises one per step. GST is 0. Coda's state is `codaStart` with
  `local_stopped j` set from index `81 + j` on.
* **Proof arrangement.** Each step lemma (`step_*`) unfolds the transition
  with one simp set (`wexpose`, plus `wcoda` for the Coda `stop` inside
  `halt`). It then closes each conjunct with `grind`, `omega`, function
  extensionality, or the explicit quorum `[0, 1, 2, 3]`. `steps` dispatches
  on the phase through the `lbl_*` lemmas. The run-premise proofs rest on
  two lemmas: `halted_tail` (every validator has halted from index 84) and
  `rule_disabled` (no rule enabled there, by the `Active` conjunct of each
  `Liveness.enabled_*_iff`).

## Deviations from the brief

* **No Byzantine validator.** `FewFaults f` allows `⌊f/2⌋` Byzantine
  validators, which is none at `f = 1`. So the requirement that `FewFaults 1`
  hold in the same model as `QuorumCounts 1` forces `Concrete.allCorrect 1`;
  this is the option the brief offered. A model with a Byzantine validator
  would need `f ≥ 2`, `n = 7` (`halfFaulty`). In this witness `FewFaults 1`
  really holds; nothing was left unwitnessed.
* **One proposer, `Unit` roots.** Every vector has one entry. A configuration
  with several proposers changes only the index arithmetic.
* **The whole slot runs at clock 0**, and every validator has halted by
  clock 0. This includes the path votes, which go out at clock 0 rather
  than at `D + Δ = 2`. (L-eager) forces this: a rule that is enabled must
  fire before the clock moves. `pathvote` is enabled as soon as every
  proposer has a fast entry, which is the paper's own trigger (Design §5.3,
  "The trigger of Step 3"). So a run in which path votes wait for `D + Δ`
  does not meet (L-eager).
* **`run_fbAdmissible` is stated for every `T`**, not only for Coda's
  temporal instance. It holds because the premise's antecedent is false.
* The statements `run_finalizes` / `run_halts` give the step index, the
  label and the clock bound. That is more than "finalized/halted by clock 2"
  and implies it.

## Findings

No premise was hard or impossible to meet. Every premise and configuration
hypothesis was met as stated; none was weakened.

1. **Once every validator has halted, the premises on runs put no
   obligation on the run.** A halted validator has no enabled rule and no
   enabled receipt, because every enabledness lemma starts with `Active`.
   This has two consequences:
   * (L-eager) constrains only clock steps, and every clock step here comes
     after index 84.
   * (N-delivery) is met for **every** message, including messages "sent"
     after the slot, since message sets persist. The delivery step is
     `max N 84`, through the disjunct "the receipt is not enabled". In this
     run every message is in fact received before index 84 as well, but the
     proof does not need that.

   This matches the design: the paper's premises bind only active correct
   validators. It does mean that a run that halts quickly meets the network
   premises cheaply.
2. **(L-instant) holds by index order alone.** Every step whose clock
   reads past `max(τ, GST) + 1` lies at an index `> max N 84`, so the
   delivery step comes first (`deliver_early`). The proof never inspects
   the labels.
3. **`FbAdmissible` is vacuous in this run.** No correct validator inputs to
   Coda, so the antecedent `∃ n i a, Correct i ∧ fb.hasInput …` is false and
   `T.Admissible (partRun p)` is never needed. **This witness therefore says
   nothing about whether the fallback's timing model can hold on a composed
   run.** That is the job of the second witness below.
4. **`STimely` and `AllParticipate` are trivial here.** The slot is at clock
   0 with `D = 1` and `Δ = 1`, so `s = 0` works. With `GST = 0` both
   halting results' `max(…, GST)` terms reduce to the participation and
   halt times.
5. **Technical notes for anyone repeating the construction.**
   * **Do not let simp split vector equations.** Veil's simproc
     `Veil.funextEq` rewrites a function equation pointwise, which loses the
     witness of `∃ e, …` in a guard. Exclude it (`-Veil.funextEq`) and close
     the equations by `funext` and `grind`.
   * **Pin the function sorts' `Inhabited` instance.** The model's
     state/label types are elaborated against `Pi.instInhabited`. In a
     client file, instance search picks `instInhabitedForallOfMonad`, and
     the run's type then does not match the transition system's. The fix
     is `attribute [local instance high] Pi.instInhabited`.
   * **Rewrite the label chain directly.** `split`/`split_ifs` on the
     14-way `lblAt` chain exceeds simp's step limit, so each `lbl_*` lemma
     is an explicit `rw [lblAt, if_neg …, dif_neg …, dif_pos …]` chain.
   * **Handle the 18 rules one by one in `rule_disabled`.** One `first`
     over the 18 rule lemmas times out in `whnf`, because each mismatched
     alternative unfolds the transition system. It needs a `case` per
     constructor.
   * **Coda's `stop` inside `halt` needs `simp +instances`.** Without it,
     simp does not unfold `System.fbOf` / `Coda.fallbackConsensusSafety`
     at the instance argument of the `trans` projection.

## What a second witness, with the fallback running, needs

The goal is a composed run in which some correct validator gives Coda an
input, Coda decides, and the slot finalizes through `fallback_finalize`.
There, `FbAdmissible T run` must be proven for **Coda's** temporal instance
`T` (`Coda.Temporal`, whose `Admissible` is `TimedAdmissible Δ`). It can no
longer be proven for every `T`.

1. **Make the fast path fail without breaking a premise.** With every
   validator correct, the fast path appears forced, though this is not
   proven here. The argument:
   * (S-timely) puts the proposer's participation and GST at `D − Δ` or
     earlier.
   * (N-delivery) and (L-instant) then deliver every chunk before any vote
     at or after `D`. So every correct vote names the value.
   * The vote clause of (L-instant) puts those votes ahead of any fallback
     entry at `D + Δ`. So every correct validator holds a supermajority
     naming the value and takes the fast entry, not a fallback entry.

   A fallback run therefore needs a **Byzantine proposer**. Its node could,
   for example, send chunks to only two of the validators, so that no value
   and no `⊥` reaches a supermajority of votes. That leads through fallback
   entries and mixed path votes to adoption at `D + 2Δ` (`adopt_fb_*`),
   then `fb_input`. With a Byzantine node, `FewFaults 1` fails at `n = 4`.
   So either that witness drops `FewFaults` (it is only Lemma 7's
   hypothesis), or it moves to `n = 7`, `f = 2` (`halfFaulty`). A second
   proposer at a correct node would show a mixed meta-block.
2. **Run Coda inside the composed run.** Coda's steps occur as the
   composed system's `fb_step` labels, and `fb_input` / `halt` drive
   Coda's `input` / `stop`. `Coda/Witness.lean` is the template for Coda's
   own part. It shows a two-delay decision in the leaderless view at
   clock 0, then `stop` at clock 2. Its index layout would have to be
   interleaved with the Quantum Chorus phases.
3. **Prove `FbAdmissible T run` for Coda's `T`.** This means exhibiting a
   projection `p` of the stutter lift `liftRun (fbComponent thW) run`
   ([PartProjection.lean](../../QuantumCadence/PartProjection.lean)). Every
   composed step must be either a Coda transition or a stutter that Coda's
   `trans` allows. Then `TimedAdmissible 1 (partRun p)` must be proven: a
   labelled Coda run with the same states, clock and GST that meets Coda's
   premises. Those are N-delivery for Coda's messages, L-eager over Coda's
   rules (Design §7.1 lists them), C-none, T-punctual timers, and
   L-rotation. Two of these matter most for the layout:
   * **The Coda part is eager too.** Every enabled Coda rule must fire
     before the composed clock moves.
   * **Coda's timers expire on the composed clock.** Coda's `expire_timer`
     steps must sit at the clock readings that (T-punctual) prescribes.
4. **Meet Coda's temporal instance's hypotheses** at the chosen sorts:
   `Fintype` validators and proposers, `ByzNodeSetHonestQuorum` (the same
   hypothesis as `CorrectQuorumExists`, via
   `QChorus.correctQuorumExists_iff_honestQuorum`),
   `EntryVectorsAreMetaBlocks`, and `ViewsHaveSuccessors`.
5. **The halt still ends the obligations**, as in Finding 1. After every
   correct validator has echoed and halted, the idle `tick` tail works as
   in this witness, provided Coda's part is also quiet: every Coda rule
   disabled for a stopped validator, and no timer pending.

## The second witness: the fallback path, with Coda running

Working note on [QuantumCadence/System/Witness.lean](../../QuantumCadence/System/Witness.lean)
(namespace `System.FallbackWitness`) and its four parts under
`QuantumCadence/System/Witness/`. It builds with no warnings
(`scripts/container.sh build QuantumCadence.System.Witness`), and no
`QChorus/Proofs/*` or `Coda/Proofs/*` module was re-solved; those modules
were only replayed after other agents' comment edits. There is no `sorry`,
no `axiom` and no `native_decide`. Nothing imports the module yet: wiring
it into `QuantumCadence.lean` is left open, because no existing file was to
be edited.

### What is proven

Every premise on runs is its own theorem at `Δ = 1`, in
[Witness/Premises.lean](../../QuantumCadence/System/Witness/Premises.lean).
`run` is a `System.TimedRun cfg`, so each is at `fb := System.fbOf cfg`.

* `run_delivery : NDelivery 1 run`
* `run_eager : LEager run`
* `run_instant : LInstant 1 run`
* `run_clock : SClock run`
* `run_timely : STimely 1 run`
* `run_participate : AllParticipate run`

The seam:

* `run_codaAdmissible : System.CodaAdmissible cfg 1 run`
* `run_inputs : ∃ n i a, Correct i ∧ Coda.StartedWith (fbPart (run.at' n)) i a`,
  witnessed by `n = 50`, `i = 0`, `a = A`.
* Underneath both is `crun_admissible : Coda.Admissible 1 crun`. It proves
  Coda's run admissible directly, in
  [Witness/Coda.lean](../../QuantumCadence/System/Witness/Coda.lean).

The configuration hypotheses:

* `cfg_valid : cfg.Valid`
* `0 < 1`
* `Fintype (Fin 4)` and `Fintype Unit`, by instances
* `honestW : ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) witnessQuorums`,
  from `byzNodeSetFinGen_honest`
* `sconfig : cfg.t_path = cfg.t_dead + 1 ∧ cfg.t_adopt = cfg.t_dead + 2 • 1`
* `succW : Coda.ViewsHaveSuccessors ℕ`, from `natViewOrderEnum`

`premises_satisfiable` conjoins all of the above, in the vocabulary of
[Timed.lean](../../QuantumCadence/System/Timed.lean):

```lean
cfg.Valid ∧ (0 : ℕ) < 1 ∧ Nonempty (Fintype (Fin 4)) ∧ Nonempty (Fintype Unit) ∧
Nonempty (ByzNodeSetHonestQuorum (Fin 4) (ByzNSet 4) witnessQuorums) ∧
(cfg.t_path = cfg.t_dead + 1 ∧ cfg.t_adopt = cfg.t_dead + 2 • 1) ∧
Coda.ViewsHaveSuccessors ℕ ∧
NDelivery 1 run ∧ LEager run ∧ LInstant 1 run ∧ SClock run ∧ STimely 1 run ∧
AllParticipate run ∧ System.CodaAdmissible cfg 1 run ∧
(∃ n i a, Correct i ∧ Coda.StartedWith (fbPart (run.at' n)) i a)
```

The library theorems, applied to the run:

* `run_terminates : ∀ i, Correct i → ∃ n, HasFinalized (run.at' n) i`, by
  `System.termination`
* `run_eventually_halts : ∀ i, Correct i → ∃ n, Halted (run.at' n) i`, by
  `System.eventual_halting`
* `run_halting_by : ∀ i, Correct i → HaltedBy run i 4`, by
  `System.halting_by` from `finalized_by : FinalizedBy run i 3`

`System.accountability_f` is **not** applied, because its last premise is
false here:

```lean
accountability_f_vacuous : ¬ ∃ i, Correct i ∧ ¬ FinalizedBy run i (cfg.t_dead + 4 • 1)
```

Every correct validator finalizes at clock 3, and `D + 4Δ = 5`.

What the run does, stated directly:

* `run_inputs_at i`. Each correct validator inputs
  `A = fun _ => .val none` (the entry `val ⊥` for the one proposer) at
  clock 3, which is `D + 2Δ`:
  ```lean
  run.lbl (49 + i) = .fb_input i A ∧ run.clk (49 + i) = 3 ∧
    InputGiven (run.at' (50 + i)) i ∧ Coda.StartedWith (fbPart (run.at' (50 + i))) i A
  ```
* `run_decides n i y`. Coda decides `A`, and nothing else, at clock 3:
  ```lean
  Coda.HasDecided (fbPart (run.at' n)) i y ↔ i < 3 ∧ y = A ∧ 82 + i < n
  ```
* `run_finalizes i`. Each correct validator finalizes `Xb = fun _ => none`,
  excluding the Byzantine proposer, at clock 3, within Lemma 8's bound of 5:
  ```lean
  run.lbl (85 + i) = .fallback_finalize i A Xb ∧ run.clk (85 + i) = 3 ∧
    run.clk (85 + i) ≤ cfg.t_dead + 4 • 1 ∧ FinalizedAs (run.at' (86 + i)) i Xb
  ```
* `run_halts i`. Each correct validator halts at clock 3, and Coda records
  it as stopped:
  ```lean
  run.lbl (97 + i) = .halt i Xb ∧ run.clk (97 + i) = 3 ∧
    Halted (run.at' (98 + i)) i ∧ Coda.HasStopped (fbPart (run.at' (98 + i))) i
  ```

The following are pinned with `#guard_msgs in #print axioms` at
`[propext, Classical.choice, Quot.sound]`:

* the six premises, the seam theorems and `crun_admissible`
* `cfg_valid`, `succW` and `premises_satisfiable`
* the three applications and `accountability_f_vacuous`
* the four direct statements

`sconfig` (`⟨rfl, rfl⟩`, axioms `[propext]`) is covered by the pin on
`premises_satisfiable`.

### The schedule as built

The configuration:

* `Fin 4`, with validator 3 Byzantine. The quorum system is
  `System.witnessQuorums`, always a local instance.
* One proposer, at validator 3.
* One root, which passes the check.
* Time and views are `ℕ`. `Δ = 1`, GST is 0, and the deadlines `D`, `D + Δ`,
  `D + 2Δ` are 1, 2, 3.
* Coda's view `0` has no leader. Validator 0 leads every later view.

In the table, `i` and `s` range over `0, 1, 2`.

| Phase | Clock | Indices | Steps | Count |
|---|---|---|---|---|
| participation | 0 | 0–2 | `participate i` | 3 |
| the one chunk | 0 | 3 | `recv_chunk 0 () (some ())` | 1 |
| validator 0 votes | 0 | 4 | `vote 0 E1` | 1 |
| clock | 0 → 1 | 5 | `tick 1` | 1 |
| votes at `D` | 1 | 6–7 | `vote i E0` (`i = 1, 2`) | 2 |
| vote receipts | 1 | 8–16 | `recv_vote i s` | 9 |
| clock | 1 → 2 | 17 | `tick 2` | 1 |
| fallback entries | 2 | 18–20 | `entry_fb_bot i ()` | 3 |
| path votes | 2 | 21–23 | `pathvote i F0` | 3 |
| path-vote receipts | 2 | 24–32 | `recv_pathvote i s F0` | 9 |
| acceptances | 2 | 33–41 | `accept_fb i s () none` | 9 |
| clean sets | 2 | 42–44 | `fix_clean i () Q3` | 3 |
| clock | 2 → 3 | 45 | `tick 3` | 1 |
| adoptions | 3 | 46–48 | `adopt_fb_bot i ()` | 3 |
| inputs | 3 | 49–51 | `fb_input i A` | 3 |
| Coda view `0` | 3 | 52–84 | `fb_step`: 9 `VOTE1` receipts, 3 locks, 9 `VOTE2` receipts, 9 acceptances, 3 decisions | 33 |
| fallback finalize | 3 | 85–87 | `fallback_finalize i A Xb` | 3 |
| `Finalized` receipts | 3 | 88–96 | `recv_finalized i s Xb` | 9 |
| halts (stop Coda) | 3 | 97–99 | `halt i Xb` | 3 |
| clock | 3 → 8 | 100 | `tick 8` | 1 |
| Coda timer expiries | 8 | 101–103 | `fb_step`: `expire_timer i 0` | 3 |
| idle | 8, 9, … | 104, … | `tick (n − 95)` | unbounded |

Where the run departs from the suggested design, and why:

* **Path votes, acceptances and clean sets fire at clock 2, not 3.** They
  are rules, and each is enabled as soon as the fallback entries are in at
  `D + Δ`. (L-eager) forbids moving the clock while one is enabled.
* **Validator 0 votes at clock 0, not at `D`.** It holds every chunk (there
  is only one), so its vote rule is enabled at once.
* **Coda's three timer expiries at clock 8 are part of the run**
  (Finding 2).
* **Every step that is not Coda's is a Coda stutter `crash 3`**
  (Finding 1).

### How the proofs are arranged

There are five modules. The proofs are small: the slowest module,
`Witness/Run.lean`, builds in about 37 s and the others in 2–30 s, once
their dependencies are built.

* [Witness/Coda.lean](../../QuantumCadence/System/Witness/Coda.lean):
  * the configuration, and `cst n`, Coda's state at composed index `n` as a
    closed formula;
  * one lemma per Coda step kind, `codaLbl` and `crun`;
  * the five admissibility parts. Eagerness is `cquiet`, before the inputs
    and after the stops. Leader rotation is at `k = 2`.
* [Witness/Run.lean](../../QuantumCadence/System/Witness/Run.lean):
  * `st n`, the composed state, whose `fb_st` column is `cst n`;
  * one lemma per step kind, `lblAt` and `run`. Coda's steps enter as
    `fb_step (cst (n+1))`, with side condition `coda_steps n`.
* [Witness/Quiet.lean](../../QuantumCadence/System/Witness/Quiet.lean):
  the three clock moves at which correct validators are still active
  (indices 5, 17, 45), rule by rule through the enabledness lemmas.
  `sm_exists` and `gtt_exists` turn the quorum guards into finite
  disjunctions over members.
* [Witness/Premises.lean](../../QuantumCadence/System/Witness/Premises.lean):
  the six premises and the seam. Delivery uses the "held" disjunct, at a
  fixed index per message kind (17, 33, 97).
* [Witness.lean](../../QuantumCadence/System/Witness.lean): the
  configuration hypotheses, the conjunction, the applications, the direct
  statements and the pins.

### Findings

1. **Constructing the projection was easy, because Coda can stutter at
   every state of the run.**

   Every composed step is a transition of Coda:
   * an input (`fb_input`);
   * a stop (`halt`);
   * Coda's own step (`fb_step`);
   * for every other step, `crash 3` on Coda's side. This is a no-op,
     because validator 3 is Byzantine and never holds a Coda message.

   So `liftRun` labels every step `.inr`, and `Projection.ofScheduled`
   applies directly. `Nat.nth` of an everywhere-true predicate is the
   identity (`nth_of_all`), so `entry k = k` (`entry_of_all`), and
   `partRun p` has exactly `crun`'s states, clock and GST. The whole seam
   proof is about ten lines.

   This depends on the Byzantine validator. With every validator correct,
   C-none forbids a `crash` label after GST, and `expire_timer` changes the
   state the first time. So the initial Coda state would have no allowed
   stutter (inferred, not checked). The projection would then be indexed by
   `Nat.nth` over Coda's own steps, and every Coda premise would have to be
   transferred through `idx`/`cover`. [PartProjection.lean](../../QuantumCadence/PartProjection.lean)
   has the transfer lemmas, but that proof is much heavier.

2. **(T-punctual) schedules Coda's timer expiries after the slot has
   ended.**

   Each correct validator enters Coda's view `0` at clock 3, which sets its
   timer. (T-punctual)'s `onTime` then demands an `expire_timer` step at
   exactly clock `3 + 5Δ = 8`. By then every correct validator has decided,
   finalized, halted and stopped Coda.

   The composed system allows these steps:
   * QChorus's `fb_step` is not gated by halting;
   * Coda's `expire_timer` has no guard, so in particular none on `stopped`.

   So the run has three Coda steps at clock 8, after the halts. The premise
   is satisfiable, but it asks for fallback activity after the slot is
   over. For every run in which Coda enters a view, this contradicts the
   assumption "no timer pending" of item 5 in the previous section.

   A `stop` that cancelled pending timers, or a (T-punctual) that exempted
   stopped validators, would remove this (inferred).

3. **Coda's eagerness inside the composed run is easy to meet.** Coda's
   whole view runs at one clock reading (3), and the clock moves only
   before the inputs or after the stops. `cquiet` shows that no Coda rule
   of a correct validator is enabled at any composed index up to 48 or from
   100 on. After unfolding, each rule needs one `grind`.

4. **(L-eager) of Quantum Chorus forces most of the shape.** Three clock
   moves happen while correct validators are active (indices 5, 17, 45),
   and at each one every one of the eighteen rules must be refuted.

   The only refutation that is not immediate is `entry_fast` at index 17.
   It needs that no supermajority of the held votes names one value:
   validator 0's vote names `()`, the votes of 1 and 2 name `⊥`, and 3's
   vote is never held. With `sm_exists` this is a case split.

5. **No premise was impossible, and the chunk clauses are vacuous.** The
   proposer is at a Byzantine node, so the chunk clauses of (N-delivery)
   and (L-instant) never apply.

   The model allows delivering the Byzantine chunk to any correct validator
   before `D`: `recv_chunk` is enabled for each of them. The run delivers it
   to validator 0 only. That is allowed, because receptions are not rules
   and nothing forces them.

6. **`FewFaults` and `QuorumCounts` are not involved.** With a Byzantine
   validator at `n = 4`, `FewFaults 1` is false. Lemma 7 would need
   `n = 7`.

7. **A witness for `accountability_f` needs a different run.** Its
   antecedent requires a correct validator that has not finalized by
   `D + 4Δ`. So Coda must not decide by clock `D + 4Δ`, for example
   because its first view times out. This is inferred from the statement,
   not proven.

### Verified by build versus inferred

Verified by the module build: every theorem named above, with the
statement given, and the axiom pins.

Inferred and not machine-checked:
* Finding 1's remark that the identity projection needs a Byzantine
  validator;
* Finding 2's remark on how a different Coda model would avoid the late
  timers;
* Finding 7.
