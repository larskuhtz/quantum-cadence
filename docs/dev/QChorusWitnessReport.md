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
