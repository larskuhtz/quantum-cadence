# Design review 1: fidelity of Design.md to the paper

Reviewer: independent fidelity review, read-only except this file.
Inputs: [Design.md](../Design.md) at the state of 2026-12-04; paper
repository HEAD `4e799f2` (the design's target): sections 3, 4, 5,
Algorithms (`alg:qv1`) and (`alg:fallback`), appendices A and B. Revision
marks were resolved as instructed (deleted text and `%` lines ignored; in
particular `def:coda:view_length` / `lem:coda:view_length` are commented out
and are not part of the paper).

Severity: **blocker** = the model would be unfaithful or a statement wrong
(false in the model, or vacuous); **major** = must be settled before the
corresponding model or statement is written; **minor** = clarity, a missing
row in §8, or an internal inconsistency with an obvious fix.

Summary of counts (design findings A–G): 3 blockers, 8 majors, 23 minors.
Paper findings: 1 major, 3 minor.

---

## A. Quantum Chorus actions (Design §5.2–§5.3) against Algorithm (`alg:qv1`) and Section 4.1

Checked, no finding (one line of evidence each):

* Chunk rule: `now ≤ t_dead` is "time has not passed D" (`ln:qv:chunk`, current text after the `\aidel{reached}\ainew{passed}` edit); "no chunk for p yet" and `is_byz (pnode p) ∨ msg_chunk p i v` match "valid … from a proposer and `chunk_i[j] = none`".
* Early voting: `vote` guard "`t_dead ≤ now` or a chunk for every proposer" is the disjunction of the Step-2 trigger (`ln:qv:vote`); the entry vector is computed from `chunk_i` at firing time; once-only via `msg_vote`.
* Step-3 trigger: "(`t_path ≤ now` ∧ votes from a supermajority) ∨ (∀p, supermajority naming one value)" is the current trigger; `|votes_i| ≥ 2f+1` = a supermajority of senders because receipt is one per sender.
* Entry rule incl. else-order and decode check: the design's set of allowed entries {fast v | 2f+1 name v} ∪ {fallback v | root v with f+1 ∧ `good v`} ∪ {fallback ⊥ | no root with f+1 ∨ some root with f+1 fails} equals the paper's {chk r | r chosen among roots with f+1, ties arbitrary} plus the two fast cases (`ln:qv:fastroot`, `ln:qv:fastbot`, `ln:qv:decode`); the order fastroot/fastbot is immaterial because two supermajorities of one-per-sender votes cannot name different values.
* Fast-path finalization: per proposer a supermajority of fast entries for v, `ent x p = chk v`, f+1 positive votes for roots (`ln:qv:fastdecide`, `ln:qv:fastcheck`); "unless already finalized" as a guard.
* Acceptance (`ln:qv:accept`): fallback on receipt; fast v once f+1 held votes name v (root or ⊥) — the derived predicate is exact.
* Adoption rule (`ln:qv:adopt`–`ln:qv:adoptbot`): branch order fast ⊥, fast root (checked), f+1 fallback root, ⊥ — exact; uniqueness of the f+1 fallback root follows from 2(f+1) > 2f+1.
* Input atomicity (Step 6, "inputting … and starting the primitive form one handler"): `adopt_input` gives `fb.input` in the same action.
* Halting gadget: f+1 rule (`ln:qv:echo`) and 2f+1 rule (`ln:qv:halt`), both "finalize and broadcast unless already finalized"; halt gives `fb.stop`; a halted validator runs no handler (all handlers require `¬ local_halted i`) while `msg_*` rows stay (broadcasts alive).
* "Finalizes at most once": every finalizing action is guarded by "not finalized" (see E3 for `fallback_finalize`).
* Finalizing does not end participation: no non-finalizing handler requires `¬finalized` (in particular `adopt_input` does not).
* "Keeps no message of the slot that arrives before it starts participating": every `recv_*` requires `local_participating i`; the sent row persists, so retransmission is modelled.
* Own broadcasts: L2 permits `s = i`, as the paper's broadcast unicasts to every validator including the sender.

**A1 (major) — `propose` / `participate` as written deadlock a proposer.**
Paper: "upon starting" (`ln:qv:disseminate`) is one handler for every validator, which for a proposer also disseminates.
Design §5.3: "all but `participate` require `local_participating i`"; `participate` is for "non-proposers"; `propose` is "Bundled with `participate` for a proposer".
As written, a proposer has no action that sets `local_participating`, and `propose` requires it: the proposer never participates (narrower). Also unspecified: where "not yet proposed for p" lives (no row in §5.2), and what happens if `pnode` is not injective (one validator would need to disseminate for several proposer indices in the same "upon starting").
Fix: make `propose i p v` the participation step of a proposer (exempt from the participating guard, sets `local_participating i`), state "not yet proposed" as `¬ ∃ R w, msg_chunk p R w` (and see G3 for the locality form), and add the configuration assumption that `pnode` is injective ("Some of the validators are proposers, each of which disseminates one proposal", Section 4.1 Setting).

**A2 (minor) — output and finalization are split; §8 does not say so.**
Paper: Step 6, "an output of the primitive and the finalization it causes form one handler (`ln:qv:fallbackdecide`), so that a crash cannot fall between them."
Design §5.3: `fb_step` sets the fallback's `decided`; `fallback_finalize` is a separate action.
Harmless (the contract's `decided` is monotone, Quantum Chorus has no crash, an intervening `halt` finalizes anyway), but it is a departure from the pseudocode's atomicity and §8 claims to list every one.
Fix: add a §8 row with this reason.

**A3 (minor) — §3.4 "a crash therefore changes nothing" is not quite the paper.**
Paper: Algorithm (`alg:qv1`) "Local variables (persistent memory)" lists chunks, entries, adopted values, `finalized_i`, messages sent, halt status, once-only steps, received Finalized messages, votes and path votes. The choice of the clean set ("the first set S obtained", `ln:qv:clean`) and the speculative-finalization status are not listed, so a crash can change which clean set is "first" after recovery.
Design §3.4 / §8 row "First clean set".
The model is still wide enough (before GST nothing is eager, so `fix_clean` can record the set the recovered validator would obtain; after GST there are no crashes), so no lemma is affected.
Fix: correct the §3.4 sentence and give this as part of the §8 "First clean set" reason. See also Paper finding P2.

(Fired-once guards for `speculate` and `fallback_finalize`: see E3.)

---

## B. Coda actions (Design §6.2–§6.3) against Algorithm (`alg:fallback`) and Section 5.1

Checked, no finding:

* Acceptance (`ln:vc:rule_accept_vote2_lock`, `ln:vc:rule_accept_vote2_bot`) and at most one accepted `Vote2` per sender and view (`ln:vc:rule_one_vote2_per_sender`) via `acc_*` rows; crash erases them, as the paper's received-message state is volatile.
* `vote1`: current view `V > 1`, `Prepare(V, x)` from `leader(V)`, `justified(x)` over echoes of `V−1`, no `Vote1` yet (`ln:core:on_prepare_header`–`ln:core:on_prepare_broadcast_vote1`).
* `lock`: current view, 2f+1 `Vote1(V, x)`, no `Vote2` yet; carries the guard of `V` (`ln:core:on_vote1_quorum_header`–`ln:core:on_vote1_quorum_set_vote2`).
* `timeout`: timer of the current view, no `Vote2` yet, lock `NONE` (`ln:core:on_timer_header`–`ln:core:on_timer_set_vote2`).
* `decide`: current or previous view, 2f+1 *received* (not accepted) `Vote2` with lock x, not decided (`ln:core:on_vote2_quorum_header`) — the design says "held", which is right; keep it the `rcv_` rows.
* View change "fires once for every such set S": the quorum `q` is an action parameter, the three branches (`ln:vc:on_vote2_quorum_set_approved_lock`, `ln:vc:on_vote2_quorum_guard_echo`, `ln:vc:on_vote2_quorum_allsafe_echo`) are there, gated by the timer (`ln:rule_view_change_gate`).
* Amplification: current or previous view, f+1 echoes (`ln:vc:upon_echo_amplification`).
* `enter_next`: `V ≥` current, 2f+1 echoes per proposer, guard for `V+1`, the leader's `Prepare` (`ln:vc:upon_enter_next_view`, `ln:core:on_enter_if_leader`).
* Leaderless view: `start` enters view 1 and broadcasts `Vote1(1, input)` (`ln:core:init_header`–`ln:core:on_enter_dummy_vote1`); view 1 has no leader.
* Persistent vs erased: view, guards, locks, own votes and echoes, decided flag, timer persist; `rcv_*`/`acc_*` are erased by `crash` (Section 5.1, State; `line:persistant_memory`).
* Abandonment (`ln:rule_abandon`) is the derived *alive* predicate (N-alive), consistent with "a validator abandons a broadcast only upon entering a higher view, not when it decides or halts" (proof of `lem:qv:acc-f`).
* Stop: every handler requires `¬ local_stopped i`; broadcasts stay alive.

**B1 (blocker) — `catch_up` lacks the effects of entering a view.**
Paper: `ln:vc:upon_catch_up` sets `guard_i[V] ← x` (`ln:vc:upon_catch_up_set_guard`) and executes "enter view V" (`ln:vc:upon_catch_up_enter`), which runs the "upon entering" handler: set the view, record the entry time, and, if `p_i = leader(V)`, broadcast `⟨PREPARE, V, guard_i[V]⟩` (`ln:core:on_enter_if_leader`).
Design §6.3: the `enter_next` row says "guard x for V+1, enter; the leader sends Prepare"; the `catch_up` row says only "`V >` current, f+1 held echoes of V for every P".
As written, a correct leader that catches up into its own view never proposes (narrower; and the guard write is not stated).
Fix: define one "enter view W with guard x" effect (set `local_entered i W`, `local_guard i W x`, and, for `W > 1`, the leader's `msg_prepare i W x`; the timer restarts because `local_timer i W` is fresh) and use it in `enter_next` and `catch_up` (and `start` for W = 1 with its `Vote1`).

**B2 (major) — "Each echo action requires that the echo has not been sent" is wrong for the multi-echo action.**
Paper: `echo(V, p_j, v)` (`ln:vc:fn_echo`, `ln:vc:fn_echo_if`) skips only the one echo already recorded; `ln:vc:on_vote2_quorum_set_approved_lock` invokes it for every proposer.
Design §6.3: `vc_lock i q x` echoes `ent x P` for every P; the closing sentence puts a not-yet-sent requirement on "each echo action".
If read as "none of the k echoes has been sent", a validator that already echoed `ent x P₁` (for instance by amplification) can never send `ent x P₂` from the lock (narrower; it breaks Step 3 of `clm:coda:all_enter`).
Fix: effect `msg_echo i V P (ent x P) := true` for all P (idempotent per echo), guard "some `ent x P` not yet echoed" (a fired-once guard, needed by E3).

**B3 (major) — "Before it starts Coda, a validator executes none of its rules" is not modelled.**
Paper: Section 5.1, Model ("From the time it starts Coda, a validator keeps the Coda messages …"; "Before it starts Coda, a validator executes none of its rules"); Step 6 / Section 5.2: a validator may stop "possibly before inputting".
Design §6.3: handlers require only `¬ is_byz i ∧ ¬ local_stopped i`. "Current view" is "the greatest entered one"; before `start` there is none, and the natural encodings of "`V ≥` current" / "`V >` current" (`∀ W, local_entered i W → W ≤ V`) are vacuously true. A validator that never started could then receive, catch up, enter views, vote and decide; in `System.lean` it could finalize through the fallback without having adopted (impossible in the paper). Wider, and not listed in §8.
Fix: every Coda handler except `start` and `stop` requires `∃ V, local_entered i V`; `start` requires `¬ ∃ V, local_entered i V`; state explicitly that `stop` does not require a start.

**B4 (minor) — acceptance has no view bound, contradicting §6.2's claim.**
Design §6.2: "no handler reads or writes a row of a view below the previous one". `accept_lock`/`accept_none` (§6.3) have no bound on `V`.
Paper: only kept messages (previous view and later) can be accepted (Section 5.1, Model).
Fix: require `V ≥` previous view in both acceptance actions (equivalently: a row the receive guard could have written).

**B5 (minor) — `vc_guard` / `vc_allsafe` split the view-change handler per proposer; §8 does not say so.**
Paper: for one S the else-branch echoes for every proposer in one handler (`ln:vc:on_vote2_quorum_set_approved_allsafe`).
Design: one action per (q, p). Each such step sends an echo the paper's handler sends for that S, so the model is wider and every lemma is unaffected.
Fix: add a §8 row.

**B6 (minor) — the format rule is not mentioned.**
Paper: `ln:vc:rule_vote2_format` ("accepted only if its guard is a meta-block and its lock is NONE or a meta-block").
Design: silent. It is vacuous for typed rows (a malformed `Vote2` is not representable), which should be said, so an auditor does not look for it.

---

## C. The contract (Design §4) against Step 6 of Section 4.1 and Section 5.2 (`sec:coda:model`)

Checked, no finding:

* **Agreement** and **obligation** are the paper's, stated at reachable states for correct parties (obligation's "some correct validator input v" becomes `hasInput` by the current state, which is what the paper's induction gives: the input precedes the decision).
* **Termination**: "if every correct party inputs and no correct party stops" = Step 6's property together with "termination is required only when no correct validator stops taking part".
* **Stopping** needs no field: `stop` is an input, so "hold even if some correct validators stop taking part, possibly before inputting" is covered by quantifying over reachable states.
* **Strong unanimity in prefix form.** The paper's property quantifies over the inputs of the whole execution ("all correct validators that input a meta-block"). The prefix form is implied by the paper's proof: in `clm:coda:unanimity_invariant`, the hypothesis `input_w[j] = v` is used only in subclaims `clm:coda:unanimity_guard` (W = 1) and `clm:coda:unanimity_vote1` (V = 1), each time for the validator `p_i` that is acting, which "entered view 1 upon starting Coda, when it input"; every other step is the induction hypothesis on earlier events. So each event depends only on inputs made before it, and a decision at state `st` is constrained by the inputs made by `st`. The case of a correct validator that inputs later with a different value is handled correctly: at states after that input the antecedent is false and the field says nothing; at the decision state it held, and the decision made there (which persists) satisfied it. The whole-execution form follows (its antecedent implies the prefix antecedent at every state). The prefix form is strictly stronger and still true for Coda, and it is the form a state invariant of Quantum Chorus needs (the mixed case of `lem:qv:agreement`, the fallback branch of `lem:qv:censorship` and of `lem:qv:speculation` all reason "every correct input made so far has entry v̂ at p"). One consequence worth stating as a sanity check: prefix strong unanimity plus obligation imply that no correct party decides before some correct party has input (true for Coda: a decision needs a correct `Vote1`, hence a correct start).
* **What the Quantum Chorus proofs use of the fallback**: `lem:qv:agreement` (agreement, strong unanimity, obligation), `lem:qv:speculation` (strong unanimity, obligation), `lem:qv:censorship` (strong unanimity, obligation), `lem:qv:termination` (termination; "no correct validator halts" supplies "none stops"), `lem:qv:acc-f` (the leaderless-view bound, C1); `clm:qv:gadget`, `clm:qv:halting`, `lem:qv:eventualhalting`, `lem:qv:acc-half` use nothing. No other property of the fallback is used.

**C1 (major) — `unanimous_fast` has its stop hypothesis at the wrong time; Lemma (`lem:qv:acc-f`) cannot be derived from it.**
Paper: proof of `lem:qv:acc-f`: "If some correct validator halts by time D+3Δ, every correct validator finalizes by D+4Δ (`clm:qv:halting`) … Otherwise, no correct validator halts by D+3Δ"; then all correct validators input a at D+2Δ, send `Vote2` by D+3Δ, and "By time D+4Δ every correct validator has received 2f+1 VOTE2 … and finalizes"; "a correct validator that has not finalized by D+4Δ has not halted by then".
Design §4.2: "if every correct party inputs the same meta-block at one time t ≥ GST and no correct party stops by t+2Δ, every correct party decides by t+2Δ".
With t = D+2Δ the paper's split is at t+Δ, not t+2Δ. Under the design's field, a correct validator that halts in (t+Δ, t+2Δ] makes the field inapplicable, and `clm:qv:halting` then gives only `max(S, H, GST)+Δ ≤ D+5Δ`, not D+4Δ. So the lemma does not follow.
Fix: **unanimous_fast**: in an admissible run, if every correct party inputs the same meta-block at one time `t ≥ GST` and no correct party stops by `t+Δ`, then every correct party has decided or stopped by `t+2Δ`. In Quantum Chorus "stopped" means halted, and a halted validator has finalized. Coda proves it by the paper's argument (Vote1 by t, Vote2 by t+Δ, received by t+2Δ; view-1 messages alive because no correct validator enters view 2 before t+5Δ, by the argument of `clm:coda:view_floor`, which does not use that validators keep running).

**C2 (minor) — `Admissible` of the temporal class is undefined.**
Design §4.2 speaks of "an admissible run" over the contract's abstract state but does not say what admissibility is for an abstract fallback (Coda's premises are about its own messages, timers and crashes), nor how a run of `QChorus` or `System` induces it.
Fix: make `Admissible` a parameter of `FallbackConsensusTemporal`, instantiate it with Coda's premise bundle (N-delivery, N-alive, T-punctual, C-none, L-eager, L-finite, L-rotation over Coda's labels), and state in `System.lean` the lemma that the composed run's premises imply it.

**C3 (minor) — the contract must say that Coda's `start`/`stop` are the inputs and are not internal steps.**
Design §4.1's frame field ("internal steps do not change a correct party's input records") excludes an internal `start` only indirectly. In `System.lean`, `fb_step` must range over Coda's non-input actions (including `crash` and `expire_timer`), so that a Coda instance cannot start with an arbitrary input outside `adopt_input`.
Fix: state the partition of Coda's labels in §4.1 and in `Coda/Compose.lean`.

---

## D. Statements against every lemma, claim and definition

| Paper label / statement | Design (name, section) | Verdict |
|---|---|---|
| `lem:qv:agreement` | `agreement` §5.4 | Equal (the paper proves equality of meta-blocks; every slot; any fallback meeting the contract). |
| `lem:qv:speculation` | `speculation` §5.4 | Equal to the evidence the proof produces (more specific than "can be proven"); wording, D1. |
| `lem:qv:censorship` | `inclusion_if_recorded` §5.4 + `QChorus.proposal_inclusion` §5.5 | Equal at root granularity; the split is sound (the state form's antecedent is exactly what the proof's first paragraph establishes, and the rest is an induction over sent messages). The timed form is false in the model with the listed premises (E2, P1). |
| `lem:qv:termination` | `QChorus.termination` §5.5 | Equal ("every correct validator starts participating", eventually). |
| `lem:qv:eventualhalting` | `QChorus.halting` §5.5 | Equal (the second part needs no participation premise; finalizing implies participating). |
| `lem:qv:complexity` | `one_vote`, `one_pathvote`, `one_finalized_msg`, `one_chunk` §5.4 | Equal for the counts; the signature sentence is declared not formalized. |
| `lem:qv:acc-half` | `QChorus.accountability_half` §5.5 | Equal as stated; false in the model with the listed premises (E2, P1). |
| `lem:qv:acc-f` | `QChorus.accountability_f` §5.5 | Generalized from "runs with Coda" to any fallback meeting `unanimous_fast` (fine), but the field must be C1's; wording, D2. |
| `clm:qv:gadget` | `gadget_backed` §5.4 | Equal (the state form gives "by time t"). |
| `clm:qv:halting` | `QChorus.finalize_after_halt` §5.5 | Equal. |
| Appendix A, "checked value" (unlabelled definition) | `chk` §5.1, `Encoding.lean` | Equal. |
| Section 4.1, "finalizes at most once" | `finalize_once` §5.4 | Equal. |
| Section 4.1, data availability | `finalized_available` §5.4 | Equal at the abstraction (holding f+1 chunks under a good root is holding the proposal); covers fast path, both adoption cases and the gadget. |
| Section 4.1, "transferable proof" | `evidence_sound` §5.4 | Equal. |
| Section 4.1, "halts by `max(T, H, GST)+2Δ`" | missing | D3. |
| Section 4.2, slot safety "holds trivially" | not formalized | Fine (one slot); say so in Status. |
| Step 6 / `sec:coda:model`, the four properties | §4.1, §4.2, `Coda` §6.4 | Agreement, obligation, termination equal; strong unanimity stronger (prefix) and implied (C). |
| Section 5, "decides within two message delays" in the leaderless view | `Coda.unanimous_fast` §7.2 | Hypotheses must be C1's (see also P4). |
| Section 5.1 Step 6, "5Δ long enough that … every correct validator locks the leader's meta-block before any correct validator leaves the view" | inside the proof of `Coda.termination` (Step 2) | Not an end statement; fine. |
| Section 5.1 Step 3, "no two correct validators lock different meta-blocks in the same view" | invariant | Fine. |
| `clm:coda:monotonic` | by construction (`local_entered` + guards), not named | Fine; it becomes an invariant once B3's guards exist. |
| `clm:coda:unique_votes` (1)–(3) | `one_vote1`, `one_vote2` §6.4; (1) and (3) by construction (lock written with `msg_vote2_lock`) | Equal. |
| `clm:coda:vote1_guard`, `clm:coda:accepted_lock` | invariants | Not end statements; fine. |
| definitions `V_dec`, `x_dec`; `clm:coda:unique_in_vdec`, `clm:coda:residue`, `clm:coda:messages_after_vdec` with subclaims `clm:coda:guard_after_vdec`, `clm:coda:vote1_after_vdec`, `clm:coda:echo_after_vdec` | §6.4 all-views strengthening | Fine in content; see G7 on what to key it on. |
| `lem:coda:agreement` | `agreement` §6.4 | Equal. |
| `clm:coda:echo_implies_entry`, `clm:coda:entry_downward_closed`, `clm:coda:forever_alive`, `clm:coda:all_enter`, `clm:coda:view_floor`, `clm:coda:prompt_entry` | proof steps of `Coda.termination` §7.2 | Fine; `clm:coda:all_enter` needs E4's timer premise. |
| `lem:coda:termination` | `Coda.termination` §7.2 | Equal, generalized to T₀ (the late-start remark); D4. |
| Late-start remark after `lem:coda:termination` | `Coda.termination` with T₀ | Equal. |
| `clm:coda:unanimity_invariant` with subclaims `clm:coda:unanimity_guard`, `clm:coda:unanimity_vote1`, `clm:coda:unanimity_echo` | per-proposer invariants §6.4 | Prefix-compatible (C). |
| `lem:coda:strong_unanimity` | `strong_unanimity` §6.4 | Stronger (prefix), implied by the proof. |
| definition "admissible for p_j" (unlabelled) | ghost history §6.4 | Equal. |
| `clm:coda:obligation_invariant` with subclaims `clm:coda:obligation_guard`, `clm:coda:obligation_vote1`, `clm:coda:obligation_echo` | `echo_admissible` §6.4 (part 1); the rest as invariants | Fine. |
| `lem:coda:obligation` | `obligation` §6.4 | Equal. |
| `clm:coda:echoes_per_view` | used by `Coda.message_complexity`, not named | Fine ("broadcast at most once" holds by construction of `msg_*` rows). |
| `lem:coda:message_complexity` | `Coda.message_complexity` §6.5 | Equal (the `O(ckn²)` sentence is a corollary). |
| `lem:coda:memory_complexity` | partial §6.5 | Weaker; declared in the design. |
| `app:coda:count` | `Coda.vc_rule_by_counts` §6.5 | Equal. |

**D1 (minor) — `speculation`: "two correct validators" should allow one.**
Paper: proof of `lem:qv:speculation`: the f+1 non-matching votes are held by "some correct validator", the 2f+1 matching ones by `p_s`; they may coincide (`p_s` can be the adopter `p_i` of scenario 1). `lem:qv:acc-f` says "two correct validators together hold", again possibly equal.
Fix: "correct validators `i`, `i'` (possibly equal) hold `rcv_vote i s E`, `rcv_vote i' s E'` with `vent E p ≠ vent E' p`".

**D2 (minor) — `accountability_f` must name the holders and the shared proposer.**
Paper: "there exists a proposer p_j such that either some correct validator holds 2f+1 PathVote messages, from different validators, whose entry for p_j is a fallback entry, or two correct validators together hold two Vote messages signed by the same validator whose entries for p_j differ."
Design §5.5: "2f+1 fallback entries for one proposer, or two differing votes of one validator" — drops who holds them and that the votes differ *at the same p_j*.
Fix: state it as above. Also state the `System`-level instance at Coda with the paper's hypothesis ("runs with Coda as its fallback consensus"), so the paper's wording appears among the end results.

**D3 (minor) — the halting bound of Section 4.1 is missing.**
Paper: "if every correct validator starts participating by time T, every correct validator halts by time `max(T, H, GST)+2Δ`" (Section 4.1, On halting).
Fix: add `QChorus.halting_bound`: from `finalize_after_halt` (S ≤ T) and the second part of `QChorus.halting`.

**D4 (minor) — §7.2 states `Coda.termination` with GST and then with T₀.**
Fix: state one theorem with `T₀ = max(GST, T_start)` and derive the literal `lem:coda:termination` (all start by GST) as a corollary.

---

## E. Premises (Design §7.1) against Section 3 and the conventions of Sections 4.1 and 5.1

Sentence by sentence:

| Paper sentence | Lands in | Verdict |
|---|---|---|
| n = 3f+1, at most f Byzantine, deviate arbitrarily (`sec:model`) | §3.5, L3 | OK |
| Point-to-point authenticated channels | L2 | OK |
| Reliability is not assumed | no receive is forced | OK |
| Broadcast and point-to-point send retransmit until abandoned | (N-alive) | OK |
| Alive / forever-alive | (N-alive) | OK |
| Forever-alive messages eventually received, incl. after recovery or start of participation | implied by (N-delivery) (GST is finite) | OK if E5's form is used |
| Forget-IT similarity; memory motivation | — | no content |
| Crash only between handlers | atomic actions | OK |
| Persistent memory intact, timers included; rest wiped; resume from persistent memory | §3.4, Coda `crash` | OK (A3 nuance) |
| Crash does not abandon broadcasts | `crash` keeps `msg_*`; alive is not a function of crashes | OK |
| Partial synchrony, unknown GST | premises parametric in GST | OK |
| Delay bound for messages alive throughout `[τ, max(τ,GST)+Δ]` | (N-delivery) | E5 |
| Applies to broadcasts and sends, incl. messages received and lost before τ | (N-delivery) over row presence | OK |
| Δ also covers retransmission wait | — | no content |
| Crashes only before GST; recovery before GST | (C-none), (L-eager) from GST | OK |
| Local computation is instantaneous | atomic actions, (L-eager) | E1 |
| Finitely many handlers in any finite interval | (L-finite) | OK (with E3) |
| Synchronized clocks | (S-clock) | OK |
| Collision-resistant hash | `Encoding.lean` | OK |
| Signatures only for accountability | receipt rows as signed evidence | OK |
| Slots: deadline D, starting time D−Δ | `t_dead`, (S-config) | OK |
| Participation from the time it starts running the slot | `participate`, untimed | OK |
| Timely slot | (S-timely) | OK |
| Conductor ensures timeliness | — | out of scope |
| §4.1 Setting: erasure code, any f+1 symbols; Merkle trees | `Encoding.lean` | OK |
| §4.1 "Every rule fires as soon as its condition holds" | (L-eager), from GST only | Weaker than the paper (which says always); fine, and needed for pre-GST crashes. Scope: E1. |
| §4.1 "a handler runs to completion before the next one starts" | atomic actions | OK |
| §4.1 Time guards remain enabled after their deadline | `≤` guards | OK |
| §4.1 Never abandons, also not when halting | (N-alive) | OK |
| §4.1 Keeps no message before participating | receive guards | OK |
| §4.1 Slot number in every message | single slot | OK |
| §4.1 Counts mean different validators | quorum sets | OK |
| §4.1 (absent) order of receipts and time-triggered rules at one instant | — | E2, P1 |
| §5.1 No synchronized clocks; local clock only for time since view entry | `local_timer`, (T-punctual) | OK |
| §5.1 Arbitrary drift before GST, drift-free after | (T-punctual) | E4 |
| §5.1 No cryptography beyond authentication | Coda model uses no `Encoding` | OK |
| §5.1 Keeps messages of previous and later views from start | receive guards | B3 |
| §5.1 Discards below new previous on entry; crash erases all | reachability of guards; `crash` | OK (B4) |
| §5.1 Kept messages count toward rules completed later, also by a view entry | state-based guards | OK |
| §5.1 Before it starts, executes none of its rules | — | B3 |
| §5.1 May stop; broadcasts remain alive | `stop`; (N-alive) | OK |
| §5.1 State paragraph (what persists) | §6.2 | OK (G8) |
| §5.1 View 1 has no leader; round-robin | `leader`, (L-rotation) | E7 |
| §5.2 / App. B participation convention, T₀ | antecedent of `Coda.termination` | OK |

**E1 (blocker) — (L-eager) applies to every enabled handler, including receptions, participation, inputs and stopping.**
Paper: "Every rule fires as soon as its condition holds" (Section 4.1, Conventions) — the protocol's rules; message delays are governed only by the delay bound (`sec:model`); participation is decided by the Conductor ("a time that the Conductor determines"); inputs and stopping are decisions of the caller (Step 6; Section 5.1, Model).
Design §7.1 (L-eager): "from GST on, an enabled handler of a correct validator fires before time advances". §5.3 and §6.3 list `recv_*`, `participate`, `propose`, `start`, `stop` among the handlers.
Consequences: every message of a correct sender is received with zero delay after GST (the delay bound is replaced by instantaneous delivery); every correct validator participates at GST; in the Coda model every correct validator stops at GST (so termination's antecedent "no correct party stops" can never hold together with the premises) and starts with an arbitrary input. The premises are far stronger than the paper's model, and some timed claims become vacuous.
Fix: (L-eager) ranges over an explicit class of *rule* actions (Quantum Chorus: `vote`, `pathvote`, `speculate`, `fast_finalize`, `fix_clean`, `adopt_input`, `fallback_finalize`, `echo_finalize`, `halt`; Coda: `vote1`, `lock`, `timeout`, `decide`, `accept_*`, `vc_*`, `amplify`, `enter_next`, `catch_up`). Receptions are governed by (N-delivery) alone; `participate`/`propose` by (S-timely) or the claim's antecedent; `start`/`stop` by the contract's caller conditions; `tick`, `crash`, `expire_timer` by their own premises. Write the class as an explicit enumeration (Cadence lesson 2.10: a complement-defined class silently made new actions eager).

**E2 (blocker) — no premise orders deliveries and time-triggered rules at the same instant; `proposal_inclusion` and `accountability_half` are false in the model as designed.**
Paper: proof of `lem:qv:censorship`: "the delay bound … delivers the chunk during `[D−Δ, D]`, and the validator records it (`ln:qv:chunk`)", then "every Vote that a correct validator broadcasts thus includes a positive entry". Proof of `lem:qv:acc-half`: "it formed its path vote at time D+Δ" and "by time D+Δ, p_w has received the Votes of all n−t correct validators", from which `P + N = n − t` is taken as what `p_w` observed.
Design: (N-delivery) delivers within the closed interval `[max(τ,GST), max(τ,GST)+Δ]`; (L-eager) does not order a reception at instant t against `vote` (enabled by `t_dead ≤ now`) or `pathvote` (enabled by `t_path ≤ now`) at the same t.
Counter-runs in the model (both also runs of the paper's model, see P1): (i) a correct proposer sends at `D−Δ = GST`; every chunk is delivered at exactly D, after the deadline rule fired at D at every correct validator; all correct votes are negative for the proposer, its entry is fast ⊥, and every finalized block excludes it. (ii) f ≥ 2, `t = ⌊f/2⌋ ≥ 1` Byzantine validators vote positive for a root of their own; a Byzantine proposer sends no chunk to any correct validator; f+1−t correct validators fire `pathvote` at D+Δ holding exactly 2f+1 votes (the t Byzantine ones and 2f+1−t correct negatives), before the remaining correct votes delivered at D+Δ, and issue fallback ⊥; the others issue fast ⊥ but are at most 2f; Byzantine path votes are fallback; no correct validator finalizes by D+2Δ, and no correct validator holds any chunk of that proposer, so neither (1) nor (2) holds.
Fix: add a named premise reflecting the paper's implicit assumption, for example "(L-instant) at any instant t, every reception owed by (N-delivery) with deadline t happens before a correct validator fires a rule enabled by time reaching t", list it in Premises.md as the paper's tacit assumption with P1 as its source, and give both counter-runs as negative witnesses (they must fail the new premise).

**E3 (major) — (L-eager) is unsatisfiable while some eager handler stays enabled after firing.**
Paper: "only finitely many handlers in any finite time interval" (`sec:model`).
Design: `speculate` (§5.3) has no fired-once guard ("own path vote all fast, not finalized, x the checked values") and stays enabled until the validator finalizes; `fallback_finalize` says "unless already finalized", which reads as a conditional effect (enabled forever once the fallback decides); B2's `vc_lock` likewise. Under "fires before time advances", such a handler must fire infinitely often at one instant, so time cannot advance, contradicting (L-finite): every timed claim becomes vacuous. (This is Cadence lesson 2.10.)
Fix: every action in E1's eager class carries a guard its own effect falsifies: `¬ ∃ y, local_spec i y` for `speculate`; `¬ ∃ y, local_finalized i y` as a guard (not a conditional) for `fallback_finalize`; "some echo not yet sent" for the multi-echo actions. Prove the acceptance lemma (every eager action is disabled by its own step) rather than relying on inspection.

**E4 (major) — (T-punctual) leaves timers of views entered before GST unconstrained; the paper bounds them.**
Paper: "Its proofs allow arbitrary drift of the local clocks before GST and require only drift-free clocks after GST" (Section 5.1, Model); proof of `clm:coda:all_enter` Step 2: "its clock advances at the rate of real time from GST onward, so the timer … eventually reaches 5Δ" — for a view possibly entered before GST.
Design §7.1: "for a view entered at or after GST, the timer expires exactly 5Δ after entry; before GST it is unconstrained".
A view entered before GST may then never time out; `clm:coda:all_enter` (hence `Coda.termination`) is not provable, and a later fix would be tempted toward a stronger premise.
Fix: for a view entered at time e by a correct validator that is still in it: if `e ≥ GST`, `local_timer i V` becomes true at exactly `e+5Δ`; if `e < GST`, it becomes true at some time in `[e, GST+5Δ]` (drift-free from GST: at most 5Δ of local time remain at GST). Check this against `clm:coda:view_floor` and `clm:coda:prompt_entry` (they use only post-GST views).

**E5 (major) — "unless the recipient's own rule does not keep it" must be formalized as an existential reception time.**
Paper: "received by every correct recipient during `[max(τ, GST), max(τ, GST)+Δ]`" — a reception event at some time of the interval; whether it is kept is decided by the recipient's rules *at that time* (proof of `clm:qv:halting`: "This interval starts no earlier than S, so the validator participates when the messages arrive").
Design §7.1 (N-delivery): "… within `[…]`, unless the recipient's own rule does not keep it" — when the keep condition is evaluated is not said. A reading such as "if the recipient keeps such messages at some time of the interval, the row is set by its end" is stronger than the paper: a validator that starts participating, or starts Coda, in mid-interval, one whose Coda view window moves past the message's view in mid-interval, or one that halts in mid-interval would be owed delivery.
Fix: (N-delivery) — ∃ t' ∈ `[max(τ,GST), max(τ,GST)+Δ]` such that at t' the recipient holds the message or its keep condition is false at t'. For Coda "holds" is the `rcv_` row; for a message already held at the interval's start the condition is met at once.

**E6 (major) — labels carry result parameters (`next`, `q`, `b`); eagerness must be stated per action family.**
Design §5.3/§6.3: `fb_step (next)`, `adopt_input i a next`, `halt i x next`, `lock i x q`, `decide i V x q`, `vc_* i q …`, `amplify i V p e b`, `accept_lock i s V x g b`.
A per-label eagerness or fairness premise cannot force such an action when the successor state or the witness set changes between steps (Cadence lesson 2.11, where the model fix did not build and the premise had to be repaired).
Fix: state (L-eager) over families "who acts on what" (`adopt_input i`, `decide i V x`, …) with the result parameters existentially closed; or drop `next` from labels and compute the successor in the body.

**E7 (minor) — the leader relation must be total on views ≥ 2.**
Paper: "every later view V has a leader, leader(V), which rotates round-robin" (Section 5.1, Protocol overview).
Design §6.1: `leader` is "functional; the first view has no leader"; (L-rotation) only bounds gaps between correct leaders. A view ≥ 2 without a leader is a configuration the paper does not have (wider; harmless for safety, absent from §8).
Fix: assumption "every view other than the minimum has exactly one leader", or a §8 row. (L-rotation) itself is weaker than round-robin and sufficient for the termination proof (it only needs `V*` to exist).

The premises bind correct parties only and name no Byzantine behaviour: checked.

---

## F. The network and fault abstraction (Design §3, §8)

Adversary behaviours, checked against L1–L5 and "a correct validator may receive anything attributed to a Byzantine sender":

* Byzantine validators: equivocation to different recipients, any content, any time (L3); several messages of one type from one Byzantine sender with recipient-side "one per sender" rules (`rcv_vote`, `rcv_pathvote`, `rcv_finalized`, `acc_*`) — expressible.
* Loss, delay, reordering: receptions are never forced and may happen in any order — expressible. Duplication: idempotent rows; re-reception after a Coda crash — expressible.
* Crashes and recovery: Quantum Chorus has no volatile state to lose (A3 aside); Coda's `crash` erases exactly the received messages and acceptance; a crashed period is a period without steps — expressible.
* Late participation / late start of Coda: `participate` and `start` at any time; messages sent earlier remain receivable — expressible.
* A validator receiving its own broadcast: L2 permits `s = i` — expressible.

No paper adversary behaviour was found that the rules cannot express. Conversely, the extra width was checked against every lemma:

* Reception from a correct sender before participating, or after halting: excluded by the receive guards, as in the paper.
* Reception of abandoned Coda messages: Coda's safety proofs use only "received from a correct sender ⇒ sent"; the timed proofs reason about deliveries of sent messages, and an extra reception only enables steps whose effects the proofs already trace to sent messages (`clm:coda:view_floor` is about the first correct echo, which comes from the gated view-change rule). Harmless.
* A non-first clean set: every proof uses an arbitrary clean set (mixed case of `lem:qv:agreement`, the three scenarios of `lem:qv:speculation`, `lem:qv:censorship` "every set of 2f+1 accepted entries … is clean", both cases of `lem:qv:acc-f`). Harmless.
* `speculate` as a separate step: the model's speculations are a subset of the paper's (if `¬finalized` holds later it held at the path vote, `finalized` being monotone) and the content is fixed by the own path vote. Harmless (with E3's guard).

§8 rows, each: Reception — agree (caveat E5). First clean set — agree (reason to be amended, A3). Ties in Step 3 — agree. `speculate` — agree (needs E3's guard). `propose` — agree (but A1). Eagerness — agree (scope E1).

**F1 (minor) — §8 omits wider places.**
Not listed: output and finalization split (A2); per-proposer view-change echoes (B5); reception of abandoned messages (only in §3.3); in `System`, a validator's Coda instance crashes independently of its Quantum Chorus part (the paper crashes the whole validator; harmless, since Quantum Chorus state is persistent and Coda's crash only erases Coda receptions); Byzantine votes naming a root for which no Merkle proof could exist (the `vvec` sort allows any value; harmless, `good` is per root); a view ≥ 2 without a leader (E7); behaviour before Coda's start (until B3 is fixed).
Fix: add rows.

**F2 (minor) — §8's "No place is narrower" is false as written.**
Narrower as written: A1 (a proposer cannot participate), B1 (no `Prepare` after catch-up), B2 (multi-echo guard), and at the premise level E1.
Fix: correct those items; keep the sentence.

---

## G. Internal consistency and gaps

**G1 (minor)** — `local_timer i V` is "Environment" in §3.1 and "Persistent local state of i" in §6.2. Pick environment (it is written by `expire_timer`) and keep it out of the crash reset.

**G2 (minor)** — `acc_lock`/`acc_none` (§6.2) are not one of the state kinds of §3.1, so the syntactic locality check of §3.2 has no rule for them. Name them `rcv_acc_*` or `local_acc_*`, or add the kind with its permissions.

**G3 (minor)** — `msg_chunk (p) (r) (v)` is indexed by a proposer, not by a sending node, so L1 ("`msg_* i …`") and L2 ("`is_byz s ∨ msg_<type> s …`") do not literally cover `recv_chunk` (`is_byz (pnode p) ∨ msg_chunk p i v`) nor A1's "not yet proposed" read. Give the script the rule "the sender of `msg_chunk p …` is `pnode p`".

**G4 (minor)** — §6.1 declares `view` with `TotalOrderWithMinimum`, but the rules need `V+1` (`enter_next`), "the previous view" (`decide`, `amplify`, receive guards, `justified`) and "n consecutive views" (L-rotation). Declare the discrete order with successor (Cadence's `ViewOrder`, which §2 says is carried over) in §6.1.

**G5 (minor)** — meta-block typing in Quantum Chorus: finalized and speculated meta-blocks are `mb`s whose entries lie in the range of `ofVal`; `fast_finalize`'s `ent x p = chk v` needs `ofVal (chk v)`, and `fallback_finalize` maps `allsafe ↦ ofVal bot`. Write it so.

**G6 (minor)** — Coda's `enter_next`/`catch_up` need a meta-block with prescribed entries per proposer (one per echoed value); §6.1 states extensionality but not existence (Quantum Chorus §5.1 does state its existence assumptions). Without it the actions can be disabled in abstract configurations (narrower). Since "every function has a meta-block" is not first-order, keep `x` as an action parameter and prove at the instantiation that every needed `x` exists, as for Quantum Chorus.

**G7 (minor)** — §6.4 keys the all-views agreement invariant on decision events recorded in `aux_*` rows. A decision in a lower view can occur after one in a higher view (a validator in view V+1 deciding on `Vote2`s of V), so an invariant triggered by decisions has to absorb late lower-view decisions. Keying it on the residue of `clm:coda:residue` — f+1 correct senders of `Vote2(V, x)` with lock x, a fact about sent messages — makes it independent of the order of decisions; the decision then follows by `clm:coda:residue`'s counting.

**G8 (minor)** — rows written but read by no handler: Coda `local_input` (not paper persistent memory: the input lives only in `guard[1]`, discarded after view 2) and `local_lock` (the lock travels in `msg_vote2_lock`); Quantum Chorus `local_adopted` and `local_spec`. Classify each as an interface or output record or as `aux_*`, so that "the model uses no memory the paper does not have" can be checked.

**G9 (minor)** — L4 says environment actions "read nothing of any validator", but `expire_timer i V` "for an entered view" reads `local_entered i V`. Either drop the condition (a timer row for a view never entered is never read) or state the exception in L4.

---

## Paper findings

**P1 (major) — receipts and time-triggered rules at the same instant are unordered; the proofs of Lemma (`lem:qv:censorship`) and Lemma (`lem:qv:acc-half`) need receipts first.**
Location: Section 4.1 Conventions ("Every rule fires as soon as its condition holds, and a handler runs to completion before the next one starts"); `ln:qv:chunk` ("time has not passed D") and `ln:qv:vote` ("upon time reaches D"); `ln:qv:pathvote` trigger; the delay bound's closed interval in `sec:model`; proof of `lem:qv:censorship`, first paragraph; proof of `lem:qv:acc-half`, "it formed its path vote at time D+Δ … by time D+Δ, p_w has received the Votes of all n−t correct validators".
A chunk delivered at exactly D may be handled after the deadline vote fired at D, and votes delivered at exactly D+Δ may be handled after the path vote fired at D+Δ. E2 gives a run that violates each lemma's conclusion while meeting its hypotheses. The change from "reached" to "passed" in `ln:qv:chunk` admits a chunk received at D but does not make it count for the vote.
Suggested fix: a convention "at any instant, a validator handles the messages delivered at that instant before the rules that time reaching that instant triggers", or a delay bound that delivers strictly before `max(τ, GST)+Δ` where a deadline depends on it.

**P2 (minor) — "the first set S obtained" (`ln:qv:clean`) is ambiguous, and not persistent.**
One receipt can complete several clean sets at once (a `Vote` can make several fast entries accepted in one step), and the chosen set is not in the persistent-memory list of Algorithm (`alg:qv1`), so after a crash the "first" set is not determined. No proof depends on which set is chosen; the text could say "some clean set, fixed once chosen".

**P3 (minor) — the halting bound in the prose is not the one in the lemma it cites.**
Location: Section 4.1, On halting: "every correct validator halts by time `max(T, H, GST)+2Δ` … (`lem:qv:eventualhalting`)", while `lem:qv:eventualhalting` states "`max(T, GST)+Δ` if every correct validator has finalized by T". The prose bound follows from `clm:qv:halting` plus the lemma; the citation should say so.

**P4 (minor) — the leaderless-view claim omits the stop condition.**
Location: Section 5, The leaderless view ("When all correct validators start Coda at the same time, after GST, with the same meta-block, this view decides within two message delays"), and Section 4.2 before `lem:qv:acc-f` ("whatever the faulty validators do"). If correct validators stop (halt) before sending their `Vote2`, view 1 need not decide; the proof of `lem:qv:acc-f` handles this by its split at D+3Δ, but the Coda-side statement is unconditional. Adding "and no correct validator stops before sending its `Vote2`" would make it the fact the lemma uses (C1).
