# Coda counting results: Lemma 9 and Appendix B.3

Working note on the two counting results about Coda named in Design §6.5,
and the generic quorum-count bridge they use. Three new files, no existing
file edited:

* [QuantumCadence/Coda/MessageComplexity.lean](../../QuantumCadence/Coda/MessageComplexity.lean)
  — Lemma 9 (`lem:coda:message_complexity`) and Claim 18
  (`clm:coda:echoes_per_view`).
* [QuantumCadence/Coda/ViewChangeCounts.lean](../../QuantumCadence/Coda/ViewChangeCounts.lean)
  — Appendix B.3 (`app:coda:count`).
* [QuantumCadence/QuorumCounts.lean](../../QuantumCadence/QuorumCounts.lean)
  — `QuantumCadence.members`, `QuantumCadence.QuorumCounts`, and their proofs
  at the concrete family and at Veil's tight instance.

Everything is proven. No `sorry`, no `axiom`, no `native_decide`, no new
invariant in the model, no hypothesis beyond those in the claims below.

## 1. Lemma 9 — `Coda.message_complexity` (proven)

Vocabulary (all in `Coda`):

```lean
inductive MsgKind (proposer : Type) | prepare | vote1 | vote2 | echo (p : proposer)
def Msg.kind : Msg proposer entry mb view → MsgKind proposer   -- vote2Lock, vote2None ↦ vote2

def BroadcastIn st s V (m : Msg proposer entry mb view) : Prop := Sent st s m ∧ m.viewOf = V

def InputEntry th st (p : proposer) (e : entry) : Prop :=
  ∃ i x, ¬ nset.is_byz i = true ∧ StartedWith st i x ∧ th.ent x p = e

def InputsBoundedBy th st (c : Nat) : Prop :=
  ∀ (p : proposer) (E : Finset entry), (∀ e ∈ E, InputEntry th st p e) → E.card ≤ c

def MessageComplexityClaim [Fintype proposer] th : Prop :=
  ∀ st, (CodaSys).reachable th st →
    ∀ (c : Nat), InputsBoundedBy th st c →
      ∀ (s : node) (V : view), ¬ nset.is_byz s = true →
        ∀ (M : Finset (Msg proposer entry mb view)), (∀ m ∈ M, BroadcastIn st s V m) →
          M.card ≤ 3 + (c + 1) * Fintype.card proposer

theorem message_complexity [Fintype proposer] th : MessageComplexityClaim th
```

The per-kind facts, each a named theorem (`hr` reachable, `hs` correct):

```lean
theorem prepare_once  hr hs : Sent st s (.prepare V x) → Sent st s (.prepare V y) → x = y
theorem vote1_once    hr hs : Sent st s (.vote1 V x) → Sent st s (.vote1 V y) → x = y
theorem vote2_once    hr hs : BroadcastIn st s V m₁ → BroadcastIn st s V m₂ →
                              m₁.kind = .vote2 → m₂.kind = .vote2 → m₁ = m₂
theorem echo_entry_admissible hr hs : Sent st s (.echo V p e) → e = th.allsafe ∨ InputEntry th st p e
theorem echoes_per_view hr (hc : InputsBoundedBy th st c) hs (M : Finset Msg)
    (hM : ∀ m ∈ M, BroadcastIn st s V m ∧ m.kind = .echo p) : M.card ≤ c + 1
```

Used: `Coda.reachable_one_prepare`, `reachable_one_vote1`,
`reachable_one_vote2`, `reachable_echo_admissible`, and `Coda.inp_link`
(which links `aux_inp` to `aux_input`, the record `StartedWith` reads). No
quorum hypothesis, no timing, `Fintype proposer` only for the final count.

Changes from the suggested shape, and why:

* **No new `ViewMsg` type.** [Schedule.lean](../../QuantumCadence/Coda/Schedule.lean)
  already has `Msg` (the five kinds, with their view) and `Sent` (the
  `msg_*` rows); a message "of view `V`" is `m.viewOf = V`. Reusing them
  keeps one message vocabulary for the timed premises and the count. A small
  `MsgKind` names the four kinds the lemma counts (the two `VOTE2` rows are
  one kind), so `vote2_once` reads "two `VOTE2` messages, each with a lock
  or without, are the same message".
* **`c` is any bound**, not the maximum: `InputsBoundedBy th st c` for every
  `c`. The paper's `c = max_j |P_j|` is the least such bound, so the theorem
  covers it.
* **Claim 18 is stated with `c + 1`** (from `InputsBoundedBy`), with
  `echo_entry_admissible` as its first half: an echoed entry is `ALLSAFE`
  or in `P_j`, which is the paper's reason for `|P_j| + 1`.

What the docstrings say the count is of: distinct messages (the `msg_*` row
is set once; "initiates each broadcast at most once" is the rows' set
semantics); `c` over the inputs recorded so far, the stronger statement at
each state since inputs only grow; the `O(c k n²)` total, the word counts and
Lemma 10 (`lem:coda:memory_complexity`) are not formalized.

## 2. Appendix B.3 — `Coda.vc_rule_by_counts` (proven, both directions, all three conditions)

```lean
-- [Fintype node]; U, L_ℓ, U_j(v), c_j(v) as sets of senders:
noncomputable def unlockedVotes st i V : Finset node := univ.filter (fun s => ∃ g, AccNone st i s V g)
noncomputable def lockVotes st i V ℓ : Finset node := univ.filter (fun s => ∃ g, AccLock st i s V ℓ g)
noncomputable def guardVotes th st i V p v : Finset node :=
  univ.filter (fun s => ∃ g, AccNone st i s V g ∧ th.ent g p = v)
noncomputable def guardCount th st i V p v : Nat := (guardVotes th st i V p v).card

def RuleEchoes th st i V p v : Prop :=
  (∃ q x, LockSet st i V q x ∧ th.ent x p = v) ∨
  (∃ q, NoneSet st i V q ∧ GuardsShare th st i V q p v) ∨
  (v = th.allsafe ∧ ∃ q, NoneSet st i V q ∧ ∀ e, ¬ GuardsShare th st i V q p e)

def CountConditions (f : Nat) th st i V p v : Prop :=
  (∃ ℓ, v = th.ent ℓ p ∧ 1 ≤ (lockVotes st i V ℓ).card ∧
      2 * f + 1 ≤ (lockVotes st i V ℓ).card + (unlockedVotes st i V).card) ∨
  (2 * f + 1 ≤ (unlockedVotes st i V).card ∧ f + 1 ≤ guardCount th st i V p v) ∨
  (v = th.allsafe ∧ 2 * f + 1 ≤ ∑ᶠ w, min (guardCount th st i V p w) f)

def VcRuleByCountsClaim th (f : Nat) : Prop :=
  QuorumCounts nset f →
    ∀ st, (CodaSys).reachable th st →
      ∀ (i : node) (V : view) (p : proposer) (v : entry),
        RuleEchoes th st i V p v ↔ CountConditions f th st i V p v

theorem vc_rule_by_counts th f : VcRuleByCountsClaim th f
```

`LockSet`, `NoneSet`, `GuardsShare` are the model's ghost relations
`lock_set`, `none_set`, `guards_share`, spelled over the observables in
[Liveness/Steps.lean](../../QuantumCadence/Coda/Liveness/Steps.lean), where
`vc_lock_enabled_iff`, `vc_guard_enabled_iff`, `vc_allsafe_enabled_iff`
state each action's guards with them. `RuleEchoes` leaves out
`current_view`, the timer, not-stopped and not-yet-echoed, as asked. The
quorum system is explicit (`QuorumCounts nset f`, `nset` the model's
`ByzNodeSet`). The claim holds for every validator `i` (a Byzantine one has
no acceptance rows), so no correctness hypothesis on `i` is stated.

Hypotheses used: `QuorumCounts nset f` (in the claim), reachability. No
invariant of the certificate is used.

**"At most one accepted `VOTE2` per sender" comes from the model**, not from
a hypothesis: `Coda.one_accepted_vote2 hr i s V : OneAccepted st i s V`
(two acceptances with a lock agree on lock and guard, two without agree on
the guard, never one of each), proven in the file by a plain induction over
reachable states (as `Coda.inp_link` is): only `accept_lock` and
`accept_none` set an acceptance row (`accLock_new`, `accNone_new`, by
case analysis on the label), both require that nothing of that sender and
view is accepted yet (`accept_lock_enabled_iff`, `accept_none_enabled_iff`),
`crash` only clears, and the initial state has none. **Finding:** the
certificate has no invariant for this (the model's clump has `acc_lock_held`,
`acc_none_held`, `acc_lock_vote1ed`, nothing about uniqueness); the smallest
invariant that would give it is exactly `OneAccepted` for all `i s V`, which
is inductive on its own. No model change is needed, since the plain-Lean
induction proves it.

Where it is used: the disjointness of `L_ℓ` and `U` (condition 1, counts →
set: `|L_ℓ ∪ U| = |L_ℓ| + |U|`), and the uniqueness of a sender's guard
entry (condition 3, both directions: each sender of `U` lies in exactly one
`U_j(w)`). The directions set → counts of conditions 1 and 2 do not need it.

The sum of condition 3 is a `finsum` over all entries; its support is
finite (it lies in the image of `U` under the guard entry,
`guardCount_finsum_eq`), so it is the paper's sum.

## 3. Findings about the paper and the model

1. **Missing invariant** (above): one accepted `VOTE2` per sender is not in
   the certificate; proven here by plain induction.
2. **Set size.** The paper's sets have exactly `2f+1` messages; the model's
   `q` is a supermajority, at least `2f+1`. The equivalence is proven for
   the model's sets. The two readings give the same echoes (every set on
   which the rule echoes `v` contains a `2f+1`-subset on which it echoes
   `v`); that remark is informal, noted in the file header. With the
   model's reading a large set may echo two entries shared by `f+1` guards
   each; the paper's parenthesis "no other entry can also reach `f+1` in a
   set of `2f+1`" holds only for exact sizes, and is not needed: condition 2
   admits each of them anyway.
3. **Condition 2 needs `|U| ≥ 2f+1` as written.** Without it the condition
   would admit `v` with `c_j(v) ≥ f+1` but fewer than `2f+1` unlocked
   messages, where no set without locks exists (e.g. `f = 1`, `U` two
   messages both with `v`, no locks); entries reachable through a lock set
   are condition 1's. Nothing in the three conditions is imprecise beyond
   that they count messages: with one accepted message per sender, messages
   and senders coincide, and `L_ℓ ∩ U = ∅`, which condition 1 relies on.
4. **"Once `5Δ` have elapsed"** is the timer gate of Algorithm 2, line 47
   (`ln:rule_view_change_gate`): a precondition of the rule firing at all,
   not part of the equivalence. Likewise "fix `p_i` in view `V`" is the
   `current_view` guard. The paper's "causes it to invoke `echo`" is before
   the echo function's not-yet-sent test (Algorithm 2, line 22
   (`ln:vc:fn_echo_if`)), which `RuleEchoes` correctly leaves out.
5. **Lemma 9's `c`** is over the whole execution in the paper; here it is
   over the inputs so far (stronger per state).

## 4. Replacing the Quantum Chorus definitions by `QuorumCounts.lean`

`QChorus.members` and `QChorus.QuorumCounts` (in `QChorus/Schedule.lean`,
section `Configuration`) take the quorum system as the instance `[nset]`;
the generic copies take it explicitly. The edit:

* `QChorus/Schedule.lean`: delete `members` and `QuorumCounts`; add
  `import QuantumCadence.QuorumCounts` (it imports only `ByzQuorum` and two
  Mathlib files).
* Every use `QuorumCounts (node := node) f` becomes
  `QuantumCadence.QuorumCounts nset f` (`QChorus/Claims.lean`,
  `QChorus/AccountabilityHalf.lean`, `System/Timed.lean`, including its
  `open QChorus (… QuorumCounts …)` list); `members (node := node) q`
  becomes `members nset q`; `@QuorumCounts (Fin 4) (ByzNSet 4) nsetW _ 1`
  becomes `QuantumCadence.QuorumCounts nsetW 1` (`QChorus/Witness.lean`,
  `QChorus/ConcreteQuorum.lean`). The fields have the same names and
  statements, so the proofs that use `hQC.supermajority_iff` etc. are
  unchanged; proofs that unfold `members` by `simp [members]` keep working
  (or use `QuantumCadence.mem_members`).
* `QChorus/ConcreteQuorum.lean`: `Concrete.members_gen`,
  `card_members_gen`, `exists_list_of_finset`, `quorumCounts_gen`,
  `members_tight`, `quorumCounts_tight` are in `QuorumCounts.lean` as
  `QuantumCadence.members_gen`, `card_members_gen`,
  `exists_byzNSet_of_finset`, `quorumCounts_gen`, `members_tight`,
  `quorumCounts_tight`, with the same explicit arguments `f is_byz hbyz`.
  `quorumCounts_allCorrect` and `quorumCounts_halfFaulty` become
  `QuantumCadence.quorumCounts_gen f _ _`. `FewFaults` and
  `CorrectQuorumExists` stay where they are (Quantum Chorus only uses them).

## 5. Build and checks

Built in the container, volume `qc-lake-cn`:

```
VOLUME=qc-lake-cn CPUS=4 JOBS=4 MEMORY=24g scripts/container.sh build \
  QuantumCadence.QuorumCounts QuantumCadence.Coda.MessageComplexity QuantumCadence.Coda.ViewChangeCounts
```

`Build completed successfully`, no warning, no error; every axiom pin
(`Coda.message_complexity`, `Coda.echoes_per_view`, `Coda.vc_rule_by_counts`,
`Coda.one_accepted_vote2`, `QuantumCadence.quorumCounts_gen`,
`QuantumCadence.quorumCounts_tight`) is `[propext, Classical.choice,
Quot.sound]`, checked by `#guard_msgs`. `scripts/paper-cites.sh` on the
three files: 26 citations, 0 problems.

Verified by building: every statement and proof above, and the pins.
Inferred, not built: that the Quantum Chorus replacement of §4 goes through
as described; that the root module and the index page need rows for the new
results (neither imports them yet; the library glob builds them); the
informal remark on set sizes (§3, item 2).
