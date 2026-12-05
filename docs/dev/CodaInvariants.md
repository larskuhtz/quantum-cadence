# Coda: invariant blueprint for the safety proofs

Working note for the stage that writes `Coda.lean` (Status.md, S5). Not part
of the audit surface. It fixes the *shape* of the inductive invariants
before any is written, because the natural shapes do not work: the paper's
agreement argument is an induction after the first decision view, and its
direct translation is not inductive (the same happened to the lock of the
MVBA in the Cadence project).

Model, rows and actions: [Design.md](../Design.md) §6.

## 1. Why the residue-keyed form is not inductive

Tempting: "if `f+1` correct validators sent `Vote2` of view `V` with lock
`x`, then every correct echo of a view `≥ V` carries `ent x P`".

It breaks at the step that *completes* the residue. A correct validator may
have echoed in view `V` from a set of `Vote2`s without a lock, before the
last locker of `x` locks. That cannot really happen, but the reason is a
counting argument about the future (the echoer's set and the residue's
quorum share a correct validator, who voted `NONE` and so never locks in
`V`), and an invariant keyed on the residue being *complete* says nothing
at the moment it is not yet complete.

## 2. The form that is inductive: blocking

For a view `V` and a meta-block `x`, say a supermajority `Q` is *blocked*
when it has a correct member that has sent its `Vote2` of view `V` and that
`Vote2` does not lock `x`. A blocked supermajority can never become a
quorum of `Vote2`s with lock `x` in `V`, because a correct validator sends
one `Vote2` per view. So "every supermajority is blocked for `(V, x)`"
means: `x` cannot be decided in `V`, now or later. This is a statement
about the present state, and it is what a view change actually establishes.

The three invariants (the all-views form of Claim 9
(`clm:coda:messages_after_vdec`) with its Subclaims 1–3):

* **(A) echoes.** If a correct validator echoed `e` for `p` in view `W`,
  then for every `V ≤ W` and every `x` with `ent x p ≠ e`, every
  supermajority is blocked for `(V, x)`.
* **(B) first votes.** If a correct validator sent `Vote1(W, y)`, then for
  every `V < W` and every `x ≠ y`, every supermajority is blocked for
  `(V, x)`.
* **(C) guards.** If a correct validator has guard `y` for view `W`, the
  same as (B).

Agreement follows. Two decisions `(V, x)`, `(V', x')` with `V ≤ V'`: each
has a supermajority whose correct members all locked. If `V = V'` the two
supermajorities share a correct validator, who sent one `Vote2`, so
`x = x'`. If `V < V'`: a lock on `x'` in `V'` needs a correct
`Vote1(V', x')`; if `x' ≠ x`, (B) blocks the supermajority of the decision
`(V, x)`, whose correct members all lock `x`. Contradiction.

## 3. Rows that keep the invariants first-order and stratified

The invariants above quantify `∀ Q, ∃ S ∈ Q`. The existential becomes a
Skolem function into `node`. To keep the sort graph acyclic (no function
from `node` back into `nodeset`, `view`, `mb` or `entry`), the antecedents
must not mention a validator. Hence auxiliary rows (`aux_*`: written by
actions, read by none), each "some correct validator has …":

| Row | Set by | Meaning |
|---|---|---|
| `aux_echoed W p e` | every echo action | a correct validator echoed `e` for `p` in `W` |
| `aux_vote1ed W y` | `start`, `vote1` | a correct validator sent `Vote1(W, y)` |
| `aux_guarded W y` | every view entry | a correct validator has guard `y` for `W` |
| `aux_v2 s V` | `lock`, `timeout` | `s` has sent its `Vote2` of `V` |
| `aux_v2lock s V x` | `lock` | `s` has sent `Vote2` of `V` with lock `x` |
| `aux_decided V x` | `decide` | a correct validator decided `x` on `Vote2`s of `V` |
| `aux_anydecided x` | `decide` | a correct validator decided `x` |
| `aux_inp i p e` | `start` | the correct validator `i` input a meta-block with `e` at `p` (the paper's "admissible for `p_j`"). It carries `i` because `start` overwrites `i`'s own row: an accumulating update would read an auxiliary row, against L5 |
| `aux_input i x` | `start` | the contract's input record (Design §6.2) |

*Blocked* is then the quantifier-free-per-member formula
`∃ S, member S Q ∧ ¬ is_byz S ∧ aux_v2 S V ∧ ¬ aux_v2lock S V x`.

Resulting Skolem dependencies: `view, proposer, entry, mb, nodeset → node`
(from A, B, C); `view, mb → nodeset` (a decision's supermajority); `mb →
view` (`aux_anydecided x → ∃ V, aux_decided V x`); `mb, mb → proposer`
(extensionality, contrapositive); `mb, proposer → entry` (`ent`). No cycle.
Keep it so: an invariant whose conclusion has an existential and whose
antecedent names a validator (`local_decided i x → ∃ V, …`) closes a cycle
through `node`.

## 4. Supporting invariants

All universal, all of the form "held ⟹ sent" or "sent ⟹ recorded", so
`crash` (which only clears `rcv_*`) preserves each trivially.

1. Every `rcv_*` row of a correct owner with a correct sender implies the
   `msg_*` row (for `rcv_acc_*`: implies the `rcv_vote2_*` row is what was
   sent).
2. Each `aux_*` row of §3 agrees with the `msg_*`/`local_*` rows of correct
   validators in the direction it is used (`msg_echo i W p e ∧ ¬ is_byz i →
   aux_echoed W p e`, and so on).
3. One `Vote2` per view (Claim 4(2) (`item:coda-one-message`)):
   `aux_v2lock s V x ∧ aux_v2lock s V y → x = y`;
   `msg_vote2_none s V g → ¬ aux_v2lock s V x`; a sent `Vote2` implies
   `aux_v2`. One `Vote1` and one `Prepare` per view.
4. The guard of a view is written once (Claim 4(1)
   (`item:coda-write-once`)), and a correct validator's `Vote2` carries it:
   `msg_vote2_none s V g → local_guard s V g`, same for the lock form.
5. A correct lock has a correct first vote behind it:
   `aux_v2lock s V x ∧ ¬ is_byz s → aux_vote1ed V x`; an accepted lock
   too: `rcv_acc_lock i s V x g ∧ ¬ is_byz i → aux_vote1ed V x`.
6. A decision's supermajority:
   `aux_decided V x → ∃ Q, supermajority Q ∧ ∀ S, member S Q → is_byz S ∨
   aux_v2lock S V x`; `aux_anydecided x → ∃ V, aux_decided V x`;
   `local_decided i x → aux_anydecided x`.
7. Views (Claim 3 (`clm:coda:monotonic`)): what "current view" needs.

## 5. Why each step preserves (A), (B), (C)

New `Vote2`s only help or are excluded: `timeout` adds `aux_v2 c V` (more
blocking); `lock` by `c` adds `aux_v2lock c V x`, and `c` cannot be the
blocking witness of any supermajority for `V`, because a witness has
already sent its `Vote2` and `lock` requires that `c` has not.

New echoes, in view `W` by `i`, from a supermajority `q` of accepted
`Vote2`s of `W`:

| Action | `V = W` | `V < W` |
|---|---|---|
| `vc_lock` (lock `ℓ` in `q`, echo `ent ℓ P`) | `Q ∩ q` has a correct `S`; its `Vote2` is `NONE` or locks `ℓ ≠ x` | `ℓ` was accepted, so a correct `Vote1(W, ℓ)` exists (item 5); (B) |
| `vc_guard` (no lock in `q`; `f+1` guards share `e` at `p`) | `Q ∩ q` has a correct `S`, which voted `NONE` | one of the `f+1` is correct, with guard `g`, `ent g p = e`; (C) for `g` |
| `vc_allsafe` (no lock; no entry shared by `f+1` guards) | as above | the correct members of `q` contain a third (`honest_third_in_supermajority`); if one has a guard `≠ x`, (C) blocks; if all have guard `x` they share `ent x p`, against the guard of the action |
| `amplify` | a correct echo of the same `(W, p, e)` exists already | same |

New first votes and guards: `vote1` for `y` in `W` is justified by `f+1`
echoes of `W−1` for every `ent y P`, so by a correct echo each; `x ≠ y`
differs at some `P` (extensionality); (A) at `W−1 ≥ V`. `enter_next` into
`W` the same with `2f+1`. `catch_up` into `W` uses echoes of `W` itself;
(A) covers `V < W ≤ W`. `start` writes view 1, below which there is no
view.

## 6. Obligation and strong unanimity

Obligation (Claim 17 (`clm:coda:obligation_invariant`)), universal:

* `aux_echoed W p e → e = allsafe ∨ ∃ I, aux_inp I p e`
* `aux_vote1ed W y → ent y p = allsafe ∨ ∃ I, aux_inp I p (ent y p)`; the
  same for `aux_guarded` and `aux_anydecided`.

Strong unanimity (Claim 16 (`clm:coda:unanimity_invariant`)). Its natural
statement has a universal antecedent ("every correct input has `v` at
`p`"), which is awkward inside the invariant clump. Equivalent and
simpler: `ALLSAFE` appears for `p` only where it is *admissible*:

`allsafe_admissible p := (∃ I, aux_inp I p allsafe) ∨
 (∃ I J e₁ e₂, aux_inp I p e₁ ∧ aux_inp J p e₂ ∧ e₁ ≠ e₂)`.

The first disjunct is needed: the contract does not restrict inputs, and
with every correct input `ALLSAFE` at `p` the inputs agree while
`vc_allsafe` can still echo `ALLSAFE`. The contract's strong unanimity
follows all the same, because its premise `v ≠ allsafe` excludes that
disjunct.

* `aux_echoed W p allsafe → allsafe_admissible p`, and the same for a
  first vote, a guard, or a decision with `allsafe` at `p`.

The only step that creates `allsafe` is `vc_allsafe`: no entry at `p` is
shared by `f+1` guards of `q`, and the correct members of `q` contain a
third, so two correct guards differ at `p`; each is `allsafe` (induction)
or admissible, hence `allsafe_admissible p`.

The contract's fields speak of `hasInput st w x`. They follow from the
above with one link, "`aux_inp i p e` implies that `i` is correct and
has an input with `e` at `p`" (`Coda.inp_link`). **Do not put that link in the clump**: with its converse it forms a
matching loop (`aux_inp i p e` yields a meta-block, whose other entries are
again `aux_inp`). Prove it in `Coda/Compose.lean` as a plain induction over
reachable states from the generated frame lemmas (`aux_inp` and
`aux_input` change only in `start`). The Veil `safety` statements
`strong_unanimity` and `obligation` are then the `aux_inp` forms, and
`Compose.lean` states the contract's forms.

## 7. What to watch

* `allsafe_admissible` in a conclusion introduces `view, proposer →
  entry` and `view, proposer → node`. The model has three more
  existentials that close a cycle through `node` (`v2_sent`,
  `anydecided_view`, the admissibility conclusions); the solver closes
  every cell all the same ([CodaReport.md](CodaReport.md) §7).
* (A) is the large one: seven universals and one existential. If cells
  diverge (different subsets time out across runs), it is e-matching, not
  budget: write the cell by hand.
* The counting facts used are `supermajority`-`supermajority` intersection
  in a correct member, a correct member in every `greater_than_third`, and
  `honest_third_in_supermajority`. Nothing arithmetic.
