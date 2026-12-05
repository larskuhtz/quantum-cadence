# Quantum Chorus: invariant blueprint for the safety proofs

Working note for the stage that writes `QChorus.lean` (Status.md, S6). Not
part of the audit surface. Model, rows and actions:
[Design.md](../Design.md) §5. The companion for Coda is
[CodaInvariants.md](CodaInvariants.md); its §3 explains why invariants are
kept stratified and how auxiliary rows do that.

Unlike Coda, nothing here needs a "blocking" form: the arguments of
Appendix A are about messages a correct validator sends once, and no
received row is ever lost (there is no crash action). Every invariant is
"held ⟹ sent", "sent ⟹ the rule held on the snapshot", or a consequence.

## 1. Sorts and the sort graph

`fmb` (finalized meta-blocks, `fent : fmb → proposer → val`) and `mb`
(the fallback's, `ent : mb → proposer → entry`) are two sorts (Design
§5.1). *Strips to*: `strip y x := ∀ P, ent y P = ofVal (fent x P) ∨
(ent y P = allsafe ∧ fent x P = bot)`. It is functional in `y` by
injectivity of `ofVal` and extensionality of `fent`.

Function symbols give the edges `proposer → node` (`pnode`),
`val → entry` (`ofVal`), `mb, proposer → entry`, `fmb, proposer → val`,
`vvec, proposer → val`, `pvec, proposer → val`. So **no invariant may
introduce a Skolem function from `node` into `proposer`, `val`, `fmb`,
`mb`, `vvec` or `nodeset` whose result feeds back into `node`**. As in
Coda, antecedents of existential invariants name no validator; the
auxiliary rows below make that possible. Write `chk` so that it adds no
`val → val` function if the spike allows (inline
`(good v ∧ r = v) ∨ (¬ good v ∧ r = bot)`).

## 2. Auxiliary rows

| Row | Set by | Meaning |
|---|---|---|
| `aux_seen i p s e` | `entry_fb_root`, `entry_fb_bot` | the votes `i` held when it computed its fallback entry for `p` |
| `aux_fastq p v` | `note_fast` | a correct validator has seen the fast-path threshold for `v` at `p` (as implemented; this draft had `aux_pv_fast s p v` and `aux_pv_fb s p v`, set by `pathvote`, in its place, and §3 below still speaks in those terms) |
| `aux_fin_fast x` | `fast_finalize` | a correct validator finalized `x` on the fast path |
| `aux_fin_fb x` | `fallback_finalize` | a correct validator finalized `x` on the fallback path |
| `aux_avail p v` | `note_fast`, `entry_fb_root`, `accept_fast` | a correct validator holds `f+1` votes positive for root `v` at `p` |

`aux_fin_gadget` of an earlier draft is not needed: `gadget_backed` is
`local_finalized i x → aux_fin_fast x ∨ aux_fin_fb x`.

## 3. Base invariants

The model computes entries, acceptance, adoption and the fast-path
threshold in recorded per-proposer steps (Design §5.3). Each recorded row
needs its "recorded ⟹ the condition held" invariant, stated over sent
rows where the condition is about messages of correct senders: for
`local_efast`, `local_efb` (with the snapshot), `local_accfast`,
`local_accfb`, `local_fastq`, `local_adopted`; and "a sent path vote
carries the recorded entries". Items 5, 6 and 8 below are these invariants.

1. Held ⟹ sent, for a correct owner and a correct sender: `rcv_vote`,
   `rcv_pathvote`, `rcv_finalized`, `rcv_chunk` (sender `pnode p`).
2. At most one of each per sender held (`rcv_*`), and sent (`one_vote`,
   `one_pathvote`, `one_finalized_msg`, `one_chunk`).
3. `msg_finalized c x ∧ ¬ is_byz c → local_finalized c x`; `finalize_once`.
4. A correct vote reports the voter's chunks:
   `msg_vote s E ∧ vent E p ≠ bot → rcv_chunk s p (vent E p)`.
5. **The entry rule on the snapshot** (what spike 2 tests), for
   `msg_pathvote s F`, correct `s`, each `p`, with `v = pval F p`:
   * the snapshot is what was held: `aux_seen s p w e → rcv_vote s w e`,
     and it is a supermajority of senders or the early trigger held;
   * fast: a supermajority of snapshot votes name `v` at `p`;
   * fallback root `v`: `good v`, and `f+1` snapshot votes name `v`;
   * fallback `bot`: no root is named by `f+1` snapshot votes, or one
     that is fails the check. Stated without the disjunction: *if* a root
     `u` with `good u` is named by `f+1` snapshot votes, *then* some root
     `u'` with `¬ good u'` is named by `f+1` snapshot votes too. (This is
     the one place where the rule's "ties broken arbitrarily" shows.)
6. Clean sets, for `local_clean i p q`: `q` is a supermajority; `i` holds a
   path vote from every member; the fast entries among them agree at `p`;
   a member's fast entry for `v` is corroborated (`i` holds `f+1` votes
   naming `v` at `p`).
7. The fallback: the model holds `fb_st` reachable (as Cadence's consumers
   do), and `fb.hasInput fb_st i a → local_input i` for correct `i`.
8. Adoption, for correct `i` with `fb.hasInput fb_st i a` and
   `local_clean i p q`: the entry `ent a p` is `ofVal` of the adoption
   rule's value. Used in two parts:
   * (Ad-fast) a member of `q` with a held fast entry for `v`:
     `ent a p = ofVal (chk v)`;
   * (Ad-fb) no fast entry in `q`: `ent a p = ofVal u` for a root `u`
     carried by `f+1` fallback entries of `q`, or `ofVal bot` and no root
     is carried by `f+1` fallback entries of `q`.

## 4. Agreement (Lemma 1 (`lem:qv:agreement`))

* (FQ) `aux_fin_fast x →` for every `p` there are `v` and a supermajority
  `Q` with `fent x p = chk v` and every correct member of `Q` has
  `aux_pv_fast · p v`.
* (FB) `aux_fin_fb x →` some correct `i` and `y` with
  `fb.decided fb_st i y` and `strip y x`.
* (M) the mixed case: `aux_fin_fast x ∧ ¬ is_byz i ∧ fb.hasInput fb_st i a
  → ent a p = ofVal (fent x p)`.

(M) is inductive both ways round. If the input comes second
(`fb_input`): (FQ)'s `Q` and the clean set share a correct `c`, whose
one path vote is fast for `v`, so (Ad-fast) applies. If the fast
finalization comes second: the finalizer's quorum and the recorded clean
set share a correct `c`; `i` still holds `c`'s path vote (no crash), it is
the one the finalizer holds, and (Ad-fast) applies.

`agreement` then: fast/fast by (FQ) and one path vote; fallback/fallback by
the contract's agreement and functionality of `strip`; mixed by (M),
strong unanimity (every correct input so far has `ofVal (fent x p)` at
`p`, which is not `allsafe`) and obligation (the decided entry was input),
then `strip`.

## 5. Speculation (Lemma 2 (`lem:qv:speculation`))

Stated as: `H → ∀ s i x y, local_spec s x ∧ local_finalized i y → x = y`
for correct `s`, `i`, with `H := ∀ j k w p E F, rcv_vote j w E ∧
rcv_vote k w F → vent E p = vent F p` over correct `j`, `k`. Keep `H`
outermost so that its negation Skolemizes to constants.

Under `H`, with `s`'s fast entry `v` at `p` and its snapshot supermajority
`Q_s` naming `v` (item 5):

* every correct fast entry at `p` is for `v`: its snapshot supermajority
  and `Q_s` share a third (`supermajorities_share_third`); each member of
  it has a vote at both holders; `H` makes them agree.
* every correct input has `ofVal (chk v)` at `p`. The paper's three
  scenarios, each ending in a `greater_than_third` set of votes that do
  not name `v`, held by one correct validator, which meets `Q_s`
  (`supermajority_meets_third`) and contradicts `H`:
  1. a fast entry for `y ≠ v` in the clean set: its corroboration (item 6);
  2. a fast entry for `v`: (Ad-fast) gives `chk v` directly;
  3. fallback entries only. A root `u ≠ v` adopted: one of its `f+1`
     carriers is correct and its snapshot names `u` `f+1` times. `bot`
     adopted while `chk v ≠ bot`: the correct members of the clean set
     contain a third (`honest_third_in_supermajority`); if all carried `v`
     the rule would adopt `v`; so one, `c`, did not. Its snapshot and `Q_s`
     share a third; if one member's vote at `c` does not name `v`, `H`
     fails; otherwise `c` held `f+1` votes naming `v` with `good v`, and by
     item 5 either issued fallback `v` or held `f+1` votes for another
     root, which again meet `Q_s`.

No pigeonhole on a predicate is needed, only the three counting facts.

## 6. Proposal inclusion, state part (`inclusion_if_recorded`)

Stated as: for `p` with correct proposer and sent root `v`,
`(∀ s E, ¬ is_byz s ∧ msg_vote s E → vent E p = v) →` every finalized `x`
has `fent x p = v`. The antecedent is not stable, which is harmless: where
it holds after a step it held before. Under it: every correct fast entry
and every correct fallback entry at `p` names `v` (item 5: the correct
third of the snapshot names `v`; no other root reaches `f+1`; `good v`
because a correct proposer's root is good); no fast entry for another
value is accepted; every clean set adopts `v`; (FQ) and the contract's
unanimity and obligation finish as in §4.

## 7. Availability (`finalized_available`)

`aux_avail p v → good v ∧ ∃ j b, …` (a correct `j` holding `f+1` votes
positive for `v`), and `local_finalized i x ∧ fent x p ≠ bot →
aux_avail p (fent x p)`. On the fallback path through obligation: a
correct input with a root `v` at `p` has `aux_avail p v`, from the
adoption cases (a corroborated fast entry at the adopter; a correct
carrier of a fallback entry at its path vote).

## 8. What to watch

* The clump will be large. Raise `maxRecDepth` and the `synthInstance.*`
  limits before `#gen_spec` (CLAUDE.md), and check the pre-simplification
  did not fail with a warning.
* Item 5 and item 8 are the two places with a negated threshold. If the
  solver struggles, record the rule's branch in an auxiliary row at the
  action (`aux_pv_fb s p v` already does for path votes) and state the
  negative part separately.
* The contract's fields reach the solver as axioms over `fb_st`. Do not
  restate any of them as an invariant.
