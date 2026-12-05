import QuantumCadence.Coda.Compose
import QuantumCadence.Coda.Schedule
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Coda.MessageComplexity — the broadcasts of a view (Lemma 9)

Lemma 9 (`lem:coda:message_complexity`): "For every view `V`, each correct
validator initiates at most `3 + (c + 1) k` broadcasts of messages of view
`V`", where `k` is the number of proposers, `P_j` the set of values correct
validators input for proposer `p_j`, and `c = max_j |P_j|`.

## What is proven

`Coda.message_complexity : MessageComplexityClaim th`: in every reachable
state of the model ([Coda.lean](../Coda.lean)), for a correct validator `s`
and a view `V`, every finite set of messages of view `V` that `s` has
broadcast has at most `3 + (c + 1) · k` elements, where `k` is the number of
proposers and `c` bounds the number of distinct entries correct validators
have input for each proposer (`InputsBoundedBy`). The count is assembled
from four facts, each a named theorem:

* `Coda.prepare_once`, `Coda.vote1_once`, `Coda.vote2_once`: at most one
  `PREPARE`, one `VOTE1` and one `VOTE2` of view `V` (Claim 4(2)
  (`item:coda-one-message`); for `PREPARE`, Claim 3 (`clm:coda:monotonic`)).
  They restate the model's `safety` properties `one_prepare`, `one_vote1`
  and `one_vote2` over messages.
* `Coda.echo_entry_admissible`: an echo of a correct validator for
  proposer `p_j` carries `ALLSAFE` or a value in `P_j` (Claim 17(1)
  (`item:coda-obligation-echo`)), from the model's `echo_admissible` and
  the input link `Coda.inp_link`.
* `Coda.echoes_per_view`: hence at most `c + 1` echoes of view `V` for each
  proposer (Claim 18 (`clm:coda:echoes_per_view`)).

Nothing else is used: no timing, no hypothesis on the quorum system, and no
invariant beyond those the certificate ([Certify.lean](Certify.lean))
proves.

## What the count is of, and what it is not

* **Distinct messages.** The model's row `msg_<type> s …` is the set of
  messages `s` has broadcast; a row is set once and stays set. So the count
  is of distinct messages. The paper's "initiates the broadcast of each of
  them at most once" (Claim 18) is, in the model, the set semantics of the
  rows: there is nothing further to count. Retransmissions are not
  represented.
* **`c` ranges over the inputs so far.** The paper's `c` is a maximum over
  the inputs of the whole execution; here `InputsBoundedBy th st c` is about
  the inputs recorded in the state `st`. Inputs are only ever added, so a
  bound on the inputs of the whole execution bounds those of every state,
  and the statement here is the stronger one at each state.
* **Not formalized**: the second sentence of the lemma, `O(c k n²)` messages
  of a view by all correct validators together (it follows by multiplying
  the bound with the `n` recipients and the at most `n` correct senders),
  the word count of the communication, and the word count of persistent
  memory of Lemma 10 (`lem:coda:memory_complexity`). Of Lemma 10 the model
  has the two-view window of the memory rule and the echo count proven
  here, nothing about words. -/

namespace Coda

open Classical
open QuantumCadence

section MessageComplexity

variable {node nodeset proposer entry mb view : Type}
  [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view]
  [nset : ByzNodeSet node nodeset] [cnt : QuantumCadence.ByzNodeSetCounting node nodeset nset]
  [vord : TotalOrderWithMinimum view]

/-- The Coda transition system, at the six sorts in scope. -/
local notation "CodaSys" => Coda.relationalTransitionSystem node nodeset proposer entry mb view

/-! ## The vocabulary of the statement -/

/-- The kind of a Coda message: `PREPARE`, `VOTE1`, `VOTE2` (with a lock or
without), or an `ECHO` for the proposer `p`. -/
inductive MsgKind (proposer : Type) where
  /-- A `PREPARE` message. -/
  | prepare
  /-- A `VOTE1` message. -/
  | vote1
  /-- A `VOTE2` message, with a lock or without. -/
  | vote2
  /-- An `ECHO` message for the proposer `p`. -/
  | echo (p : proposer)
  deriving DecidableEq

/-- The kind of a message. -/
def Msg.kind : Msg proposer entry mb view → MsgKind proposer
  | .prepare _ _ => .prepare
  | .vote1 _ _ => .vote1
  | .vote2Lock _ _ _ => .vote2
  | .vote2None _ _ => .vote2
  | .echo _ p _ => .echo p

/-- `s` has broadcast `m`, a message of view `V`: its `msg_*` row for `m`
is set (`Sent`, [Schedule.lean](Schedule.lean)). -/
def BroadcastIn (st : ModelState node nodeset proposer entry mb view) (s : node) (V : view)
    (m : Msg proposer entry mb view) : Prop :=
  Sent st s m ∧ m.viewOf = V

/-- `e` is in `P_j` for the proposer `p`: some correct validator has input a
meta-block whose entry for `p` is `e` (`StartedWith`, the input record, read
in the observable vocabulary of [Schedule.lean](Schedule.lean)). -/
def InputEntry (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (p : proposer) (e : entry) : Prop :=
  ∃ i x, ¬ nset.is_byz i = true ∧ StartedWith st i x ∧ th.ent x p = e

/-- **`c` bounds the inputs**: for every proposer `p`, every finite set of
entries each of which a correct validator has input for `p` has at most `c`
elements. This is `max_j |P_j| ≤ c`, over the inputs recorded so far. -/
def InputsBoundedBy (th : Coda.Theory node nodeset proposer entry mb view)
    (st : ModelState node nodeset proposer entry mb view) (c : Nat) : Prop :=
  ∀ (p : proposer) (E : Finset entry), (∀ e ∈ E, InputEntry th st p e) → E.card ≤ c

/-- **Lemma 9 (`lem:coda:message_complexity`), the claim.** In every
reachable state, if `c` bounds the inputs, then for every correct validator
`s` and every view `V`, every finite set of messages of view `V` that `s`
has broadcast has at most `3 + (c + 1) · k` elements, where `k` is the
number of proposers. -/
def MessageComplexityClaim [Fintype proposer]
    (th : Coda.Theory node nodeset proposer entry mb view) : Prop :=
  ∀ (st : ModelState node nodeset proposer entry mb view), (CodaSys).reachable th st →
    ∀ (c : Nat), InputsBoundedBy th st c →
      ∀ (s : node) (V : view), ¬ nset.is_byz s = true →
        ∀ (M : Finset (Msg proposer entry mb view)), (∀ m ∈ M, BroadcastIn st s V m) →
          M.card ≤ 3 + (c + 1) * Fintype.card proposer

/-! ## The four facts -/

variable {th : Coda.Theory node nodeset proposer entry mb view}
  {st : ModelState node nodeset proposer entry mb view}

/-- **At most one `PREPARE` per view** (Claim 3 (`clm:coda:monotonic`): a
validator enters a view at most once, and broadcasts its `PREPARE` on
entering it, Algorithm 2, line 33 (`ln:core:on_enter_if_leader`)): two
`PREPARE` messages of view `V` broadcast by a correct validator are equal.
The model's `one_prepare`. -/
theorem prepare_once (hr : (CodaSys).reachable th st) {s : node} (hs : ¬ nset.is_byz s = true)
    {V : view} {x y : mb} (hx : Sent st s (.prepare V x)) (hy : Sent st s (.prepare V y)) :
    x = y :=
  Coda.reachable_one_prepare hr s V x y hs hx hy

/-- **At most one `VOTE1` per view** (Claim 4(2) (`item:coda-one-message`)):
two `VOTE1` messages of view `V` broadcast by a correct validator are equal.
The model's `one_vote1`. -/
theorem vote1_once (hr : (CodaSys).reachable th st) {s : node} (hs : ¬ nset.is_byz s = true)
    {V : view} {x y : mb} (hx : Sent st s (.vote1 V x)) (hy : Sent st s (.vote1 V y)) :
    x = y :=
  Coda.reachable_one_vote1 hr s V x y hs hx hy

/-- **At most one `VOTE2` per view** (Claim 4(2) (`item:coda-one-message`)):
two `VOTE2` messages of view `V` broadcast by a correct validator, each with
a lock or without, are the same message. The model's `one_vote2`. -/
theorem vote2_once (hr : (CodaSys).reachable th st) {s : node} (hs : ¬ nset.is_byz s = true)
    {V : view} {m₁ m₂ : Msg proposer entry mb view}
    (h₁ : BroadcastIn st s V m₁) (h₂ : BroadcastIn st s V m₂)
    (hk₁ : m₁.kind = .vote2) (hk₂ : m₂.kind = .vote2) : m₁ = m₂ := by
  obtain ⟨hs₁, hv₁⟩ := h₁
  obtain ⟨hs₂, hv₂⟩ := h₂
  rcases m₁ with _ | _ | ⟨V₁, x, g⟩ | ⟨V₁, g⟩ | _ <;> simp only [Msg.kind, reduceCtorEq] at hk₁ <;>
  rcases m₂ with _ | _ | ⟨V₂, x', g'⟩ | ⟨V₂, g'⟩ | _ <;> simp only [Msg.kind, reduceCtorEq] at hk₂ <;>
  simp only [Msg.viewOf] at hv₁ hv₂ <;> subst hv₁ hv₂
  · obtain ⟨rfl, rfl⟩ := (Coda.reachable_one_vote2 hr s _ x x' g g' hs).1 hs₁ hs₂
    rfl
  · exact absurd hs₂ ((Coda.reachable_one_vote2 hr s _ x x g g' hs).2.2 hs₁)
  · exact absurd hs₁ ((Coda.reachable_one_vote2 hr s _ x' x' g' g hs).2.2 hs₂)
  · obtain rfl := (Coda.reachable_one_vote2 hr s _ g g g g' hs).2.1 hs₁ hs₂
    rfl

/-- **An echo carries an admissible entry** (Claim 17(1)
(`item:coda-obligation-echo`)): an echo for `p` broadcast by a correct
validator carries `ALLSAFE` or an entry in `P_j`, an entry some correct
validator has input for `p`. From the model's `echo_admissible` and the
input link `Coda.inp_link`. -/
theorem echo_entry_admissible (hr : (CodaSys).reachable th st) {s : node}
    (hs : ¬ nset.is_byz s = true) {V : view} {p : proposer} {e : entry}
    (he : Sent st s (.echo V p e)) : e = th.allsafe ∨ InputEntry th st p e := by
  rcases Coda.reachable_echo_admissible hr s V p e hs he with h | ⟨I, hI⟩
  · exact Or.inl h
  · obtain ⟨hb, x, hx, hxe⟩ := inp_link th hr I p e hI
    exact Or.inr ⟨I, x, hb, hx, hxe⟩

omit [Inhabited node] [Inhabited nodeset] [Inhabited proposer] [Inhabited entry] [Inhabited mb]
  [Inhabited view] cnt vord in
/-- A finite set of entries, each `ALLSAFE` or in `P_j`, has at most `c + 1`
elements when `c` bounds the inputs. -/
theorem card_admissible_le {c : Nat} (hc : InputsBoundedBy th st c) {p : proposer}
    (E : Finset entry) (hE : ∀ e ∈ E, e = th.allsafe ∨ InputEntry th st p e) :
    E.card ≤ c + 1 := by
  have h₁ : (E.erase th.allsafe).card ≤ c := by
    refine hc p _ (fun e he => ?_)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he
    exact (hE e hmem).resolve_left hne
  have h₂ : E ⊆ insert th.allsafe (E.erase th.allsafe) := fun e he => by
    by_cases h : e = th.allsafe
    · exact h ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, he⟩)
  calc E.card ≤ (insert th.allsafe (E.erase th.allsafe)).card := Finset.card_le_card h₂
    _ ≤ (E.erase th.allsafe).card + 1 := Finset.card_insert_le _ _
    _ ≤ c + 1 := Nat.add_le_add_right h₁ 1

/-- The entry an echo carries (`ALLSAFE` for the other kinds, never used). -/
def Msg.echoEntry (th : Coda.Theory node nodeset proposer entry mb view) :
    Msg proposer entry mb view → entry
  | .echo _ _ e => e
  | _ => th.allsafe

/-- **At most `c + 1` echoes per proposer and view** (Claim 18
(`clm:coda:echoes_per_view`)): if `c` bounds the inputs, every finite set of
`ECHO` messages of view `V` for the proposer `p` that a correct validator
has broadcast has at most `c + 1` elements, the paper's `|P_j| + 1 ≤ c + 1`.
-/
theorem echoes_per_view (hr : (CodaSys).reachable th st) {c : Nat} (hc : InputsBoundedBy th st c)
    {s : node} (hs : ¬ nset.is_byz s = true) {V : view} {p : proposer}
    (M : Finset (Msg proposer entry mb view))
    (hM : ∀ m ∈ M, BroadcastIn st s V m ∧ m.kind = .echo p) : M.card ≤ c + 1 := by
  -- An echo of view `V` for `p` is determined by its entry.
  have hshape : ∀ m ∈ M, m = .echo V p (m.echoEntry th) := by
    intro m hm
    obtain ⟨⟨-, hv⟩, hk⟩ := hM m hm
    rcases m with _ | _ | _ | _ | ⟨V', p', e⟩ <;>
      simp only [Msg.kind, reduceCtorEq, MsgKind.echo.injEq] at hk
    simp only [Msg.viewOf] at hv
    subst hv hk
    rfl
  have hinj : Set.InjOn (Msg.echoEntry th) (M : Set (Msg proposer entry mb view)) := by
    intro m₁ hm₁ m₂ hm₂ he
    rw [hshape m₁ hm₁, hshape m₂ hm₂, he]
  rw [← Finset.card_image_of_injOn hinj]
  refine card_admissible_le (p := p) hc _ (fun e he => ?_)
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
  have hsent := (hM m hm).1.1
  rw [hshape m hm] at hsent
  exact echo_entry_admissible hr hs hsent

/-! ## The count -/

/-- Whether a message is an echo. -/
def Msg.isEcho : Msg proposer entry mb view → Bool
  | .echo _ _ _ => true
  | _ => false

/-- The proposer an echo is for (the default proposer for the other kinds,
never used). -/
def Msg.echoProposer : Msg proposer entry mb view → proposer
  | .echo _ p _ => p
  | _ => default

/-- The messages of a set that are not echoes number at most three: one per
kind, by `Coda.prepare_once`, `Coda.vote1_once` and `Coda.vote2_once`. -/
theorem card_not_echo_le (hr : (CodaSys).reachable th st) {s : node}
    (hs : ¬ nset.is_byz s = true) {V : view} (M : Finset (Msg proposer entry mb view))
    (hM : ∀ m ∈ M, BroadcastIn st s V m) :
    (M.filter (fun m => ¬ m.isEcho = true)).card ≤ 3 := by
  -- Two non-echo messages of one kind are equal, so the kind is injective.
  have hinj : Set.InjOn Msg.kind
      ((M.filter (fun m => ¬ m.isEcho = true)) : Set (Msg proposer entry mb view)) := by
    intro m₁ hm₁ m₂ hm₂ hk
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hm₁ hm₂
    obtain ⟨hm₁, he₁⟩ := hm₁
    obtain ⟨hm₂, he₂⟩ := hm₂
    have hb₁ := hM m₁ hm₁
    have hb₂ := hM m₂ hm₂
    rcases m₁ with ⟨V₁, x⟩ | ⟨V₁, x⟩ | ⟨V₁, x, g⟩ | ⟨V₁, g⟩ | _ <;>
    rcases m₂ with ⟨V₂, y⟩ | ⟨V₂, y⟩ | ⟨V₂, y, g'⟩ | ⟨V₂, g'⟩ | _ <;>
    simp only [Msg.kind, Msg.isEcho, reduceCtorEq, not_true_eq_false] at hk he₁ he₂
    · obtain ⟨hs₁, hv₁⟩ := hb₁
      obtain ⟨hs₂, hv₂⟩ := hb₂
      simp only [Msg.viewOf] at hv₁ hv₂
      subst hv₁ hv₂
      rw [prepare_once hr hs hs₁ hs₂]
    · obtain ⟨hs₁, hv₁⟩ := hb₁
      obtain ⟨hs₂, hv₂⟩ := hb₂
      simp only [Msg.viewOf] at hv₁ hv₂
      subst hv₁ hv₂
      rw [vote1_once hr hs hs₁ hs₂]
    all_goals exact vote2_once hr hs hb₁ hb₂ rfl rfl
  have hmaps : Set.MapsTo Msg.kind
      ((M.filter (fun m => ¬ m.isEcho = true)) : Set (Msg proposer entry mb view))
      ({.prepare, .vote1, .vote2} : Finset (MsgKind proposer)) := by
    intro m hm
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hm
    rcases m with _ | _ | _ | _ | _ <;> simp [Msg.kind, Msg.isEcho] at hm ⊢
  calc (M.filter (fun m => ¬ m.isEcho = true)).card
      ≤ ({.prepare, .vote1, .vote2} : Finset (MsgKind proposer)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp

/-- The echoes of a set number at most `(c + 1) · k`: at most `c + 1` per
proposer, by `Coda.echoes_per_view`. -/
theorem card_echo_le [Fintype proposer] (hr : (CodaSys).reachable th st) {c : Nat}
    (hc : InputsBoundedBy th st c) {s : node} (hs : ¬ nset.is_byz s = true) {V : view}
    (M : Finset (Msg proposer entry mb view)) (hM : ∀ m ∈ M, BroadcastIn st s V m) :
    (M.filter (fun m => m.isEcho = true)).card ≤ (c + 1) * Fintype.card proposer := by
  set E := M.filter (fun m => m.isEcho = true) with hE
  have hfib : ∀ p ∈ E.image Msg.echoProposer,
      (E.filter (fun m => m.echoProposer = p)).card ≤ c + 1 := by
    intro p _
    refine echoes_per_view (V := V) (p := p) hr hc hs _ (fun m hm => ?_)
    simp only [hE, Finset.mem_filter] at hm
    obtain ⟨⟨hmM, he⟩, hp⟩ := hm
    refine ⟨hM m hmM, ?_⟩
    rcases m with _ | _ | _ | _ | ⟨V', p', e⟩ <;> simp only [Msg.isEcho, reduceCtorEq] at he
    simp only [Msg.echoProposer] at hp
    simp only [Msg.kind, hp]
  calc E.card ≤ (c + 1) * (E.image Msg.echoProposer).card :=
        Finset.card_le_mul_card_image E (c + 1) hfib
    _ ≤ (c + 1) * Fintype.card proposer :=
        Nat.mul_le_mul_left _ (Finset.card_le_univ _)

/-- **Lemma 9 (`lem:coda:message_complexity`).** In every reachable state,
if `c` bounds the inputs, a correct validator has broadcast at most
`3 + (c + 1) · k` distinct messages of any view, `k` the number of
proposers: at most one `PREPARE`, one `VOTE1` and one `VOTE2`, and at most
`c + 1` echoes per proposer. -/
theorem message_complexity [Fintype proposer]
    (th : Coda.Theory node nodeset proposer entry mb view) : MessageComplexityClaim th := by
  intro st hr c hc s V hs M hM
  rw [← Finset.card_filter_add_card_filter_not (fun m => m.isEcho = true)]
  have h₁ := card_echo_le hr hc hs M hM
  have h₂ := card_not_echo_le hr hs M hM
  omega

end MessageComplexity

end Coda

/-! ## The pinned trust base -/

/--
info: 'Coda.message_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.message_complexity

/--
info: 'Coda.echoes_per_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.echoes_per_view
