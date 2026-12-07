import Veil
import QuantumCadence.Tooling
import QuantumCadence.QuorumCounting
import QuantumCadence.Interfaces

/-! # NoCorroboration — mutation test of the acceptance rule

A copy of the Quantum Chorus model ([QChorus.lean](../QChorus.lean)) with one
change: `accept_fast` accepts a fast entry without the `f+1` corroborating
votes that Algorithm 1, line 18 (`ln:qv:accept`) requires. The copy is
generated from the model; it leaves out the proof invariants, the auxiliary
records (`aux_*`, which no action reads) and the two safety properties stated
over them (`gadget_backed`, `finalized_available`). Every action and every
other safety property is the model's.

**What the trace below shows.** The mutant lets a correct validator adopt,
for a correct proposer, a value other than the proposer's root although
every vote a correct validator sent names that root: the state the model's
invariant `incl_adopt` excludes, and the step of Lemma 3
(`lem:qv:censorship`) that the corroboration rule carries. A Byzantine
validator's fast entry, never corroborated, enters a clean set next to a
correct fallback entry and decides the adoption. The file builds only while
that trace is satisfiable: a `sat trace` that has no satisfying run is an
error. This is the protocol rule's reason to exist; do not "fix" the file.

From that state three more steps reach the violation of the safety property
`inclusion_if_recorded`: the validator inputs its adoption, the fallback
consensus decides it (its contract allows a decision on the one input made,
by its obligation), and the validator finalizes a meta-block without the
root. The same construction, with a second correct validator that
speculates on the root, violates **speculation** (Lemma 2
(`lem:qv:speculation`)) with no evidence of misbehaviour. Neither full run is
pinned: the trace pipeline's simplification of runs of fifteen or more steps
of this model exceeds its fixed step budget (`simp` "maximum number of steps
exceeded"), which no option raises.

Agreement survives the mutation: a fast finalization rests on a supermajority
of fast path votes, which meets every clean set in a correct validator whose
fast entry is accepted (with or without corroboration), so every clean set
holds that fast entry and adoption follows it. -/

/-- The action tags the trace query ranges over, declared by hand in the
shape `#gen_spec` gives this class: `#gen_spec` emits it only together with
the explicit-state scaffolding, which the module turns off. It stands outside
the module, as in the model. -/
class QChorusNoCorroboration.ActionTag_EnumClass (ActionTag : outParam Type) where
  tick : ActionTag
  fb_step : ActionTag
  participate : ActionTag
  propose : ActionTag
  recv_chunk : ActionTag
  vote : ActionTag
  decline : ActionTag
  recv_vote : ActionTag
  entry_fast : ActionTag
  entry_fb_root : ActionTag
  entry_fb_bot : ActionTag
  pathvote : ActionTag
  speculate : ActionTag
  recv_pathvote : ActionTag
  note_fast : ActionTag
  fast_finalize : ActionTag
  accept_fast : ActionTag
  accept_fb : ActionTag
  fix_clean : ActionTag
  adopt_fast : ActionTag
  adopt_fb_root : ActionTag
  adopt_fb_bot : ActionTag
  fb_input : ActionTag
  fallback_finalize : ActionTag
  recv_finalized : ActionTag
  echo_finalize : ActionTag
  halt : ActionTag
  «distinct» : distinctN [tick, fb_step, participate, propose, recv_chunk, vote, decline, recv_vote, entry_fast, entry_fb_root, entry_fb_bot, pathvote, speculate, recv_pathvote, note_fast, fast_finalize, accept_fast, accept_fb, fix_clean, adopt_fast, adopt_fb_root, adopt_fb_bot, fb_input, fallback_finalize, recv_finalized, echo_finalize, halt]
  «complete» : ∀ (x : ActionTag), x = tick ∨ x = fb_step ∨ x = participate ∨ x = propose ∨ x = recv_chunk ∨ x = vote ∨ x = decline ∨ x = recv_vote ∨ x = entry_fast ∨ x = entry_fb_root ∨ x = entry_fb_bot ∨ x = pathvote ∨ x = speculate ∨ x = recv_pathvote ∨ x = note_fast ∨ x = fast_finalize ∨ x = accept_fast ∨ x = accept_fb ∨ x = fix_clean ∨ x = adopt_fast ∨ x = adopt_fb_root ∨ x = adopt_fb_bot ∨ x = fb_input ∨ x = fallback_finalize ∨ x = recv_finalized ∨ x = echo_finalize ∨ x = halt

