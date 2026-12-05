/- No `#model_check` here; see the model file. -/
set_option veil.gen.modelCheckScaffolding false
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option veil.smt.trust false
set_option veil.smt.timeout 600

#gen_spec

-- One correct validator, which is the (only) proposer, and one Byzantine
-- validator. The correct validator holds its own vote for its root `v` and a
-- Byzantine vote naming something else, so no value has a supermajority and
-- its entry is fallback for `v`. Its clean set is its own fallback entry and
-- the Byzantine validator's fast entry, accepted without corroboration; it
-- adopts the checked value of that entry, which is not `v`.
sat trace [adoption_excludes_proposer] {
  propose
  recv_chunk
  vote
  recv_vote
  recv_vote
  entry_fb_root
  pathvote
  recv_pathvote
  recv_pathvote
  accept_fb
  accept_fast
  fix_clean
  adopt_fast
  -- Proposer `P` sent a chunk under its root `V` (only a correct proposer
  -- sends chunks, `propose`), every vote a correct validator sent names `V`
  -- at `P`, and a correct validator adopted for `P` a value other than `V`.
  assert (∃ (P : proposer) (U : val) (I : node) (R : node) (V : val),
    msg_chunk P R V ∧ ¬ is_byz I ∧ local_adopted I P U ∧ U ≠ V ∧
    ∀ (S : node) (E : vvec), ¬ is_byz S ∧ msg_vote S E → vent E P = V)
}

end QChorusNoCorroboration
