# Scratch: generate QuantumCadence/QChorus/NoCorroboration.lean from the model.
# The mutant: `accept_fast` without its corroboration guard. The proof
# invariants are dropped (the mutant is not proven); the safety properties
# stay. The header and the trace come from spikes/qchorus/mutant_*.inc.
import re
s = open('QuantumCadence/QChorus.lean').read()
head = open('spikes/qchorus/mutant_head.inc').read()
tail = open('spikes/qchorus/mutant_tail.inc').read()
# Body from `veil module` to just before the invariants section.
i = s.index('veil module QChorus')
j = s.index('/-! ## Invariants (the proof')
body = s[i:j]
body = body.replace('veil module QChorus', 'veil module QChorusNoCorroboration', 1)
guard = ("  require ∃ q, nset.greater_than_third q ∧ ∀ S, nset.member S q → "
         "∃ E, rcv_vote i S E ∧ vent E p = v\n  require ¬ local_accfast i s p v\n")
assert body.count(guard) == 1, body.count(guard)
body = body.replace(guard,
  "  -- MUTATION: the corroboration guard (`f+1` held votes naming `v` at `p`)\n"
  "  -- is removed here.\n  require ¬ local_accfast i s p v\n")
# The action's doc comment must not claim the threshold.
old_doc = ("/-- Step 4: `i` accepts the fast entry for `v` at `p` of the path vote it holds\n"
           "from `s`, once it holds `f+1` votes naming `v` at `p` (Algorithm 1, line 18\n"
           "(`ln:qv:accept`)). -/")
assert body.count(old_doc) == 1
body = body.replace(old_doc,
  "/-- **Mutated** Step 4: `i` accepts the fast entry for `v` at `p` of the path\n"
  "vote it holds from `s` upon receipt, without the `f+1` corroborating votes\n"
  "that Algorithm 1, line 18 (`ln:qv:accept`) requires. -/")
# The auxiliary records (`aux_*`) are read by no action: they exist for the
# proof's invariants, which the mutant omits, and for the two safety
# properties stated over them (`gadget_backed`, `finalized_available`). The
# mutant drops all of them; this keeps the trace query below within the
# trace pipeline's simplification budget.
lines = body.split('\n')
out = []
for l in lines:
    if re.match(r'\s*aux_\w+ .*:= (true|false|rcv_vote i S E)$', l):
        continue
    if re.match(r'relation aux_', l):
        d = max(k for k in range(len(out)) if out[k].startswith('/--'))
        del out[d:]
        continue
    out.append(l)
body = '\n'.join(out)
cond = "  if v ≠ bot then\n  else\n    pure ()\n"
assert body.count(cond) == 1
body = body.replace(cond, "")
for name in ['gadget_backed', 'finalized_available']:
    k = body.index(f'safety [{name}]')
    d = body.rindex('/--', 0, k)
    e = body.index('\n\n', k)
    body = body[:d] + body[e + 2:]
assert 'aux_' not in body.replace('aux_*', ''), [l for l in body.split('\n') if 'aux_' in l]
open('QuantumCadence/QChorus/NoCorroboration.lean', 'w').write(head + body + tail)
