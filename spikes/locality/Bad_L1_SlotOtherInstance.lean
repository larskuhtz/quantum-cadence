import Veil

/-! # Locality checker — rejected example: an input given to one slot's instance moves another's

Test input for [locality.py](../../scripts/locality.py), not part of any
claim. The module is the glue's shape ([Glue.lean](../../QuantumCadence/Glue.lean)),
cut down, with one violation: the handler `on_open i s t n` gives the input
`participate` to slot `t`'s instance, `sc.participate (sc_state t) i n`, and
writes its successor into slot `s`'s, `sc_state s := n` (L1).
`scripts/locality-test.sh` requires the checker to reject it with tag `L1`
and no other. -/

namespace LocalitySpike

/-- A toy stand-in for the contract `SlotConsensusSafety`, under its name:
two of its operations only. -/
class SlotConsensusSafety (party state : Type) where
  participate : state → party → state → Prop
  step : state → state → Prop

end LocalitySpike

open LocalitySpike

veil module LocalityBadL1SlotOtherInstance

type node
type nodeset
type slot
type scstate

instantiate nset : ByzNodeSet node nodeset
open ByzNodeSet
instantiate sc : SlotConsensusSafety node scstate

immutable function sc_init_state : slot → scstate

function sc_state (s : slot) : scstate

#gen_state

after_init {
  sc_state S := sc_init_state S
}

action sc_step (s : slot) (n : scstate) {
  require sc.step (sc_state s) n
  sc_state s := n
}

action on_open (i : node) (s : slot) (t : slot) (n : scstate) {
  require ¬ is_byz i
  require sc.participate (sc_state t) i n
  sc_state s := n
}

end LocalityBadL1SlotOtherInstance
