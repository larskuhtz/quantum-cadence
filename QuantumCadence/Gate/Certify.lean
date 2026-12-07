import QuantumCadence.Gate.Proofs.Init
import QuantumCadence.Gate.Proofs.Tick
import QuantumCadence.Gate.Proofs.OpenSlot
import QuantumCadence.Gate.Proofs.CompleteSlot

/-! # `Gate` certificate

Composes the per-action preservation lemmas of [Proofs](Proofs) into
`Gate.invariants_of_reachable`, with one named projection
`Gate.reachable_<property>` per property. Downstream files import this one
and nothing heavier. -/

open Veil Gate

namespace Gate

#gen_composition Gate

end Gate

/--
info: 'Gate.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gate.invariants_of_reachable

/-! `#veil_status`: every cell of the model's VC registry has a real,
statement-matching, kernel-checked theorem in the import closure, over
exactly the standard axioms. `#veil_status Gate table` lists the cells. -/

/--
info: #veil_status Gate: 20/20 real; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#veil_status Gate
