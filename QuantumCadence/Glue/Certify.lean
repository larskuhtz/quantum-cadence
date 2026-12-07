import QuantumCadence.Glue.Proofs.Init
import QuantumCadence.Glue.Proofs.OrchStep
import QuantumCadence.Glue.Proofs.ScStep
import QuantumCadence.Glue.Proofs.OnOpen
import QuantumCadence.Glue.Proofs.OnPropose
import QuantumCadence.Glue.Proofs.OnDeadline
import QuantumCadence.Glue.Proofs.OnHalt
import QuantumCadence.Glue.Proofs.Append

/-! # `Glue` certificate

Composes the per-action preservation lemmas of [Proofs](Proofs) into
`Glue.invariants_of_reachable`, with one named projection
`Glue.reachable_<property>` per property. The statements hold for every
orchestrator and every slot consensus that meet their contracts. Downstream
files import this one and nothing heavier. -/

open Veil Glue

namespace Glue

#gen_composition Glue

end Glue

/--
info: 'Glue.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Glue.invariants_of_reachable

/-! `#veil_status`: every cell of the model's VC registry has a real,
statement-matching, kernel-checked theorem in the import closure, over
exactly the standard axioms. `#veil_status Glue table` lists the cells. -/

/--
info: #veil_status Glue: 88/88 real; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#veil_status Glue
