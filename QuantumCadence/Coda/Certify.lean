import QuantumCadence.Coda.Proofs.Init
import QuantumCadence.Coda.Proofs.ExpireTimer
import QuantumCadence.Coda.Proofs.Crash
import QuantumCadence.Coda.Proofs.Start
import QuantumCadence.Coda.Proofs.Stop
import QuantumCadence.Coda.Proofs.RecvPrepare
import QuantumCadence.Coda.Proofs.RecvVote1
import QuantumCadence.Coda.Proofs.RecvVote2Lock
import QuantumCadence.Coda.Proofs.RecvVote2None
import QuantumCadence.Coda.Proofs.RecvEcho
import QuantumCadence.Coda.Proofs.Vote1
import QuantumCadence.Coda.Proofs.Lock
import QuantumCadence.Coda.Proofs.Timeout
import QuantumCadence.Coda.Proofs.Decide
import QuantumCadence.Coda.Proofs.AcceptLock
import QuantumCadence.Coda.Proofs.AcceptNone
import QuantumCadence.Coda.Proofs.VcLock
import QuantumCadence.Coda.Proofs.VcGuard
import QuantumCadence.Coda.Proofs.VcAllsafe
import QuantumCadence.Coda.Proofs.Amplify
import QuantumCadence.Coda.Proofs.EnterNext
import QuantumCadence.Coda.Proofs.CatchUp

/-! # `Coda` certificate

Composes the per-action preservation lemmas of [Proofs](Proofs) into
`Coda.invariants_of_reachable`, with one named projection
`Coda.reachable_<property>` per property and step property. Downstream files
import this one and nothing heavier. -/

open Veil Coda

namespace Coda

#gen_composition Coda

end Coda

/--
info: 'Coda.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Coda.invariants_of_reachable

/-! `#veil_status`: every cell of the model's VC registry has a real,
statement-matching, kernel-checked theorem in the import closure, over
exactly the standard axioms. `#veil_status Coda table` lists the cells. -/

/--
info: #veil_status Coda: 1055/1055 real; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#veil_status Coda
