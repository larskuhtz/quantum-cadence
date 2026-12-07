import QuantumCadence.QChorus.Proofs.Init
import QuantumCadence.QChorus.Proofs.Tick
import QuantumCadence.QChorus.Proofs.FbStep
import QuantumCadence.QChorus.Proofs.Participate
import QuantumCadence.QChorus.Proofs.Propose
import QuantumCadence.QChorus.Proofs.RecvChunk
import QuantumCadence.QChorus.Proofs.Vote
import QuantumCadence.QChorus.Proofs.Decline
import QuantumCadence.QChorus.Proofs.RecvVote
import QuantumCadence.QChorus.Proofs.EntryFast
import QuantumCadence.QChorus.Proofs.EntryFbRoot
import QuantumCadence.QChorus.Proofs.EntryFbBot
import QuantumCadence.QChorus.Proofs.Pathvote
import QuantumCadence.QChorus.Proofs.Speculate
import QuantumCadence.QChorus.Proofs.RecvPathvote
import QuantumCadence.QChorus.Proofs.NoteFast
import QuantumCadence.QChorus.Proofs.FastFinalize
import QuantumCadence.QChorus.Proofs.AcceptFast
import QuantumCadence.QChorus.Proofs.AcceptFb
import QuantumCadence.QChorus.Proofs.FixClean
import QuantumCadence.QChorus.Proofs.AdoptFast
import QuantumCadence.QChorus.Proofs.AdoptFbRoot
import QuantumCadence.QChorus.Proofs.AdoptFbBot
import QuantumCadence.QChorus.Proofs.FbInput
import QuantumCadence.QChorus.Proofs.FallbackFinalize
import QuantumCadence.QChorus.Proofs.RecvFinalized
import QuantumCadence.QChorus.Proofs.EchoFinalize
import QuantumCadence.QChorus.Proofs.Halt

/-! # `QChorus` certificate

Imports the per-action proof files and composes their preservation lemmas
into `QChorus.invariants_of_reachable`, with one named
`reachable_<property>` projection per property. The `#veil_status` pin at the
end says that every verification condition of the model has a real,
statement-matching, kernel-checked theorem. -/

open Veil QChorus

namespace QChorus

#gen_composition QChorus

end QChorus

/--
info: 'QChorus.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QChorus.invariants_of_reachable

/-! `#veil_status`: the machine-checked trust table — every registry cell
has a real, statement-matching, kernel-checked theorem in the import
closure, over exactly the standard axioms. Run `#veil_status QChorus table`
interactively for the per-cell table (theorem, defining file, per-cell axiom
set). -/

/-- info: #veil_status QChorus: 2184/2184 real; axioms: propext, Classical.choice, Quot.sound -/
#guard_msgs in
#veil_status QChorus
