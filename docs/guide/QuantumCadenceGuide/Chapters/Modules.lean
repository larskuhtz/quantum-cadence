/-
A chapter of the guide. The contract between Quantum Chorus and its fallback consensus, and both sides of it.
-/
import QuantumCadenceGuide.Elements

open Verso.Genre Manual
open QuantumCadenceGuide

set_option pp.rawOnError true

#doc (Manual) "The modules and the contract" =>
%%%
file := "modules"
%%%

_The contract between Quantum Chorus and its fallback consensus, what is proven on each side of it, and how the two sides are joined so that no hypothesis "the fallback consensus meets its contract" remains._

The paper specifies the fallback consensus by its properties (Step 6 of
{cite}`sec:qv:description`) and proves Quantum Chorus from those
properties alone; Coda is then one implementation. The development keeps
that structure, for the same reason the paper has it: Quantum Chorus's
proofs do not depend on how Coda works. This chapter is for a reader who
wants to see that the two halves fit. The end results of chapters 2 and 3
do not depend on reading it.

# The contract

The contract has two levels. The first is about states and is what the
Quantum Chorus model consumes:

{defn TransitionSystemSafety}

{defn FallbackConsensusSafety}

The last three fields are the paper's agreement, strong unanimity and
obligation. They are stated for every reachable state and over the inputs
made so far, which is stronger in form than the paper's sentences about
whole executions. The fields before them say what an input and a decision
are: an implementation offers `input` and `stop` as transitions, records
them, and its own steps never change a correct party's input records.

The second level is about timed runs and is used only by the two results
that need Coda to make progress:

{defn FallbackConsensusTemporal}

`Admissible` is left to the implementation: each fallback consensus says
under which conditions on a run it promises to terminate. The properties
are the paper's termination, the two-delay decision of Coda's leaderless
view, which the proof of {cite}`lem:qv:acc-f` uses, and a decision within a
latency constant `ℓ`, under conditions `BoundedAdmissible` of the
implementation's own. The paper states no such constant; only the claims of
the fixed schedule use it ({chapter FixedSchedule}[chapter 6]).

That the contract can be met at all, independently of Coda, is shown by a
trivial instance: {decl}`QuantumCadence.IdealFallback.idealFull`.

# Quantum Chorus, for any fallback consensus

The model declares the fallback consensus as a parameter:

{model "QuantumCadence/QChorus.lean" "instantiate fb"}

Every safety property of the model is proven for every instance of the
class. Agreement, as the model declares it:

{model "QuantumCadence/QChorus.lean" "safety [agreement]"}

The theorem that it holds in every reachable state is
{decl}`QChorus.reachable_agreement`. Veil generates its statement from the
declaration, and {src}`QuantumCadence/QChorus/Certify.lean` assembles its
proof from the proofs of the verification conditions.

The timed results are stated as named claims and proven for every instance
of both levels. The premise about the fallback consensus is that its part
of the run is admissible in the instance's own sense:

{defn QChorus.FbAdmissible}

{defn QChorus.TerminationClaim}

{claim QChorus.termination}

# Coda meets the contract

Coda's model has its own safety properties, the paper's
{cite}`lem:coda:agreement`, {cite}`lem:coda:strong_unanimity` and
{cite}`lem:coda:obligation`:

{model "QuantumCadence/Coda.lean" "safety [agreement]"}

Agreement holds in every reachable state by
{decl}`Coda.reachable_agreement`. The other two are proven in the form of
the contract's fields above, over the inputs:
{decl}`Coda.strong_unanimity_contract` and {decl}`Coda.obligation_contract`.

With them, Coda's transition system is an instance of the first level. The
contract's transitions are the model's own: `input` is the action `start`,
`stop` is `stop`, a `step` is any other action.

{claim Coda.fallbackConsensusSafety}

For the second level, Coda's admissible runs are those that meet its five
premises ({chapter Timed}[chapter 3]). Termination is the paper's
{cite}`lem:coda:termination`, with its bound:

{defn Coda.TerminationGstClaim}

{claim Coda.termination_gst}

`IsVStar r r.gst V` says that `V` is the first view above view 1 that no
correct validator enters before GST and whose leader is correct
({decl}`Coda.IsVStar`), and the bound is `5Δ` after its first entry. Quantum Chorus starts Coda when it
adopts, which may be after GST, so the form used is
{decl}`Coda.termination`, with any time from GST on in place of GST.

The two-delay decision is the contract's second timed field, over Coda's
runs:

{claim Coda.unanimous_fast}

{claim Coda.fallbackConsensusTemporal}

{claim Coda.fallbackConsensusFull}

The full instance is nothing but the two proven levels put together:

{claim Coda.fallbackConsensusFull_toSafety}

# Coda's counting results

Two results about Coda are not needed by Quantum Chorus. The paper states
them, and they are proven in every reachable state:

{claim Coda.message_complexity}

{claim Coda.vc_rule_by_counts}

The first is the first sentence of {cite}`lem:coda:message_complexity`:
the number of distinct messages a correct validator broadcasts in one
view. The second is {cite}`app:coda:count`: the view-change rule can be
evaluated from counts of accepted messages. One step of the second is not
formalized. The model's view-change rule reads the messages of a set of
at least `2f + 1` validators, the paper's exactly `2f + 1` messages; that
both produce the same echoes is argued in the header of
{src}`QuantumCadence/Coda/ViewChangeCounts.lean`.

# Joining the two

The composed system is the Quantum Chorus model with Coda's instance in
the place of the parameter. Nothing else is added:

{defn System.fbOf}

{defn System.rts}

Both models are stated against the same predicate for "Byzantine", the
`is_byz` of their common quorum system, so Coda's instance is literally of
the type that Quantum Chorus's parameter asks for. The end theorems of
chapter 2 are then the model's properties at this instance. The proof of
{decl}`System.agreement` is one line, the application of
{decl}`QChorus.reachable_agreement` at `fbOf c`; the others restate the
model's property over the observables first, and some combine several.

For the timed results the join is the premise of chapter 3:
`System.CodaAdmissible` is `QChorus.FbAdmissible` at Coda's instance, by
definition. The instance takes the rotation window `k` of the latency
constant as a parameter; admissibility does not depend on it.

{claim System.codaAdmissible_iff}

Two side conditions of the generic claims are properties of the instance
and are proven there: the vectors that the handlers build exist
({decl}`System.vectorsExist`), and Coda accepts an input from a correct
validator that has none and a stop from one that has not stopped
({decl}`System.fbAcceptsInputs`). The second matters for fidelity: without
it, the model's `fb_input` and `halt` could be blocked by the fallback
consensus where the paper's validator is not.
