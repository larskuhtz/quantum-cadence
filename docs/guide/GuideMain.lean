/-
Entry point for the guide. [guide.sh](../../scripts/guide.sh) runs this on the
interpreter with `--output`.
-/
import VersoManual
import QuantumCadenceGuide

open Verso.Genre.Manual

def main := manualMain (%doc QuantumCadenceGuide)
