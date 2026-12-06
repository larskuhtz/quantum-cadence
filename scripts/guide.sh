#!/usr/bin/env bash
# Build the guide, "Quantum Cadence Verification", and render it as a site:
# one page for the front matter and one per chapter, at the root of OUTDIR.
#
#   scripts/guide.sh [outdir]      # default: site
#
# Usually run in the container: `scripts/container.sh guide`. GUIDE_REF names
# the revision every source link points at on GitHub (default `master`; CI
# passes the commit).
#
# The guide is a Verso document (docs/guide/) that imports the development, so
# building it resolves every declaration it names, quotes every statement and
# model command from the source files, and checks every axiom footprint and
# paper label (docs/guide/QuantumCadenceGuide/Elements.lean lists the
# elements). A renamed declaration, a model command that is gone or ambiguous,
# an unknown label or a non-standard axiom fails this build.
#
# Needs the development built (`lake build`); the first run fetches and builds
# Verso, which a normal `lake build` never sees (`-Kenv=dev`, lakefile.lean).
set -euo pipefail

cd "$(dirname "$0")/.."
OUT="${1:-site}"
WORK=".lake/build/guide"

# Lake caches the elaborated lakefile and reuses it when a `-K` option
# changes, so a workspace last configured without `-Kenv=dev` does not know
# the guide or Verso. Reconfigure for the guide (about 15 s) unless the
# workspace already is, and back on the way out, so that a later plain
# `lake build` sees exactly the normal configuration. GUIDE_KEEP_CONFIG=1
# skips the way back, for the editing loop: the next run then starts at once.
# (A plain `lake build` in a workspace left configured for the guide builds
# the same jobs; the way back is so that it also loads the same lakefile.)
if ! lake -Kenv=dev env printenv LEAN_PATH 2> /dev/null | grep -q '/packages/verso/'; then
  lake -R -Kenv=dev env true
fi
if [ -z "${GUIDE_KEEP_CONFIG:-}" ]; then
  trap 'lake -R env true > /dev/null 2>&1 || true' EXIT
fi

echo "=== building the guide (Verso)"
# The chapters read files lake does not track while they elaborate (the
# source files they quote, the label map, GUIDE_REF), so dropping the oleans
# of the root and the chapters forces them to re-elaborate. The elements'
# own modules read no file while they build.
rm -f .lake/build/lib/lean/QuantumCadenceGuide.olean
rm -f .lake/build/lib/lean/QuantumCadenceGuide/Chapters/*.olean
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake -Kenv=dev build QuantumCadenceGuide

echo "=== rendering to $OUT"
rm -rf "$WORK" "$OUT"
mkdir -p "$WORK"
# On the interpreter: an executable would link the whole import closure,
# Mathlib included. `--depth 1`: the root's parts (the chapters) are pages,
# their sections stay on them.
lake -Kenv=dev env lean --run docs/guide/GuideMain.lean --output "$WORK" --depth 1
mv "$WORK/html-multi" "$OUT"

if [ ! -s "$OUT/index.html" ]; then
  echo "error: the guide produced no index.html in $OUT" >&2
  exit 1
fi

# The palette, appended to Verso's own variables file so it wins without
# patching anything Verso generated.
cat docs/guide/theme.css >> "$OUT/verso-vars.css"

echo "=== guide rendered into $OUT ($(du -sh "$OUT" | cut -f1))"
