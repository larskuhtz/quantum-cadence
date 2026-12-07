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
# Beside it, in OUTDIR/explorer, the model explorer: pages generated from the
# four model files (the two consensus models, the gate and the glue) by
# scripts/explorer.py (its header says what they show and
# when it fails), and the models' build output they read the runs from,
# published as OUTDIR/explorer/models-build.txt. A link from the guide to an
# explorer card that does not exist fails this build too, and so does a
# build log that names a path outside the container's workspace.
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

echo "=== the model explorer (scripts/explorer.py) into $OUT/explorer"
# The runs of the models' `sat trace` queries are in their build output, which
# lake replays for an up-to-date module. In the workspace as configured above
# (-Kenv=dev), so that nothing is reconfigured or rebuilt.
lake -Kenv=dev build QuantumCadence.QChorus QuantumCadence.Coda QuantumCadence.Gate \
    QuantumCadence.Glue > "$WORK/models-build.log" 2>&1 || {
  cat "$WORK/models-build.log" >&2
  echo "error: lake build of the models failed" >&2
  exit 1
}
# The pages, then a check of every link into the explorer from the guide's
# pages and of every link inside it.
python3 scripts/explorer.py --out "$OUT/explorer" --ref "${GUIDE_REF:-master}" \
  --log "$WORK/models-build.log" --check-site "$OUT"

echo "=== guide rendered into $OUT ($(du -sh "$OUT" | cut -f1))"
