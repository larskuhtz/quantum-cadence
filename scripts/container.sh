#!/usr/bin/env bash
# Build and check this repository inside the Cadence project's published
# development image.
#
#   scripts/container.sh build [TARGET ...]   lake build (default: everything)
#   scripts/container.sh scratch FILE         scripts/scratch.sh FILE, solver loaded
#   scripts/container.sh guide [OUTDIR]       scripts/guide.sh: the guide, into ./site
#   scripts/container.sh run CMD [ARG ...]    any command in the workspace
#   scripts/container.sh shell                interactive shell
#
# Why a container. Building Veil needs Node (its widget step), and the image
# already holds the toolchain and the whole dependency tree, built, at exactly
# the pins of this repository's lake-manifest.json (they are the Cadence
# project's pins). Nothing has to be built but this repository's own files.
#
# How it works. The repository is bind-mounted at the path baked into the
# image, and a named volume is mounted over its .lake. The volume is seeded
# from the image's .lake on first use, so it starts with the built dependency
# tree; this repository's oleans and the proof cache then live in it. The
# host's .lake directory stays empty.
#
#   RUNTIME   podman (default) or docker. With docker, files written into the
#             repository are owned by root; podman maps them to you.
#   IMAGE     default: the Cadence development image, pinned by digest (the
#             multi-architecture manifest list that `:latest` named on
#             2026-12-05). A digest, because the image must hold exactly the
#             pins of this repository's lake-manifest.json, and `:latest`
#             moves when the Cadence project moves its pins.
#   VOLUME    default qc-lake-dev. After a change of the dependency pins or of
#             the image: remove it (`podman volume rm qc-lake-dev`).
#   CPUS, MEMORY, JOBS (LEAN_NUM_THREADS)   defaults 12, 40g, 8
#   GUIDE_REF the revision the guide's source links name (default: master)
#   GUIDE_KEEP_CONFIG=1  leave the workspace configured for the guide
#             (scripts/guide.sh says why; for the editing loop)
#
# `guide` needs the development built. Its first run fetches Verso (network)
# and builds it into the volume. The image names its C compiler only `clang`,
# and Verso's MD4Lean dependency calls `cc`, so the command links one first.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUNTIME="${RUNTIME:-podman}"
IMAGE="${IMAGE:-ghcr.io/larskuhtz/cadence-dev@sha256:aee5807dbf3aa0c53e888c695f78c5d7952818df9197bb60a392ab47e555e2a6}"
VOLUME="${VOLUME:-qc-lake-dev}"
WORKSPACE=/workspaces/cadence          # the path baked into the image
[ $# -ge 1 ] || { sed -n '2,10p' "$0" >&2; exit 2; }
cmd="$1"; shift
tty=()
case "$cmd" in
  build)   set -- lake build "$@" ;;
  scratch) set -- scripts/scratch.sh "$@" ;;
  guide)   set -- bash -c 'command -v cc > /dev/null || ln -s "$(command -v clang)" /usr/local/bin/cc
                       exec scripts/guide.sh "$@"' guide "$@" ;;
  run)     ;;
  shell)   set -- bash; tty=(-it) ;;
  *)       echo "unknown command: $cmd" >&2; exit 2 ;;
esac
mkdir -p "$REPO/.lake"
exec "$RUNTIME" run --rm "${tty[@]}" \
  --cpus "${CPUS:-12}" --memory "${MEMORY:-40g}" \
  -v "$REPO":"$WORKSPACE" -v "$VOLUME":"$WORKSPACE/.lake" \
  -w "$WORKSPACE" -e LEAN_NUM_THREADS="${JOBS:-8}" \
  ${VEIL_NO_VERIFY:+-e VEIL_NO_VERIFY="$VEIL_NO_VERIFY"} \
  ${GUIDE_REF:+-e GUIDE_REF="$GUIDE_REF"} \
  ${GUIDE_KEEP_CONFIG:+-e GUIDE_KEEP_CONFIG="$GUIDE_KEEP_CONFIG"} \
  "$IMAGE" "$@"
