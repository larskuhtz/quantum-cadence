#!/usr/bin/env bash
# Test the locality checker (scripts/locality.py) on spikes/locality/.
#
#   scripts/locality-test.sh
#
# Good.lean must pass. Every Bad_<TAG>_<what>.lean must fail, and the set of
# tags in its findings must be exactly {TAG}: each file violates one rule, and
# a checker that reports the wrong rule, or a second one, is as wrong as one
# that reports nothing.
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CHECK="$REPO/scripts/locality.py"
DIR="$REPO/spikes/locality"
fail=0

if out="$(python3 "$CHECK" "$DIR/Good.lean" 2>&1)"; then
  echo "ok    Good.lean passes"
else
  echo "FAIL  Good.lean: expected no findings"
  echo "$out" | sed 's/^/      /'
  fail=1
fi

n=0
for f in "$DIR"/Bad_*.lean; do
  n=$((n + 1))
  base="$(basename "$f" .lean)"
  want="$(echo "$base" | cut -d_ -f2)"
  out="$(python3 "$CHECK" "$f" 2>/dev/null)"
  status=$?
  got="$(echo "$out" | grep -o '\[[A-Z0-9]*\]' | sort -u | tr -d '[]' | paste -sd, -)"
  if [ "$status" -eq 1 ] && [ "$got" = "$want" ]; then
    echo "ok    $base: [$want] $(echo "$out" | head -n 1 | sed 's/^[^]]*\] //')"
  else
    echo "FAIL  $base: expected exit 1 with tags {$want}, got exit $status with {$got}"
    echo "$out" | sed 's/^/      /'
    fail=1
  fi
done

[ "$n" -ge 8 ] || { echo "FAIL  only $n Bad_*.lean files"; fail=1; }
[ "$fail" -eq 0 ] && echo "locality-test: all $((n + 1)) cases pass" || echo "locality-test: FAILED"
exit "$fail"
