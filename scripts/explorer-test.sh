#!/usr/bin/env bash
# Test the model explorer's generator (scripts/explorer.py): it must pass on
# the checked-in models, and fail, with the expected message, on each
# mutation of its inputs below (a fail-closed condition each).
#
#   scripts/explorer-test.sh BUILDLOG
#
# BUILDLOG is the output of `lake build QuantumCadence.QChorus
# QuantumCadence.Coda QuantumCadence.Gate QuantumCadence.Glue`, which holds the
# runs of the models' trace queries;
# scripts/guide.sh writes it to .lake/build/guide/models-build.log, and the
# explorer publishes it as site/explorer/models-build.txt (usable here on a
# host that does not see the container's .lake). Source mutations are made
# in a copy of QuantumCadence/ and docs/ in a temporary directory; the
# repository is not touched.
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
[ $# -eq 1 ] || { sed -n '2,14p' "$0" >&2; exit 2; }
LOG="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
fail=0
n=0

gen() {   # gen ROOT LOG
  python3 "$REPO/scripts/explorer.py" --root "$1" --out "$TMP/out" --ref test --log "$2" 2>&1
}

fresh() {  # a copy of the sources the generator reads
  rm -rf "$TMP/root"
  mkdir -p "$TMP/root"
  cp -r "$REPO/QuantumCadence" "$REPO/docs" "$TMP/root/"
}

# mutate FILE PYTHON-EXPR: rewrite FILE with `s` bound to its text.
mutate() {
  python3 -I - "$1" "$2" <<'PY'
import sys
path, expr = sys.argv[1], sys.argv[2]
s = open(path, encoding="utf-8").read()
t = eval(expr, {"s": s})
if t == s:
    sys.exit("mutation changed nothing in %s" % path)
open(path, "w", encoding="utf-8").write(t)
PY
}

expect_fail() {  # expect_fail NAME PATTERN ROOT LOG
  n=$((n + 1))
  out="$(gen "$3" "$4")"
  status=$?
  if [ "$status" -ne 0 ] && echo "$out" | grep -q -- "$2"; then
    echo "ok    $1: $(echo "$out" | tail -n 1 | sed 's/^explorer: error: //' | cut -c1-150)"
  else
    echo "FAIL  $1: expected a failure matching \`$2\`, got exit $status"
    echo "$out" | sed 's/^/      /'
    fail=1
  fi
}

# The unmutated inputs pass.
fresh
n=$((n + 1))
if out="$(gen "$TMP/root" "$LOG")"; then
  echo "ok    the checked-in models pass"
else
  echo "FAIL  the checked-in models: expected no error"
  echo "$out" | sed 's/^/      /'
  fail=1
fi

# Log mutations, all in the run of QChorus's trace [speculation_reachable].
B='s.index("QChorus.lean:1226:0: ")'
cp "$LOG" "$TMP/log"; mutate "$TMP/log" "s[:$B] + s[$B:].replace('(via vote(', '(via vote9(', 1)"
expect_fail "a step names an action the query does not" "are not the query's" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"
mutate "$TMP/log" "(lambda b: s[:b] + s[b:].replace('(via vote(', '(via vote(x=0, ', 1))($B)"
expect_fail "a step's parameters are not the action's" "parameters" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"
mutate "$TMP/log" "(lambda b: (lambda v: s[:v] + s[v:].replace('local_halted = []', 'local_halted = [0]', 1))(s.index('(via vote(', b)))($B)"
expect_fail "a step changes a row its action does not write" "which it does not write" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"
mutate "$TMP/log" "s[:$B] + s[$B:].replace('msg_chunk = [[[0, 0], 1]]', 'msg_chunk = [[0, 1]]', 1)"
expect_fail "a tuple's shape does not match the row's arity" "left-nested" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"
mutate "$TMP/log" "s.replace('QChorus.lean:1226:0: ✅ Satisfying trace found', 'QChorus.lean:1226:0: (dropped)', 1)"
expect_fail "a trace query without a run" "has no run in the build log" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"
mutate "$TMP/log" "s.replace('QChorus.lean:1226:0: ✅', 'QChorus.lean:1227:0: ✅', 1)"
expect_fail "a run where no trace query starts" "where no \`sat trace\` starts" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"
mutate "$TMP/log" "s[:$B] + s[$B:].replace('    vent = [[0, 0, 1]]', '    vent = [[0, 1]]', 1)"
expect_fail "a configuration value's shape does not match its declaration" "expected \[vvec, proposer, val\]" "$TMP/root" "$TMP/log"

G='s.index("Glue.lean:345:0: ")'
cp "$LOG" "$TMP/log"; mutate "$TMP/log" "s[:$G] + s[$G:].replace('    sc_state = [[0, 0]]', '    sc_state = [0]', 1)"
expect_fail "a mutable function's value is not [arguments…, result]" "a function's value is a list" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"; printf 'info: built in /home/someone/src\n' >> "$TMP/log"
expect_fail "the log names a home directory" "names a home directory" "$TMP/root" "$TMP/log"

cp "$LOG" "$TMP/log"; printf 'info: cache at /var/cache/lake\n' >> "$TMP/log"
expect_fail "the log names a path outside the container workspace" "outside the container's workspace" "$TMP/root" "$TMP/log"

# Source mutations.
fresh; mutate "$TMP/root/QuantumCadence/QChorus.lean" "s.replace('(\`ln:qv:vote\`)', '(\`ln:qv:nosuch\`)', 1)"
expect_fail "a doc comment cites an unknown paper label" "not in docs/paper-labels.tsv" "$TMP/root" "$LOG"

fresh; mutate "$TMP/root/QuantumCadence/QChorus.lean" "s.replace('  require local_participating i\n  require ¬ local_halted i\n  require ∀ E, ¬ msg_vote i E', '  require local_participating e\n  require ¬ local_halted i\n  require ∀ E, ¬ msg_vote i E', 1)"
expect_fail "the locality check reports a finding" "the locality check reports" "$TMP/root" "$LOG"

fresh; mutate "$TMP/root/QuantumCadence/QChorus/Schedule.lean" "s.replace('  | .vote .. => True', '  | .vote9 .. => True', 1)"
expect_fail "a rule enumeration names an unknown action" "which is no action" "$TMP/root" "$LOG"

fresh; mutate "$TMP/root/QuantumCadence/Gate/Schedule.lean" "s.replace('  | .open_slot .. => True\n', '', 1)"
expect_fail "a rule enumeration lists no action" "lists no action" "$TMP/root" "$LOG"

fresh; mutate "$TMP/root/QuantumCadence/System.lean" "s.replace('theorem one_chunk ', 'theorem one_chunkX ', 1)"
expect_fail "a configured end theorem is missing" "0 theorems \`one_chunk\`" "$TMP/root" "$LOG"

fresh; rm "$TMP/root/QuantumCadence/QChorus/Proofs/Vote.lean"
expect_fail "an action without a proof file" "no proof file for action \`vote\`" "$TMP/root" "$LOG"

fresh; mutate "$TMP/root/QuantumCadence/QChorus.lean" "s.replace('  require ∀ E, ¬ msg_vote i E\n', '  require ∀ E, (msg_vote i E ↔ False)\n', 1)"
expect_fail "a read under \`↔\`" "has no polarity" "$TMP/root" "$LOG"

[ "$fail" -eq 0 ] && echo "explorer-test: all $n cases pass" || echo "explorer-test: FAILED"
exit "$fail"
