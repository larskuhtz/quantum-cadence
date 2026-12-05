#!/usr/bin/env bash
# Check every paper citation against the label map docs/paper-labels.tsv.
#
#   scripts/paper-cites.sh [FILE...]   (default: every .lean and .md file of the
#                                       repository, except the notes in docs/dev/)
#
# A citation names a LaTeX label of the paper. It is written as what a reader
# sees in the rendered PDF, with the label in parentheses as the secondary key:
#
#   Lemma 3 (`lem:qv:censorship`)
#   Algorithm 1, line 30 (`ln:qv:accept`)
#   Algorithm 1, lines 49–58 (`ln:qv:fastroot`–`ln:qv:pathvote`)
#   Claim 4(2) (`item:coda-one-message`)
#
# The check fails, listing file:line, when a cited label is not in the map, or
# when the reference written in front of it is not the map's reference for that
# label (a bare "(`label`)" has none). A citation may wrap across lines; Lean
# comment leaders ("--") at the start of a continuation line are ignored.
# Markdown fenced code blocks are not read.
#
# Python 3 standard library only.
set -eu
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
exec python3 -I - "$@" <<'PY'
import os, re, subprocess, sys

MAP = "docs/paper-labels.tsv"
EXCLUDE = ("docs/dev/",)          # working notes, not checked

ref = {}
for line in open(MAP, encoding="utf-8"):
    if line.startswith("#") or not line.strip():
        continue
    label, reference, _page = line.rstrip("\n").split("\t")
    ref[label] = reference

files = sys.argv[1:]
if not files:
    try:
        out = subprocess.run(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard",
             "*.lean", "*.md"], capture_output=True, text=True, check=True).stdout
        files = out.split()
    except (OSError, subprocess.CalledProcessError):
        files = [os.path.relpath(os.path.join(d, f)) for d, ds, fs in os.walk(".")
                 for f in fs if f.endswith((".lean", ".md"))
                 and not d.startswith(("./.lake", "./.git"))]
files = sorted(f for f in files if not f.startswith(EXCLUDE))

# A label: a prefix of the map (sec, lem, ln, ...) or another LaTeX-style one.
prefixes = sorted({l.split(":")[0] for l in ref} |
                  {"def", "eq", "thm", "cor", "prop", "tab", "subsec", "fig"})
LAB = r"(?:%s):[A-Za-z0-9_:.\-]*[A-Za-z0-9_]" % "|".join(map(re.escape, prefixes))
CITE = re.compile(r"\(`(%s)`(?:–`(%s)`)?\)" % (LAB, LAB))
# What a reference looks like, to tell a wrong one from a missing one.
REFSHAPE = re.compile(r"((?:Section|Appendix|Lemma|Claim|Subclaim|Figure|Algorithm|"
                      r"Definition)(?: [A-Z0-9][0-9.()]*)?(?:, lines? [0-9–]+)?) \($")

def expected(a, b):
    if b is None:
        return ref[a]
    ma = re.fullmatch(r"(Algorithm \d+), line (\d+)", ref[a])
    mb = re.fullmatch(r"(Algorithm \d+), line (\d+)", ref[b])
    if ma and mb and ma.group(1) == mb.group(1):
        return "%s, lines %s–%s" % (ma.group(1), ma.group(2), mb.group(2))
    return ref[a] if ref[a] == ref[b] else "%s–%s" % (ref[a], ref[b])

def prose(path):
    """The file's text, with Markdown fenced code blanked (line numbers kept)."""
    lines = open(path, encoding="utf-8").read().split("\n")
    if path.endswith(".md"):
        fence = None
        for i, l in enumerate(lines):
            f = l.lstrip()[:3]
            if fence is None and f in ("```", "~~~"):
                fence, lines[i] = f, ""
            elif fence is not None:
                if f == fence:
                    fence = None
                lines[i] = ""
    return "\n".join(lines)

def flat(s):
    # Join a wrapped citation: drop line breaks, indentation and comment leaders.
    return re.sub(r"[ \t]*\n[ \t]*(?:--[ \t]*|>[ \t]*)?", " ", s)

problems, cites = [], 0
for path in files:
    text = prose(path)
    for m in CITE.finditer(text):
        a, b = m.group(1), m.group(2)
        where = "%s:%d" % (path, text.count("\n", 0, m.start()) + 1)
        unknown = [l for l in (a, b) if l is not None and l not in ref]
        if unknown:
            problems.append("%s: `%s` is not a label of the paper" % (where, unknown[0]))
            continue
        cites += 1
        want = expected(a, b)
        before = flat(text[max(0, m.start() - 160):m.start()]) + "("
        if before.endswith(want + " ("):
            continue
        shape = REFSHAPE.search(before)
        cited = "`%s`" % a + ("–`%s`" % b if b else "")
        if shape:
            problems.append('%s: %s: reference mismatch: "%s", the map says "%s"'
                            % (where, cited, shape.group(1), want))
        else:
            problems.append('%s: %s: reference missing: should read "%s (%s)"'
                            % (where, cited, want, cited))

for p in problems:
    print(p)
print("paper-cites: %d citation(s) checked in %d file(s), %d problem(s), map of %d labels"
      % (cites, len(files), len(problems), len(ref)))
sys.exit(1 if problems else 0)
PY
