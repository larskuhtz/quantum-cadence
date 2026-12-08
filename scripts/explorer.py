#!/usr/bin/env python3
"""Model explorer for the Quantum Cadence Veil models: static HTML pages
generated from the model files.

    scripts/explorer.py --out DIR --ref REV --log BUILDLOG [--check-site SITEDIR]

writes DIR/index.html, one page per model (DIR/qchorus.html, DIR/coda.html,
DIR/gate.html, DIR/glue.html), DIR/explorer.css, DIR/explorer.js and
DIR/models-build.txt. REV is the revision the source links name on GitHub.
BUILDLOG is the output of `lake build QuantumCadence.QChorus
QuantumCadence.Coda QuantumCadence.Gate QuantumCadence.Glue`, which holds the
state dumps of the models' `sat trace` queries; it is published as
DIR/models-build.txt, and every reference to a line of it links there.
With --check-site, every link into the explorer from an HTML file under
SITEDIR, and every link inside the explorer, is checked after the pages are
written. scripts/guide.sh runs it.
Two options are for development: --svg DIR also writes each map as a
standalone SVG file (to look at), --root DIR reads the sources from another
tree (scripts/explorer-test.sh mutates a copy).

What it shows. Everything on a page is one of two things:

  * quoted: text copied verbatim from a source file (code, doc comments,
    comments in front of a trace query, theorem statements), or from the
    build log (the runs the solver found), or the meaning of a state kind
    from the table of docs/Design.md §3.1;
  * derived: computed syntactically from the model text by this script:
    which action reads and writes which row, the polarity of each read,
    which action can enable which, the paper places a doc comment cites,
    the change each step of a run makes, the configuration's values in
    their declared signatures. The parser is the one of the locality check
    (scripts/locality.py), imported, not copied.

The maps. One per section of a model file, and one of the sections. A
row of kind `sub` (the sub-protocol's state) gives no edges between
actions: the sub-protocol is one node, and an edge to or from it is
labelled with a contract operation, directed by the operation's role in
the locality check's tables (an input or a step from the action to it, an
output read in positive position by a guard from it to the action).

Polarity of a read. An occurrence of a row in a guard is positive or
negated by its position: `¬` negates its operand, the left side of `→` is
negated, `∧`, `∨`, `∀`, `∃` and brackets keep the polarity. Through a ghost
relation the polarities compose. An individual (`now`) passed as an argument
to a configuration predicate (`time_ord.le now t_dead`) has no polarity: it
is shown as compared. A row that is an operand of `=` or `≠`, and `↔`, stop
the script.

Fail closed. The script exits non-zero, naming file, line and item, when the
locality check reports a finding; when a command, statement or log line is
of a form it does not read; when a name in the configuration tables below is
not found (an end theorem, a proof file, a witness file, a label
enumeration); when a doc comment cites a paper label that is not in
docs/paper-labels.tsv; when a trace query has no run in the build log, or a
run in the log matches no query; when a step of a run names an unknown
action or parameters other than the action's, changes a row the action does
not write, or prints a tuple whose shape does not match the row's arity;
when a configuration value of a run does not match its declaration (shape,
sort sizes, a function's domain), or has a shape no log has shown yet;
when the build log names a home directory (`/home/`, `/Users/`) or an
absolute path outside the container's workspace (WORKSPACE in
scripts/container.sh), so that it is not published; when a contract
operation is applied to a row of kind `sub` of no `instantiate`, or such a
row is read other than through a contract operation; when two elements of
a page get the same id, or a link of a page names an id or a file that does
not exist; and when two boxes or labels of a map overlap, or an edge of a
map passes through a box or label it does not start or end at.
"Passes" means: every page was written and every check above held.

What it does not do. It does not run Lean, and it does not decide whether an
action can actually fire: "can enable" is a syntactic over-approximation
(B writes a row that a guard of A reads in positive position). The kernel-
checked enabling conditions are theorems elsewhere, linked where they exist.

Python 3.12 or later, standard library only.
"""

import argparse
import ast
import glob
import html
import os
import posixpath
import re
import shutil
import sys
from dataclasses import dataclass, field

sys.dont_write_bytecode = True  # leave no __pycache__ in scripts/
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import locality as L  # noqa: E402  (the parser of the locality check)

REPO_URL = "https://github.com/larskuhtz/quantum-cadence"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LABELS = "docs/paper-labels.tsv"
DESIGN = "docs/Design.md"

# ---------------------------------------------------------------------------
# Per-model configuration. Every name here is checked: a configured file,
# theorem or definition that is not found stops the script.
# ---------------------------------------------------------------------------

MODELS = [
    {
        "key": "qchorus",
        "title": "Quantum Chorus",
        "file": "QuantumCadence/QChorus.lean",
        "page": "qchorus.html",
        # Labels of this algorithm in docs/paper-labels.tsv; None for a model
        # the paper has no algorithm for (no section "Paper lines").
        "algorithm": "Algorithm 1",
        # The enumerations of the rule actions and the receptions (None: the
        # model has no reception class). A reception enumeration may list no
        # action (`| _ => False` alone); a rule enumeration may not.
        "schedule": ("QuantumCadence/QChorus/Schedule.lean", "IsRule", "IsReception"),
        # Kernel-checked enabling conditions, found by name.
        "enabled": ("QuantumCadence/QChorus/**/*.lean", "enabled_{action}_iff"),
        # One proof file per action; {Camel} is the action name in CamelCase.
        "proofs": "QuantumCadence/QChorus/Proofs/{Camel}.lean",
        # Theorems that restate a safety property, by safety name.
        "restated": {
            "file": "QuantumCadence/System.lean",
            "namespace": "System",
            "caption": "Restated over the composed system's observables as",
            "names": {n: n for n in [
                "agreement", "finalize_once", "gadget_backed", "speculation",
                "evidence_sound", "finalized_available", "inclusion_if_recorded",
                "one_vote", "one_pathvote", "one_finalized_msg", "one_chunk"]},
        },
        "witnesses": ["QuantumCadence/QChorus/Witness.lean",
                      "QuantumCadence/QChorus/WitnessMixed.lean",
                      "QuantumCadence/QChorus/WitnessTimed/Empty.lean",
                      "QuantumCadence/QChorus/WitnessTimed/ThirdDelta.lean",
                      "QuantumCadence/QChorus/WitnessTimed/Behind.lean",
                      "QuantumCadence/QChorus/WitnessExtra/NoEarlyStart.lean",
                      "QuantumCadence/QChorus/WitnessExtra/ByzVote.lean",
                      "QuantumCadence/QChorus/WitnessExtra/LateChunk.lean"],
    },
    {
        "key": "coda",
        "title": "Coda",
        "file": "QuantumCadence/Coda.lean",
        "page": "coda.html",
        "algorithm": "Algorithm 2",
        "schedule": ("QuantumCadence/Coda/Schedule.lean", "Label.IsRule", "Label.IsReception"),
        "enabled": ("QuantumCadence/Coda/**/*.lean", "{action}_enabled_iff"),
        "proofs": "QuantumCadence/Coda/Proofs/{Camel}.lean",
        "restated": {
            "file": "QuantumCadence/Coda/Compose.lean",
            "namespace": "Coda",
            "caption": "In the contract's form, over the input record, as",
            "names": {"strong_unanimity": "strong_unanimity_contract",
                      "obligation": "obligation_contract"},
        },
        "witnesses": ["QuantumCadence/Coda/Witness.lean",
                      "QuantumCadence/Coda/Witness/Termination.lean",
                      "QuantumCadence/Coda/Witness/ViewChange.lean"],
    },
    {
        "key": "gate",
        "title": "Gate",
        "file": "QuantumCadence/Gate.lean",
        "page": "gate.html",
        # The paper has no algorithm for the gate (Section 6 outlines the
        # Conductor it replaces): no section "Paper lines".
        "algorithm": None,
        "schedule": ("QuantumCadence/Gate/Schedule.lean", "IsRule", "IsReception"),
        "enabled": ("QuantumCadence/Gate/**/*.lean", "enabled_{action}_iff"),
        "proofs": "QuantumCadence/Gate/Proofs/{Camel}.lean",
        "restated": None,
        "witnesses": ["QuantumCadence/Gate/Witness.lean",
                      "QuantumCadence/Gate/WitnessStall.lean"],
    },
    {
        "key": "glue",
        "title": "Glue",
        "file": "QuantumCadence/Glue.lean",
        "page": "glue.html",
        # The paper has no algorithm for the glue either.
        "algorithm": None,
        # The handlers are the glue's eager class; it has no receptions
        # (no message of its own), and no enumeration of them.
        "schedule": ("QuantumCadence/Composed/Schedule.lean", "IsHandler", None),
        "enabled": None,
        "proofs": "QuantumCadence/Glue/Proofs/{Camel}.lean",
        "restated": {
            "file": "QuantumCadence/Composed/System.lean",
            "namespace": "Composed",
            "caption": "At the gate and Quantum Chorus over Coda, as",
            "names": {"log_gapless": "system_log_gapless"},
        },
        "witnesses": ["QuantumCadence/Composed/Witness.lean",
                      "QuantumCadence/Composed/WitnessStall.lean",
                      "QuantumCadence/Composed/WitnessBacklog.lean",
                      "QuantumCadence/Composed/WitnessMixed.lean",
                      "QuantumCadence/Composed/WitnessByz.lean"],
    },
]

#: A row read in positive position by at least this share of the validator
#: actions (handlers and receive actions) is left out of the map's edges and
#: listed under it (the participation and halting flags).
GROUP_SHARE = 2 / 3

#: The order of the state kinds, and the kind names of the table in
#: docs/Design.md §3.1 whose "Meaning" cell is quoted for each.
KIND_ORDER = [("msg", "Sent", "Sent messages"),
              ("rcv", "Received", "Held messages"),
              ("local", "Local", "Local state"),
              ("env", "Environment", "Environment"),
              ("sub", "Sub-protocol", "Sub-protocol state"),
              ("aux", "Auxiliary", "Auxiliary rows")]


class Fail(Exception):
    """A condition the generator does not accept. The message names the file,
    the line and the item."""


def fail(path, line, msg):
    raise Fail("%s:%s: %s" % (path, line if line is not None else "-", msg))


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as fh:
        return fh.read()


def blob(ref, path, a=None, b=None):
    url = "%s/blob/%s/%s" % (REPO_URL, ref, path)
    if a is not None:
        url += "#L%d" % a if b is None or a == b else "#L%d-L%d" % (a, b)
    return url


def camel(name):
    return "".join(p[:1].upper() + p[1:] for p in name.split("_"))


# ---------------------------------------------------------------------------
# The source file: commands, doc comments, section headings
# ---------------------------------------------------------------------------

@dataclass
class Section:
    line: int
    level: int
    title: str
    body: str
    slug: str = ""


@dataclass
class Cmd:
    kind: str                 # see COMMAND_KINDS
    name: str | None
    header_line: int
    doc_line: int
    end_line: int
    doc: str | None
    code: str
    section: Section | None
    comment: str | None = None   # contiguous `--` lines in front (traces)


def comment_starts(text):
    """For each line (0-based), whether it begins inside a block comment.
    `--` comments and strings at depth 0 are skipped; block comments nest."""
    out, depth, i, n = [False], 0, 0, len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        if depth == 0 and text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if text[i] == "\n":
            out.append(depth > 0)
        i += 1
    return out


def skip_opaque(text, i):
    """If a comment or string starts at i, the offset after it, else None."""
    if text.startswith("--", i):
        j = text.find("\n", i)
        return len(text) if j < 0 else j
    if text.startswith("/-", i):
        j, depth = i + 2, 1
        while j < len(text) and depth:
            if text.startswith("/-", j):
                depth, j = depth + 1, j + 2
            elif text.startswith("-/", j):
                depth, j = depth - 1, j + 2
            else:
                j += 1
        return j
    if text[i] == '"':
        j = i + 1
        while j < len(text) and text[j] != '"':
            j += 2 if text[j] == "\\" else 1
        return j + 1
    return None


class Source:
    """A Lean source file, read as lines with comment structure."""

    def __init__(self, path):
        self.path = path
        self.text = read(path)
        self.lines = self.text.split("\n")
        self.starts = [0]
        for k, c in enumerate(self.text):
            if c == "\n":
                self.starts.append(k + 1)
        self.commented = comment_starts(self.text)

    def line_of(self, off):
        lo, hi = 0, len(self.starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self.starts[mid] <= off:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1

    def span(self, a, b):
        """Lines a..b (1-based, inclusive), verbatim."""
        return "\n".join(self.lines[a - 1:b])

    def doc_before(self, l):
        """The `/-- … -/` comment directly in front of line l: (first line,
        text with delimiters removed and continuation lines dedented)."""
        if l <= 1 or not self.lines[l - 2].rstrip().endswith("-/"):
            return None
        k = l - 1
        while k >= 1:
            t = self.lines[k - 1]
            if t.startswith("/--"):
                break
            if t.startswith("/-") or not t.strip():
                return None
            k -= 1
        if k == 0:
            return None
        raw = self.span(k, l - 1).rstrip()
        inner = raw[3:-2].rstrip()
        parts = inner.split("\n")
        rest = [p for p in parts[1:] if p.strip()]
        common = min((len(p) - len(p.lstrip(" ")) for p in rest), default=0)
        body = [parts[0].lstrip(" ")] + [p[common:] for p in parts[1:]]
        return k, "\n".join(body).strip()

    def command_end(self, l):
        """Last line of the command headed on line l (the rule of the guide's
        `commandEnd`, docs/guide/QuantumCadenceGuide/Source.lean): to the
        matching `}` if its first depth-0 `{` ends a line, else to the end of
        the paragraph (the next blank line or line in column 0)."""
        para = l
        while para < len(self.lines):
            t = self.lines[para]
            if not t.strip() or not t[0].isspace():
                break
            para += 1
        stop = self.starts[para] if para < len(self.starts) else len(self.text)
        i, depth = self.starts[l - 1], 0
        while i < stop:
            j = skip_opaque(self.text, i)
            if j is not None:
                i = j
                continue
            c = self.text[i]
            if c == "{" and depth == 0:
                rest = self.text[i + 1:].split("\n", 1)[0]
                rest = rest.split("--", 1)[0]
                if not rest.strip():
                    k, d = i + 1, 1
                    while k < len(self.text) and d:
                        j = skip_opaque(self.text, k)
                        if j is not None:
                            k = j
                            continue
                        d += self.text[k] == "{"
                        d -= self.text[k] == "}"
                        k += 1
                    if d:
                        fail(self.path, l, "the `{` that opens the command has no matching `}`")
                    return self.line_of(k - 1)
            if c in L.OPEN:
                depth += 1
            elif c in L.CLOSE and depth > 0:
                depth -= 1
            i += 1
        return para


COMMAND_KINDS = {
    "type": "sort", "instantiate": "instance", "open": "open", "relation": "row",
    "individual": "row", "function": "row", "ghost": "ghost", "assumption": "assumption",
    "after_init": "init", "action": "action", "safety": "safety", "invariant": "invariant",
    "step_property": "step", "set_option": "option", "#gen_state": "gen", "#gen_spec": "gen",
    "sat": "trace", "immutable": "config",
}


def anchor(kind, name):
    """The id of a command's card: a function of (kind, name) that the guide's
    `{model}` element computes too (docs/guide/QuantumCadenceGuide/Model.lean,
    `explorerAnchor`)."""
    prefix = {"action": "action", "row": "row", "config": "config", "ghost": "ghost",
              "sort": "sort", "instance": "instance", "safety": "safety", "step": "step",
              "assumption": "assumption", "trace": "run"}[kind]
    return "%s-%s" % (prefix, name)


def slugify(s):
    return re.sub(r"-+", "-", re.sub(r"[^a-z0-9]+", "-", s.lower())).strip("-")


def read_commands(src, module):
    """The commands of the `veil module M … end M` block, with their doc
    comments and the `##` section they are in."""
    start = end = None
    for k, ln in enumerate(src.lines):
        if start is None and ln.strip() == "veil module %s" % module:
            start = k + 1
        elif start is not None and ln.strip() == "end %s" % module:
            end = k + 1
            break
    if start is None or end is None:
        fail(src.path, None, "no `veil module %s … end %s` block" % (module, module))
    cmds, sections, section = [], [], None
    k = start + 1
    while k < end:
        ln = src.lines[k - 1]
        if src.commented[k - 1] or not ln or ln[0].isspace():
            k += 1
            continue
        if ln.startswith("/-!"):
            close = k
            while "-/" not in src.lines[close - 1]:
                close += 1
            raw = src.span(k, close)
            inner = raw[3:raw.rindex("-/")].strip("\n ")
            first, _, body = inner.partition("\n")
            m = re.match(r"(#+)\s+(.*)$", first.strip())
            if not m:
                fail(src.path, k, "a module comment that is not a section heading `/-! ## … -/`")
            sec = Section(k, len(m.group(1)), m.group(2).strip(), body.strip())
            sections.append(sec)
            if sec.level == 2:
                section = sec
            k = close + 1
            continue
        if ln.startswith("/-") or ln.startswith("--"):
            k += 1
            continue
        word = ln.split()[0]
        if word not in COMMAND_KINDS:
            fail(src.path, k, "unknown command `%s`" % word)
        kind = COMMAND_KINDS[word]
        e = src.command_end(k)
        doc = src.doc_before(k)
        toks = ln.split()
        name = None
        if kind in ("sort", "instance", "row", "action"):
            name = re.match(r"[^\s(:{]+", toks[1]).group(0)
        elif kind == "config":
            if len(toks) < 3 or toks[1] not in ("relation", "individual", "function"):
                fail(src.path, k, "unknown declaration `%s`" % " ".join(toks[:2]))
            name = re.match(r"[^\s(:{]+", toks[2]).group(0)
        elif kind == "ghost":
            if toks[1] != "relation":
                fail(src.path, k, "unknown ghost declaration")
            name = toks[2]
        elif kind in ("assumption", "safety", "invariant", "step"):
            m = re.match(r"\S+\s+\[([A-Za-z0-9_']+)\]", ln)
            if not m:
                fail(src.path, k, "`%s` without a `[name]`" % word)
            name = m.group(1)
        elif kind == "trace":
            m = re.match(r"sat trace \[([A-Za-z0-9_]+)\] \{", ln)
            if not m:
                fail(src.path, k, "a trace query that is not `sat trace [name] { … }`")
            name = m.group(1)
        comment = None
        if kind == "trace":
            j = k - 1
            while j >= 1 and src.lines[j - 1].startswith("--"):
                j -= 1
            if j < k - 1:
                comment = "\n".join(t[2:].strip() for t in src.lines[j:k - 1])
        cmds.append(Cmd(kind, name, k, doc[0] if doc else k, e, doc[1] if doc else None,
                        src.span(k, e), section, comment))
        k = e + 1
    seen = {}
    for c in cmds:
        if c.name is not None and c.kind not in ("invariant",):
            key = (c.kind, c.name)
            if key in seen:
                fail(src.path, c.header_line, "`%s %s` declared twice" % key)
            seen[key] = c
    return cmds, sections


# ---------------------------------------------------------------------------
# Paper labels
# ---------------------------------------------------------------------------

def read_labels():
    labels = {}
    for k, line in enumerate(read(LABELS).split("\n"), 1):
        if line.startswith("#") or not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) != 3:
            fail(LABELS, k, "not three tab-separated fields")
        labels[parts[0]] = parts[1]
    return labels


def label_regex(labels):
    prefixes = sorted({l.split(":")[0] for l in labels} |
                      {"def", "eq", "thm", "cor", "prop", "tab", "subsec", "fig"})
    return r"(?:%s):[A-Za-z0-9_:.\-]*[A-Za-z0-9_]" % "|".join(map(re.escape, prefixes))


@dataclass
class Cite:
    first: str
    last: str | None
    text: str          # the reference as the map gives it


def citations(doc, labels, lab, path, line):
    """The paper places a doc comment cites: every `(`label`)` and
    `(`a`–`b`)`. Every backticked label must be in the label map."""
    flat = re.sub(r"\s+", " ", doc)
    for m in re.finditer(r"`(%s)`" % lab, flat):
        if m.group(1) not in labels:
            fail(path, line, "cites the paper label `%s`, which is not in %s" % (m.group(1), LABELS))
    out = []
    for m in re.finditer(r"\(`(%s)`(?:–`(%s)`)?\)" % (lab, lab), flat):
        a, b = m.group(1), m.group(2)
        text = labels[a]
        if b:
            mb = re.search(r"line (\d+)$", labels[b])
            ma = re.match(r"(.*), line (\d+)$", labels[a])
            if not (ma and mb):
                fail(path, line, "a label range `%s`–`%s` that is not a line range" % (a, b))
            text = "%s, lines %s–%s" % (ma.group(1), ma.group(2), mb.group(1))
        out.append(Cite(a, b, text))
    return out


# ---------------------------------------------------------------------------
# Expressions: polarity
# ---------------------------------------------------------------------------

POS, NEG, ARG = "+", "-", "arg"
CMP_OPS = {"=", "≠", "!=", "==", "<", ">", "≤", "≥", "<=", ">="}


def flip(s):
    return NEG if s == POS else POS


def polarity(toks, stateful, where):
    """The polarity of every token position of an expression: POS, NEG, ARG
    (inside an application's argument), or None (operators, binder
    headers). `stateful(name)` says whether an identifier is state (a row, a
    ghost relation, a contract operation); such a name next to a comparison
    is not understood. `where` is (path, line, item) for the message."""
    pol = [None] * len(toks)
    n = len(toks)

    def bad(msg):
        fail(where[0], where[1], "%s: %s" % (where[2], msg))

    def close_of(k):
        d = 0
        for j in range(k, n):
            d += toks[j].kind == "open"
            d -= toks[j].kind == "close"
            if d == 0:
                return j
        bad("unbalanced bracket")

    def expr(a, b, s):
        parts, start, d, k = [], a, 0, a
        while k < b:
            t = toks[k]
            if t.kind == "open":
                d += 1
            elif t.kind == "close":
                d -= 1
            elif t.text in ("↔", "<->"):
                bad("`↔` in a guard: a read under `↔` has no polarity")
            elif d == 0 and t.text in L.BINDERS:
                break
            elif d == 0 and t.text in ("→", "->"):
                parts.append((start, k))
                start = k + 1
            k += 1
        parts.append((start, b))
        for x, y in parts[:-1]:
            seq(x, y, flip(s))
        seq(parts[-1][0], parts[-1][1], s)

    def seq(a, b, s):
        k = a
        while k < b:
            t = toks[k]
            if t.text in L.BINDERS:
                binder(k, b, s)
                return
            if t.text in ("¬", "!"):
                k = operand(k + 1, b, flip(s))
            elif t.kind == "open":
                c = close_of(k)
                expr(k + 1, c, s)
                k = c + 1
            elif t.kind == "id" and t.text not in L.KEYWORDS:
                k = app(k, b, s, a)
            else:
                k += 1

    def operand(k, b, s):
        if k >= b:
            bad("`¬` without an operand")
        t = toks[k]
        if t.text in L.BINDERS:
            binder(k, b, s)
            return b
        if t.text in ("¬", "!"):
            return operand(k + 1, b, flip(s))
        if t.kind == "open":
            c = close_of(k)
            expr(k + 1, c, s)
            return c + 1
        if t.kind == "id":
            return app(k, b, s, k)
        bad("`¬` applied to `%s`" % t.text)

    def binder(k, b, s):
        stop = "," if toks[k].text in ("∀", "∃", "∃!") else "=>"
        j, d = k + 1, 0
        while j < b:
            u = toks[j]
            d += u.kind == "open"
            d -= u.kind == "close"
            if d == 0 and u.text in (stop, "↦"):
                break
            j += 1
        if j >= b:
            bad("binder without `%s`" % stop)
        expr(j + 1, b, s)

    def app(k, b, s, seg_start):
        pol[k] = s
        j = k + 1
        while j < b:
            t = toks[j]
            if t.kind in ("id", "num") and t.text not in L.KEYWORDS:
                pol[j] = ARG
                j += 1
            elif t.kind == "open":
                c = close_of(j)
                for m in range(j, c + 1):
                    pol[m] = ARG
                j = c + 1
            else:
                break
        if stateful(toks[k].text):
            before = toks[k - 1].text if k > seg_start else None
            after = toks[j].text if j < b else None
            if before in CMP_OPS or after in CMP_OPS:
                bad("`%s` is an operand of a comparison: no polarity" % toks[k].text)
        return j

    expr(0, n, POS)
    return pol


# ---------------------------------------------------------------------------
# The model: declarations, actions, reads and writes
# ---------------------------------------------------------------------------

@dataclass
class Stmt:
    kind: str            # require assume assert let assign if
    line: int
    end: int
    text: str            # the source lines, verbatim
    top: bool            # not inside an `if` branch
    context: str | None  # the `if … then` line(s) it is under


@dataclass
class Read:
    row: str
    action: str
    stmt: Stmt
    pol: str             # POS NEG ARG
    via: tuple           # ghost relations it is read through
    role: str            # guard (require/assume/assert/let :|) | if | value


@dataclass
class Write:
    row: str
    action: str
    stmt: Stmt
    rhs: str


@dataclass
class Action:
    name: str
    params: list
    cmd: Cmd
    cls: str
    actor: str
    reads_by_kind: dict
    writes_by_kind: dict
    ops: list
    stmts: list = field(default_factory=list)
    reads: list = field(default_factory=list)
    writes: list = field(default_factory=list)
    cites: list = field(default_factory=list)
    rule: str = ""
    enabled: tuple | None = None
    proof: str = ""


class ModelInfo:
    def __init__(self, cfg, labels):
        self.cfg = cfg
        self.path = cfg["file"]
        self.labels = labels
        self.lab = label_regex(labels)
        self.src = Source(self.path)
        # The locality check, on the same text, must pass.
        self.lm = L.Model(self.path)
        self.lm.load(self.src.text)
        rows = L.Checker(self.lm).run() if self.lm.name else []
        if self.lm.findings:
            f = sorted(self.lm.findings)[0]
            fail(self.path, f.line, "the locality check reports [%s] %s: %s (and %d more); "
                 "run scripts/locality.py" % (f.tag, f.where, f.msg, len(self.lm.findings) - 1))
        self.module = self.lm.name
        self.cmds, self.sections = read_commands(self.src, self.module)
        self.by = {}
        for c in self.cmds:
            if c.name is not None:
                self.by.setdefault(c.kind, {})[c.name] = c
        for kind in ("action", "row", "config", "ghost", "sort", "instance", "safety",
                     "step", "assumption", "trace", "invariant"):
            self.by.setdefault(kind, {})
        # Cross-check the two readings of the file.
        names = [a[0] for a in self.lm.actions]
        if sorted(names) != sorted(self.by["action"]):
            fail(self.path, None, "the locality parser and this script disagree on the actions")
        if set(self.lm.rows) != set(self.by["row"]) or set(self.lm.config) != set(self.by["config"]):
            fail(self.path, None, "the locality parser and this script disagree on the declarations")
        for r in self.lm.rows.values():
            if r.decl == "function" and len(r.params) not in (1, 2):
                fail(self.path, self.by["row"][r.name].header_line,
                     "mutable function `%s` of %d arguments: runs print it in a form this script "
                     "has not seen in a log" % (r.name, len(r.params)))
        self.check_names()
        self.ghost_reads = {}
        self.actions = {}
        loc = {r[0]: r for r in rows}
        for name, params, stmts, line in self.lm.actions:
            _, cls, actor, reads, writes, ops, _ = loc[name]
            a = Action(name, params, self.by["action"][name], cls, actor, reads, writes, ops)
            self.actions[name] = a
            self.collect(a, stmts)
        self.order = names
        self.init = self.read_init()
        self.derive()
        self.props = self.read_properties()
        self.read_rules()
        self.read_enabled()
        self.read_proofs()
        self.read_restated()
        for w in self.cfg["witnesses"]:
            if not os.path.isfile(os.path.join(ROOT, w)):
                fail(w, None, "configured witness file does not exist")
        self.check_docs()

    # -- names ---------------------------------------------------------------

    def symbol_kind(self, name):
        if name in self.lm.rows:
            return "row"
        if name in self.lm.config:
            return "config"
        if name in self.lm.ghosts:
            return "ghost"
        return None

    def check_names(self):
        """Every occurrence of a row, configuration or ghost name in the code
        is that symbol: no parameter or bound variable is named like one.
        This is what lets the highlighter link names without scoping."""
        symbols = set(self.lm.rows) | set(self.lm.config) | set(self.lm.ghosts)

        def check(toks, a, b):
            """Binder groups between a and b: names before `:` in each group."""
            after_colon = False
            for u in toks[a:b]:
                if u.kind in ("open", "close"):
                    after_colon = False
                elif u.text == ":":
                    after_colon = True
                elif u.kind == "id" and not after_colon and u.text in symbols:
                    fail(self.path, u.line, "`%s` is bound as a variable and also names a "
                         "declaration" % u.text)

        for c in self.cmds:
            if c.kind not in ("action", "ghost", "safety", "step", "assumption", "invariant", "trace"):
                continue
            toks = L.tokenize(L.strip_comments(c.code), c.header_line)
            if c.kind in ("action", "ghost"):
                stop = next(k for k, t in enumerate(toks) if t.text in ("{", ":="))
                check(toks, 2 + (c.kind == "ghost"), stop)
            for k, t in enumerate(toks):
                if t.text in L.BINDERS:
                    end = ("," if t.text in ("∀", "∃", "∃!") else "=>")
                    j, d = k + 1, 0
                    while j < len(toks) and not (d == 0 and toks[j].text in (end, "↦")):
                        d += toks[j].kind == "open"
                        d -= toks[j].kind == "close"
                        j += 1
                    check(toks, k + 1, j)
                elif t.text == "let" and k + 1 < len(toks) and toks[k + 1].text in symbols:
                    fail(self.path, t.line, "`let %s`: a variable named like a declaration"
                         % toks[k + 1].text)

    def stateful(self, name):
        if name in self.lm.rows or name in self.lm.ghosts:
            return True
        if "." in name and name.split(".", 1)[0] in self.lm.instances:
            return name.split(".", 1)[1] in (L.CONTRACT_INPUTS | L.CONTRACT_OBSERVATIONS |
                                             L.CONTRACT_STEP)
        return False

    # -- statements of an action ---------------------------------------------

    def stmt_span(self, line, until_then=False):
        """The source lines of the statement starting on `line`: that line
        and the continuation lines indented deeper than it (for an `if`, up
        to the line that ends with `then`)."""
        lines = self.src.lines
        first = lines[line - 1]
        ind = len(first) - len(first.lstrip())
        end = line
        if until_then:
            while not re.search(r"\bthen\s*$", lines[end - 1]):
                end += 1
            return end
        while end < len(lines):
            nxt = lines[end]
            if not nxt.strip() or len(nxt) - len(nxt.lstrip()) <= ind:
                break
            end += 1
        return end

    def collect(self, a, stmts):
        where = "action %s" % a.name
        scope = L.Scope([p for p, _ in a.params])
        before = len(self.lm.findings)
        self.walk(a, stmts, scope, where, True, None)
        if len(self.lm.findings) > before:
            f = self.lm.findings[before]
            fail(self.path, f.line, "re-reading %s: [%s] %s" % (where, f.tag, f.msg))

    def make_stmt(self, kind, line, top, context, until_then=False):
        end = self.stmt_span(line, until_then)
        text = "\n".join(t.rstrip() for t in self.src.lines[line - 1:end])
        st = Stmt(kind, line, end, dedent(text), top, context)
        return st

    def walk(self, a, stmts, scope, where, top, context):
        for s in stmts:
            if isinstance(s, L.Guard):
                st = self.make_stmt(s.kw, s.line, top, context)
                a.stmts.append(st)
                self.reads_of(a, st, s.toks, scope, "guard", where)
            elif isinstance(s, L.Let):
                st = self.make_stmt("let", s.line, top, context)
                a.stmts.append(st)
                if s.form == ":|":
                    inner = scope.child()
                    inner.names[s.name] = ("let", s.name)
                    self.reads_of(a, st, s.toks, inner, "guard", where)
                elif s.form == ":=":
                    self.reads_of(a, st, s.toks, scope, "value", where)
                scope.names[s.name] = ("let", s.name)
            elif isinstance(s, L.Assign):
                st = self.make_stmt("assign", s.line, top, context)
                a.stmts.append(st)
                bulk = {x[0].text for x in s.args if len(x) == 1 and
                        re.fullmatch(r"[A-Z]", x[0].text) and x[0].text not in scope.names}
                self.reads_of(a, st, s.rhs, scope, "value", where, bulk)
                a.writes.append(Write(s.target, a.name, st, L.text_of(s.rhs)))
            elif isinstance(s, L.If):
                st = self.make_stmt("if", s.line, top, context, until_then=True)
                a.stmts.append(st)
                inner = scope.child()
                if s.bind:
                    inner.names[s.bind] = ("let", s.bind)
                self.reads_of(a, st, s.cond, inner, "if", where)
                self.walk(a, s.then, inner, where, False, st.text)
                self.walk(a, s.els, scope.child(), where, False, st.text + " … else")
            elif isinstance(s, L.Noop):
                continue
            else:
                fail(self.path, getattr(s, "line", None), "%s: unknown statement" % where)

    def reads_of(self, a, st, toks, scope, role, where, bulk=()):
        refs = L.analyse(self.lm, toks, scope, where, bulk)
        pol = polarity(toks, self.stateful, (self.path, st.line, where))
        for r in refs:
            p = pol[r.pos]
            if p is None:
                fail(self.path, r.line, "%s: no polarity for `%s`" % (where, r.name))
            self.add_ref(a, st, r, p, (), role)

    def add_ref(self, a, st, r, p, via, role):
        if r.what == "row":
            a.reads.append(Read(r.name, a.name, st, p, via, role))
        elif r.what == "op":
            # A contract operation reads the sub-protocol state it is applied
            # to: the one state row of its contract class.
            states = L.states_of(self.lm, r.name)
            if len(states) != 1:
                fail(self.path, r.line, "%s: contract operation `%s` has %d state rows in this model "
                     "(expected one)" % (where, r.name, len(states)))
            a.reads.append(Read(next(iter(states)), a.name, st, p, via + (r.name,), role))
        elif r.what == "ghost":
            if r.name in via:
                fail(self.path, r.line, "ghost relation `%s` refers to itself" % r.name)
            for gr, gp in self.ghost_refs(r.name):
                q = p if p == ARG or gp == ARG else (gp if p == POS else flip(gp))
                self.add_ref(a, st, gr, q, via + (r.name,), role)

    def ghost_refs(self, name):
        if name not in self.ghost_reads:
            params, body, line = self.lm.ghosts[name]
            where = "ghost relation %s" % name
            before = len(self.lm.findings)
            refs = L.analyse(self.lm, body, L.Scope(params), where)
            if len(self.lm.findings) > before:
                f = self.lm.findings[before]
                fail(self.path, f.line, "%s: [%s] %s" % (where, f.tag, f.msg))
            pol = polarity(body, self.stateful, (self.path, line, where))
            self.ghost_reads[name] = [(r, pol[r.pos]) for r in refs]
        return self.ghost_reads[name]

    # -- the initializer ----------------------------------------------------------

    def read_init(self):
        if self.lm.init is None:
            fail(self.path, None, "no `after_init`")
        line, (lines, _, _) = self.lm.init
        stmts = L.Block(self.lm, "after_init").parse(lines)
        init = {}
        for s in stmts:
            if not isinstance(s, L.Assign):
                fail(self.path, getattr(s, "line", line), "after_init: only assignments are read")
            init[s.target] = self.make_stmt("assign", s.line, True, None)
        missing = set(self.lm.rows) - set(init)
        if missing:
            fail(self.path, line, "after_init does not assign %s" % ", ".join(sorted(missing)))
        return init

    # -- derived relations ------------------------------------------------------

    def derive(self):
        self.writers, self.readers = {}, {}
        for a in self.actions.values():
            for w in a.writes:
                self.writers.setdefault(w.row, []).append(w)
            for r in a.reads:
                self.readers.setdefault(r.row, []).append(r)
            # The write sets of the locality check and of this script agree.
            mine = {w.row for w in a.writes}
            theirs = set().union(*a.writes_by_kind.values()) if a.writes_by_kind else set()
            if mine != theirs:
                fail(self.path, a.cmd.header_line, "action %s: write sets disagree with the "
                     "locality check (%s vs %s)" % (a.name, sorted(mine), sorted(theirs)))
        validator = [a for a in self.actions.values() if a.cls in ("handler", "receive")]
        self.n_validator = len(validator)
        self.group = {}
        for row in self.lm.rows:
            pos = {r.action for r in self.readers.get(row, [])
                   if r.role == "guard" and r.pol == POS
                   and self.actions[r.action].cls in ("handler", "receive")}
            neg = {r.action for r in self.readers.get(row, [])
                   if r.role == "guard" and r.pol == NEG
                   and self.actions[r.action].cls in ("handler", "receive")}
            if len(pos) >= GROUP_SHARE * len(validator):
                self.group[row] = ("positive", len(pos))
            elif len(neg) >= GROUP_SHARE * len(validator):
                self.group[row] = ("negated", len(neg))
        # B can enable A: B sets a row (to anything but `false`) that a guard
        # of A reads in positive position. B can re-enable A by erasing: it
        # sets a row to `false` that a guard of A reads negated.
        self.enables = []          # (src, row, dst)
        self.reenables = []
        for row, ws in self.writers.items():
            for w in ws:
                for r in self.readers.get(row, []):
                    if r.role != "guard":
                        continue
                    if w.rhs != "false" and r.pol == POS:
                        self.enables.append((w.action, row, r.action))
                    if w.rhs == "false" and r.pol == NEG:
                        self.reenables.append((w.action, row, r.action))
        self.enables = sorted(set(self.enables))
        self.reenables = sorted(set(self.reenables))

    # -- properties -------------------------------------------------------------

    def read_properties(self):
        """The symbols each `safety` and `step_property` uses, by kind."""
        props = {}
        for kind in ("safety", "step"):
            for name, c in self.by[kind].items():
                text = L.strip_comments(c.code)
                body = text[text.index("]") + 1:]
                toks = L.tokenize(body, c.header_line)
                if kind == "step":
                    toks = [t for t in toks if t.text not in ("{", "}")]
                    toks = [t._replace(text=t.text[:-1]) if t.kind == "id" and t.text.endswith("'")
                            and t.text[:-1] in self.lm.rows else t for t in toks]
                before = len(self.lm.findings)
                refs = L.analyse(self.lm, toks, L.Scope([]), "%s %s" % (kind, name))
                if len(self.lm.findings) > before:
                    f = self.lm.findings[before]
                    fail(self.path, f.line, "%s [%s]: %s" % (kind, name, f.msg))
                used = {"row": set(), "config": set(), "ghost": set(), "op": set(),
                        "instance": set(), "via": {}}
                ids = {t.text for t in toks if t.kind == "id"}
                for r in refs:
                    if r.what in ("row", "config", "ghost", "op"):
                        used[r.what].add(r.name)
                for i in ids:
                    if "." in i and i.split(".", 1)[0] in self.lm.instances:
                        used["instance"].add(i.split(".", 1)[0])
                    if i in L.BYZ_NAMES:
                        used["instance"].add(self.byz_instance())
                for g in sorted(used["ghost"]):
                    for gr, _ in self.ghost_refs(g):
                        if gr.what == "row":
                            used["via"].setdefault(gr.name, set()).add(g)
                        elif gr.what == "op":
                            # through a contract operation: its state row
                            for st in L.states_of(self.lm, gr.name):
                                used["via"].setdefault(st, set()).add(g)
                props[(kind, name)] = used
        return props

    def byz_instance(self):
        for inst, (cls, _) in self.lm.instances.items():
            if cls == "ByzNodeSet":
                return inst
        fail(self.path, None, "no `ByzNodeSet` instance")

    # -- rule and reception enumerations ----------------------------------------

    def read_rules(self):
        path, rule, recv = self.cfg["schedule"]
        text = read(path)
        lines = text.split("\n")
        result = {}
        for defname, tag in ((rule, "rule"), (recv, "reception")):
            if defname is None:
                continue
            hits = [k for k, ln in enumerate(lines) if re.match(r"def %s\s*:" % re.escape(defname), ln)]
            if len(hits) != 1:
                fail(path, None, "%d definitions `def %s` (expected one)" % (len(hits), defname))
            k = hits[0] + 1
            names = []
            while True:
                if k >= len(lines):
                    fail(path, hits[0] + 1, "`%s` has no final arm `| _ => False`" % defname)
                ln = lines[k].strip()
                m = re.fullmatch(r"\| \.([A-Za-z0-9_]+) \.\. => True", ln)
                if m:
                    if m.group(1) not in self.actions:
                        fail(path, k + 1, "`%s` names `%s`, which is no action of %s"
                             % (defname, m.group(1), self.path))
                    names.append((m.group(1), k + 1))
                elif ln == "| _ => False":
                    break
                else:
                    fail(path, k + 1, "an arm of `%s` this script does not read: `%s`" % (defname, ln))
                k += 1
            if not names and tag == "rule":
                fail(path, hits[0] + 1, "`%s` lists no action" % defname)
            for n, ln in names:
                if n in result:
                    fail(path, ln, "`%s` is both %s and %s" % (n, result[n][0], tag))
                result[n] = (tag, defname, ln)
        self.rules = result
        self.schedule_path = path
        for a in self.actions.values():
            a.rule = result.get(a.name, ("neither", None, None))[0]

    # -- enabling theorems, proof files, end theorems ---------------------------

    def read_enabled(self):
        self.n_enabled = 0
        if self.cfg["enabled"] is None:
            return
        pattern, namefmt = self.cfg["enabled"]
        files = sorted(glob.glob(os.path.join(ROOT, pattern), recursive=True))
        if not files:
            fail(pattern, None, "configured glob matches no file")
        found = {}
        for f in files:
            rel = os.path.relpath(f, ROOT).replace(os.sep, "/")
            src = Source(rel)
            for k, ln in enumerate(src.lines, 1):
                m = re.match(r"theorem ([A-Za-z0-9_'.]+)", ln)
                if m and not src.commented[k - 1]:
                    found.setdefault(m.group(1), []).append((src, k))
        self.n_enabled = 0
        for a in self.actions.values():
            name = namefmt.format(action=a.name)
            hits = found.get(name, [])
            if len(hits) > 1:
                fail(hits[1][0].path, hits[1][1], "two theorems `%s`" % name)
            if hits:
                src, k = hits[0]
                end_off = statement_end(src, src.starts[k - 1] + len("theorem"))
                e = src.line_of(end_off)
                stmt = src.text[src.starts[k - 1]:end_off].rstrip()
                doc = src.doc_before(k)
                a.enabled = (name, src.path, doc[0] if doc else k, k, e, stmt,
                             doc[1] if doc else None)
                self.n_enabled += 1

    def read_proofs(self):
        for a in self.actions.values():
            p = self.cfg["proofs"].format(Camel=camel(a.name))
            if not os.path.isfile(os.path.join(ROOT, p)):
                fail(p, None, "no proof file for action `%s` (pattern %s)" % (a.name, self.cfg["proofs"]))
            a.proof = p

    def read_restated(self):
        cfg = self.cfg["restated"]
        self.restated = {}
        if cfg is None:
            return
        src = Source(cfg["file"])
        for safety, thm in cfg["names"].items():
            if safety not in self.by["safety"]:
                fail(cfg["file"], None, "configured safety `%s` is not a `safety` of %s" % (safety, self.path))
            hits = [k for k, ln in enumerate(src.lines, 1)
                    if re.match(r"theorem %s\b" % re.escape(thm), ln) and not src.commented[k - 1]]
            if len(hits) != 1:
                fail(cfg["file"], None, "%d theorems `%s` (expected one)" % (len(hits), thm))
            k = hits[0]
            end_off = statement_end(src, src.starts[k - 1] + len("theorem"))
            doc = src.doc_before(k)
            self.restated[safety] = ("%s.%s" % (cfg["namespace"], thm), cfg["file"],
                                     doc[0] if doc else k, src.line_of(end_off))

    # -- doc comments -----------------------------------------------------------

    def check_docs(self):
        for c in self.cmds:
            if c.doc:
                cs = citations(c.doc, self.labels, self.lab, self.path, c.doc_line)
                if c.kind == "action":
                    self.actions[c.name].cites = cs
        for s in self.sections:
            citations(s.body + " " + s.title, self.labels, self.lab, self.path, s.line)


def statement_end(src, start):
    """Offset of the `:=` at bracket depth 0 that ends a theorem statement."""
    t, i, depth, pending = src.text, start, 0, 0
    while i < len(t):
        j = skip_opaque(t, i)
        if j is not None:
            i = j
            continue
        c = t[i]
        if c in "([{⟨⦃⟦":
            depth += 1
        elif c in ")]}⟩⦄⟧":
            depth -= 1
        elif depth == 0 and t.startswith(":=", i):
            if pending:
                pending -= 1
            else:
                return i
        elif depth == 0 and re.match(r"(let|have)\b", t[i:i + 5]) and not (t[i - 1].isalnum() or t[i - 1] == "_"):
            pending += 1
        i += 1
    fail(src.path, src.line_of(start), "no `:=` at bracket depth 0 ends the statement")


def dedent(text):
    ls = text.split("\n")
    ind = min((len(x) - len(x.lstrip()) for x in ls if x.strip()), default=0)
    return "\n".join(x[ind:] for x in ls)


# ---------------------------------------------------------------------------
# Runs: the `sat trace` state dumps of the build log
# ---------------------------------------------------------------------------

#: The build log is published beside the pages, under this name.
LOG_NAME = "models-build.txt"
#: An absolute path in the log: `/` starting a word, followed by a name.
ABS_PATH = re.compile(r"(?<![\w.\-~/])/[A-Za-z_][\w.+\-]*(?:/[\w.+\-]*)*")


def container_workspace():
    """The path the container mounts the repository at (scripts/container.sh)."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "container.sh")
    with open(path, encoding="utf-8") as fh:
        m = re.search(r"^WORKSPACE=(/\S+)", fh.read(), re.M)
    if not m:
        fail("scripts/container.sh", None, "no `WORKSPACE=` line: the container's workspace path is unknown")
    return m.group(1).rstrip("/")


def publish_log(log, out):
    """Copy the build log to OUT/models-build.txt, after checking that it
    names no home directory and no absolute path outside the container's
    workspace."""
    ws = container_workspace()
    with open(log, encoding="utf-8") as fh:
        text = fh.read()
    for k, ln in enumerate(text.split("\n"), 1):
        for home in ("/home/", "/Users/"):
            if home in ln:
                fail(log, k, "the build log names a home directory (`%s…`); it is not published" % home)
        for m in ABS_PATH.finditer(ln):
            if m.group(0) != ws and not m.group(0).startswith(ws + "/"):
                fail(log, k, "the build log names the absolute path `%s`, outside the container's "
                     "workspace %s; it is not published" % (m.group(0), ws))
    dst = os.path.join(out, LOG_NAME)
    if not (os.path.exists(dst) and os.path.samefile(log, dst)):
        shutil.copyfile(log, dst)


def log_link(lno, text=None):
    return '<a class="src" href="%s">%s</a>' % (LOG_NAME, E(text or "log line %d" % lno))


TRACE_HEAD = re.compile(r"info: (\S+\.lean):(\d+):0: ✅ Satisfying trace found\s*$")
STATE_HEAD = re.compile(r"  State (\d+) \(via (?:init|([A-Za-z0-9_]+)\((.*)\))\):$")


def read_log(path):
    """(file, line) -> the indented lines of the trace's block."""
    blocks = {}
    with open(path, encoding="utf-8") as fh:
        lines = fh.read().split("\n")
    k = 0
    while k < len(lines):
        m = TRACE_HEAD.match(lines[k])
        if not m:
            k += 1
            continue
        start, body = k + 1, []
        k += 1
        while k < len(lines) and lines[k].startswith("  "):
            body.append(lines[k])
            k += 1
        key = (m.group(1), int(m.group(2)))
        if key in blocks and blocks[key][1] != body:
            fail(path, start, "two different runs for the trace at %s:%d" % key)
        blocks[key] = (start, body)
    return blocks


@dataclass
class Run:
    sorts: list
    theory: list
    states: list      # (k, action or None, {param: value}, {row: value text}, log line)


def parse_run(log, start, body, mi, trace):
    where = "%s (run of trace [%s])" % (mi.path, trace)
    run, section, cur = Run([], [], []), None, None
    for off, ln in enumerate(body):
        lno = start + 1 + off       # start is the line of the header
        if ln in ("  Instantiation:", "  Theory:"):
            section = ln.strip()[:-1]
            continue
        m = STATE_HEAD.match(ln)
        if m:
            k = int(m.group(1))
            if k != len(run.states):
                fail(log, lno, "%s: state %d out of order" % (where, k))
            params = {}
            if m.group(2):
                for p in m.group(3).split(", "):
                    pm = re.fullmatch(r"([A-Za-z0-9_']+)=(\S+)", p)
                    if not pm:
                        fail(log, lno, "%s: cannot read parameter `%s`" % (where, p))
                    params[pm.group(1)] = pm.group(2)
            elif k != 0:
                fail(log, lno, "%s: state %d via init" % (where, k))
            cur = {}
            run.states.append((k, m.group(2), params, cur, lno))
            section = "State"
            continue
        im = re.fullmatch(r"    ([A-Za-z0-9_']+) = (.*)", ln)
        if not im or section is None:
            fail(log, lno, "%s: a line this script does not read: `%s`" % (where, ln.strip()))
        if section == "Instantiation":
            run.sorts.append((im.group(1), im.group(2), lno))
        elif section == "Theory":
            run.theory.append((im.group(1), im.group(2), lno))
        else:
            cur[im.group(1)] = (im.group(2), lno)
    if not run.states:
        fail(log, start, "%s: no states" % where)
    if {s for s, _, _ in run.sorts} != set(mi.lm.sorts):
        fail(log, start, "%s: the instantiated sorts are not the model's" % where)
    if {t for t, _, _ in run.theory} != set(mi.lm.config):
        fail(log, start, "%s: the theory is not the model's configuration" % where)
    return run


def unnest(v, n, log, lno, what):
    """A tuple of a relation of arity n, printed as left-nested pairs."""
    if n == 1:
        if isinstance(v, int):
            return (v,)
        fail(log, lno, "%s: expected a value, found %r" % (what, v))
    if not (isinstance(v, list) and len(v) == 2 and isinstance(v[1], int)):
        fail(log, lno, "%s: a tuple of arity %d is a pair (left-nested), found %r" % (what, n, v))
    return unnest(v[0], n - 1, log, lno, what) + (v[1],)


def state_values(mi, state, log, trace):
    """{row: frozenset of tuples | int}, checked against the declarations."""
    k, _, _, rows, _ = state
    if set(rows) != set(mi.lm.rows):
        fail(log, state[4], "trace [%s], state %d: the rows printed are not the model's rows" % (trace, k))
    out = {}
    for name, (text, lno) in rows.items():
        try:
            v = ast.literal_eval(text)
        except (ValueError, SyntaxError):
            fail(log, lno, "trace [%s]: cannot read the value of %s: `%s`" % (trace, name, text))
        r = mi.lm.rows[name]
        what = "trace [%s], state %d, %s" % (trace, k, name)
        if r.decl == "individual":
            if not isinstance(v, int):
                fail(log, lno, "%s: an individual's value is a number" % what)
            out[name] = v
        elif r.decl == "function":
            # A list of flat [arguments…, result], one per argument tuple, as
            # the configuration's functions print (theory_html).
            n = len(r.params)
            if not isinstance(v, list) or not all(
                    isinstance(t, list) and len(t) == n + 1 and all(isinstance(x, int) for x in t)
                    for t in v):
                fail(log, lno, "%s: a function's value is a list of [arguments…, result]" % what)
            if len({tuple(t[:-1]) for t in v}) != len(v):
                fail(log, lno, "%s: two values at one argument tuple" % what)
            out[name] = frozenset(tuple(t) for t in v)
        else:
            if not isinstance(v, list):
                fail(log, lno, "%s: a relation's value is a list of tuples" % what)
            out[name] = frozenset(unnest(t, len(r.params), log, lno, what) for t in v)
    return out


# ---------------------------------------------------------------------------
# HTML helpers
# ---------------------------------------------------------------------------

def E(s):
    return html.escape(s, quote=True)


KEYWORDS = {
    "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive",
    "where", "extends", "fun", "let", "have", "show", "from", "by", "at", "with", "match",
    "if", "then", "else", "do", "return", "forall", "exists", "Type", "Prop", "Sort",
    "open", "end", "action", "safety", "invariant", "relation", "individual", "function",
    "immutable", "after_init", "instantiate", "type", "require", "ghost", "assumption",
    "assert", "assume", "step_property", "pure", "sat", "trace", "pick"}
SYMBOL_KEYWORDS = set("∀∃λ¬")


class Page:
    """Symbol links and rendering helpers for one model page."""

    def __init__(self, mi, ref):
        self.mi, self.ref = mi, ref
        self.syms = {}
        for kind, table in (("row", mi.by["row"]), ("config", mi.by["config"]),
                            ("ghost", mi.by["ghost"]), ("sort", mi.by["sort"])):
            for name, c in table.items():
                self.syms[name] = (anchor(kind, name), short_tip(c.doc), kind)
        self.insts = {name: (anchor("instance", name), short_tip(c.doc))
                      for name, c in mi.by["instance"].items()}
        self.byz = mi.byz_instance()
        self.svgs = {}     # name -> standalone SVG of each map (--svg)

    def src_link(self, a, b, path=None, text=None):
        path = path or self.mi.path
        if text is None:
            text = "%s, line %d" % (path, a) if a == b else "%s, lines %d–%d" % (path, a, b)
        return '<a class="src" href="%s">%s</a>' % (E(blob(self.ref, path, a, b)), E(text))

    def sym(self, name, label=None, code=True, tip=True):
        """A link to a symbol's card, with the first sentence of its doc
        comment as tooltip (`tip`)."""
        base = name[:-1] if name.endswith("'") and name[:-1] in self.syms else name
        if base in self.syms:
            aid, title, kind = self.syms[base]
        elif base in self.insts:
            aid, title = self.insts[base]
            kind = "instance"
        else:
            raise KeyError(name)
        inner = E(label if label is not None else name)
        if code:
            inner = "<code>%s</code>" % inner
        return '<a class="sym %s" href="#%s"%s>%s</a>' % (
            kind, E(aid), ' title="%s"' % E(title) if tip and title else "", inner)

    def action(self, name):
        return '<a class="act" href="#%s"><code>%s</code></a>' % (E(anchor("action", name)), E(name))

    def highlight(self, code, links=True, tips=True):
        """Lean text with lexical highlighting; in the model's own text
        (`links`), every row, configuration symbol, ghost relation, sort and
        instance is a link to its card."""
        out, i, n = [], 0, len(code)
        while i < n:
            c = code[i]
            j = skip_opaque(code, i) if c in '-/"' else None
            if j is not None and j > i:
                cls = "doc" if code.startswith("/--", i) else ("str" if c == '"' else "com")
                out.append('<span class="%s">%s</span>' % (cls, E(code[i:j])))
                i = j
            elif L._id_start(c):
                j = i + 1
                while j < n and (L._id_cont(code[j]) or
                                 (code[j] == "." and j + 1 < n and L._id_start(code[j + 1]))):
                    j += 1
                w = code[i:j]
                head = w.split(".", 1)[0]
                base = w[:-1] if w.endswith("'") else w
                if w in KEYWORDS:
                    out.append('<span class="kw">%s</span>' % E(w))
                elif not links:
                    out.append(E(w))
                elif base in self.syms and "." not in w:
                    out.append(self.sym(w, code=False, tip=tips))
                elif "." in w and head in self.insts:
                    out.append(self.sym(head, label=w, code=False, tip=tips))
                elif w in L.BYZ_NAMES and self.byz in self.insts:
                    out.append(self.sym(self.byz, label=w, code=False, tip=tips))
                else:
                    out.append(E(w))
                i = j
            elif c.isdigit() and (i == 0 or not L._id_cont(code[i - 1])):
                j = i
                while j < n and code[j].isdigit():
                    j += 1
                out.append('<span class="num">%s</span>' % code[i:j])
                i = j
            elif c in SYMBOL_KEYWORDS:
                out.append('<span class="kw">%s</span>' % E(c))
                i += 1
            else:
                out.append(E(c))
                i += 1
        return "".join(out)

    def code(self, text):
        return '<pre class="lean">%s</pre>' % self.highlight(text)

    def inline(self, s, path):
        """Inline Markdown of a doc comment: `code`, **strong**, [text](link).
        A relative link resolves against the file, as on GitHub; its target
        must exist."""
        out, pos = [], 0
        pat = re.compile(r"`([^`]+)`|\*\*(.+?)\*\*|\[([^\]]+)\]\(([^)\s]+)\)", re.S)
        for m in pat.finditer(s):
            out.append(E(s[pos:m.start()]))
            if m.group(1) is not None:
                t = m.group(1)
                if t in self.syms or (t in self.insts):
                    out.append(self.sym(t))
                elif t in self.mi.actions:
                    out.append(self.action(t))
                else:
                    out.append("<code>%s</code>" % E(t))
            elif m.group(2) is not None:
                out.append("<strong>%s</strong>" % self.inline(m.group(2), path))
            else:
                target = m.group(4)
                if re.match(r"[a-z]+:", target):
                    url = target
                else:
                    p, _, frag = target.partition("#")
                    full = posixpath.normpath(posixpath.join(posixpath.dirname(path), p))
                    if not os.path.exists(os.path.join(ROOT, full)):
                        fail(path, None, "a doc comment links to `%s`, which does not exist" % target)
                    url = blob(self.ref, full) + ("#" + frag if frag else "")
                out.append('<a href="%s">%s</a>' % (E(url), self.inline(m.group(3), path)))
            pos = m.end()
        out.append(E(s[pos:]))
        return "".join(out)

    def doc(self, text, path=None):
        """A doc comment as paragraphs and bullet lists; the text is quoted."""
        path = path or self.mi.path
        if not text:
            return ""
        out = []
        for para in re.split(r"\n\s*\n", text.strip()):
            lines = para.split("\n")
            if all(re.match(r"\s*[*-] |\s{2,}\S", ln) for ln in lines) and re.match(r"\s*[*-] ", lines[0]):
                items, cur = [], []
                for ln in lines:
                    if re.match(r"\s*[*-] ", ln):
                        if cur:
                            items.append(" ".join(cur))
                        cur = [re.sub(r"^\s*[*-] ", "", ln)]
                    else:
                        cur.append(ln.strip())
                items.append(" ".join(cur))
                out.append("<ul>%s</ul>" % "".join("<li>%s</li>" % self.inline(x, path) for x in items))
            else:
                out.append("<p>%s</p>" % self.inline(" ".join(x.strip() for x in lines), path))
        return '<div class="docc">%s</div>' % "".join(out)


def flat(s):
    return re.sub(r"\s+", " ", s).strip()


def first_sentence(s):
    s = flat(s)
    m = re.match(r"(.+?\.)(\s|$)", s)
    return m.group(1) if m else s


def quoted(inner, src=""):
    return '<div class="quoted"><span class="tag q">source</span>%s%s</div>' % (
        inner, '<div class="srcline">%s</div>' % src if src else "")


def derived(inner):
    return '<div class="derived"><span class="tag d">derived</span>%s</div>' % inner


POL_TEXT = {POS: "positive", NEG: "negated", ARG: "compared"}


def joined(items, empty="none"):
    return ", ".join(items) if items else '<span class="none">%s</span>' % empty


# ---------------------------------------------------------------------------
# The maps: one layered drawing per section, and one of the sections
# ---------------------------------------------------------------------------

MONO_W12, MONO_W11, MONO_W10 = 7.3, 6.7, 6.1
BOX_H, LEVEL_GAP, GAP_X, DUMMY_W, LABEL_H = 44, 92, 34, 10, 15
KIND_COLOR = {"msg": "#0b57d0", "rcv": "#1a7f37", "local": "#8250df", "env": "#6e7781",
              "sub": "#bc4c00", "aux": "#6e7781"}
HUB_FILL, HUB_TEXT = "#fff4ec", "#953800"


@dataclass
class GNode:
    text: str
    level: int
    order: float
    style: str                 # action | stub | hub | section
    href: str = ""
    tip: str = ""
    badges: list = field(default_factory=list)


@dataclass
class GEdge:
    src: object
    label: str
    dst: object
    color: str
    label_href: str
    label_tip: str
    tip: str


def overlaps(a, b):
    return a[0] < b[2] and b[0] < a[2] and a[1] < b[3] and b[1] < a[3]


def cubic_points(p, q, n=24):
    """Points of the cubic from p to q with vertical tangents at both ends."""
    (x0, y0), (x1, y1) = p, q
    dy = (y1 - y0) / 2
    out = []
    for k in range(n + 1):
        t = k / n
        a, b, c, d = (1 - t) ** 3, 3 * (1 - t) ** 2 * t, 3 * (1 - t) * t * t, t ** 3
        out.append((a * x0 + b * x0 + c * x1 + d * x1,
                    a * y0 + b * (y0 + dy) + c * (y1 - dy) + d * y1))
    return out


def line_points(p, q):
    n = max(1, int(max(abs(q[0] - p[0]), abs(q[1] - p[1])) / 3))
    return [(p[0] + (q[0] - p[0]) * k / n, p[1] + (q[1] - p[1]) * k / n) for k in range(n + 1)]


def layered_svg(nodes, edges, where, aria, slug, standalone=False):
    """A layered drawing: `nodes` (key -> GNode, its level given) and
    `edges`. Each edge's label sits under its source box, one label per
    (source, label), from which the edges to its targets fan out. An edge
    to a lower level passes the levels between through a reserved slot of
    its own (so it runs between boxes, never through one); an edge to the
    same or a higher level runs in a lane beside the drawing. The order
    within a level is chosen by barycenter sweeps. Fails if two boxes or
    labels overlap, or an edge passes through a box or label it does not
    start or end at."""
    path, line, what = where
    uniform = max([max(len(n.text) * MONO_W12 + 24, len(" · ".join(n.badges)) * MONO_W10 + 18, 120)
                   for n in nodes.values() if n.style != "section"] + [0])
    width = {k: (max(len(n.text) * MONO_W12 + 24, len(" · ".join(n.badges)) * MONO_W10 + 18, 120)
                 if n.style == "section" else uniform) for k, n in nodes.items()}
    bundles = {}
    for e in edges:
        bundles.setdefault(e.src, {}).setdefault(e.label, []).append(e)

    def lw(label):
        return len(label) * MONO_W11 + 8

    def bundle_w(k):
        ls = bundles.get(k, {})
        return sum(lw(x) for x in ls) + 6 * (len(ls) - 1) if ls else 0

    lv = {k: n.level for k, n in nodes.items()}
    order0 = {k: n.order for k, n in nodes.items()}
    chains, dummies = [], set()
    for i, e in enumerate(edges):
        a, b = lv[e.src], lv[e.dst]
        if b > a:
            ch = [e.src]
            for li in range(a + 1, b):
                dk = ("~", i, li)
                dummies.add(dk)
                lv[dk] = li
                order0[dk] = (order0[e.src] + order0[e.dst]) / 2
                ch.append(dk)
            chains.append(ch + [e.dst])
        else:
            chains.append(None)
    nlev = max(lv.values()) + 1
    levels = [sorted((k for k in lv if lv[k] == li), key=lambda k: (order0[k], str(k)))
              for li in range(nlev)]
    preds, succs = {}, {}
    for ch in chains:
        if ch:
            for u, v in zip(ch, ch[1:]):
                succs.setdefault(u, []).append(v)
                preds.setdefault(v, []).append(u)
    pos = {}

    def place(level):
        for k, n in enumerate(level):
            pos[n] = k - (len(level) - 1) / 2

    for level in levels:
        place(level)
    for sweep in range(8):
        down = sweep % 2 == 0
        nb = preds if down else succs
        for li in (range(1, nlev) if down else range(nlev - 2, -1, -1)):
            def key(k):
                ps = [pos[m] for m in nb.get(k, [])]
                return (sum(ps) / len(ps) if ps else pos[k], order0[k], str(k))
            levels[li].sort(key=key)
            place(levels[li])
    slot = {k: DUMMY_W if k in dummies else max(width[k], bundle_w(k)) for k in lv}

    def gap(a, b):
        return 14 if a in dummies or b in dummies else GAP_X

    level_w = [sum(slot[k] for k in L_) + sum(gap(L_[j], L_[j + 1]) for j in range(len(L_) - 1))
               for L_ in levels]
    total = max(level_w)
    cx = {}
    for li, L_ in enumerate(levels):
        x = (total - level_w[li]) / 2
        for j, k in enumerate(L_):
            cx[k] = x + slot[k] / 2
            x += slot[k] + (gap(k, L_[j + 1]) if j + 1 < len(L_) else 0)

    def ytop(li):
        return li * (BOX_H + LEVEL_GAP)

    boxes = {k: (cx[k] - width[k] / 2, ytop(lv[k]), cx[k] + width[k] / 2, ytop(lv[k]) + BOX_H)
             for k in nodes}
    labels, port = [], {}
    for k in sorted(bundles, key=lambda k: (lv[k], cx[k])):
        bl = bundles[k]

        def first_x(lab):
            xs = [cx[chains[edges.index(e)][1]] if chains[edges.index(e)] else cx[e.dst]
                  for e in bl[lab]]
            return sum(xs) / len(xs)

        names = sorted(bl, key=lambda lab: (first_x(lab), lab))
        x = cx[k] - bundle_w(k) / 2
        y = boxes[k][3] + 4
        for lab in names:
            e0 = bl[lab][0]
            labels.append(((x, y, x + lw(lab), y + LABEL_H), lab, e0, k))
            port[(k, lab)] = (x + lw(lab) / 2, y + LABEL_H)
            x += lw(lab) + 6
    rects = [("box %s" % nodes[k].text, b, ("n", k)) for k, b in boxes.items()]
    rects += [("label %s under %s" % (lab, nodes[k].text), r, ("l", k, lab)) for r, lab, _, k in labels]
    for i in range(len(rects)):
        for j in range(i + 1, len(rects)):
            if overlaps(rects[i][1], rects[j][1]):
                fail(path, line, "%s: %s overlaps %s" % (what, rects[i][0], rects[j][0]))
    left = min([r[1][0] for r in rects] + [cx[d] for d in dummies])
    right = max([r[1][2] for r in rects] + [cx[d] for d in dummies])
    mid = (left + right) / 2
    lanes = {"L": 0, "R": 0}
    paths = []
    order_e = sorted(range(len(edges)), key=lambda i: (lv[edges[i].src], cx[edges[i].src],
                                                       edges[i].label, cx[edges[i].dst]))
    for i in order_e:
        e, ch = edges[i], chains[i]
        sx, sy = port[(e.src, e.label)]
        tx, ty = cx[e.dst], boxes[e.dst][1]
        if ch:
            cur, d, pts = (sx, sy), "M%.1f,%.1f" % (sx, sy), []
            for dk in ch[1:-1]:
                top = (cx[dk], ytop(lv[dk]))
                bot = (cx[dk], ytop(lv[dk]) + BOX_H + 4 + LABEL_H)
                dy = (top[1] - cur[1]) / 2
                d += " C%.1f,%.1f %.1f,%.1f %.1f,%.1f L%.1f,%.1f" % (
                    cur[0], cur[1] + dy, top[0], top[1] - dy, top[0], top[1], bot[0], bot[1])
                pts += cubic_points(cur, top) + line_points(top, bot)
                cur = bot
            dy = (ty - cur[1]) / 2
            d += " C%.1f,%.1f %.1f,%.1f %.1f,%.1f" % (cur[0], cur[1] + dy, tx, ty - dy, tx, ty)
            pts += cubic_points(cur, (tx, ty))
        else:
            side = "L" if (sx + tx) / 2 < mid else "R"
            k = lanes[side]
            lanes[side] += 1
            lx = left - 22 - 10 * k if side == "L" else right + 22 + 10 * k
            y1, y2 = sy + 10 + 5 * k, ty - 18 - 5 * k
            corners = [(sx, sy), (sx, y1), (lx, y1), (lx, y2), (tx, y2), (tx, ty)]
            d = "M" + " L".join("%.1f,%.1f" % p for p in corners)
            pts = [p for a, b in zip(corners, corners[1:]) for p in line_points(a, b)]
        own = {("n", e.src), ("n", e.dst), ("l", e.src, e.label)}
        for desc, (x0, y0, x1, y1_), ident in rects:
            if ident in own:
                continue
            for px, py in pts:
                if x0 + 0.5 < px < x1 - 0.5 and y0 + 0.5 < py < y1_ - 0.5:
                    fail(path, line, "%s: the edge %s → %s (%s) passes through %s (at %.0f,%.0f)"
                         % (what, nodes[e.src].text, nodes[e.dst].text, e.label, desc, px, py))
        paths.append((d, e, pts))
    ys = [p[1] for _, _, pts in paths for p in pts] + [b[1] for b in boxes.values()]
    y_min = min(ys + [0]) - 16
    y_max = max([b[3] + 4 + LABEL_H for b in boxes.values()] + ys) + 16
    x_min = left - 40 - 10 * lanes["L"]
    x_max = right + 40 + 10 * lanes["R"]
    W, H = x_max - x_min, y_max - y_min
    out = []
    if standalone:
        out.append('<?xml version="1.0" encoding="UTF-8"?>')
    out.append('<svg xmlns="http://www.w3.org/2000/svg" class="map" viewBox="%.0f %.0f %.0f %.0f" '
               'width="%.0f" height="%.0f" role="img" aria-label="%s">'
               % (x_min, y_min, W, H, W, H, E(aria)))
    if standalone:
        out.append('<rect x="%.0f" y="%.0f" width="%.0f" height="%.0f" fill="white"/>'
                   % (x_min, y_min, W, H))
    out.append("<defs>")
    for col in sorted({e.color for e in edges}):
        out.append('<marker id="ah-%s-%s" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" '
                   'markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" '
                   'fill="%s"/></marker>' % (slug, col[1:], col))
    out.append("</defs>")

    def href(h):
        return "" if standalone else h

    for d, e, _ in paths:
        out.append('<path class="edge" d="%s" stroke="%s" fill="none" stroke-width="1.4" '
                   'stroke-linejoin="round" marker-end="url(#ah-%s-%s)"><title>%s</title></path>'
                   % (d, e.color, slug, e.color[1:], E(e.tip)))
    for (x, y, x1, _), lab, e, _ in labels:
        out.append('<a href="%s" class="elabel"><rect x="%.1f" y="%.1f" width="%.1f" height="%d" '
                   'rx="3" fill="white" stroke="%s" stroke-width="0.8"/><text x="%.1f" y="%.1f" '
                   'fill="%s" font-family="monospace" font-size="11" text-anchor="middle">%s</text>'
                   '<title>%s</title></a>'
                   % (E(href(e.label_href)), x, y, x1 - x, LABEL_H, e.color, (x + x1) / 2, y + 11.5,
                      e.color, E(lab), E(e.label_tip)))
    for k in sorted(nodes, key=lambda k: (boxes[k][1], boxes[k][0])):
        n, (x0, y0, x1, _) = nodes[k], boxes[k]
        fill, stroke, sw, rx, dash, col, bcol = {
            "action": ("#ffffff", "#24292f", 1.2, 5, "", "#1c1e21", "#9a6700"),
            "section": ("#ffffff", "#24292f", 1.2, 5, "", "#1c1e21", "#57606a"),
            "stub": ("#f6f8fa", "#8c959f", 1.2, 5, ' stroke-dasharray="4 3"', "#57606a", "#9a6700"),
            "hub": (HUB_FILL, KIND_COLOR["sub"], 1.8, BOX_H / 2, "", HUB_TEXT, KIND_COLOR["sub"]),
        }[n.style]
        font = "sans-serif" if n.style == "section" else "monospace"
        out.append('<a href="%s" class="node %s"><rect x="%.1f" y="%.1f" width="%.1f" height="%d" '
                   'rx="%.0f" fill="%s" stroke="%s" stroke-width="%.1f"%s/>'
                   % (E(href(n.href)), n.style, x0, y0, x1 - x0, BOX_H, rx, fill, stroke, sw, dash))
        out.append('<text x="%.1f" y="%.1f" font-family="%s" font-size="12" text-anchor="middle" '
                   'fill="%s">%s</text>' % ((x0 + x1) / 2, y0 + (18 if n.badges else 26), font, col,
                                            E(n.text)))
        if n.badges:
            out.append('<text x="%.1f" y="%.1f" font-family="%s" font-size="10" text-anchor="middle" '
                       'fill="%s">%s</text>' % ((x0 + x1) / 2, y0 + 34, font, bcol,
                                                E(" · ".join(n.badges))))
        out.append("<title>%s</title></a>" % E(n.tip))
    out.append("</svg>")
    return "\n".join(out)


def badges_of(mi, a):
    """Badges of an action in the map: `once` (a guard reads negated a row
    the action writes) and deadline guards on `now`."""
    out = []
    writes = {w.row for w in a.writes}
    if any(r.role == "guard" and r.pol == NEG and r.row in writes and not r.via for r in a.reads):
        # a guard reads negated, directly, a row the action itself writes
        out.append("once")
    if a.cls in ("environment", "sub-protocol step"):
        return out
    for st in a.stmts:
        if "now" not in st.text:
            continue
        toks = L.tokenize(L.strip_comments(st.text), st.line)
        if st.kind != "require" or not any(t.text == "now" for t in toks):
            if any(t.text == "now" for t in toks):
                fail(mi.path, st.line, "action %s: `now` outside a `require`" % a.name)
            continue
        conj = [[t.text for t in c] for c, _ in L.conjuncts(toks[1:])]
        for k, t in enumerate(toks):
            if t.text != "now":
                continue
            if k >= 2 and toks[k - 2].text.endswith(".le"):
                b, form = "≥ %s" % toks[k - 1].text, [toks[k - 2].text, toks[k - 1].text, "now"]
            elif k >= 1 and toks[k - 1].text == ")":
                # `ord.le (f x) now`: a bracketed application, without nesting.
                j = k - 1
                while j >= 0 and toks[j].text != "(":
                    j -= 1
                inner = [x.text for x in toks[j + 1:k - 1]]
                if j < 1 or not toks[j - 1].text.endswith(".le") or "(" in inner or not inner:
                    fail(mi.path, t.line, "action %s: a guard on `now` this script does not read" % a.name)
                b = "≥ %s" % " ".join(inner)
                form = [x.text for x in toks[j - 1:k + 1]]
            elif k >= 1 and toks[k - 1].text.endswith(".le") and k + 1 < len(toks):
                b, form = "≤ %s" % toks[k + 1].text, [toks[k - 1].text, "now", toks[k + 1].text]
            else:
                fail(mi.path, t.line, "action %s: a guard on `now` this script does not read" % a.name)
            out.append(b if form in conj else b + " ∨ …")
    return out


def map_edges(mi):
    """The map's edges between actions: (src, row, dst) of `can enable`,
    without self-edges, without the rows read by nearly every validator
    action, and without the rows of kind `sub` (those go through the hub)."""
    return [(s, r, d) for s, r, d in mi.enables
            if s != d and r not in mi.group and mi.lm.rows[r].kind != "sub"]


def hub_ops(mi):
    """(action, operation, role) for every contract operation an action
    applies to a row of kind `sub`, the role from the locality check's
    tables: an `input` or a `step` goes from the action to the
    sub-protocol, an `output` (read in positive position by a guard) from
    the sub-protocol to the action."""
    out = []
    for n in mi.order:
        a = mi.actions[n]
        for r in a.reads:
            if mi.lm.rows[r.row].kind != "sub":
                continue
            if not r.via or "." not in r.via[-1] or r.via[-1].split(".", 1)[0] not in mi.lm.instances:
                fail(mi.path, r.stmt.line, "action %s reads the sub-protocol row `%s` other than "
                     "through a contract operation" % (n, r.row))
            op = r.via[-1]
            role = L.op_role(op)
            if role == "output" and not (r.role == "guard" and r.pol == POS):
                continue
            if (n, op, role) not in out:
                out.append((n, op, role))
    return out


def hub_name(mi, inst):
    """The sub-protocol's name, from its contract class: `FallbackConsensusSafety`
    is "fallback consensus"."""
    if inst not in mi.by["instance"]:
        fail(mi.path, None, "contract operation of `%s`, which is no `instantiate`" % inst)
    cls = mi.lm.instances[inst][0].split(".")[-1]
    cls = re.sub(r"Safety$", "", cls)
    words = re.findall(r"[A-Z][a-z0-9]*|[a-z0-9]+", cls)
    if not words:
        fail(mi.path, mi.by["instance"][inst].header_line, "cannot name the sub-protocol of `%s`" % inst)
    return " ".join(w.lower() for w in words)


def short_tip(text, cap=240):
    """The first sentence of a doc comment, at most `cap` characters, as
    plain text (code marks, emphasis and link targets dropped)."""
    s = re.sub(r"\[([^\]]+)\]\([^)\s]+\)", r"\1", text or "")
    s = first_sentence(re.sub(r"`([^`]*)`|\*\*(.+?)\*\*", lambda m: m.group(1) if m.group(1) is not None else m.group(2), s))
    if len(s) > cap:
        s = s[:cap].rsplit(" ", 1)[0].rstrip(",;:") + " …"
    return s


def hub_node(mi, inst, level, order):
    return GNode(hub_name(mi, inst), level, order, "hub", "#" + anchor("instance", inst),
                 "%s (instance %s): %s" % (hub_name(mi, inst), inst,
                                           short_tip(mi.by["instance"][inst].doc)),
                 ["sub-protocol"])


def hub_edge(mi, src, op, dst, role, between):
    inst = op.split(".", 1)[0]
    return GEdge(src, op, dst, KIND_COLOR["sub"], "#" + anchor("instance", inst),
                 "contract operation %s (%s) of the %s" % (op, role, hub_name(mi, inst)),
                 "%s: %s" % (between, op))


def row_edge(pg, src, r, dst, tip):
    return GEdge(src, r, dst, KIND_COLOR[pg.mi.lm.rows[r].kind], "#" + anchor("row", r),
                 pg.syms[r][1], tip)


def section_svg(pg, sec, acts, edges, hubs, standalone=False):
    """One section's actions (solid boxes), on the level of the longest
    chain of edges reaching each from earlier actions of the section (file
    order); the actions of other sections that can enable them (dashed, one
    box each, top row) and that they can enable (dashed, one box each,
    bottom row); and the sub-protocol as one hub (top row when it enables an
    action of the section, else bottom row)."""
    mi = pg.mi
    idx = {a: i for i, a in enumerate(mi.order)}
    inside = set(acts)
    es = [e for e in edges if e[0] in inside or e[2] in inside]
    hes = [h for h in hubs if h[0] in inside]
    depth = {a: 0 for a in acts}
    for a in acts:
        for s, _, d in es:
            if d == a and s in inside and idx[s] < idx[a]:
                depth[a] = max(depth[a], depth[s] + 1)
    srcs = sorted({s for s, _, _ in es if s not in inside}, key=idx.get)
    dsts = sorted({d for _, _, d in es if d not in inside}, key=idx.get)
    insts = sorted({op.split(".", 1)[0] for _, op, _ in hes})
    hub_top = {i: any(role == "output" and op.startswith(i + ".") for _, op, role in hes) for i in insts}
    off = 1 if srcs or any(hub_top.values()) else 0
    bottom = max(depth.values()) + off + 1
    nodes = {}
    for a in acts:
        ac = mi.actions[a]
        nodes[a] = GNode(a, depth[a] + off, idx[a], "action", "#" + anchor("action", a),
                         short_tip(ac.cmd.doc), badges_of(mi, ac))
    for role, names, level in (("src", srcs, 0), ("dst", dsts, bottom)):
        for n in names:
            ac = mi.actions[n]
            nodes[(role, n)] = GNode(n, level, idx[n], "stub", "#" + anchor("action", n),
                                     "%s (section: %s)" % (short_tip(ac.cmd.doc), ac.cmd.section.title),
                                     badges_of(mi, ac))
    for i in insts:
        nodes[("hub", i)] = hub_node(mi, i, 0 if hub_top[i] else bottom, len(idx))
    gedges = []
    for s, r, d in es:
        gedges.append(row_edge(pg, s if s in inside else ("src", s), r, d if d in inside else ("dst", d),
                               "%s can enable %s through %s" % (s, d, r)))
    for a, op, role in hes:
        hk = ("hub", op.split(".", 1)[0])
        if role == "output":
            gedges.append(hub_edge(mi, hk, op, a, role, "the %s can enable %s" % (nodes[hk].text, a)))
        else:
            gedges.append(hub_edge(mi, a, op, hk, role, "%s acts on the %s" % (a, nodes[hk].text)))
    return layered_svg(nodes, gedges, (mi.path, sec.line, "map of section `%s`" % sec.title),
                       "Map of the section " + sec.title, sec.slug, standalone)


def overview_svg(pg, secs, edges, hubs, standalone=False):
    """The file's sections as boxes, each on the level of the longest chain
    of edges reaching it from earlier sections; an edge per row (or contract
    operation) through which an action of one section can enable an action
    of another."""
    mi = pg.mi
    sec_of = {a.name: s for s, acts in secs for a in acts}
    sidx = {s.slug: k for k, (s, _) in enumerate(secs)}
    pairs = sorted({(sec_of[s].slug, r, sec_of[d].slug) for s, r, d in edges
                    if sec_of[s] is not sec_of[d]}, key=lambda x: (sidx[x[0]], x[1], sidx[x[2]]))
    depth = {s.slug: 0 for s, _ in secs}
    for s, _ in secs:
        for a, _, b in pairs:
            if b == s.slug and sidx[a] < sidx[b]:
                depth[b] = max(depth[b], depth[a] + 1)
    hes = sorted({(sec_of[a].slug, op, role) for a, op, role in hubs},
                 key=lambda x: (sidx[x[0]], x[1]))
    insts = sorted({op.split(".", 1)[0] for _, op, _ in hes})
    hub_top = {i: any(role == "output" and op.startswith(i + ".") for _, op, role in hes) for i in insts}
    off = 1 if any(hub_top.values()) else 0
    bottom = max(depth.values()) + off + 1
    nodes = {}
    for s, acts in secs:
        nodes[s.slug] = GNode(s.title, depth[s.slug] + off, sidx[s.slug], "section", "#map-" + s.slug,
                              "The map of the section %s" % s.title,
                              ["%d action%s" % (len(acts), "" if len(acts) == 1 else "s")])
    for i in insts:
        nodes[("hub", i)] = hub_node(mi, i, 0 if hub_top[i] else bottom, len(secs))
    title = {s.slug: s.title for s, _ in secs}
    gedges = [row_edge(pg, a, r, b, "an action of %s can enable one of %s through %s"
                       % (title[a], title[b], r)) for a, r, b in pairs]
    for sl, op, role in hes:
        hk = ("hub", op.split(".", 1)[0])
        if role == "output":
            gedges.append(hub_edge(mi, hk, op, sl, role, "the %s can enable an action of %s"
                                   % (nodes[hk].text, title[sl])))
        else:
            gedges.append(hub_edge(mi, sl, op, hk, role, "an action of %s acts on the %s"
                                   % (title[sl], nodes[hk].text)))
    return layered_svg(nodes, gedges, (mi.path, None, "overview map"),
                       "Overview: the sections of %s" % mi.path, "overview", standalone)


# ---------------------------------------------------------------------------
# The model page
# ---------------------------------------------------------------------------

def occurrences(page, reads):
    """Reads grouped by statement: the statement quoted, its tags derived."""
    groups = {}
    for r in reads:
        groups.setdefault((r.stmt.line, r.stmt.text), []).append(r)
    out = []
    for (line, text), rs in sorted(groups.items()):
        tags = []
        for r in rs:
            t = POL_TEXT[r.pol]
            if r.role == "value":
                t = "value (right-hand side)"
            elif r.role == "if":
                t = "`if` condition, " + t
            if r.via:
                t += ", via " + " → ".join(r.via)
            if t not in tags:
                tags.append(t)
        st = rs[0].stmt
        ctx = ('<div class="ctx">under <code>%s</code></div>' % E(flat(st.context))
               if st.context else "")
        out.append('<div class="occ">%s%s<div class="tags">%s %s</div></div>' % (
            ctx, page.code(text), " ".join('<span class="pol p-%s">%s</span>'
                                           % (slugify(t.split(",")[0]), E(t)) for t in tags),
            page.src_link(st.line, st.end, text="line %d" % st.line if st.line == st.end
                          else "lines %d–%d" % (st.line, st.end))))
    return "".join(out)


def guards_details(page, a):
    reqs = [s for s in a.stmts if s.kind in ("require", "assume", "assert") or
            (s.kind == "let" and s.text.split()[2:3] == [":|"])]
    if not reqs:
        return ""
    return ('<details class="guards"><summary>the guards of %s (%d)</summary>%s</details>'
            % (page.action(a.name), len(reqs), page.code("\n".join(s.text for s in reqs))))


def kind_cell(page, d, order):
    parts = []
    for k in order + sorted(set(d) - set(order)):
        if d.get(k):
            names = []
            for n in sorted(d[k]):
                names.append(page.sym(n) if n in page.syms else "<code>%s</code>" % E(n))
            parts.append("<span class=\"k\">%s:</span> %s" % (E(k), ", ".join(names)))
    return "; ".join(parts) if parts else '<span class="none">none</span>'


def render_model(mi, ref, blocks, logpath):
    pg = Page(mi, ref)
    cfg = mi.cfg
    for s in mi.sections:
        s.slug = "sec-" + slugify(s.title)
    toc, body = [], []

    def h2(aid, title):
        toc.append((2, aid, title))
        return '<h2 id="%s">%s</h2>' % (aid, E(title))

    def h3(aid, title):
        toc.append((3, aid, title))
        return '<h3 id="%s">%s</h3>' % (aid, E(title))

    actions = [mi.actions[n] for n in mi.order]

    # -- header --------------------------------------------------------------
    alg = cfg["algorithm"]
    body.append('<header id="top"><p class="crumbs"><a href="index.html">Model explorer</a> · '
                '<a href="../index.html">The guide</a></p>')
    body.append("<h1>%s: the model</h1>" % E(cfg["title"]))
    body.append('<p class="meta">Generated from %s at revision <code>%s</code> by '
                '<a href="%s"><code>scripts/explorer.py</code></a>.</p>'
                % (pg.src_link(1, len(mi.src.lines) - 1, text=mi.path), E(ref),
                   E(blob(ref, "scripts/explorer.py"))))
    body.append(
        '<div class="legend"><p><span class="tag q">source</span> Quoted verbatim from the '
        'source file, or from the build log for the runs.</p>'
        '<p><span class="tag d">derived</span> Computed syntactically from the model text by '
        '<code>scripts/explorer.py</code>, with the same parser as the locality check '
        '(<code>scripts/locality.py</code>). A read is <em>positive</em> or <em>negated</em> by '
        'its position in a guard: <code>¬</code> negates its operand, the left side of '
        '<code>→</code> is negated, and through a ghost relation the polarities compose. '
        '<em>Compared</em>: an individual such as <code>now</code> passed to an order '
        'predicate. Hovering a linked name shows the first sentence of its doc comment.</p>'
        '<p>In the maps: %s</p></div>' % HUB_RULE)
    body.append(
        '<div class="start"><h2 class="plain">Where to start</h2><ul>'
        '<li><strong>What a property means.</strong> Start at <a href="#props">Properties</a>. '
        'Each lists the symbols it uses; each symbol\'s card says how it starts, which actions '
        'write it and under which guards, and which actions read it.</li>'
        '%s'
        '<li><strong>The model and an implementation.</strong> Start at '
        '<a href="#impl">Messages and storage</a>: what a validator sends, holds and stores, '
        'and which actions are rules, receptions and environment steps.</li></ul></div>'
        "</header>"
        % ('<li><strong>The model and the paper.</strong> Start at <a href="#paper">Paper lines</a>: '
           'which action cites which labelled line of %s, and which lines no action cites.</li>'
           % E(alg) if alg else
           '<li><strong>The model and the paper.</strong> The paper has no algorithm for this '
           'model; the doc comments cite the sections it rests on.</li>'))

    # -- properties --------------------------------------------------------------
    body.append(h2("props", "Properties"))
    body.append("<p>The model's <code>safety</code> declarations%s, in file order.</p>"
                % (" and step properties" if mi.by["step"] else ""))
    ptrs = []
    for c in mi.cmds:
        if c.kind not in ("safety", "step"):
            continue
        used = mi.props[(c.kind, c.name)]
        direct = [pg.sym(n) for n in sorted(used["row"])]
        via = ['%s <span class="via">(via %s)</span>' % (pg.sym(n), ", ".join(pg.sym(g) for g in sorted(gs)))
               for n, gs in sorted(used["via"].items()) if n not in used["row"]]
        ops = ["<code>%s</code>" % E(n) for n in sorted(used["op"])]
        ptrs.append('<tr><td><a href="#%s"><code>%s</code></a></td><td>%s</td></tr>'
                    % (E(anchor(c.kind, c.name)), E(c.name), joined(direct + via + ops)))
    body.append(derived('<p>The state rows each property mentions (directly, through a ghost '
                        'relation, or a contract operation on the sub-protocol\'s state):</p>'
                        '<table class="ptab"><tr><th>Property</th><th>State rows</th></tr>%s</table>'
                        % "".join(ptrs)))
    for c in mi.cmds:
        if c.kind not in ("safety", "step"):
            continue
        used = mi.props[(c.kind, c.name)]
        aid = anchor(c.kind, c.name)
        rows = [pg.sym(n) for n in sorted(used["row"])]
        via = ["%s (via %s)" % (pg.sym(n), ", ".join(pg.sym(g) for g in sorted(gs)))
               for n, gs in sorted(used["via"].items()) if n not in used["row"]]
        dl = ['<dt>%s</dt><dd>%s</dd>' % (E(t), ", ".join(items)) for t, items in (
            ("State rows", rows + via),
            ("Configuration", [pg.sym(n) for n in sorted(used["config"])]),
            ("Ghost relations", [pg.sym(n) for n in sorted(used["ghost"])]),
            ("Contract operations", ["<code>%s</code>" % E(n) for n in sorted(used["op"])]),
            ("Instances", [pg.sym(n) for n in sorted(used["instance"])])) if items]
        extra = ""
        if c.kind == "safety" and c.name in mi.restated:
            thm, f, a, b = mi.restated[c.name]
            extra = ("<p>%s <a href=\"%s\"><code>%s</code></a> (%s).</p>"
                     % (E(cfg["restated"]["caption"]), E(blob(ref, f, a, b)), E(thm),
                        E("%s, lines %d–%d" % (f, a, b))))
        head = "safety [%s]" % c.name if c.kind == "safety" else "step_property [%s]" % c.name
        body.append('<section class="card prop" id="%s"><h3 class="ch"><code>%s</code></h3>%s%s</section>'
                    % (E(aid), E(head),
                       quoted(pg.doc(c.doc) + pg.code(c.code), pg.src_link(c.doc_line, c.end_line)),
                       derived("<p>Symbols it uses:</p><dl class=\"uses\">%s</dl>%s" % ("".join(dl), extra))))
    invs = [c for c in mi.cmds if c.kind == "invariant"]
    if invs:
        body.append('<p class="note">The model also declares %d <code>invariant</code>s: the lemmas '
                    'of the safety proofs, not listed here (%s).</p>'
                    % (len(invs), pg.src_link(invs[0].doc_line, invs[-1].end_line)))

    # -- vocabulary -------------------------------------------------------------
    body.append(h2("vocab", "Vocabulary"))
    body.append(h3("sorts", "Sorts and instances"))
    for c in mi.cmds:
        if c.kind in ("sort", "instance"):
            body.append('<section class="card small" id="%s">%s</section>' % (
                E(anchor(c.kind, c.name)),
                quoted(pg.doc(c.doc) + pg.code(c.code), pg.src_link(c.doc_line, c.end_line))))

    body.append(h3("config", "Configuration"))
    body.append("<p>Fixed per execution (<code>immutable</code>), with the assumptions on "
                "it after the declarations.</p>")
    assume_syms = {}
    for c in mi.cmds:
        if c.kind == "assumption":
            ids = {t.text for t in L.tokenize(L.strip_comments(c.code), c.header_line) if t.kind == "id"}
            assume_syms[c.name] = sorted(i for i in ids if i in mi.lm.config)
    config_readers = {}
    for a in actions:
        for n in a.reads_by_kind.get("config", ()):
            config_readers.setdefault(n, []).append(a.name)
    for c in mi.cmds:
        if c.kind != "config":
            continue
        ass = [n for n, syms in assume_syms.items() if c.name in syms]
        inprops = [k for k, u in mi.props.items() if c.name in u["config"]]
        d = ("<p>Assumptions mentioning it: %s</p><p>Read by actions: %s</p><p>In properties: %s</p>"
             % (joined(['<a href="#%s"><code>%s</code></a>' % (E(anchor("assumption", n)), E(n)) for n in ass]),
                joined([pg.action(n) for n in config_readers.get(c.name, [])]),
                joined(['<a href="#%s"><code>%s</code></a>' % (E(anchor(k, n)), E(n)) for k, n in inprops])))
        body.append('<section class="card small" id="%s">%s%s</section>' % (
            E(anchor("config", c.name)),
            quoted(pg.doc(c.doc) + pg.code(c.code), pg.src_link(c.doc_line, c.end_line)), derived(d)))
    for c in mi.cmds:
        if c.kind == "assumption":
            d = "<p>Configuration it mentions: %s</p>" % joined([pg.sym(n) for n in assume_syms[c.name]])
            body.append('<section class="card small" id="%s">%s%s</section>' % (
                E(anchor("assumption", c.name)),
                quoted(pg.doc(c.doc) + pg.code(c.code), pg.src_link(c.doc_line, c.end_line)), derived(d)))

    if mi.by["ghost"]:
        body.append(h3("ghosts", "Ghost relations"))
        body.append("<p>Abbreviations over the state: a guard or a property that uses one reads "
                    "the rows in its body.</p>")
        for c in mi.cmds:
            if c.kind != "ghost":
                continue
            refs = mi.ghost_refs(c.name)
            rows = sorted({"%s (%s)" % (r.name, POL_TEXT[p]) for r, p in refs if r.what == "row"})
            ghosts = sorted({r.name for r, _ in refs if r.what == "ghost"})
            users = [a.name for a in actions if any(c.name in r.via for r in a.reads)]
            props = [k for k, u in mi.props.items() if c.name in u["ghost"]]
            rowlinks = []
            for item in rows:
                n, p = item.split(" ", 1)
                rowlinks.append("%s %s" % (pg.sym(n), E(p)))
            d = ("<p>Rows it reads: %s</p>%s<p>Used by actions: %s</p><p>In properties: %s</p>"
                 % (joined(rowlinks),
                    "<p>Ghost relations it uses: %s</p>" % ", ".join(pg.sym(g) for g in ghosts) if ghosts else "",
                    joined([pg.action(n) for n in users]),
                    joined(['<a href="#%s"><code>%s</code></a>' % (E(anchor(k, n)), E(n)) for k, n in props])))
            body.append('<section class="card small" id="%s">%s%s</section>' % (
                E(anchor("ghost", c.name)),
                quoted(pg.doc(c.doc) + pg.code(c.code), pg.src_link(c.doc_line, c.end_line)), derived(d)))

    body.append(h3("state", "State"))
    meaning = design_kinds()
    body.append("<p>The mutable state, grouped by kind. A row's kind is in its name "
                "(%s §3.1); the sentence under each heading is that table's.</p>"
                % '<a href="%s">Design.md</a>' % E(blob(ref, DESIGN)))
    for kind, design_name, title in KIND_ORDER:
        rows = [c for c in mi.cmds if c.kind == "row" and mi.lm.rows[c.name].kind == kind]
        if not rows:
            continue
        body.append('<h4 id="kind-%s">%s</h4>' % (kind, E(title)))
        toc.append((4, "kind-" + kind, title))
        body.append(quoted("<p>%s</p>" % pg.inline(meaning[design_name], DESIGN),
                           '<a class="src" href="%s">docs/Design.md §3.1</a>' % E(blob(ref, DESIGN))))
        for c in rows:
            body.append(row_card(pg, c))

    # -- actions ------------------------------------------------------------------
    body.append(h2("actions", "Actions"))
    body.append('<p>Grouped under the file\'s own section headings, in file order.</p>'
                '<p class="filter" hidden><label>Filter actions: <input id="act-filter" '
                'type="search" placeholder="name or text"></label></p>')
    secs = []
    for a in actions:
        s = a.cmd.section
        if s is None:
            fail(mi.path, a.cmd.header_line, "action %s is under no `##` section heading" % a.name)
        if not secs or secs[-1][0] is not s:
            secs.append((s, []))
        secs[-1][1].append(a)
    for s, acts in secs:
        body.append(h3(s.slug, s.title))
        if s.body:
            body.append(quoted(pg.doc(s.body), pg.src_link(s.line, s.line)))
        for a in acts:
            body.append(action_card(pg, a))

    # -- map ------------------------------------------------------------------------
    body.append(h2("map", "Map"))
    body.append(render_map(pg, secs))

    # -- paper lines -------------------------------------------------------------------
    if alg:
        body.append(h2("paper", "Paper lines"))
        body.append(render_paper(pg, actions))

    # -- messages and storage ----------------------------------------------------------
    body.append(h2("impl", "Messages and storage"))
    body.append(render_impl(pg, actions))

    # -- runs ------------------------------------------------------------------------
    body.append(h2("runs", "Runs"))
    body.append(render_runs(pg, blocks, logpath))

    return page_html("%s: the model" % cfg["title"], toc, "\n".join(body)), pg


def row_card(pg, c):
    mi = pg.mi
    row = mi.lm.rows[c.name]
    kinds = {k: t for k, _, t in KIND_ORDER}
    init = mi.init[c.name]
    parts = [quoted(pg.doc(c.doc) + pg.code(c.code), pg.src_link(c.doc_line, c.end_line)),
             quoted("<p>Initial value:</p>" + pg.code(init.text), pg.src_link(init.line, init.end))]
    ws = mi.writers.get(c.name, [])
    by_action = {}
    for w in ws:
        by_action.setdefault(w.action, []).append(w)
    items = []
    for n in mi.order:
        if n not in by_action:
            continue
        a = mi.actions[n]
        stmts = []
        for w in by_action[n]:
            ctx = ('<div class="ctx">under <code>%s</code></div>' % E(flat(w.stmt.context))
                   if w.stmt.context else "")
            stmts.append('<div class="occ">%s%s<div class="tags">%s</div></div>' % (
                ctx, pg.code(w.stmt.text), pg.src_link(w.stmt.line, w.stmt.end, text="line %d" % w.stmt.line)))
        items.append('<li>%s <span class="cls">%s</span>%s%s</li>'
                     % (pg.action(n), E(a.cls), "".join(stmts), guards_details(pg, a)))
    written = "<ul class=\"wl\">%s</ul>" % "".join(items) if items else '<p><span class="none">no action writes it</span></p>'
    rs = mi.readers.get(c.name, [])
    by_reader = {}
    for r in rs:
        by_reader.setdefault(r.action, []).append(r)
    ritems = []
    for n in mi.order:
        if n in by_reader:
            ritems.append('<li>%s <span class="cls">%s</span>%s</li>'
                          % (pg.action(n), E(mi.actions[n].cls), occurrences(pg, by_reader[n])))
    readby = "<ul class=\"wl\">%s</ul>" % "".join(ritems) if ritems else '<p><span class="none">no action reads it</span></p>'
    props = []
    for (k, n), u in mi.props.items():
        if c.name in u["row"]:
            props.append('<a href="#%s"><code>%s</code></a>' % (E(anchor(k, n)), E(n)))
        elif c.name in u["via"]:
            props.append('<a href="#%s"><code>%s</code></a> (via %s)' % (
                E(anchor(k, n)), E(n), ", ".join(pg.sym(g) for g in sorted(u["via"][c.name]))))
    if ws and all(w.rhs == "true" for w in ws):
        mono = "<p>Only ever set to <code>true</code>: every assignment to it, in every action, has right-hand side <code>true</code>.</p>"
    elif ws:
        other = sorted({(w.action, w.rhs) for w in ws if w.rhs != "true"}, key=lambda x: mi.order.index(x[0]))
        mono = "<p>Set to other values than <code>true</code> by: %s.</p>" % ", ".join(
            "%s (<code>%s</code>)" % (pg.action(n), E(rhs)) for n, rhs in other)
    else:
        mono = ""
    grp = ""
    if c.name in mi.group:
        how, k = mi.group[c.name]
        grp = ("<p>Read in %s position by %d of the %d validator actions: left out of the map's "
               "edges and listed under it.</p>" % (how, k, mi.n_validator))
    n_set = len({w.action for w in ws})
    n_read = len({r.action for r in rs})
    summary = "Set by %d action%s, read by %d, in %d propert%s%s." % (
        n_set, "" if n_set == 1 else "s", n_read, len(props), "y" if len(props) == 1 else "ies",
        "; only ever set to <code>true</code>" if ws and all(w.rhs == "true" for w in ws) else "")
    d = ('<p class="summary">%s</p><h5>Written by</h5>%s<h5>Read by</h5>%s<h5>In properties</h5><p>%s</p>%s%s'
         % (summary, written, readby, joined(props), mono, grp))
    return ('<section class="card row" id="%s"><h4 class="ch"><code>%s</code> <span class="cls">%s</span></h4>%s%s</section>'
            % (E(anchor("row", c.name)), E(c.name), E(kinds[row.kind]), "".join(parts), derived(d)))


READ_ORDER = L.READ_ORDER
WRITE_ORDER = L.WRITE_ORDER


def action_card(pg, a):
    mi = pg.mi
    c = a.cmd
    if a.rule == "neither":
        rule = "neither a rule action nor a reception"
    else:
        tag, defname, line = mi.rules[a.name]
        rule = '%s (<a href="%s"><code>%s</code></a>)' % (
            "rule action" if tag == "rule" else "reception",
            E(blob(pg.ref, mi.schedule_path, line, line)), E(defname))
    ops = ", ".join("<code>%s</code> (%s)" % (E(o), E(L.op_role(o))) for o in a.ops)
    cites = []
    for ct in a.cites:
        lab = ct.first if not ct.last else "%s–%s" % (ct.first, ct.last)
        cites.append('%s (<code>%s</code>)' % (E(ct.text), E(lab)))
    rows = [("Class", "%s (from <code>scripts/locality.py</code>)" % E(a.cls)),
            ("Acting validator" if a.cls in ("handler", "receive") else "Validator acted on",
             "<code>%s</code>" % E(a.actor) if a.actor != "—" else '<span class="none">none</span>'),
            ("Label class", rule),
            ("Reads", kind_cell(pg, a.reads_by_kind, READ_ORDER)),
            ("Writes", kind_cell(pg, a.writes_by_kind, WRITE_ORDER)),
            ("Contract operations", ops or '<span class="none">none</span>'),
            ("Paper places cited", "; ".join(cites) or '<span class="none">none</span>'),
            ("Proof file", '<a href="%s">%s</a>' % (E(blob(pg.ref, a.proof)), E(a.proof)))]
    facts = "<table class=\"facts\">%s</table>" % "".join(
        "<tr><th>%s</th><td>%s</td></tr>" % (E(k), v) for k, v in rows)
    # can be enabled by / can enable
    sub = {r for r in mi.lm.rows if mi.lm.rows[r].kind == "sub"}
    by = sorted({(s, r) for s, r, d in mi.enables if d == a.name and r not in sub},
                key=lambda x: (mi.order.index(x[0]), x[1]))
    to = sorted({(d, r) for s, r, d in mi.enables if s == a.name and r not in sub},
                key=lambda x: (mi.order.index(x[0]), x[1]))
    hubs = hub_ops(mi)

    def through_hub(direction):
        """The sub-protocol as one group: `by`, for an action that observes
        an output; `to`, for one that calls an input or a step."""
        out = []
        mine = [(op, role) for n, op, role in hubs if n == a.name
                and (role == "output") == (direction == "by")]
        for op, role in mine:
            inst = op.split(".", 1)[0]
            others = [(n, o) for n, o, r in hubs if o.startswith(inst + ".")
                      and (r == "output") != (direction == "by")]
            ops = sorted({o for _, o in others})
            names = sorted({n for n, _ in others}, key=mi.order.index)
            out.append('<li class="grp">through the <a href="#%s">%s</a> (contract operation '
                       '<code>%s</code>, %s), as a group: the actions that %s %s: %s</li>'
                       % (E(anchor("instance", inst)), E(hub_name(mi, inst)), E(op), E(role),
                          "call" if direction == "by" else "observe",
                          ", ".join("<code>%s</code>" % E(o) for o in ops),
                          joined([pg.action(n) for n in names])))
        return out

    def lst(pairs, word):
        normal = [(n, r) for n, r in pairs if r not in mi.group]
        grouped = {}
        for n, r in pairs:
            if r in mi.group:
                grouped.setdefault(r, []).append(n)
        out = []
        byrow = {}
        for n, r in normal:
            byrow.setdefault(r, []).append(n)
        for r in sorted(byrow, key=lambda r: min(mi.order.index(n) for n in byrow[r])):
            out.append("<li>through %s: %s</li>" % (pg.sym(r), ", ".join(pg.action(n) for n in byrow[r])))
        for r, ns in grouped.items():
            how, k = mi.group[r]
            out.append('<li class="grp">through %s, a row read in positive position by %d of the %d '
                       'validator actions (summarized; not drawn in the map): %s</li>'
                       % (pg.sym(r), k, mi.n_validator, ", ".join(pg.action(n) for n in ns)))
        out += through_hub(word)
        return "<ul>%s</ul>" % "".join(out) if out else '<p><span class="none">none</span></p>'

    reby = sorted({(s, r) for s, r, d in mi.reenables if d == a.name})
    reto = sorted({(d, r) for s, r, d in mi.reenables if s == a.name})
    re_html = ""
    if reby:
        re_html += "<h5>Can be re-enabled by erasing</h5><ul>%s</ul>" % "".join(
            "<li>%s erases %s</li>" % (pg.action(n), pg.sym(r)) for n, r in reby)
    if reto:
        re_html += "<h5>Can re-enable by erasing</h5><ul>%s</ul>" % "".join(
            "<li>%s, by erasing %s</li>" % (pg.action(n), pg.sym(r)) for n, r in reto)
    en = ("<h5>Can be enabled by</h5>%s<h5>Can enable</h5>%s%s"
          '<p class="note">B can enable A when B sets a row (to anything but <code>false</code>) '
          'that a guard of A reads in positive position; A fires only when all its guards hold. '
          'Through the sub-protocol\'s state (a row of kind <code>sub</code>) the actions are '
          'grouped by contract operation: those that call an input or a step can enable those '
          'that observe an output.</p>'
          % (lst(by, "by"), lst(to, "to"), re_html))
    kern = ""
    if a.enabled:
        name, path, da, ha, e, stmt, doc = a.enabled
        kern = ('<h5>Enabling condition, kernel-checked</h5>' +
                quoted(pg.doc(doc, path) + '<pre class="lean">%s</pre>' % pg.highlight(stmt, links=False),
                       pg.src_link(da, e, path=path)))
    badge = badges_of(mi, a)
    head = ('<h4 class="ch"><code>%s</code> <span class="cls">%s</span>%s</h4>'
            % (E(a.name), E(a.cls), "".join(' <span class="badge">%s</span>' % E(b) for b in badge)))
    return ('<section class="card action" id="%s" data-name="%s">%s%s%s%s</section>'
            % (E(anchor("action", a.name)), E(a.name), head,
               quoted(pg.doc(c.doc) + pg.code(c.code), pg.src_link(c.doc_line, c.end_line)),
               derived(facts + en), kern))


def design_kinds():
    """The "Meaning" column of the state-kind table, docs/Design.md §3.1."""
    text = read(DESIGN)
    m = re.search(r"^### 3\.1 .*?$(.*?)^### ", text, re.S | re.M)
    if not m:
        fail(DESIGN, None, "no section `### 3.1`")
    out = {}
    for ln in m.group(1).split("\n"):
        cells = [x.strip() for x in ln.strip().strip("|").split("|")]
        if ln.startswith("|") and len(cells) == 3 and cells[0] not in ("Kind", "---"):
            out[cells[0]] = cells[2]
    for _, name, _ in KIND_ORDER:
        if name not in out:
            fail(DESIGN, None, "the table of §3.1 has no kind `%s`" % name)
    return out


HUB_RULE = ("A row of kind <code>sub</code> (the sub-protocol's state) is not drawn as edges: the "
            "sub-protocol is one node (orange, rounded), and an edge to or from it is labelled with the "
            "contract operation, directed by the operation's role in the locality check's tables: an "
            "<em>input</em> or a <em>step</em> runs from the action to the sub-protocol, an "
            "<em>output</em> read by a guard from the sub-protocol to the action.")


def render_map(pg, secs):
    mi = pg.mi
    edges = map_edges(mi)
    hubs = hub_ops(mi)
    sec_of = {a.name: s for s, acts in secs for a in acts}
    out = ['<p class="caption">The maps show which action can enable which, through which row; they '
           'are not an order of execution. An action can fire only when all its <code>require</code> '
           'lines hold. One map per section of the file: its actions (solid boxes), the actions of '
           'other sections that can enable them (dashed, top row) and that they can enable (dashed, '
           'bottom row), each drawn at most once in each role. An edge label is the row written; it '
           'links to the row\'s card. %s</p>' % HUB_RULE]
    ov = overview_svg(pg, secs, edges, hubs)
    pg.svgs["overview"] = overview_svg(pg, secs, edges, hubs, standalone=True)
    # The table: which section feeds which.
    pairs = {}
    for s, r, d in edges:
        a, b = sec_of[s], sec_of[d]
        if a is not b:
            pairs.setdefault((a.line, b.line), (a, b, set()))[2].add((s, r, d))
    rows = []
    for (_, _), (a, b, es) in sorted(pairs.items()):
        byrow = {}
        for s, r, d in sorted(es):
            byrow.setdefault(r, set()).add((s, d))
        cells = "; ".join("%s (%s)" % (pg.sym(r), ", ".join("%s → %s" % (s, d) for s, d in sorted(v)))
                          for r, v in sorted(byrow.items()))
        rows.append('<tr><td><a href="#map-%s">%s</a></td><td><a href="#map-%s">%s</a></td><td>%s</td></tr>'
                    % (a.slug, E(a.title), b.slug, E(b.title), cells))
    for n, op, role in hubs:
        s = sec_of[n]
        inst = op.split(".", 1)[0]
        hub = '<a href="#%s">the %s</a>' % (E(anchor("instance", inst)), E(hub_name(mi, inst)))
        sec = '<a href="#map-%s">%s</a>' % (s.slug, E(s.title))
        rows.append("<tr><td>%s</td><td>%s</td><td><code>%s</code> (%s; %s)</td></tr>"
                    % (hub if role == "output" else sec, sec if role == "output" else hub,
                       E(op), E(role), E(n)))
    out.append(derived('<h3 id="map-overview" class="plain">Between sections</h3>'
                       '<p>The file\'s sections in order, each box linking to its map; an edge per row '
                       '(or contract operation) through which an action of one section can enable an '
                       'action of another.</p><div class="svgwrap">%s</div>'
                       '<table class="ov"><tr><th>From</th><th>To</th><th>Through (source → target)</th>'
                       '</tr>%s</table>' % (ov, "".join(rows))))
    for s, acts in secs:
        names = [a.name for a in acts]
        svg = section_svg(pg, s, names, edges, hubs)
        pg.svgs[s.slug] = section_svg(pg, s, names, edges, hubs, standalone=True)
        out.append('<div class="mapbox" id="map-%s"><h3 class="plain">%s <a class="small" href="#%s">(actions)</a></h3>%s</div>'
                   % (s.slug, E(s.title), s.slug, derived('<div class="svgwrap">%s</div>' % svg)))
    # Rows left out, badges, erasing.
    items = []
    for r, (how, k) in sorted(mi.group.items()):
        ws = sorted({w.action for w in mi.writers.get(r, [])}, key=mi.order.index)
        what = ("left out of the edges" if how == "positive" else
                "a negated read is never an edge")
        items.append("<li>%s: read in %s position by %d of the %d validator actions (%s); written by %s.</li>"
                     % (pg.sym(r), how, k, mi.n_validator, what, joined([pg.action(n) for n in ws])))
    subs = [r for r in sorted(mi.lm.rows) if mi.lm.rows[r].kind == "sub"]
    era = sorted(mi.reenables)
    compared = []
    for r in sorted(mi.lm.rows):
        rs = mi.readers.get(r, [])
        if rs and all(x.pol == ARG for x in rs):
            ws = sorted({w.action for w in mi.writers.get(r, [])}, key=mi.order.index)
            us = sorted({x.action for x in rs}, key=mi.order.index)
            compared.append("<li>%s is only ever compared, never read as a condition: written by %s, "
                            "compared by %s.</li>" % (pg.sym(r), joined([pg.action(n) for n in ws]),
                                                      joined([pg.action(n) for n in us])))
    out.append(derived(
        "<h3 class=\"plain\">Not drawn</h3><p>Rows read by at least two thirds of the validator "
        "actions (handlers and receive actions):</p><ul>%s</ul>%s"
        "<p>Badges on a box: <span class=\"badge\">once</span> a guard reads negated a row the action "
        "itself writes (it fires at most once per instance of that row); <span class=\"badge\">≥ t</span> "
        "and <span class=\"badge\">≤ t</span> a guard compares <code>now</code> with the deadline "
        "<code>t</code> (<code>∨ …</code>: inside a disjunction).</p>%s%s"
        % ("".join(items),
           "<p>Rows of kind <code>sub</code>, drawn as the sub-protocol's node: %s.</p>"
           % ", ".join(pg.sym(r) for r in subs) if subs else "",
           "<p>No edges:</p><ul>%s</ul>" % "".join(compared) if compared else "",
           "<p>Erasing (an assignment <code>:= false</code> to a row that a guard reads negated) "
           "can re-enable: %s.</p>" % "; ".join("%s → %s (%s)" % (pg.action(s), pg.action(d), pg.sym(r))
                                                 for s, r, d in era) if era else "")))
    return "\n".join(out)


def render_paper(pg, actions):
    mi = pg.mi
    alg = mi.cfg["algorithm"]
    rx = re.compile(r"%s, line (\d+)$" % re.escape(alg))
    rows = [(int(rx.match(ref).group(1)), lab, ref) for lab, ref in mi.labels.items() if rx.match(ref)]
    if not rows:
        fail(LABELS, None, "no label of %s" % alg)
    order = {lab: k for k, lab in enumerate(mi.labels)}
    rows.sort(key=lambda x: (x[0], order[x[1]]))
    line_of = {lab: n for n, lab, _ in rows}
    direct, ranged = {}, {}
    for a in actions:
        for ct in a.cites:
            if ct.last is None:
                direct.setdefault(ct.first, []).append(a.name)
            elif ct.first in line_of and ct.last in line_of:
                direct.setdefault(ct.first, []).append(a.name)
                direct.setdefault(ct.last, []).append(a.name)
                for n, lab, _ in rows:
                    if line_of[ct.first] < n < line_of[ct.last] or (
                            n in (line_of[ct.first], line_of[ct.last]) and lab not in (ct.first, ct.last)):
                        ranged.setdefault(lab, []).append(a.name)
    others = {}
    for c in mi.cmds:
        if c.doc and c.kind != "action":
            for ct in citations(c.doc, mi.labels, mi.lab, mi.path, c.doc_line):
                for lab in (ct.first, ct.last):
                    if lab:
                        others.setdefault(lab, set()).add((c.kind, c.name))
    trs, uncited = [], 0
    for n, lab, ref in rows:
        d = sorted(set(direct.get(lab, [])), key=mi.order.index)
        r = sorted(set(ranged.get(lab, [])) - set(d), key=mi.order.index)
        if not d and not r:
            uncited += 1
        cell = ", ".join(pg.action(x) for x in d)
        if r:
            cell += ("; " if d else "") + "within a cited range: " + ", ".join(pg.action(x) for x in r)
        oth = ", ".join('<a href="#%s"><code>%s</code></a>' % (E(anchor(k, nm)), E(nm))
                        for k, nm in sorted(others.get(lab, ()))
                        if k in ("row", "config", "ghost", "safety", "step", "assumption", "sort", "instance"))
        trs.append('<tr class="%s"><td>%s</td><td><code>%s</code></td><td>%s</td><td>%s</td></tr>'
                   % ("" if (d or r) else "uncited", E(ref), E(lab), cell, oth))
    return derived(
        "<p>The labelled lines of %s in <a href=\"%s\">docs/paper-labels.tsv</a>, in line order, "
        "with the actions whose doc comments cite them. A citation of a range of lines covers "
        "the labels between its ends. %d of %d labels are cited by no action's doc comment, "
        "directly or within a range.</p>"
        "<table class=\"paper\"><tr><th>Reference</th><th>Label</th><th>Actions citing it</th>"
        "<th>Other declarations citing it</th></tr>%s</table>"
        % (E(alg), E(blob(pg.ref, LABELS)), uncited, len(rows), "".join(trs)))


def render_impl(pg, actions):
    mi = pg.mi
    out = []
    trs = []
    for c in mi.cmds:
        if c.kind != "row" or mi.lm.rows[c.name].kind != "msg":
            continue
        senders = sorted({w.action for w in mi.writers.get(c.name, [])}, key=mi.order.index)
        recv = [a for a in actions if a.cls == "receive" and c.name in a.reads_by_kind.get("msg (received)", ())]
        held = sorted({w.row for a in recv for w in a.writes})
        users = sorted({r.action for h in held for r in mi.readers.get(h, []) if r.action not in {a.name for a in recv}},
                       key=mi.order.index)
        trs.append("<tr><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (
            pg.sym(c.name), joined([pg.action(n) for n in senders]),
            joined([pg.action(a.name) for a in recv]), joined([pg.sym(h) for h in held]),
            joined([pg.action(n) for n in users])))
    out.append("<h3 class=\"plain\">Messages</h3><p>Per message type: who sends it, which receive "
               "action takes it in, which row holds it, and which actions read that row.</p>"
               "<table class=\"impl\"><tr><th>Sent row</th><th>Sent by</th><th>Received by</th>"
               "<th>Held in</th><th>Read from there by</th></tr>%s</table>" % "".join(trs))
    lis = []
    for kind in ("rcv", "local"):
        for c in mi.cmds:
            if c.kind == "row" and mi.lm.rows[c.name].kind == kind:
                ws = sorted({w.action for w in mi.writers.get(c.name, [])}, key=mi.order.index)
                lis.append("<li>%s: %s <span class=\"w\">Written by %s.</span></li>"
                           % (pg.sym(c.name), pg.inline(first_sentence(c.doc or ""), mi.path),
                              joined([pg.action(n) for n in ws])))
    out.append("<h3 class=\"plain\">What a validator stores</h3><p>Its held messages "
               "(<code>rcv_</code>) and its local state (<code>local_</code>), each with the first "
               "sentence of its doc comment.</p><ul class=\"store\">%s</ul>" % "".join(lis))
    cls = {}
    for a in actions:
        key = a.cls if a.cls != "handler" else ("rule action" if a.rule == "rule" else "other handler")
        if a.cls == "receive":
            key = "reception" if a.rule == "reception" else "receive action, not a reception"
        cls.setdefault(key, []).append(a.name)
    order = ["rule action", "other handler", "reception", "receive action, not a reception",
             "environment", "sub-protocol step"]
    out.append("<h3 class=\"plain\">Kinds of actions</h3><p>The class is the locality check's; rule "
               "action and reception are the enumerations in <a href=\"%s\">%s</a>.</p><table class=\"impl\">%s</table>"
               % (E(blob(pg.ref, mi.schedule_path)), E(mi.schedule_path),
                  "".join("<tr><th>%s</th><td>%s</td></tr>" % (E(k), ", ".join(pg.action(n) for n in cls[k]))
                          for k in order if k in cls)))
    env = [a for a in actions if a.cls == "environment"]
    out.append("<h3 class=\"plain\">Environment actions</h3><ul>%s</ul>" % "".join(
        "<li>%s: %s <span class=\"w\">Writes %s.</span></li>"
        % (pg.action(a.name), pg.inline(first_sentence(a.cmd.doc or ""), mi.path),
           kind_cell(pg, a.writes_by_kind, WRITE_ORDER)) for a in env))
    ops = {}
    for a in actions:
        for o in a.ops:
            ops.setdefault(o, []).append(a.name)
    if ops:
        out.append("<h3 class=\"plain\">Contract operations</h3><table class=\"impl\"><tr><th>Operation</th>"
                   "<th>Role</th><th>Called by</th></tr>%s</table>" % "".join(
                       "<tr><td><code>%s</code></td><td>%s</td><td>%s</td></tr>"
                       % (E(o), E(L.op_role(o)), ", ".join(pg.action(n) for n in ns))
                       for o, ns in sorted(ops.items())))
    return derived("\n".join(out))


def config_sig(mi, name):
    """(decl, argument sorts, result sort) of a configuration symbol, from
    its declaration: `immutable function vent : vvec → proposer → val` is
    ("function", ["vvec", "proposer"], "val"); a relation's result is None."""
    c = mi.by["config"][name]
    text = L.strip_comments(c.code).strip()
    m = re.match(r"immutable\s+(individual|function|relation)\s+(\S+)(.*)$", text, re.S)
    if not m or m.group(2) != name:
        fail(mi.path, c.header_line, "cannot read the declaration of `%s`" % name)
    decl, rest = m.group(1), flat(m.group(3))
    args = [t for _, t in mi.lm.config[name]]
    if decl == "relation":
        return decl, args, None
    depth, colon = 0, None
    for k, ch in enumerate(rest):
        depth += ch in "([{"
        depth -= ch in ")]}"
        if ch == ":" and depth == 0:
            colon = k
    if colon is None:
        fail(mi.path, c.header_line, "`%s`: no result sort" % name)
    result = re.split(r"→|->", rest[colon + 1:])[-1].strip()
    return decl, args, result


def theory_html(pg, run, log, trace):
    """The configuration's values in the declared signatures: an individual
    as `bot = 0`, a function as one line per argument tuple, a relation as
    its tuples. Every value is checked against the declaration and the
    instantiated sort sizes. The shapes read are the ones the logs show: a
    function of one or two arguments prints a list of flat
    [arguments…, result]; a Bool-valued function, and a relation, print the
    argument tuples that hold, a value for one argument and a flat pair for
    two. Any other shape stops the script."""
    mi = pg.mi
    sizes = {}
    for s, v, lno in run.sorts:
        m = re.fullmatch(r"Fin (\d+)", v)
        if not m:
            fail(log, lno, "trace [%s]: sort %s is instantiated as `%s`, not `Fin n`" % (trace, s, v))
        sizes[s] = int(m.group(1))

    def size(sort, lno, name):
        if sort not in sizes:
            fail(log, lno, "trace [%s], %s: `%s` is not an instantiated sort" % (trace, name, sort))
        return sizes[sort]

    def check_int(v, sort, lno, name):
        if not isinstance(v, int) or isinstance(v, bool) or not 0 <= v < size(sort, lno, name):
            fail(log, lno, "trace [%s], %s: `%r` is not a value of %s (Fin %d)"
                 % (trace, name, v, sort, size(sort, lno, name)))

    def tuples(v, args, lno, name):
        """The argument tuples of a relation (or Bool-valued function)."""
        if not isinstance(v, list):
            fail(log, lno, "trace [%s], %s: expected a list of tuples, found `%r`" % (trace, name, v))
        out = []
        for t in v:
            if len(args) == 1:
                t = [t]
            elif len(args) != 2 or not isinstance(t, list) or len(t) != 2:
                fail(log, lno, "trace [%s], %s: a tuple of %d arguments printed as `%r`, a shape "
                     "this script has not seen in a log" % (trace, name, len(args), t))
            for x, sort in zip(t, args):
                check_int(x, sort, lno, name)
            out.append(tuple(t))
        if len(set(out)) != len(out):
            fail(log, lno, "trace [%s], %s: a tuple printed twice" % (trace, name))
        return sorted(out)

    def domain(args, lno, name):
        dom = [()]
        for sort in args:
            dom = [d + (x,) for d in dom for x in range(size(sort, lno, name))]
        return dom

    lines = []
    for name, text, lno in sorted(run.theory):
        decl, args, result = config_sig(mi, name)
        try:
            v = ast.literal_eval(text)
        except (ValueError, SyntaxError):
            fail(log, lno, "trace [%s]: cannot read the value of %s: `%s`" % (trace, name, text))
        nm = pg.sym(name, code=False)
        if decl == "individual":
            check_int(v, result, lno, name)
            lines.append("%s : %s" % (nm, E(result)))
            lines.append("  %s = %d" % (nm, v))
        elif decl == "relation":
            lines.append("%s %s" % (nm, " ".join("(%s : %s)" % (E(n or "_"), E(t))
                                                 for n, t in mi.lm.config[name])))
            ts = tuples(v, args, lno, name)
            lines += ["  %s %s" % (nm, " ".join(map(str, t))) for t in ts] or ["  (no tuple)"]
        elif result == "Bool":
            lines.append("%s : %s" % (nm, E(" → ".join(args + ["Bool"]))))
            ts = set(tuples(v, args, lno, name))
            lines += ["  %s %s = %s" % (nm, " ".join(map(str, d)), "true" if d in ts else "false")
                      for d in domain(args, lno, name)]
        else:
            if len(args) not in (1, 2):
                fail(log, lno, "trace [%s], %s: a function of %d arguments, a shape this script has "
                     "not seen in a log" % (trace, name, len(args)))
            if not isinstance(v, list):
                fail(log, lno, "trace [%s], %s: a function's value is a list, found `%r`" % (trace, name, v))
            table = {}
            for t in v:
                if not isinstance(t, list) or len(t) != len(args) + 1:
                    fail(log, lno, "trace [%s], %s: expected [%s], found `%r`"
                         % (trace, name, ", ".join(args + [result]), t))
                for x, sort in zip(t, args + [result]):
                    check_int(x, sort, lno, name)
                if tuple(t[:-1]) in table:
                    fail(log, lno, "trace [%s], %s: two values at %r" % (trace, name, t[:-1]))
                table[tuple(t[:-1])] = t[-1]
            dom = domain(args, lno, name)
            if set(table) != set(dom):
                fail(log, lno, "trace [%s], %s: the printed arguments are not the domain %s"
                     % (trace, name, " × ".join(args)))
            lines.append("%s : %s" % (nm, E(" → ".join(args + [result]))))
            lines += ["  %s %s = %d" % (nm, " ".join(map(str, d)), table[d]) for d in dom]
    raw = "\n".join("%s = %s" % (t, v) for t, v, _ in run.theory)
    return ('<pre class="theory">%s</pre><details><summary>as printed in the log</summary>'
            '<pre>%s</pre></details>' % ("\n".join(lines), E(raw)))


def tuple_text(row, t):
    names = [p or "_%d" % k for k, (p, _) in enumerate(row.params)]
    args = ", ".join("%s=%s" % (n, v) for n, v in zip(names, t))
    return "%s ↦ %s" % (args, t[-1]) if row.decl == "function" else args


def render_runs(pg, blocks, logpath):
    mi = pg.mi
    traces = [c for c in mi.cmds if c.kind == "trace"]
    lines = {c.header_line for c in traces}
    for (f, ln), (start, _) in blocks.items():
        if f == mi.path and ln not in lines:
            fail(logpath, start, "a run for %s:%d, where no `sat trace` starts" % (f, ln))
    wit = ", ".join('<a href="%s">%s</a>' % (E(blob(pg.ref, w)), E(w)) for w in mi.cfg["witnesses"])
    wit = " Runs with four validators are theorems elsewhere: %s." % wit if wit else ""
    out = ['<p class="caption">The solver picks a smallest instance (often one validator), so these '
           'runs show that a state is reachable and how each action changes the state, not a '
           'realistic execution.%s Each step '
           'shows the action\'s code beside the change it made. The runs are read from the build '
           'output of the models, published as <a href="%s">%s</a>.</p>'
           % (wit, LOG_NAME, LOG_NAME)]
    for c in traces:
        key = (mi.path, c.header_line)
        if key not in blocks:
            fail(mi.path, c.header_line, "trace [%s] has no run in the build log %s" % (c.name, logpath))
        start, body = blocks[key]
        run = parse_run(logpath, start, body, mi, c.name)
        query = []
        in_assert = False
        for ln in c.code.split("\n")[1:-1] if c.code.count("\n") else []:
            w = ln.strip()
            if not w:
                continue
            # An `assert` may span several lines, indented under it.
            if w.startswith("assert"):
                in_assert = True
                continue
            if in_assert and ln.startswith("    "):
                continue
            in_assert = False
            m = re.fullmatch(r"any (\d+) actions?", w)
            if m:
                # `any N actions`: N steps, each by any action of the model.
                query += [None] * int(m.group(1))
                continue
            if w not in mi.actions:
                fail(mi.path, c.header_line, "trace [%s]: `%s` is not an action" % (c.name, w))
            query.append(w)
        steps = [s[1] for s in run.states[1:]]
        if len(steps) != len(query) or any(q is not None and q != st for q, st in zip(query, steps)):
            fail(logpath, start, "trace [%s]: the run's actions %s are not the query's %s"
                 % (c.name, steps, query))
        vals = [state_values(mi, s, logpath, c.name) for s in run.states]
        theory = theory_html(pg, run, logpath, c.name)
        stepl = []
        for k, (state, cur) in enumerate(zip(run.states, vals)):
            n, act, params, _, lno = state
            full = "".join("<tr><td>%s</td><td>%s</td></tr>" % (
                pg.sym(r, tip=False), E(str(cur[r])) if mi.lm.rows[r].decl == "individual" else
                ("; ".join(E(tuple_text(mi.lm.rows[r], t)) for t in sorted(cur[r])) or "∅"))
                for r in sorted(mi.lm.rows))
            details = ('<details><summary>full state (%s)</summary><table class="st">%s</table></details>'
                       % (log_link(lno), full))
            if k == 0:
                stepl.append('<li class="step" id="run-%s-%d"><div class="sh">State 0: the initial '
                             'state</div>%s</li>' % (E(c.name), k, details))
                continue
            a = mi.actions.get(act)
            if a is None:
                fail(logpath, lno, "trace [%s], state %d: unknown action `%s`" % (c.name, k, act))
            declared = [p for p, _ in a.params]
            if set(params) != set(declared):
                fail(logpath, lno, "trace [%s], state %d: parameters %s, but `%s` has %s"
                     % (c.name, k, sorted(params), act, declared))
            head = "State %d, via %s" % (k, pg.action(act))
            plist = "".join("<li><code>%s : %s = %s</code></li>" % (E(p), E(t), E(params[p]))
                            for p, t in a.params)
            prev = vals[k - 1]
            changed = [r for r in mi.lm.rows if cur[r] != prev[r]]
            allowed = {w.row for w in a.writes}
            bad = [r for r in changed if r not in allowed]
            if bad:
                fail(logpath, lno, "trace [%s], state %d: `%s` changes %s, which it does not write"
                     % (c.name, k, act, ", ".join(bad)))
            items = []
            for r in sorted(changed):
                row = mi.lm.rows[r]
                if row.decl == "individual":
                    items.append("<li>%s: %s → %s</li>" % (pg.sym(r), prev[r], cur[r]))
                    continue
                add = sorted(cur[r] - prev[r])
                rem = sorted(prev[r] - cur[r])
                bits = []
                if add:
                    bits.append("added " + "; ".join("<code>%s</code>" % E(tuple_text(row, t)) for t in add))
                if rem:
                    bits.append("removed " + "; ".join("<code>%s</code>" % E(tuple_text(row, t)) for t in rem))
                items.append("<li>%s: %s</li>" % (pg.sym(r), ", ".join(bits)))
            diff = ("<ul class=\"diff\">%s</ul>" % "".join(items) if items
                    else '<p><span class="none">no change</span></p>')
            code = ('<pre class="lean">%s</pre>' % pg.highlight(a.cmd.code, tips=False))
            stepl.append(
                '<li class="step" id="run-%s-%d"><div class="sh">%s</div><div class="stepgrid">'
                '<div class="quoted stepcode"><span class="tag q">source</span>%s<div class="srcline">%s</div></div>'
                '<div class="derived stepdiff"><span class="tag d">derived</span><p>Parameters:</p>'
                '<ul class="params">%s</ul><p>Changed:</p>%s%s</div></div></li>'
                % (E(c.name), k, head, code, pg.src_link(a.cmd.header_line, a.cmd.end_line),
                   plist, diff, details))
        inst = ", ".join("<code>%s = %s</code>" % (E(s), E(v)) for s, v, _ in run.sorts)
        comment = "<p class=\"cmt\">%s</p>" % pg.inline(flat(c.comment), mi.path) if c.comment else ""
        out.append('<section class="card run" id="%s"><h3 class="ch"><code>sat trace [%s]</code></h3>%s%s'
                   % (E(anchor("trace", c.name)), E(c.name),
                      quoted(comment + pg.code(c.code), pg.src_link(c.header_line, c.end_line)),
                      quoted("<p>The run the solver found (%d step%s). Instantiation: %s.</p>"
                             % (len(run.states) - 1, "" if len(run.states) == 2 else "s", inst),
                             log_link(start, "build log, line %d" % start))))
        out.append(derived("<details><summary>the configuration's values (the solver's, in the "
                           "declared signatures, checked against them)</summary>%s</details>"
                           "<p>Each step: the action's code, and beside it its parameters with their "
                           "sorts and the difference to the previous state. Every changed row is one "
                           "the action writes (checked).</p>" % theory)
                   + '<ol class="steps" start="0">%s</ol></section>' % "".join(stepl))
    return "\n".join(out)


# ---------------------------------------------------------------------------
# Page shell, index, CSS, JS
# ---------------------------------------------------------------------------

def page_html(title, toc, body):
    nav = []
    for level, aid, t in toc:
        nav.append('<li class="l%d"><a href="#%s">%s</a></li>' % (level, E(aid), E(t)))
    return ('<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width, initial-scale=1">'
            '<title>%s</title><link rel="stylesheet" href="explorer.css">'
            '<script src="explorer.js" defer></script></head>\n<body>'
            '<nav class="toc" aria-label="Contents"><p><a href="#top">Top</a></p><ul>%s</ul></nav>'
            '<main>\n%s\n</main></body></html>\n' % (E(title), "".join(nav), body))


def render_index(models, ref):
    lis = "".join('<li><a href="%s">%s</a>: the model in <a href="%s"><code>%s</code></a>, '
                  '%d actions over %d state rows.</li>'
                  % (m.cfg["page"], E(m.cfg["title"]), E(blob(ref, m.path)), E(m.path),
                     len(m.actions), len(m.lm.rows)) for m in models)
    body = ('<header id="top"><p class="crumbs"><a href="../index.html">The guide</a></p>'
            "<h1>Model explorer</h1></header>"
            "<p>These pages present the Veil models of the development for reading. They are "
            "generated from the model files at revision <code>%s</code> by "
            "<a href=\"%s\"><code>scripts/explorer.py</code></a> when the guide is built; the Lean "
            "text stays the source of truth. Everything on them is either quoted from the source "
            "or derived from it syntactically, and marked as such.</p>"
            "<p>Each page has a card per declaration of the model file: the declaration and its "
            "doc comment as written, then what the script derives about it (for a state row, "
            "which actions write and read it and which properties mention it; for an action, what "
            "it reads and writes, what can enable it and what it can enable, the paper lines it "
            "cites).</p>"
            "<h2>The models</h2><ul>%s</ul>"
            "<h2>Where to start</h2><ul>"
            "<li><strong>What a property means:</strong> a model page's Properties, then the cards "
            "of the symbols a property uses.</li>"
            "<li><strong>The model and the paper:</strong> a model page's Paper lines (the two "
            "consensus models; the paper has no algorithm for the gate and the glue).</li>"
            "<li><strong>The model and an implementation:</strong> a model page's Messages and "
            "storage.</li></ul>"
            % (E(ref), E(blob(ref, "scripts/explorer.py")), lis))
    return page_html("Model explorer", [], body).replace(
        '<nav class="toc" aria-label="Contents"><p><a href="#top">Top</a></p><ul></ul></nav>', "")


CSS = """/* Model explorer: generated by scripts/explorer.py. Palette and fonts follow
 * the guide (docs/guide/theme.css); system font stacks only. */
:root {
  --text: #1c1e21; --muted: #57606a; --line: #d0d7de; --bg-code: #f6f8fa;
  --link: #0b57d0; --kw: #6f42c1; --const: #0550ae; --sel: #dbeafe;
  --quoted: #8c959f; --derived: #9a6700; --derived-bg: #fffbeb;
  --sans: "Helvetica Neue", "Segoe UI", "Roboto", Arial, sans-serif;
  --mono: ui-monospace, "SFMono-Regular", "DejaVu Sans Mono", Menlo, Consolas, monospace;
}
* { box-sizing: border-box; }
body { margin: 0; color: var(--text); font-family: var(--sans); font-size: 16px; line-height: 1.5; }
main { max-width: 1060px; margin: 0 auto; padding: 1rem 1.5rem 4rem; }
@media (min-width: 1200px) { main { margin-left: 260px; } }
nav.toc { font-size: 0.85rem; }
@media (min-width: 1200px) {
  nav.toc { position: fixed; top: 0; left: 0; bottom: 0; width: 240px; overflow-y: auto;
            padding: 1rem; border-right: 1px solid var(--line); background: #fbfbfc; }
}
@media (max-width: 1199px) { nav.toc { padding: 0.5rem 1.5rem; border-bottom: 1px solid var(--line); } }
nav.toc ul { list-style: none; padding: 0; margin: 0; }
nav.toc li.l3 { padding-left: 0.9rem; }
nav.toc li.l4 { padding-left: 1.8rem; font-size: 0.8rem; }
a { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; }
h1 { font-size: 1.8rem; margin: 0.4rem 0; }
h2 { font-size: 1.45rem; margin-top: 2.5rem; border-bottom: 1px solid var(--line); padding-bottom: 0.2rem; }
h2.plain { border: 0; margin-top: 0.5rem; font-size: 1.1rem; }
h3 { font-size: 1.15rem; margin-top: 1.8rem; }
h3.plain { margin-top: 0.6rem; }
h4 { font-size: 1.05rem; margin: 1.4rem 0 0.4rem; }
h5 { font-size: 0.9rem; margin: 0.8rem 0 0.2rem; color: var(--muted); }
.ch { margin-top: 0; }
code, pre { font-family: var(--mono); font-size: 0.88em; }
pre.lean { background: var(--bg-code); border-left: 3px solid var(--line); padding: 0.55rem 0.8rem;
           border-radius: 3px; overflow-x: auto; margin: 0.4rem 0; line-height: 1.4; }
pre.lean .kw { color: var(--kw); font-weight: 600; }
pre.lean .com { color: var(--muted); }
pre.lean .doc { color: #3a6d99; }
pre.lean .num, pre.lean .str { color: var(--const); }
pre.lean a.sym { color: var(--const); }
pre.lean a.sym.row { color: #0b57d0; }
pre.lean a.sym.ghost { color: #8250df; }
pre.lean a.sym.sort, pre.lean a.sym.instance { color: #24292f; }
.crumbs, .meta { color: var(--muted); font-size: 0.9rem; margin: 0.2rem 0; }
.legend, .start { border: 1px solid var(--line); border-radius: 4px; padding: 0.4rem 0.9rem; margin: 0.8rem 0; }
.legend p { margin: 0.4rem 0; }
.tag { display: inline-block; font-size: 0.7rem; font-family: var(--sans); text-transform: uppercase;
       letter-spacing: 0.04em; padding: 0 0.35rem; border-radius: 3px; margin-right: 0.4rem;
       vertical-align: 1px; }
.tag.q { color: #fff; background: var(--quoted); }
.tag.d { color: #fff; background: var(--derived); }
.quoted { border-left: 3px solid var(--quoted); padding: 0.2rem 0 0.2rem 0.7rem; margin: 0.5rem 0; }
.derived { border-left: 3px solid var(--derived); background: var(--derived-bg);
           padding: 0.3rem 0.7rem; margin: 0.5rem 0; border-radius: 0 3px 3px 0; }
.quoted > .tag, .derived > .tag { float: right; margin: 0.2rem 0 0.2rem 0.5rem; }
.srcline { font-size: 0.8rem; color: var(--muted); }
a.src { font-size: 0.8rem; }
.docc p { margin: 0.35rem 0; }
.card { border: 1px solid var(--line); border-radius: 5px; padding: 0.6rem 0.9rem; margin: 1rem 0;
        scroll-margin-top: 0.8rem; }
.card.small { padding: 0.3rem 0.9rem; }
.card:target, .step:target { outline: 3px solid #f2cc60; background: #fffdf2; }
.cls { font-size: 0.75rem; font-weight: normal; color: var(--muted); border: 1px solid var(--line);
       border-radius: 3px; padding: 0 0.3rem; vertical-align: 2px; font-family: var(--sans); }
.badge { font-size: 0.75rem; font-weight: normal; color: var(--derived); border: 1px solid #e3c77a;
         border-radius: 3px; padding: 0 0.3rem; font-family: var(--mono); }
.none { color: var(--muted); font-style: italic; }
.note, .caption { color: var(--muted); font-size: 0.9rem; }
.ctx { font-size: 0.8rem; color: var(--muted); }
.occ { margin: 0.3rem 0 0.6rem; }
.tags { font-size: 0.8rem; }
.pol { display: inline-block; border-radius: 3px; padding: 0 0.35rem; margin-right: 0.3rem; background: #eaeef2; }
.pol.p-positive { background: #dafbe1; }
.pol.p-negated { background: #ffebe9; }
.pol.p-compared { background: #ddf4ff; }
ul.wl { padding-left: 1.1rem; }
ul.wl > li { margin: 0.5rem 0; }
details > summary { cursor: pointer; font-size: 0.85rem; color: var(--muted); }
table { border-collapse: collapse; margin: 0.5rem 0; font-size: 0.9rem; }
th, td { border: 1px solid var(--line); padding: 0.25rem 0.5rem; vertical-align: top; text-align: left; }
table.facts th { background: #f6f8fa; white-space: nowrap; font-weight: 600; }
table.facts { width: 100%; }
tr.uncited td { background: #fff8f0; }
dl.uses { display: grid; grid-template-columns: max-content 1fr; gap: 0.15rem 0.8rem; margin: 0.3rem 0; }
dl.uses dt { color: var(--muted); }
dl.uses dd { margin: 0; }
.k { color: var(--muted); }
.w { color: var(--muted); font-size: 0.9em; }
.svgwrap { overflow-x: auto; background: #fff; }
svg.map { max-width: 100%; height: auto; display: block; margin: 0.4rem auto; }
svg.map a.node:hover rect, svg.map a.node:focus rect { stroke: var(--link); stroke-width: 2; }
ol.steps { padding-left: 1.4rem; }
li.step { margin: 0.4rem 0; padding: 0.1rem 0.3rem; }
li.step .stepgrid { display: grid; grid-template-columns: minmax(0, 1fr); gap: 0.6rem; margin: 0.3rem 0 0.8rem; }
@media (min-width: 900px) { li.step .stepgrid { grid-template-columns: minmax(0, 1.15fr) minmax(0, 1fr); } }
li.step .stepgrid > div { margin: 0; }
li.step .stepcode pre.lean { overflow-x: auto; font-size: 0.78rem; }
ul.params { margin: 0.2rem 0 0.4rem; padding-left: 1.2rem; }
pre.theory { font-size: 0.8rem; }
table.ptab td:first-child { white-space: nowrap; }
p.summary { font-weight: 600; }
span.via { color: var(--muted); }
.sh { font-weight: 600; }
ul.diff { margin: 0.2rem 0; }
table.st td { font-family: var(--mono); font-size: 0.8rem; }
.hl { background: var(--sel); outline: 1px solid #93c5fd; }
.filter input { font: inherit; padding: 0.15rem 0.4rem; width: 16rem; }
.small { font-size: 0.8rem; font-weight: normal; }
@media print { nav.toc, .filter { display: none; } main { margin: 0; max-width: none; }
  details { display: block; } .card { break-inside: avoid; } }
"""

JS = """// Model explorer: optional enhancements, generated by scripts/explorer.py.
// Every page is complete without this file.
(function () {
  'use strict';
  // Hovering or focusing a linked name highlights its other occurrences.
  function mark(key, on) {
    var els = document.querySelectorAll('a.sym[href="' + key + '"], a.act[href="' + key + '"]');
    for (var i = 0; i < els.length; i++) { els[i].classList.toggle('hl', on); }
  }
  ['mouseover', 'focusin'].forEach(function (ev) {
    document.addEventListener(ev, function (e) {
      var t = e.target.closest && e.target.closest('a.sym, a.act');
      if (t) { mark(t.getAttribute('href'), true); }
    });
  });
  ['mouseout', 'focusout'].forEach(function (ev) {
    document.addEventListener(ev, function (e) {
      var t = e.target.closest && e.target.closest('a.sym, a.act');
      if (t) { mark(t.getAttribute('href'), false); }
    });
  });
  // A text filter over the action cards.
  var box = document.getElementById('act-filter');
  if (box) {
    box.parentNode.parentNode.hidden = false;
    box.addEventListener('input', function () {
      var q = box.value.toLowerCase();
      var cards = document.querySelectorAll('section.card.action');
      for (var i = 0; i < cards.length; i++) {
        var c = cards[i];
        c.hidden = q !== '' && c.textContent.toLowerCase().indexOf(q) < 0;
      }
    });
  }
  // In a run, n and p move to the next and previous step.
  document.addEventListener('keydown', function (e) {
    if (e.target.tagName === 'INPUT' || e.altKey || e.ctrlKey || e.metaKey) { return; }
    if (e.key !== 'n' && e.key !== 'p') { return; }
    var m = /^#run-(.+)-(\\d+)$/.exec(location.hash);
    if (!m) { return; }
    var k = parseInt(m[2], 10) + (e.key === 'n' ? 1 : -1);
    var next = document.getElementById('run-' + m[1] + '-' + k);
    if (next) { location.hash = next.id; }
  });
})();
"""


# ---------------------------------------------------------------------------
# Checks over the written pages
# ---------------------------------------------------------------------------

def ids_and_hrefs(text):
    return re.findall(r'\sid="([^"]*)"', text), re.findall(r'\shref="([^"]*)"', text)


def check_pages(out):
    """Unique ids per page; every in-page and cross-page link resolves."""
    pages = {}
    for f in sorted(os.listdir(out)):
        if f.endswith(".html"):
            with open(os.path.join(out, f), encoding="utf-8") as fh:
                pages[f] = fh.read()
    ids = {}
    for f, text in pages.items():
        found, _ = ids_and_hrefs(text)
        seen = set()
        for i in found:
            if i in seen:
                fail(os.path.join(out, f), None, "duplicate id `%s`" % html.unescape(i))
            seen.add(i)
        ids[f] = {html.unescape(i) for i in seen}
    for f, text in pages.items():
        for h in ids_and_hrefs(text)[1]:
            h = html.unescape(h)
            if re.match(r"[a-z]+:", h) or h.startswith("../"):
                continue
            p, _, frag = h.partition("#")
            target = p or f
            if not target.endswith(".html"):
                if not os.path.isfile(os.path.join(out, target)):
                    fail(os.path.join(out, f), None, "link `%s` names a file that does not exist" % h)
                continue
            if target not in ids:
                fail(os.path.join(out, f), None, "link `%s` names a page that does not exist" % h)
            if frag and frag not in ids[target]:
                fail(os.path.join(out, f), None, "link `%s` names an id that does not exist" % h)


def check_site(site):
    """Every link into explorer/ from an HTML file under SITE, and every
    relative link of the explorer's pages, resolves to a file and an id."""
    site = os.path.abspath(site)
    cache = {}

    def ids_of(path):
        if path not in cache:
            with open(path, encoding="utf-8") as fh:
                cache[path] = {html.unescape(i) for i in ids_and_hrefs(fh.read())[0]}
        return cache[path]

    n = 0
    for d, _, fs in os.walk(site):
        for f in sorted(fs):
            if not f.endswith(".html"):
                continue
            path = os.path.join(d, f)
            rel = os.path.relpath(path, site).replace(os.sep, "/")
            with open(path, encoding="utf-8") as fh:
                text = fh.read()
            bm = re.search(r'<base\s+href="([^"]*)"', text)
            base = posixpath.join(posixpath.dirname(rel), html.unescape(bm.group(1)) if bm else "")
            in_explorer = rel.startswith("explorer/")
            for h in ids_and_hrefs(text)[1]:
                h = html.unescape(h)
                if re.match(r"[a-z][a-z0-9+.-]*:", h) or h.startswith("//"):
                    continue
                p, _, frag = h.partition("#")
                p = p.split("?", 1)[0]
                if not p and not bm:
                    resolved = rel
                else:
                    resolved = posixpath.normpath(posixpath.join(base, p)) if p else posixpath.normpath(base)
                if not (resolved.startswith("explorer/") or in_explorer):
                    continue
                if resolved.startswith(".."):
                    fail(path, None, "link `%s` leaves the site" % h)
                target = os.path.join(site, resolved)
                if os.path.isdir(target):
                    target = os.path.join(target, "index.html")
                if not os.path.isfile(target):
                    fail(path, None, "link `%s` names %s, which does not exist" % (h, resolved))
                if frag and target.endswith(".html") and resolved.startswith("explorer/") and frag not in ids_of(target):
                    fail(path, None, "link `%s`: %s has no id `%s`" % (h, resolved, frag))
                n += 1
    return n


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv):
    ap = argparse.ArgumentParser(description="Generate the model explorer (static HTML).")
    ap.add_argument("--out", required=True, help="output directory")
    ap.add_argument("--ref", required=True, help="git revision for the source links")
    ap.add_argument("--log", required=True, help="build log with the models' trace output")
    ap.add_argument("--check-site", metavar="SITEDIR", help="check every link into the explorer")
    ap.add_argument("--svg", metavar="DIR", help="also write each map as a standalone SVG file")
    ap.add_argument("--root", help="read the sources from this tree (tests; default: the repository)")
    args = ap.parse_args(argv[1:])
    if args.root:
        global ROOT
        ROOT = os.path.abspath(args.root)
    try:
        labels = read_labels()
        blocks = read_log(args.log)
        models = [ModelInfo(cfg, labels) for cfg in MODELS]
        os.makedirs(args.out, exist_ok=True)
        stats = []
        publish_log(args.log, args.out)
        for mi in models:
            text, pg = render_model(mi, args.ref, blocks, args.log)
            with open(os.path.join(args.out, mi.cfg["page"]), "w", encoding="utf-8") as fh:
                fh.write(text)
            if args.svg:
                os.makedirs(args.svg, exist_ok=True)
                for name, svg in sorted(pg.svgs.items()):
                    with open(os.path.join(args.svg, "%s-%s.svg" % (mi.cfg["key"], name)), "w",
                              encoding="utf-8") as fh:
                        fh.write(svg)
            traces = [c for c in mi.cmds if c.kind == "trace"]
            steps = sum(len(parse_run(args.log, *blocks[(mi.path, c.header_line)], mi, c.name).states) - 1
                        for c in traces)
            stats.append("%s: %d actions, %d rows, %d safety properties, %d traces with %d steps"
                         % (mi.cfg["key"], len(mi.actions), len(mi.lm.rows), len(mi.by["safety"]),
                            len(traces), steps))
        with open(os.path.join(args.out, "index.html"), "w", encoding="utf-8") as fh:
            fh.write(render_index(models, args.ref))
        with open(os.path.join(args.out, "explorer.css"), "w", encoding="utf-8") as fh:
            fh.write(CSS)
        with open(os.path.join(args.out, "explorer.js"), "w", encoding="utf-8") as fh:
            fh.write(JS)
        check_pages(args.out)
        for s in stats:
            sys.stderr.write("explorer: %s\n" % s)
        if args.check_site:
            n = check_site(args.check_site)
            sys.stderr.write("explorer: %d links into or inside the explorer resolve\n" % n)
    except Fail as e:
        sys.stderr.write("explorer: error: %s\n" % e)
        return 1
    sys.stderr.write("explorer: pages written to %s\n" % args.out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
