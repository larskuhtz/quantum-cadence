#!/usr/bin/env python3
"""Locality checker for the Quantum Cadence Veil models.

    scripts/locality.py FILE.lean            check; exit 1 on any finding
    scripts/locality.py FILE.lean --table    also print the audit table (Markdown)

What it checks. The locality rules of docs/Design.md §3.2 (L1-L6), the state
kinds of §3.1, and the monotonicity of sent rows, syntactically, over the one
`veil module ... end` block of FILE. Every mutable state component's kind is
in its name (§3.1); every index position is fixed (owner first, then sender);
every action is of exactly one class:

  * a handler of a validator: its first parameter is the acting validator
    (the actor), and it carries `require ¬ is_byz <actor>`;
  * a receive action `recv_<type> i s ...` (recipient first, then the sender,
    or the proposer for a proposer-indexed message, rule L6);
  * an environment action, or the sub-protocol's internal step: named in the
    tables ENV_ACTIONS and SUBPROTOCOL_ACTIONS below. A model cannot add to
    these lists; only this script can.

Findings are printed as `FILE:LINE: [TAG] where: message`. Tags: KIND (state
kinds, §3.1), CLASS (action not classifiable), L1-L6 (§3.2), MONO (a sent row
set to anything but `true`), PARSE (a construct the checker does not
understand).

Fail closed. "Passes" means: every statement of every action was parsed into
one of the forms below, and every identifier in it was resolved to a binder,
a parameter, a declared state component, configuration, a ghost relation, a
contract operation or a name in the small whitelist of this script. A
statement, command or identifier the checker does not understand is a PARSE
finding naming the action and the text; nothing is skipped silently.

Statement forms understood inside `action` and `after_init` bodies:
`require e`, `assume e`, `assert e`; `row a1 ... an := e` (single-tuple, or
bulk with single-capital-letter indices, or `:= *`); `let x := e`,
`let x ← pick T`, `let x :| e`; `if [x :|] c then` (indented block)
[`else` (indented block) | `else if ...`]; `pure ()`. Statements are split by
indentation and by `;`. Procedure calls, `procedure` declarations, `←` inside
an expression, `match`, `do`, `have`, `by` are PARSE findings.

Where §3.2 leaves a choice, the checker takes the stricter reading:

  * `is_byz` appears only as a top-level conjunct `¬ is_byz <actor>` of an
    unconditional `require`, or in the reception guard. Any other use reads
    a validator's fault status, which no validator knows: L3 if positive,
    L1 if negated, L4 in an environment action.
  * The reception guard is a whole `require` of exactly the form
    `is_byz s ∨ msg_<type> s a…` (no further conjuncts), with plain names as
    arguments, and the row written records exactly the received content:
    `rcv_<type> i s a…`. A receive action also requires `¬ is_byz i`.
  * `env_*` rows with indices are owned by their first index: a handler
    reads `env_timer i …` of its actor only. `now` is global.
  * A sub-protocol state (`fb_st`; in the glue `os` and `sc_state s`, one
    per slot) is read only as the state argument of an operation of its own
    contract, and `fb_st := n` (`os := n`, `sc_state s := n`) needs `n`
    bound by an unconditional `require` conjunct or a `let n :| …` conjunct
    that is exactly an input of that contract at `<actor>` on that state
    (`fb.input/stop fb_st <actor> … n`, `orch.complete os <actor> … n`,
    `sc.participate (sc_state s) <actor> n`, …); in the sub-protocol's own
    internal step, its contract's `step` on that state. Contract fields
    other than the operations (e.g. `fb.reachable`) are unresolved names in
    an action: a guard does not restate a contract property.
  * An observation of a contract is read at the actor's index only, except
    the observations without a validator index that CONTRACTS lists as
    global: `sc.deadline_passed (sc_state s)`, that the slot's deadline has
    passed, is a reading of the clock, which every validator has, as `now`
    is global.
  * A receive action and an environment action write no `aux_*` row (L2
    and L4 list what they write, and `aux_*` is not in the lists).

What it does not see (trust it only this far):

  * It trusts names and positions. A row named `local_x i ...` is taken to be
    owned by its first index; the checker verifies that index's declared sort
    is the validator sort (the first argument of the `ByzNodeSet` instance),
    but not what the row means. A model that stores another validator's state
    in a correctly named row of its own passes.
  * It does not check `safety`, `invariant`, `step_property`, `assumption` or
    any command other than declarations, ghost relations, `after_init` and
    actions: properties are not actions and may read anything.
  * It checks ghost relations only when an action uses them, and then with
    their first parameter as the owner. A ghost relation used only in
    properties is not checked.
  * It does not check the contract instance: that `fb.decided st i y` depends
    only on `i`'s part of the sub-protocol is an obligation on the instance
    (as in the Cadence project's Locality.md §5), not on the consumer.
  * Pure functions of their arguments (immutables, the `ByzNodeSet` and order
    instances, a contract's pure fields such as `ent`) are configuration; the
    checker does not look inside them.
  * Which messages are point-to-point is not in the naming convention. Only
    the proposer-indexed messages of L6_SENDER (`msg_chunk p r v`, recipient
    second) get a recipient check in their reception guard.
  * It parses a subset of Lean's expression syntax: binders `∀ ∃ ∃! fun λ`
    (scope to the end of the enclosing bracket group), application by
    juxtaposition of atoms, and operators. Its scoping is that subset's, not
    Lean's elaborator's; a construct outside the subset is a PARSE finding.
  * It does not run Lean. A file it accepts may still fail to compile.
"""

import re
import sys
from collections import namedtuple

# ---------------------------------------------------------------------------
# Configuration tables. These are the only places where model-specific names
# live; a model cannot extend them.
# ---------------------------------------------------------------------------

#: Environment actions (L4): read nothing of any validator, write only
#: environment rows. `crash i` may in addition set `rcv_* i ...` to `false`.
ENV_ACTIONS = {"tick", "expire_timer", "crash"}
#: The action allowed the crash exception of L4 (§3.4).
CRASH_ACTION = "crash"
#: The sub-protocols' internal steps (Design §4.1), each with the state
#: component it moves: it reads that state only through its contract's
#: `step`, and writes only that state. `orch_step` and `sc_step` are the
#: glue's (FixedSchedule.md §2.3).
SUBPROTOCOL_STEPS = {"fb_step": "fb_st", "orch_step": "os", "sc_step": "sc_state"}
SUBPROTOCOL_ACTIONS = set(SUBPROTOCOL_STEPS)
#: The sub-protocol state components (§3.1), each with the contract class
#: whose operations alone read and write it. `fb_st` and `os` are
#: individuals; `sc_state` is a function of the slot, one instance per slot.
SUBPROTOCOL_STATES = {"fb_st": "FallbackConsensusSafety",
                      "os": "OrchestratorSafety",
                      "sc_state": "SlotConsensusSafety"}
#: The sub-protocol state of the two consensus models (the model explorer
#: reads this name).
SUBPROTOCOL_STATE = "fb_st"
#: Proposer-indexed messages (L6): row name -> the immutable function that
#: maps the proposer index to its sender. The recipient is the second index.
L6_SENDER = {"msg_chunk": "pnode"}
#: A receive action of these message types records into this row instead of
#: `rcv_<type>`. Empty: every receipt row is `rcv_<type>`.
RECV_TARGET_OVERRIDE = {}

#: Contract operations by role, per contract class. A state operation's
#: first argument must be the sub-protocol state of its class and, unless it
#: is a global observation, its second the validator index it is performed
#: at; an input's last argument is the successor state. Pure fields are
#: functions of their arguments (configuration). These tables must match
#: QuantumCadence/Interfaces.lean (FallbackConsensusSafety) and
#: QuantumCadence/SlotInterfaces.lean (OrchestratorSafety,
#: SlotConsensusSafety).
CONTRACTS = {
    "FallbackConsensusSafety": {
        "inputs": {"input", "stop"},
        "observations": {"decided", "hasInput", "stopped"},
        "global": set(),
        "step": {"step"},
        "pure": {"ent", "allsafe"},
    },
    "OrchestratorSafety": {
        "inputs": {"complete"},
        "observations": {"opened", "completed"},
        "global": set(),
        "step": {"step"},
        "pure": {"start_time"},
    },
    "SlotConsensusSafety": {
        "inputs": {"participate", "propose", "decline"},
        "observations": {"finalized", "halted", "participating", "declined", "proposed"},
        "global": {"deadline_passed"},
        "step": {"step"},
        "pure": set(),
    },
}
#: The fallback consensus's roles, by their old names (the model explorer
#: reads them; the two consensus models use this contract only).
CONTRACT_INPUTS = CONTRACTS["FallbackConsensusSafety"]["inputs"]
CONTRACT_OBSERVATIONS = CONTRACTS["FallbackConsensusSafety"]["observations"]
CONTRACT_STEP = CONTRACTS["FallbackConsensusSafety"]["step"]
CONTRACT_PURE = CONTRACTS["FallbackConsensusSafety"]["pure"]
#: Every input and every step field, over all contracts (for the table).
ALL_INPUTS = set().union(*(c["inputs"] for c in CONTRACTS.values()))
ALL_STEPS = set().union(*(c["step"] for c in CONTRACTS.values()))


def op_class(model, opname):
    """The contract class of an operation `inst.field`, or None."""
    inst = opname.split(".", 1)[0]
    cls = model.instances.get(inst, (None,))[0]
    return cls if cls in CONTRACTS else None


def op_roles(model, opname):
    """The role table of an operation's contract (empty if none)."""
    return CONTRACTS.get(op_class(model, opname), {})

#: Classes whose instances are pure configuration (quorum predicates, orders).
UTILITY_CLASSES = {"ByzNodeSet", "ByzNodeSetCounting", "TotalOrder",
                   "TotalOrderWithMinimum", "Cadence.ByzNodeSetCounting",
                   "QuantumCadence.ByzNodeSetCounting"}
#: Names an `open ByzNodeSet` brings into scope that the models use bare.
#: (The quorum predicates are written `nset.supermajority q` etc.)
OPEN_NAMES = {"ByzNodeSet": {"is_byz"}}
#: The Byzantine-status predicate (L1, L3).
BYZ_NAMES = {"is_byz", "nset.is_byz"}
#: Constants and builtin sorts that resolve to nothing stateful.
WHITELIST = {"true", "false", "True", "False", "Bool", "Prop", "Nat"}

# Top-level commands inside the module that are not checked (not actions).
IGNORED_COMMANDS = {"safety", "invariant", "step_property", "trusted",
                    "assumption", "sat", "unsat", "set_option", "attribute",
                    "open"}
BINDERS = {"∀", "∃", "∃!", "fun", "λ"}
KEYWORDS = {"if", "then", "else", "let", "pick", "require", "assume", "assert",
            "pure"} | BINDERS
UNSUPPORTED = {"match", "with", "do", "have", "show", "by", "return",
               "procedure", "while", "for", "calc"}

# ---------------------------------------------------------------------------
# Lexing
# ---------------------------------------------------------------------------

Tok = namedtuple("Tok", "kind text line")   # kind: id num op open close
OPEN, CLOSE = "([{⟨", ")]}⟩"
MULTI_OPS = sorted([":=", ":|", "=>", "->", "<-", "==", "!=", "&&", "||",
                    "<=", ">=", "<|", "|>", "::", "∃!"], key=len, reverse=True)


def strip_comments(text):
    """Blank out `--` and (nested) `/- -/` comments, keeping line structure."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth > 0:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _id_start(c):
    return (c.isalpha() or c == "_") and c not in "λ"


def _id_cont(c):
    return c.isalnum() or c in "_'!?" or "₀" <= c <= "₉"


def tokenize(text, line):
    toks, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
        elif c.isspace():
            i += 1
        elif _id_start(c):
            j = i + 1
            while j < n and (_id_cont(text[j]) or
                             (text[j] == "." and j + 1 < n and _id_start(text[j + 1]))):
                j += 1
            toks.append(Tok("id", text[i:j], line))
            i = j
        elif c.isdigit():
            j = i
            while j < n and text[j].isdigit():
                j += 1
            toks.append(Tok("num", text[i:j], line))
            i = j
        elif c in OPEN:
            toks.append(Tok("open", c, line))
            i += 1
        elif c in CLOSE:
            toks.append(Tok("close", c, line))
            i += 1
        else:
            for op in MULTI_OPS:
                if text.startswith(op, i):
                    toks.append(Tok("op", op, line))
                    i += len(op)
                    break
            else:
                toks.append(Tok("op", c, line))
                i += 1
    return toks


def is_atom(t):
    """An application argument or head: identifier, numeral, closing bracket."""
    return (t.kind == "id" and t.text not in KEYWORDS) or t.kind in ("num", "close")


def split_top(toks, sep):
    """Split a token list at depth-0 tokens whose text is `sep`."""
    parts, cur, depth = [], [], 0
    for t in toks:
        if t.kind == "open":
            depth += 1
        elif t.kind == "close":
            depth -= 1
        if depth == 0 and t.kind == "op" and t.text == sep:
            parts.append(cur)
            cur = []
        else:
            cur.append(t)
    parts.append(cur)
    return parts


def strip_parens(toks):
    while len(toks) >= 2 and toks[0].text == "(" and toks[-1].text == ")":
        depth = 0
        for k, t in enumerate(toks):
            depth += t.kind == "open"
            depth -= t.kind == "close"
            if depth == 0 and k < len(toks) - 1:
                return toks
        toks = toks[1:-1]
    return toks


def text_of(toks):
    s = " ".join(t.text for t in toks)
    return re.sub(r"([(⟨\[]) ", r"\1", re.sub(r" ([)⟩\],])", r"\1", s))


def atoms(toks, k):
    """The application arguments following position k: atoms and bracket
    groups at the same depth. Returns (list of token lists, next index)."""
    args = []
    while k < len(toks):
        t = toks[k]
        if t.kind in ("id", "num") and t.text not in KEYWORDS:
            args.append([t])
            k += 1
        elif t.kind == "open":
            depth, j = 0, k
            while j < len(toks):
                depth += toks[j].kind == "open"
                depth -= toks[j].kind == "close"
                j += 1
                if depth == 0:
                    break
            args.append(toks[k:j])
            k = j
        else:
            break
    return args, k


# ---------------------------------------------------------------------------
# The model: declarations
# ---------------------------------------------------------------------------

Row = namedtuple("Row", "name kind decl params line")        # mutable state
Finding = namedtuple("Finding", "line tag where msg")
KIND_OF_PREFIX = [("msg_", "msg"), ("rcv_", "rcv"), ("local_", "local"),
                  ("env_", "env"), ("aux_", "aux")]


def row_kind(name):
    if name == "now":
        return "env"
    if name in SUBPROTOCOL_STATES:
        return "sub"
    for prefix, kind in KIND_OF_PREFIX:
        if name.startswith(prefix) and len(name) > len(prefix):
            return kind
    return None


class Model:
    def __init__(self, path):
        self.path = path
        self.findings = []
        self.sorts = set()
        self.rows = {}         # name -> Row
        self.config = {}       # immutable name -> params
        self.ghosts = {}       # name -> (params, body tokens, line)
        self.instances = {}    # name -> (class, arg texts)
        self.opened = set()    # names brought in by `open`
        self.actions = []      # (name, params, statements, line)
        self.init = None
        self.node_sort = None
        self.name = None

    def find(self, line, tag, where, msg):
        self.findings.append(Finding(line, tag, where, msg))

    # -- splitting the module into commands --------------------------------

    def load(self, text):
        lines = strip_comments(text).split("\n")
        start = end = None
        for k, ln in enumerate(lines):
            m = re.match(r"veil module (\S+)", ln)
            if m and start is None:
                start, self.name = k, m.group(1)
                self.module_line = k + 1
            elif start is not None and re.match(r"end\s+%s\s*$" % re.escape(self.name), ln):
                end = k
                break
        if start is None or end is None:
            self.find(1, "PARSE", "module", "no `veil module NAME ... end NAME` block")
            return
        cmd = None
        for k in range(start + 1, end):
            ln = lines[k]
            if ln.strip() == "":
                if cmd is not None:
                    cmd[1].append(ln)
                continue
            if not ln[0].isspace() and ln[0] not in CLOSE:
                if cmd is not None:
                    self.command(*cmd)
                cmd = (k + 1, [ln])
            else:
                if cmd is None:
                    self.find(k + 1, "PARSE", "module", "indented text before any command")
                    continue
                cmd[1].append(ln)
        if cmd is not None:
            self.command(*cmd)
        self.check_declarations()

    def command(self, line, lines):
        text = "\n".join(lines)
        head = text.split(None, 2)
        word = head[0]
        if word.startswith("#") or word in IGNORED_COMMANDS:
            if word == "open":
                for cls in head[1:2]:
                    self.opened |= OPEN_NAMES.get(cls.strip(), set())
                    if cls.strip() not in OPEN_NAMES:
                        self.find(line, "PARSE", "module",
                                  "`open %s`: the checker knows only `open ByzNodeSet`" % cls.strip())
            return
        if word == "type":
            self.sorts.add(head[1].strip())
        elif word in ("relation", "function", "individual"):
            self.declaration(line, text[len(word):], word, mutable=True)
        elif word == "immutable":
            rest = text[len(word):].lstrip()
            decl = rest.split(None, 1)[0]
            if decl not in ("relation", "function", "individual"):
                self.find(line, "PARSE", "module", "unknown declaration `immutable %s`" % decl)
                return
            self.declaration(line, rest[len(decl):], decl, mutable=False)
        elif word == "ghost":
            self.ghost(line, text)
        elif word == "instantiate":
            toks = tokenize(text[len(word):], line)
            if len(toks) < 3 or toks[1].text != ":":
                self.find(line, "PARSE", "module", "cannot read `%s`" % text.strip())
                return
            self.instances[toks[0].text] = (toks[2].text, [t.text for t in toks[3:]])
            if toks[2].text == "ByzNodeSet" and len(toks) > 3:
                self.node_sort = toks[3].text
        elif word == "after_init":
            body = self.body(line, text, "after_init")
            if body is not None:
                self.init = (line, body)
        elif word == "action":
            self.action(line, text)
        else:
            self.find(line, "PARSE", "module",
                      "unknown command `%s` (procedures and other commands are not supported)" % word)

    def params_of(self, toks, where, line):
        """Binder groups `(a b : T)` -> [(name, type text)]."""
        params = []
        for grp in atoms(toks, 0)[0]:
            if grp[0].text != "(" or ":" not in [t.text for t in grp]:
                self.find(line, "PARSE", where, "cannot read parameter `%s`" % text_of(grp))
                continue
            inner = grp[1:-1]
            colon = [t.text for t in inner].index(":")
            for t in inner[:colon]:
                params.append((t.text, text_of(inner[colon + 1:])))
        return params

    def declaration(self, line, text, decl, mutable):
        toks = tokenize(text, line)
        name = toks[0].text
        rest = toks[1:]
        colon = next((k for k, t in enumerate(rest) if t.text == ":"
                      and sum(u.kind == "open" for u in rest[:k]) ==
                      sum(u.kind == "close" for u in rest[:k])), None)
        binders = rest if colon is None else rest[:colon]
        params = self.params_of(binders, "declaration %s" % name, line)
        if colon is not None and not params and decl != "individual":
            parts = [text_of(p) for p in split_top(rest[colon + 1:], "->")]
            if len(parts) == 1:
                parts = [text_of(p) for p in split_top(rest[colon + 1:], "→")]
            params = [(None, p) for p in parts[:-1]]
        if mutable:
            self.rows[name] = Row(name, row_kind(name), decl, params, line)
        else:
            self.config[name] = params

    def ghost(self, line, text):
        m = re.match(r"ghost\s+relation\s", text)
        if not m:
            self.find(line, "PARSE", "module", "unknown ghost declaration")
            return
        toks = tokenize(text[m.end():], line)
        parts = split_top(toks, ":=")
        if len(parts) != 2:
            self.find(line, "PARSE", "module", "cannot read ghost relation `%s`" % text_of(toks[:3]))
            return
        name = parts[0][0].text
        params = self.params_of(parts[0][1:], "ghost relation %s" % name, line)
        self.ghosts[name] = ([p for p, _ in params], parts[1], line)

    def body(self, line, text, where):
        """The lines of a `{ ... }` body as (line, indent, text) triples."""
        depth, start = 0, None
        for k, c in enumerate(text):
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
            elif c == "{" and depth == 0:
                start = k
                break
        if start is None:
            self.find(line, "PARSE", where, "no body `{ ... }`")
            return None
        depth, end = 0, None
        for k in range(start, len(text)):
            depth += text[k] in OPEN
            depth -= text[k] in CLOSE
            if depth == 0:
                end = k
                break
        if end is None or text[end + 1:].strip():
            self.find(line, "PARSE", where, "unbalanced body or text after it")
            return None
        header_line = line + text[:start].count("\n")
        out = []
        cur_line = header_line
        col0 = start + 1 - (text.rfind("\n", 0, start) + 1)
        for k, ln in enumerate(text[start + 1:end].split("\n")):
            indent = len(ln) - len(ln.lstrip()) + (col0 if k == 0 else 0)
            if ln.strip():
                out.append((cur_line, indent, ln.strip()))
            cur_line += 1
        return out, header_line, text[:start]

    def action(self, line, text):
        got = self.body(line, text, "action")
        if got is None:
            return
        lines, _, header = got
        toks = tokenize(header[len("action"):], line)
        name = toks[0].text
        params = self.params_of(toks[1:], "action %s" % name, line)
        stmts = Block(self, "action %s" % name).parse(lines)
        self.actions.append((name, params, stmts, line))

    def instance_states(self):
        """The sub-protocol state names whose contract class the model
        instantiates."""
        classes = {c for c, _ in self.instances.values()}
        return {n for n, c in SUBPROTOCOL_STATES.items() if c in classes}

    # -- §3.1: every mutable component has a kind --------------------------

    def check_declarations(self):
        node = self.node_sort
        if node is None:
            self.find(self.module_line, "KIND", "module",
                      "no `instantiate _ : ByzNodeSet node _`: no validator sort, "
                      "so no index can be checked to be a validator")
        pnode_dom = {}
        for msg, fn in L6_SENDER.items():
            if fn in self.config and self.config[fn]:
                pnode_dom[msg] = self.config[fn][0][1]
        for r in self.rows.values():
            where = "declaration %s" % r.name
            types = [t for _, t in r.params]
            if r.kind is None:
                self.find(r.line, "KIND", where,
                          "row of no kind: a mutable component must be named msg_*, rcv_*, "
                          "local_*, env_*, aux_*, `now` or a sub-protocol state %s (Design §3.1)"
                          % ", ".join("`%s`" % n for n in sorted(SUBPROTOCOL_STATES)))
                continue
            if r.kind in ("msg", "rcv") and r.decl != "relation":
                self.find(r.line, "KIND", where, "%s_* rows must be relations" % r.kind)
            if r.kind == "sub":
                # A sub-protocol state is an individual, or (one instance
                # per slot) a function of indices none of which is a validator.
                if r.decl == "individual" or (r.decl == "function" and types and
                                              node not in types):
                    if r.name not in self.instance_states():
                        self.find(r.line, "KIND", where, "sub-protocol state `%s` without an "
                                  "`instantiate _ : %s …`" % (r.name, SUBPROTOCOL_STATES[r.name]))
                    continue
                self.find(r.line, "KIND", where, "`%s` must be an individual, or a function of "
                          "indices that are not validators" % r.name)
                continue
            if r.name == "now":
                if r.decl != "individual":
                    self.find(r.line, "KIND", where, "`%s` must be an individual" % r.name)
                continue
            need = {"msg": 1, "rcv": 2, "local": 1}.get(r.kind, 0)
            if len(types) < need:
                self.find(r.line, "KIND", where, "%s_* rows need %d index(es): owner%s"
                          % (r.kind, need, ", sender" if need == 2 else ""))
                continue
            if node is None or not types or r.kind == "aux":
                continue
            first = pnode_dom.get(r.name, node)
            if r.name in L6_SENDER and r.name not in pnode_dom:
                self.find(r.line, "KIND", where, "L6 row without the immutable function `%s`"
                          % L6_SENDER[r.name])
            elif types[0] != first:
                self.find(r.line, "KIND", where, "first index is of sort `%s`, not the %s sort `%s`"
                          % (types[0], "proposer" if r.name in L6_SENDER else "validator", first))
            if r.kind == "rcv" and types[1] != node and types[1] not in pnode_dom.values():
                self.find(r.line, "KIND", where, "second index (the sender) is of sort `%s`" % types[1])


# ---------------------------------------------------------------------------
# Statements
# ---------------------------------------------------------------------------

Guard = namedtuple("Guard", "kw toks line")
Assign = namedtuple("Assign", "target args rhs line")
Let = namedtuple("Let", "name form toks line")          # form: := pick :|
If = namedtuple("If", "bind cond then els line")
Noop = namedtuple("Noop", "line")


class Block:
    def __init__(self, model, where):
        self.model, self.where = model, where

    def bad(self, line, msg):
        self.model.find(line, "PARSE", self.where, msg)

    def parse(self, lines):
        if not lines:
            return []
        stmts, i = self.block(lines, 0, lines[0][1])
        if i < len(lines):
            self.bad(lines[i][0], "unexpected indentation at `%s`" % lines[i][2])
        return stmts

    def block(self, lines, i, base):
        stmts = []
        while i < len(lines) and lines[i][1] >= base:
            if lines[i][1] > base:
                self.bad(lines[i][0], "unexpected indentation at `%s`" % lines[i][2])
                i += 1
                continue
            if re.match(r"if\b", lines[i][2]):
                stmt, i = self.if_(lines, i, base, lines[i][2])
                stmts.append(stmt)
                continue
            if re.match(r"else\b", lines[i][2]):
                self.bad(lines[i][0], "`else` without `if`")
                i += 1
                continue
            j = i + 1
            while j < len(lines) and lines[j][1] > base:
                j += 1
            text = "\n".join(t for _, _, t in lines[i:j])
            for part in split_top(tokenize(text, lines[i][0]), ";"):
                if part:
                    stmts.append(self.simple(part, lines[i][0]))
            i = j
        return stmts, i

    def if_(self, lines, i, base, first_text):
        line = lines[i][0]
        j, header = i, [first_text]
        while not re.search(r"\bthen\s*$", header[-1]):
            j += 1
            if j >= len(lines) or lines[j][1] <= base:
                self.bad(line, "`if` whose `then` does not end a line: `%s`" % first_text)
                return Noop(line), j
            header.append(lines[j][2])
        toks = tokenize("\n".join(header), line)[1:-1]       # drop `if`, `then`
        bind = None
        if len(toks) > 2 and toks[0].kind == "id" and toks[1].text == ":|":
            bind, toks = toks[0].text, toks[2:]
        j += 1
        then, j = self.sub_block(lines, j, base)
        els = []
        if j < len(lines) and lines[j][1] == base and re.match(r"else\b", lines[j][2]):
            rest = lines[j][2][4:].strip()
            if rest.startswith("if"):
                stmt, j = self.if_(lines, j, base, rest)
                els = [stmt]
            elif rest:
                self.bad(lines[j][0], "`else` followed by text on its line: `%s`" % rest)
                j += 1
            else:
                els, j = self.sub_block(lines, j + 1, base)
        return If(bind, toks, then, els, line), j

    def sub_block(self, lines, j, base):
        if j < len(lines) and lines[j][1] > base:
            return self.block(lines, j, lines[j][1])
        self.bad(lines[j - 1][0], "empty `if`/`else` block")
        return [], j

    def simple(self, toks, line):
        first = toks[0].text
        line = toks[0].line
        for t in toks:
            if t.text in UNSUPPORTED or (t.text in ("←", "<-") and first != "let"):
                self.bad(line, "unsupported construct `%s` in `%s`" % (t.text, text_of(toks)))
                return Noop(line)
        if first in ("require", "assume", "assert"):
            return Guard(first, toks[1:], line)
        if first == "pure" and text_of(toks) == "pure ()":
            return Noop(line)
        if first == "let":
            if len(toks) >= 3 and toks[1].kind == "id":
                if toks[2].text == ":=":
                    return Let(toks[1].text, ":=", toks[3:], line)
                if toks[2].text == ":|":
                    return Let(toks[1].text, ":|", toks[3:], line)
                if toks[2].text in ("←", "<-") and len(toks) >= 4 and toks[3].text == "pick":
                    return Let(toks[1].text, "pick", toks[4:], line)
            self.bad(line, "unsupported `let` form `%s`" % text_of(toks))
            return Noop(line)
        parts = split_top(toks, ":=")
        if len(parts) == 2 and parts[0] and parts[0][0].kind == "id" and parts[1]:
            args, k = atoms(parts[0], 1)
            if k == len(parts[0]):
                return Assign(parts[0][0].text, args, parts[1], line)
        self.bad(line, "unrecognised statement `%s`" % text_of(toks))
        return Noop(line)


# ---------------------------------------------------------------------------
# Expressions: name resolution and the references they make
# ---------------------------------------------------------------------------

# A reference to something that matters for locality.
#   what: row | ghost | byz | op (contract state operation) | config
#   owner: the binding of the first argument (None if absent or not a name)
#   neg: the reference is directly negated (`¬ r …`)
Ref = namedtuple("Ref", "what name args owner line pos neg")


class Scope:
    """Statement-level bindings: name -> binding tag."""

    def __init__(self, params):
        self.names = {p: ("param", p) for p in params}

    def child(self):
        s = Scope([])
        s.names = dict(self.names)
        return s


def analyse(model, toks, scope, where, bulk=()):
    """Walk an expression; return its references. Unresolvable names and
    higher-order uses of state are PARSE findings."""
    refs = []
    binders = []                       # [(depth, {name: binding})]
    consumed = set()                   # positions of a sub-state used as an op argument
    depth, k, fresh = 0, 0, [0]

    def bind_of(name):
        for _, names in reversed(binders):
            if name in names:
                return names[name]
        if name in bulk:
            return ("bulk", name)
        return scope.names.get(name)

    while k < len(toks):
        t = toks[k]
        if t.kind == "open":
            depth += 1
        elif t.kind == "close":
            depth -= 1
            while binders and binders[-1][0] > depth:
                binders.pop()
        elif t.kind == "op" and t.text in ("←", "<-"):
            model.find(t.line, "PARSE", where, "monadic call `←` inside an expression")
        elif t.text in BINDERS:
            # Binder header up to `,` (∀ ∃) or `=>` (fun λ) at this depth.
            stop = "," if t.text in ("∀", "∃", "∃!") else "=>"
            j, d, names, after_colon = k + 1, 0, {}, False
            while j < len(toks):
                u = toks[j]
                if u.kind == "open":
                    d += 1
                    after_colon = False
                elif u.kind == "close":
                    d -= 1
                    after_colon = False
                elif d == 0 and u.text in (stop, "↦"):
                    break
                elif u.text == ":":
                    after_colon = True
                elif u.kind == "op" and not after_colon:
                    model.find(u.line, "PARSE", where, "unsupported binder form (`%s` in a "
                               "binder header)" % u.text)
                elif u.kind == "id" and not after_colon:
                    fresh[0] += 1
                    names[u.text] = ("bound", fresh[0])
                elif u.kind == "id" and u.text not in model.sorts | WHITELIST:
                    model.find(u.line, "PARSE", where, "binder type `%s` is not a declared sort" % u.text)
                j += 1
            if j >= len(toks):
                model.find(t.line, "PARSE", where, "binder without `%s`" % stop)
            binders.append((depth, names))
            k = j + 1
            continue
        elif t.kind == "id" and t.text not in KEYWORDS:
            prev = toks[k - 1] if k > 0 else None
            in_arg = prev is not None and is_atom(prev)
            args, _ = atoms(toks, k + 1)
            owner = None
            if args and len(args[0]) == 1 and args[0][0].kind == "id":
                owner = bind_of(args[0][0].text)
            name = t.text
            what = resolve(model, name, bind_of)
            if what is None:
                model.find(t.line, "PARSE", where, "unresolved name `%s`" % name)
            elif what == "sub-state":
                if k not in consumed:
                    model.find(t.line, "L1", where, "`%s` used other than as the state argument "
                               "of a contract operation" % name)
            elif what in ("row", "ghost", "byz", "op", "config"):
                if in_arg and arity(model, what, name) > 0:
                    model.find(t.line, "PARSE", where,
                               "`%s` used as an argument (higher-order use of state)" % name)
                if what == "op":
                    pos = state_arg(model, name, args)
                    if pos is not None:
                        consumed.add(k + 1 + pos)
                    else:
                        model.find(t.line, "L1", where, "contract operation `%s` not applied to "
                                   "its sub-protocol state %s" % (name, " or ".join(
                                       "`%s`" % n for n in sorted(states_of(model, name))) or
                                       "(none declared)"))
                    owner = None
                    if len(args) > 1 and len(args[1]) == 1 and args[1][0].kind == "id":
                        owner = bind_of(args[1][0].text)
                neg = prev is not None and prev.text in ("¬", "!")
                refs.append(Ref(what, name, args, owner, t.line, k, neg))
        k += 1
    return refs


def states_of(model, opname):
    """The declared sub-protocol states of an operation's contract class."""
    cls = op_class(model, opname)
    return {n for n, c in SUBPROTOCOL_STATES.items() if c == cls and n in model.rows}


def state_arg(model, opname, args):
    """If the first argument of the operation is a sub-protocol state of its
    contract — the bare individual (`fb_st`, `os`) or a parenthesised
    application to one plain name (`(sc_state s)`) — the offset of the
    state's token from the first argument's start; otherwise None."""
    if not args:
        return None
    a, states = args[0], states_of(model, opname)
    if len(a) == 1 and a[0].text in states and model.rows[a[0].text].decl == "individual":
        return 0
    if (len(a) == 4 and a[0].text == "(" and a[3].text == ")" and a[1].text in states
            and model.rows[a[1].text].decl == "function" and a[2].kind == "id"):
        return 1
    return None


def state_of_ref(r):
    """(state name, index token text or None) of an operation reference."""
    a = r.args[0] if r.args else []
    if len(a) == 1:
        return a[0].text, None
    if len(a) == 4:
        return a[1].text, a[2].text
    return None, None


def arity(model, what, name):
    """Declared number of indices of a stateful name. A name of arity 0 (an
    individual, a parameterless ghost) may be a function's argument; one
    with indices may not, since its owner index would then be invisible."""
    if what == "row":
        return len(model.rows[name].params)
    if what == "ghost":
        return len(model.ghosts[name][0])
    return 0 if what == "config" else 1


def resolve(model, name, bind_of):
    """Classify one identifier. None means unresolved."""
    if bind_of(name) is not None:
        return "bound"
    if name in BYZ_NAMES and (name != "is_byz" or "is_byz" in model.opened):
        return "byz"
    if name in SUBPROTOCOL_STATES and name in model.rows:
        return "sub-state"
    if name in model.rows:
        return "row"
    if name in model.ghosts:
        return "ghost"
    if name in model.config:
        return "config"
    if name in model.sorts or name in WHITELIST or name in model.opened:
        return "pure"
    if re.fullmatch(r"[A-Z]", name):
        return None                    # a capital index outside an assignment
    if "." in name:
        inst, field = name.split(".", 1)
        if inst in model.instances:
            cls = model.instances[inst][0]
            if cls in UTILITY_CLASSES:
                return "pure"
            roles = CONTRACTS.get(cls)
            if roles is None:
                return None
            if field in roles["pure"]:
                return "pure"
            if field in roles["inputs"] | roles["observations"] | roles["global"] | roles["step"]:
                return "op"
            return None                # e.g. `fb.reachable`: not an operation
    return None


# ---------------------------------------------------------------------------
# The rules
# ---------------------------------------------------------------------------

class Checker:
    """Applies the rules to every action. Each action is first collected:
    its statements in order, each with the references it makes and a snapshot
    of the statement-level bindings in force (so a `let` that rebinds a
    parameter name is not mistaken for the parameter)."""

    def __init__(self, model):
        self.m = model
        self.ghost_memo = {}

    def find(self, line, tag, where, msg):
        self.m.find(line, tag, where, msg)

    @staticmethod
    def add(d, kind, name):
        d.setdefault(kind, set()).add(name)

    # -- collection ---------------------------------------------------------

    def collect(self, stmts, scope, where, out, top=True):
        """Append (kind, statement, refs, bindings, top) for every statement;
        `top` is false inside an `if` branch."""
        for s in stmts:
            snap = dict(scope.names)
            if isinstance(s, Guard):
                out.append(("guard", s, analyse(self.m, s.toks, scope, where), snap, top))
            elif isinstance(s, Let):
                refs = []
                if s.form == "pick":
                    if len(s.toks) != 1 or s.toks[0].text not in self.m.sorts:
                        self.find(s.line, "PARSE", where, "`pick` of `%s`, not a sort" % text_of(s.toks))
                elif s.form == ":|":
                    inner = scope.child()
                    inner.names[s.name] = ("let", s.name)
                    refs = analyse(self.m, s.toks, inner, where)
                else:
                    refs = analyse(self.m, s.toks, scope, where)
                out.append(("let", s, refs, snap, top))
                scope.names[s.name] = ("let", s.name)
            elif isinstance(s, Assign):
                # Single capital letters on the left that name nothing else are
                # the universal indices of a bulk assignment.
                bulk = {a[0].text for a in s.args
                        if len(a) == 1 and re.fullmatch(r"[A-Z]", a[0].text)
                        and a[0].text not in scope.names}
                refs = []
                for a in s.args:
                    if not (len(a) == 1 and a[0].text in bulk):
                        refs += analyse(self.m, a, scope, where, bulk)
                refs += analyse(self.m, s.rhs, scope, where, bulk)
                out.append(("assign", s, refs, snap, top))
            elif isinstance(s, If):
                inner = scope.child()
                if s.bind:
                    inner.names[s.bind] = ("let", s.bind)
                out.append(("cond", s, analyse(self.m, s.cond, inner, where), snap, top))
                self.collect(s.then, inner, where, out, False)
                self.collect(s.els, scope.child(), where, out, False)

    def run(self):
        if self.m.init is not None:
            _, (lines, _, _) = self.m.init
            out = []
            self.collect(Block(self.m, "after_init").parse(lines), Scope([]), "after_init", out)
            for kind, s, _, _, _ in out:
                if kind != "assign":
                    self.find(s.line, "PARSE", "after_init", "only assignments are expected here")
        return [self.action(*a) for a in self.m.actions]

    # -- one action -------------------------------------------------------------

    def action(self, name, params, stmts, line):
        m, where = self.m, "action %s" % name
        before = len(m.findings)
        out = []
        self.collect(stmts, Scope([p for p, _ in params]), where, out)
        info = {"reads": {}, "writes": {}, "ops": set(), "actor": "—"}
        ptypes = [t for _, t in params]
        is_node = bool(params) and ptypes[0] == m.node_sort

        # Classes. The environment and sub-protocol lists are this script's.
        if name in ENV_ACTIONS:
            cls = "environment"
        elif name in SUBPROTOCOL_ACTIONS:
            cls = "sub-protocol step"
        elif name.startswith("recv_") and is_node and len(params) >= 2:
            cls = "receive"
        elif name.startswith("recv_"):
            self.find(line, "CLASS", where, "a receive action's parameters are the recipient "
                      "(a validator), then the sender or proposer")
            return self.row(name, "unclassified", info, before)
        elif is_node:
            cls = "handler"
        else:
            self.find(line, "CLASS", where, "cannot classify: not an environment or sub-protocol "
                      "action, not `recv_*`, and the first parameter is not a validator")
            return self.row(name, "unclassified", info, before)
        actor = ("param", params[0][0]) if is_node else None
        if actor:
            info["actor"] = params[0][0]
        ctx = {"name": name, "cls": cls, "actor": actor, "where": where,
               "params": params, "l6_ok": set()}

        # Recognised top-level conjuncts of unconditional `require`s: the
        # standing guard `¬ is_byz <actor>` (L1), the L6 guard
        # `pnode p = <actor>`, the reception guard (L2), and the contract
        # operations that bind a successor state. The references of the
        # first and third are exempt from `read`.
        standing, byz_action, l2_guards, exempt = False, False, [], set()
        ctx["succ"] = successors(out)
        for kind, s, refs, snap, top in out:
            if kind != "guard" or not top:
                continue
            for conj, pos in conjuncts(s.toks):
                c = [t.text for t in conj]
                if actor and len(c) == 3 and c[0] == "¬" and c[1] in BYZ_NAMES and \
                        snap.get(c[2]) == actor:
                    standing = True
                    exempt.add((id(s), pos + 1))
                if actor and len(c) == 2 and c[0] in BYZ_NAMES and snap.get(c[1]) == actor:
                    byz_action = True             # reported as L3 by `read`
                if actor and len(c) == 4:
                    for fn in L6_SENDER.values():
                        if c[0] == fn and c[2] == "=" and snap.get(c[3]) == actor:
                            ctx["l6_ok"].add(snap.get(c[1]))
                        if c[1] == "=" and c[2] == fn and snap.get(c[0]) == actor:
                            ctx["l6_ok"].add(snap.get(c[3]))
            if cls == "receive":
                g = l2_form(strip_parens(s.toks), params, snap)
                if g is not None:
                    l2_guards.append((s, refs, g))

        # L1: a handler (and a receive action) of a validator requires that
        # the validator is correct.
        if cls in ("handler", "receive") and not standing and not byz_action:
            self.find(line, "L1", where, "no `require ¬ is_byz %s`: an action of a validator "
                      "requires that it is correct" % params[0][0])

        # L2: exactly one reception guard, for the action's own message type.
        recv = None
        if cls == "receive":
            mtype, sender = name[len("recv_"):], params[1][0]
            if not l2_guards:
                self.find(line, "L2", where, "no reception guard `require is_byz %s ∨ msg_%s %s …`"
                          % (sender, mtype, sender))
            elif len(l2_guards) > 1:
                self.find(line, "L2", where, "more than one reception guard")
            else:
                s, refs, (msg, margs) = l2_guards[0]
                if msg != "msg_" + mtype:
                    self.find(s.line, "L2", where, "`%s` receives `%s`, not `msg_%s`" % (name, msg, mtype))
                recv = (msg, margs)
                exempt |= {(id(s), r.pos) for r in refs}
                self.add(info["reads"], "msg (received)", msg)

        for kind, s, refs, snap, _ in out:
            for r in refs:
                if (id(s), r.pos) not in exempt:
                    self.read(r, ctx, info)
            if kind == "assign":
                self.write(s, snap, ctx, info, out, recv)
        return self.row(name, cls, info, before)

    # -- reads ------------------------------------------------------------------

    def read(self, r, ctx, info, via=""):
        """One reference of an action (or of a ghost relation it uses)."""
        cls, actor, where, line = ctx["cls"], ctx["actor"], ctx["where"], r.line
        tail = " (via ghost `%s`)" % via if via else ""
        env_like = cls in ("environment", "sub-protocol step")
        if r.what == "config":
            self.add(info["reads"], "config", r.name)
            return
        if r.what == "byz":
            # L3: no action requires `is_byz x` positively (outside the
            # reception guard); any other use of `is_byz` reads a validator's
            # fault status, which no validator knows (L1, L4).
            tag = "L4" if env_like else ("L1" if r.neg else "L3")
            self.find(line, tag, where, "`%sis_byz` outside `require ¬ is_byz <actor>` and the "
                      "reception guard%s" % ("¬ " if r.neg else "", tail))
            return
        if r.what == "op":
            op = r.name.split(".", 1)[1]
            roles = op_roles(self.m, r.name)
            info["ops"].add(r.name)
            if cls == "sub-protocol step":
                own = SUBPROTOCOL_STEPS.get(ctx["name"])
                if op not in roles.get("step", ()):
                    self.find(line, "L4", where, "the sub-protocol step uses `%s`, not `step`" % r.name)
                elif state_of_ref(r)[0] != own:
                    self.find(line, "L4", where, "the sub-protocol step `%s` moves `%s`, not `%s`"
                              % (ctx["name"], own, state_of_ref(r)[0]))
            elif env_like:
                self.find(line, "L4", where, "environment action reads the sub-protocol (`%s`)%s"
                          % (r.name, tail))
            elif op in roles.get("step", ()):
                self.find(line, "L1", where, "a validator's action takes the sub-protocol's "
                          "internal step `%s`%s" % (r.name, tail))
            elif op in roles.get("global", ()):
                # A global observation: no validator index (the clock).
                if len(r.args) != 1:
                    self.find(line, "L1", where, "global observation `%s` with an index%s"
                              % (r.name, tail))
                self.add(info["reads"], "env", r.name)
            elif r.owner is None or r.owner != actor:
                # L1: the sub-protocol only at the actor's index.
                self.find(line, "L1", where, "`%s` not at the actor's index%s" % (r.name, tail))
            return
        if r.what == "ghost":
            gparams = self.m.ghosts[r.name][0]
            self.add(info["reads"], "ghost", r.name)
            if not env_like and gparams and r.owner != actor:
                self.find(line, "L1", where, "ghost relation `%s` applied at another index than "
                          "the actor%s" % (r.name, tail))
            for f in self.ghost(r.name, "env" if env_like else "owner"):
                self.find(line, f.tag, where, f.msg)
            return
        row = self.m.rows[r.name]
        kind = row.kind
        if kind is None:
            self.find(line, "KIND", where, "reads `%s`, a row of no kind" % r.name)
        elif kind == "aux":
            # L5: no action reads an auxiliary row.
            self.find(line, "L5", where, "reads auxiliary row `%s`%s" % (r.name, tail))
        elif kind == "env":
            self.add(info["reads"], "env", r.name)
            if row.params and not env_like and r.owner != actor:
                self.find(line, "L1", where, "reads `%s` of another validator than the actor%s"
                          % (r.name, tail))
        elif env_like:
            # L4: the environment reads nothing of any validator.
            self.find(line, "L4", where, "environment action reads validator state `%s`%s"
                      % (r.name, tail))
        elif kind == "msg" and r.name in L6_SENDER:
            # L6: a proposer's sent row is the actor's own iff `pnode p = actor`.
            if r.owner is None or r.owner not in ctx["l6_ok"]:
                self.find(line, "L6", where, "reads `%s p …` without `require %s p = <actor>`%s"
                          % (r.name, L6_SENDER[r.name], tail))
            self.add(info["reads"], "msg (own)", r.name)
        elif r.owner is None or r.owner != actor:
            if kind == "msg":
                # L2: another validator's sent row only in a reception guard.
                self.find(line, "L2", where, "reads `%s` of another sender outside the reception "
                          "guard of a receive action%s" % (r.name, tail))
            else:
                # L1: only the actor's own received and local rows.
                self.find(line, "L1", where, "reads `%s` of another validator than the actor%s"
                          % (r.name, tail))
        else:
            self.add(info["reads"], "msg (own)" if kind == "msg" else kind, r.name)

    def ghost(self, name, mode):
        """Findings of a ghost relation's body, memoised. Mode `owner`: the
        handler rules with the first parameter as the owner; mode `env`: the
        environment rules."""
        key = (name, mode)
        if key in self.ghost_memo:
            return self.ghost_memo[key] or []
        self.ghost_memo[key] = None                      # cycle guard
        gparams, body, _ = self.m.ghosts[name]
        saved, self.m.findings = self.m.findings, []
        where = "ghost relation %s" % name
        refs = analyse(self.m, body, Scope(gparams), where)
        gctx = {"name": name, "cls": "environment" if mode == "env" else "handler",
                "actor": ("param", gparams[0]) if gparams and mode == "owner" else None,
                "where": where, "params": [], "l6_ok": set()}
        sink = {"reads": {}, "writes": {}, "ops": set()}
        for r in refs:
            self.read(r, gctx, sink, via=name)
        found, self.m.findings = self.m.findings, saved
        result = [f if "via ghost" in f.msg else f._replace(msg=f.msg + " (via ghost `%s`)" % name)
                  for f in found]
        self.ghost_memo[key] = result
        return result

    # -- writes -----------------------------------------------------------------

    def write(self, s, snap, ctx, info, out, recv):
        cls, actor, where, line, target = ctx["cls"], ctx["actor"], ctx["where"], s.line, s.target
        rhs = text_of(s.rhs)
        if target not in self.m.rows:
            self.find(line, "PARSE", where, "assignment to `%s`, which is not mutable state" % target)
            return
        kind = self.m.rows[target].kind
        first = s.args[0] if s.args else None
        owner = snap.get(first[0].text) if first and len(first) == 1 else None
        if kind is None:
            self.find(line, "KIND", where, "writes `%s`, a row of no kind" % target)
            return
        # MONO: a sent row is only ever set to `true`.
        if kind == "msg" and rhs != "true":
            self.find(line, "MONO", where, "`%s … := %s`: a sent row is only ever set to `true`"
                      % (target, rhs))
        if kind == "sub":
            self.write_sub(s, ctx, info, out)
        elif cls == "environment":
            # L4: environment rows only; `crash i` erases `i`'s received rows.
            if kind == "env":
                self.add(info["writes"], "env", target)
            elif kind == "rcv" and ctx["name"] == CRASH_ACTION and actor and owner == actor \
                    and rhs == "false":
                self.add(info["writes"], "rcv (erased)", target)
            else:
                self.find(line, "L4", where, "environment action writes `%s`" % target)
        elif cls == "sub-protocol step":
            self.find(line, "L4", where, "the sub-protocol step writes `%s`" % target)
        elif cls == "receive":
            self.write_recv(s, snap, ctx, info, recv, owner)
        elif kind == "aux":
            self.add(info["writes"], "aux", target)
        elif kind == "env":
            self.find(line, "L1", where, "a handler writes environment row `%s`" % target)
        elif kind == "msg" and target in L6_SENDER:
            if owner is None or owner not in ctx["l6_ok"]:
                self.find(line, "L6", where, "writes `%s p …` without `require %s p = <actor>`"
                          % (target, L6_SENDER[target]))
            self.add(info["writes"], "msg", target)
        elif owner is None or owner != actor:
            # L1: a handler writes only its own rows.
            self.find(line, "L1", where, "writes `%s` of another validator than the actor" % target)
        else:
            self.add(info["writes"], kind, target)

    def write_recv(self, s, snap, ctx, info, recv, owner):
        """L2: a receive action writes `rcv_<type> i s …` only, recording
        exactly the content of the message it received."""
        params, where = ctx["params"], ctx["where"]
        mtype = ctx["name"][len("recv_"):]
        want = RECV_TARGET_OVERRIDE.get(mtype, "rcv_" + mtype)
        recipient, sender = params[0][0], params[1][0]
        ok = (s.target == want and len(s.args) >= 2 and owner == ctx["actor"] and
              len(s.args[1]) == 1 and snap.get(s.args[1][0].text) == ("param", sender))
        if not ok:
            self.find(s.line, "L2", where, "a receive action writes only `%s %s %s …`, not `%s %s`"
                      % (want, recipient, sender, s.target, " ".join(text_of(a) for a in s.args)))
            return
        if recv is not None:
            msg, margs = recv
            content = [text_of(a) for a in margs[1:]]
            if msg in L6_SENDER:
                content = content[1:]                    # the recipient
            got = [text_of(a) for a in s.args[2:]]
            if got != content:
                self.find(s.line, "L2", where, "records `%s`, but the received message carries `%s`"
                          % (" ".join(got), " ".join(content)))
        self.add(info["writes"], "local" if want.startswith("local_") else "rcv", s.target)

    def write_sub(self, s, ctx, info, out):
        """`fb_st := t` (`os := t`, `sc_state x := t`): `t` is the successor of
        an input of the state's contract that the actor performs at its own
        index on that same state (L1), or of the contract's `step` on it, in
        that state's own internal step."""
        cls, where = ctx["cls"], ctx["where"]
        if cls in ("environment", "receive"):
            self.find(s.line, "L4" if cls == "environment" else "L2", where,
                      "%s action writes `%s`" % (cls, s.target))
            return
        decl = self.m.rows[s.target].decl
        nargs = 0 if decl == "individual" else 1
        if (len(s.args) != nargs or any(len(a) != 1 or a[0].kind != "id" for a in s.args)
                or len(s.rhs) != 1 or s.rhs[0].kind != "id"):
            self.find(s.line, "L1", where, "`%s` is assigned only a successor variable%s"
                      % (s.target, ", at one plain index" if nargs else ""))
            return
        index = s.args[0][0].text if nargs else None
        succ = s.rhs[0].text
        step = cls == "sub-protocol step"
        if step and SUBPROTOCOL_STEPS.get(ctx["name"]) != s.target:
            self.find(s.line, "L4", where, "the sub-protocol step `%s` writes `%s`"
                      % (ctx["name"], s.target))
            return
        roles = CONTRACTS[SUBPROTOCOL_STATES[s.target]]
        allowed = roles["step"] if step else roles["inputs"]
        found = [r for r in ctx["succ"].get(succ, [])
                 if r.name.split(".", 1)[1] in allowed and op_class(self.m, r.name) ==
                 SUBPROTOCOL_STATES[s.target] and state_of_ref(r) == (s.target, index)]
        tag = "L4" if step else "L1"
        if not found:
            target = s.target if index is None else "(%s %s)" % (s.target, index)
            self.find(s.line, tag, where, "`%s := %s`, but `%s` is not the successor of an "
                      "unconditional `require`/`let … :|` conjunct %s"
                      % (" ".join([s.target] + ([index] if index else [])), succ, succ,
                         " | ".join("`<contract>.%s %s … %s`" % (o, target, succ)
                                    for o in sorted(allowed))))
        elif cls == "handler" and any(r.owner != ctx["actor"] for r in found):
            self.find(s.line, "L1", where, "the sub-protocol input is not at the actor's index")
        else:
            self.add(info["writes"], "sub", s.target)

    def row(self, name, cls, info, before):
        mine = self.m.findings[before:]
        verdict = "ok" if not mine else "**%s**" % ", ".join(sorted({f.tag for f in mine}))
        return (name, cls, info["actor"], info["reads"], info["writes"], sorted(info["ops"]), verdict)


def successors(out):
    """Successor variable -> the contract operations that bind it: a
    top-level conjunct, exactly an operation application whose last argument
    is the variable, of an unconditional `require` or of a `let n :| …`.
    A negated or nested occurrence binds nothing."""
    succ = {}
    for kind, s, refs, _, top in out:
        if not top or kind not in ("guard", "let") or (kind == "let" and s.form != ":|"):
            continue
        toks = s.toks
        for conj, pos in conjuncts(toks):
            ops = [r for r in refs if r.what == "op" and r.pos == pos]
            if len(ops) == 1 and ops[0].args and len(ops[0].args[-1]) == 1:
                _, end = atoms(conj, 1)
                if end == len(conj):
                    succ.setdefault(ops[0].args[-1][0].text, []).append(ops[0])
    return succ


def conjuncts(toks):
    """Top-level `∧`-conjuncts of a guard, with their start positions; a
    binder at depth 0 ends the splitting (its scope runs to the end)."""
    out, cur, start, depth = [], [], 0, 0
    for k, t in enumerate(toks):
        if t.kind == "open":
            depth += 1
        elif t.kind == "close":
            depth -= 1
        if depth == 0 and t.text in BINDERS:
            cur.extend(toks[k:])
            break
        if depth == 0 and t.text == "∧":
            out.append((cur, start))
            cur, start = [], k + 1
        else:
            cur.append(t)
    out.append((cur, start))
    res = []
    for c, st in out:
        sp = strip_parens(c)
        res.append((sp, st + (c.index(sp[0]) if sp else 0)))
    return res


def l2_form(toks, params, snap):
    """The reception guard (L2): exactly `is_byz s ∨ msg_T s …`, with `s` the
    sender parameter; for an L6 message exactly `is_byz (fn p) ∨ msg_T p i …`,
    with `p` the proposer parameter and `i` the recipient. Every argument of
    the message is a plain name. Returns (msg, args) or None."""
    recipient, sender = ("param", params[0][0]), ("param", params[1][0])
    parts = split_top(toks, "∨")
    if len(parts) != 2 or not parts[0] or parts[0][0].text not in BYZ_NAMES:
        return None
    left, right = parts
    if not right or right[0].kind != "id" or row_kind(right[0].text) != "msg":
        return None
    msg = right[0].text
    margs, k = atoms(right, 1)
    if k != len(right) or not margs or any(len(a) != 1 or a[0].kind != "id" for a in margs):
        return None
    names = [snap.get(a[0].text) for a in margs]
    if msg in L6_SENDER:
        inner = left[1:]
        if [t.text for t in inner[:2]] + [t.text for t in inner[3:]] != ["(", L6_SENDER[msg], ")"] \
                or len(inner) != 4 or snap.get(inner[2].text) != sender:
            return None
        if names[0] != sender or len(names) < 2 or names[1] != recipient:
            return None
    elif len(left) != 2 or snap.get(left[1].text) != sender or names[0] != sender:
        return None
    return msg, margs


# ---------------------------------------------------------------------------
# Output
# ---------------------------------------------------------------------------

READ_ORDER = ["rcv", "local", "msg (own)", "msg (received)", "env", "ghost", "config"]
WRITE_ORDER = ["rcv", "rcv (erased)", "local", "msg", "env", "aux", "sub"]


def cell(d, order):
    parts = []
    for k in order + sorted(set(d) - set(order)):
        if d.get(k):
            parts.append("%s: %s" % (k, ", ".join("`%s`" % n for n in sorted(d[k]))))
    return "; ".join(parts) if parts else "—"


def op_role(op):
    field = op.split(".", 1)[1]
    return "input" if field in ALL_INPUTS else "step" if field in ALL_STEPS else "output"


def table(rows):
    out = ["| Action | Class | Actor | Reads | Writes | Contract operations | Verdict |",
           "|---|---|---|---|---|---|---|"]
    for name, cls, actor, reads, writes, ops, verdict in rows:
        out.append("| `%s` | %s | %s | %s | %s | %s | %s |" % (
            name, cls, "`%s`" % actor if actor != "—" else actor, cell(reads, READ_ORDER),
            cell(writes, WRITE_ORDER), ", ".join("`%s` (%s)" % (o, op_role(o)) for o in ops) or "—", verdict))
    return "\n".join(out)


def main(argv):
    args = [a for a in argv[1:] if not a.startswith("--")]
    flags = {a for a in argv[1:] if a.startswith("--")}
    if len(args) != 1 or flags - {"--table"}:
        sys.stderr.write("usage: scripts/locality.py FILE.lean [--table]\n")
        return 2
    path = args[0]
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    model = Model(path)
    model.load(text)
    rows = Checker(model).run() if model.name else []
    seen = set()
    for f in sorted(model.findings, key=lambda f: (f.line, f.tag, f.where, f.msg)):
        if f in seen:
            continue
        seen.add(f)
        print("%s:%d: [%s] %s: %s" % (path, f.line, f.tag, f.where, f.msg))
    if "--table" in flags:
        print(table(rows))
    n = len(seen)
    sys.stderr.write("%s: %d action(s), %d finding(s)\n" % (path, len(rows), n))
    return 1 if n else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
