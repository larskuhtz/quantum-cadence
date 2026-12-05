#!/usr/bin/env python3
"""Check that every relative Markdown link in the repository names a file.

    scripts/links.py

Reads every tracked `.md` and `.lean` file and resolves each link
`[text](target)` relative to the file it is written in (CLAUDE.md,
"Documentation rules"). A link to a file that does not exist fails the
check. Absolute URLs are not fetched. The two digests of the Cadence
repository under docs/dev quote that repository's own links and are skipped.
"""
import os
import re
import subprocess
import sys

SKIP = {
    "docs/dev/CadenceArchitectureDigest.md",
    "docs/dev/CadenceLessonsDigest.md",
}
LINK = re.compile(r"\]\(([^)#\s]+)(#[^)]*)?\)")

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
files = subprocess.run(
    ["git", "ls-files", "*.md", "*.lean"], check=True, capture_output=True, text=True
).stdout.split()

checked = broken = 0
for f in files:
    if f in SKIP or f.startswith("spikes/"):
        continue
    with open(f, encoding="utf-8") as fh:
        text = fh.read()
    for m in LINK.finditer(text):
        target = m.group(1)
        if re.match(r"[a-z]+:", target):
            continue
        checked += 1
        if not os.path.exists(os.path.normpath(os.path.join(os.path.dirname(f), target))):
            broken += 1
            line = text.count("\n", 0, m.start()) + 1
            print(f"{f}:{line}: broken link: {target}")

print(f"links: {checked} relative link(s) checked, {broken} broken")
sys.exit(1 if broken else 0)
