#!/usr/bin/env python3
"""Check that the living records agree with the machine-checked state.

Checks, standard library only:

1. The README's line "The latest frozen brief is **Brief N**" names the highest
   ``N`` for which ``lean/PsiQ2/FINGERPRINT_briefN.txt`` is tracked by git.
2. ``docs/STATUS.md`` says "current at Brief N" for the same ``N``, and so does
   the ``STATUS.md`` row of ``docs/INDEX.md``.
3. Every row of the named-hypotheses registry in ``docs/STATUS.md`` (section
   "3. The named hypotheses") quotes the status that
   ``lean/PsiQ2/OBLIGATIONS_baseline.txt`` records for that hypothesis. The
   quoted status is the first word of the status cell (``open``, ``reduced`` or
   ``proved``); documentary markers after it (``**superseded**``, ``*``, ``†``)
   are ignored. The registry is the first table of that section, up to the next
   heading (the classification table of §3.1 is not read). The registry and the
   baseline must list the same hypotheses.

The fingerprint files are found with ``git ls-files``, as in
``tools/check_doc_links.py``, so the result is the same on a fresh clone as on
a working machine; the three documents read are tracked files.

Usage, from the repository root::

    python3 tools/check_records.py

Exit status 0 when everything agrees, 1 otherwise, with each disagreement
printed.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def tracked(pattern: str) -> list[str]:
    out = subprocess.run(
        ["git", "ls-files", "--", pattern],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout
    return [line for line in out.splitlines() if line]


def read(rel: str) -> str:
    return (ROOT / rel).read_text(encoding="utf-8")


def main() -> int:
    errors: list[str] = []

    # 1. README against the highest tracked fingerprint file.
    nums = []
    for path in tracked("lean/PsiQ2/FINGERPRINT_brief*.txt"):
        m = re.fullmatch(r"lean/PsiQ2/FINGERPRINT_brief(\d+)\.txt", path)
        if m:
            nums.append(int(m.group(1)))
    if not nums:
        errors.append("no tracked lean/PsiQ2/FINGERPRINT_briefN.txt")
        latest = None
    else:
        latest = max(nums)
    readme = read("README.md")
    m = re.search(r"The latest frozen brief is \*\*Brief (\d+)\*\*", readme)
    if not m:
        errors.append("README.md: no line 'The latest frozen brief is **Brief N**'")
    elif latest is not None and int(m.group(1)) != latest:
        errors.append(
            f"README.md names Brief {m.group(1)} as the latest frozen brief; "
            f"the highest tracked fingerprint file is FINGERPRINT_brief{latest}.txt"
        )

    # 2. STATUS and INDEX "current at Brief N".
    status = read("docs/STATUS.md")
    for rel, text, pat in [
        ("docs/STATUS.md", status, r"living document, current at Brief (\d+)"),
        ("docs/INDEX.md", read("docs/INDEX.md"), r"`STATUS\.md`[^\n]*current at Brief (\d+)"),
    ]:
        mm = re.search(pat, text)
        if not mm:
            errors.append(f"{rel}: no 'current at Brief N' for STATUS.md")
        elif latest is not None and int(mm.group(1)) != latest:
            errors.append(f"{rel}: current at Brief {mm.group(1)}, expected Brief {latest}")

    # 3. The registry against the baseline.
    baseline: dict[str, str] = {}
    for line in read("lean/PsiQ2/OBLIGATIONS_baseline.txt").splitlines():
        if line.startswith("HYP "):
            fields = [f.strip() for f in line[4:].split("|")]
            short = fields[0].rsplit(".", 1)[-1]
            st = next((f[len("status="):] for f in fields if f.startswith("status=")), None)
            if short in baseline:
                errors.append(f"baseline: two hypotheses with the short name {short}")
            baseline[short] = st
    sec = re.search(r"^## 3\. The named hypotheses\n(.*?)^#{2,3} ", status, re.S | re.M)
    if not sec:
        errors.append("docs/STATUS.md: no section '## 3. The named hypotheses'")
        registry: dict[str, str] = {}
    else:
        registry = {}
        for row in sec.group(1).splitlines():
            cells = [c.strip() for c in row.strip().strip("|").split("|")]
            if len(cells) < 4 or not cells[0].startswith("`"):
                continue
            name = cells[0].strip("`")
            word = re.match(r"(open|reduced|proved)\b", cells[3])
            if not word:
                errors.append(f"docs/STATUS.md registry: {name}: unreadable status '{cells[3]}'")
                continue
            registry[name] = word.group(1)
    for name, st in sorted(registry.items()):
        if name not in baseline:
            errors.append(f"docs/STATUS.md registry lists {name}, which the baseline does not")
        elif baseline[name] != st:
            errors.append(
                f"docs/STATUS.md registry: {name} is '{st}', the baseline says '{baseline[name]}'"
            )
    for name in sorted(set(baseline) - set(registry)):
        errors.append(f"the baseline lists {name}, which docs/STATUS.md's registry does not")

    # 4. Every open hypothesis, and every hypothesis that is a premise of a headline, has a row
    #    in docs/hypothesis_audit.md (Brief 112).
    try:
        audit = read("docs/hypothesis_audit.md")
    except FileNotFoundError:
        audit = None
        errors.append("docs/hypothesis_audit.md is missing")
    if audit is not None:
        rows = set(re.findall(r"^\| `([^`]+)` \|", audit, re.M))
        base_text = read("lean/PsiQ2/OBLIGATIONS_baseline.txt")
        required = {n for n, st in baseline.items() if st == "open"}
        for line in base_text.splitlines():
            if line.startswith("HEADLINE ") and not line.startswith("HEADLINE_CLOSURE"):
                m2 = re.search(r"premises=\[([^\]]*)\]", line)
                if m2:
                    for full in [x.strip() for x in m2.group(1).split(",") if x.strip()]:
                        short = full.rsplit(".", 1)[-1]
                        if short in baseline:
                            required.add(short)
        for name in sorted(required - rows):
            errors.append(f"docs/hypothesis_audit.md has no row for {name}")

    for e in errors:
        print(e)
    print(
        f"records check: latest brief {latest}, {len(registry)} registry entries, "
        f"{len(errors)} disagreement(s)"
    )
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
