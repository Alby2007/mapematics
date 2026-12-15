"""Score a filled-in review/alignment_sample.md.

Reads verdict lines and reports precision per label. Verdicts: ok / wrong / unsure.
Blank or missing verdicts are skipped.
"""

from __future__ import annotations

import json
import re
import sys
from collections import defaultdict
from pathlib import Path


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("review/alignment_sample.md")
    text = path.read_text(encoding="utf-8")
    blocks = re.split(r"^## ", text, flags=re.MULTILINE)[1:]
    rows = []
    for block in blocks:
        header = block.splitlines()[0]
        match = re.search(r"`([^`]+)`\s+—\s+proposed: \*\*(\w+)\*\*", header)
        if not match:
            continue
        concept_id, label = match.group(1), match.group(2)
        verdict_match = re.search(r"^verdict:\s*(\w+)", block, flags=re.MULTILINE)
        verdict = verdict_match.group(1).strip().lower() if verdict_match else ""
        rows.append({"concept": concept_id, "label": label, "verdict": verdict})

    per_label: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    for row in rows:
        if row["verdict"] in ("ok", "wrong", "unsure"):
            per_label[row["label"]][row["verdict"]] += 1

    print(f"{'label':15s} {'ok':>4s} {'wrong':>6s} {'unsure':>7s} {'precision':>10s}")
    overall = defaultdict(int)
    for label in sorted(per_label):
        counts = per_label[label]
        total = counts["ok"] + counts["wrong"]
        precision = counts["ok"] / total if total else float("nan")
        print(f"{label:15s} {counts['ok']:>4d} {counts['wrong']:>6d} {counts['unsure']:>7d} {precision:>10.2f}")
        for key in ("ok", "wrong", "unsure"):
            overall[key] += counts[key]
    total = overall["ok"] + overall["wrong"]
    answered = total + overall["unsure"]
    print(f"{'TOTAL':15s} {overall['ok']:>4d} {overall['wrong']:>6d} {overall['unsure']:>7d} {(overall['ok']/total if total else float('nan')):>10.2f}")
    print(f"\nanswered {answered} of {len(rows)} items; blanks skipped")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
