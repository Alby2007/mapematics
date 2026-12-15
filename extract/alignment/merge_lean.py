"""Merge all lean check runs into the canonical lean_checks.jsonl.

Sources (later runs override earlier for the same (concept, part)):
  lean_checks.jsonl          — first full run (Fintype.card shapes)
  lean_checks_rerun.jsonl    — selective reruns
  lean_checks_rerun2.jsonl   — selective reruns
  lean_checks_v2.jsonl       — normalized Nat.card rerun
  lean_checks_witness.jsonl  — witness-mechanism files

Merge rule per (concept_id, part): prefer verified over failed/timeout/error;
a witness verification is recorded as verification=witness. Rows are enriched
with proof_term and lemma_principal extracted from stdout snippets.

Usage: .venv/Scripts/python -m extract.alignment.merge_lean
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data/alignment/v3"

SOURCES = [
    "lean_checks_orig.jsonl",
    "lean_checks_rerun.jsonl",
    "lean_checks_rerun2.jsonl",
    "lean_checks_v2.jsonl",
    "lean_checks_witness.jsonl",
    "lean_checks_w2.jsonl",
]

RANK = {"verified": 4, "failed": 3, "timeout": 2, "error": 1}


def load_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def principal(term: str, nodes: set[str]) -> str | None:
    toks = re.findall(r"[A-Za-z_][A-Za-z0-9_.']+", term)
    cands = [t for t in toks if t in nodes]
    if not cands:
        return None
    skip = {"Eq.symm", "Iff.symm", "Nonempty.intro", "id", "instNonemptyOfInhabited"}
    princip = [c for c in cands if c not in skip]
    return (princip or cands)[0]


def main() -> None:
    nodes = {n["id"] for n in load_jsonl(ROOT / "data/mathlib/nodes.jsonl")}
    best: dict[tuple[str, str], dict] = {}
    for source in SOURCES:
        for row in load_jsonl(OUT / source):
            key = (row["concept_id"], str(row.get("part", "1")))
            cur = best.get(key)
            if cur is None or RANK.get(row["status"], 0) >= RANK.get(cur["status"], 0):
                # prefer later witness/verification info at equal rank
                best[key] = row
            elif cur is not None and row.get("verification") == "witness":
                best[key] = row
    rows = []
    for (cid, part), row in sorted(best.items()):
        if row["status"] == "verified" and row.get("stdout_snippet") and not row.get("lemma_principal"):
            m = re.search(r"exact\s+(.+?)\s*(?:\n\n|\Z)", row["stdout_snippet"], re.S) or re.search(r"exact\s+(.+)", row["stdout_snippet"], re.S)
            if m:
                row["proof_term"] = m.group(1).strip()[:300]
                row["lemma_principal"] = principal(row["proof_term"], nodes)
        rows.append(row)
    from extract.alignment.check_specs import WITNESSES
    for r in rows:
        if r.get("verification") == "witness" and not r.get("lemma"):
            decl = WITNESSES.get((r["concept_id"], int(r.get("part", "1"))), (None, None))[1]
            if decl:
                r["lemma"] = decl
                r["lemma_principal"] = decl
    with open(OUT / "lean_checks.jsonl", "w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    from collections import Counter
    print("merged rows:", len(rows))
    print(Counter(r["status"] for r in rows))
    verified = [r for r in rows if r["status"] == "verified"]
    print("verified concepts:", len({r['concept_id'] for r in verified}))
    wit = [r for r in verified if r.get("verification") == "witness"]
    print("of which witness-mechanism:", len(wit), [r["concept_id"] for r in wit])


if __name__ == "__main__":
    main()
