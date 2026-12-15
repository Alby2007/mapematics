"""Generate lean/alignment_checks/*.lean from check_specs.SPECS.

Each file: umbrella imports, the Judson statement as a comment (required for
faithfulness review), then `theorem check_<id>__<part> ... := by exact?` with a
heartbeat cap. Files are deleted and regenerated wholesale (except probe files).

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.gen_checks
"""

from __future__ import annotations

import json
from pathlib import Path

from .check_specs import NOT_FORMALISED, SPECS, WITNESSES

ROOT = Path(__file__).resolve().parents[2]
CHECKS = ROOT / "lean/alignment_checks"


def judson_statements() -> dict:
    concepts = {}
    for line in (ROOT / "data/concepts/judson_concepts.jsonl").read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            concepts[row["id"]] = row
    judson_nodes = {}
    for line in (ROOT / "data/judson/nodes.jsonl").read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            judson_nodes[row["id"]] = row
    out = {}
    for cid in SPECS:
        concept = concepts.get(cid, {})
        stmt = ""
        for r in concept.get("realizations", []):
            if r["source"] == "judson" and r["role"] == "defines":
                node = judson_nodes.get(r["node_id"], {})
                stmt = node.get("statement") or ""
                break
        out[cid] = (concept.get("name") or cid, stmt)
    return out


def main() -> int:
    imports = [
        line[7:].strip()
        for line in (ROOT / "lean/MathAtlas/GroupUmbrella.lean").read_text(encoding="utf-8").splitlines()
        if line.startswith("import ")
    ]
    header = "\n".join(f"import {m}" for m in imports)

    CHECKS.mkdir(exist_ok=True)
    for old in CHECKS.glob("check_*.lean"):
        old.unlink()

    names = judson_statements()
    count = 0
    for cid, parts in sorted(SPECS.items()):
        name, stmt = names.get(cid, (cid, ""))
        comment_lines = "\n".join(
            "-- " + line for line in (f"Judson ({name}): {stmt[:600]}").splitlines()
        )
        for idx, body in enumerate(parts, 1):
            suffix = f"__{idx}" if len(parts) > 1 else ""
            theorem_name = f"check_{cid.replace('-', '_')}{suffix.replace('__', '_p')}"
            text = (
                header
                + "\n\n"
                + comment_lines
                + "\n\nset_option maxHeartbeats 800000 in\n"
                + f"theorem {theorem_name}"
                + body
                + " := by\n  exact?\n"
            )
            path = CHECKS / f"{cid}{suffix}.lean"
            path.write_text(text, encoding="utf-8", newline="\n")
            count += 1
            # construction-valued statements: separate witness file whose clean
            # compilation is itself the verification (exact? cannot synthesize
            # MulEquiv-producing definitions as they are not proposition proofs)
            witness = WITNESSES.get((cid, idx))
            if witness:
                wtext = (
                    header
                    + "\n\n"
                    + comment_lines
                    + f"\n\n-- witness check: compiles iff the proposed mathlib declaration\n"
                    + f"-- ({witness[1]}) inhabits the Judson statement\n"
                    + f"theorem {theorem_name}_witness"
                    + body
                    + f" := by\n  exact {witness[0]}\n"
                )
                wpath = CHECKS / f"{cid}__w{idx}.lean"
                wpath.write_text(wtext, encoding="utf-8", newline="\n")
                count += 1
    print(f"generated {count} check files for {len(SPECS)} concepts; not formalised: {len(NOT_FORMALISED)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
