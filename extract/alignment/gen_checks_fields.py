"""Generate lean/fields_checks/*.lean from check_specs_fields (Brief 6 Part B).

Same file format as gen_checks_ernst: full Mathlib import (the field scope
spans FieldTheory + the LinearAlgebra slice — no narrower umbrella exists),
the Judson statement in the comment, then theorem check_<id> ... := by exact?.
Witness files carry the source statement in the comment per Brief 6 A3.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.gen_checks_fields
"""

from __future__ import annotations

import json
from pathlib import Path

from .check_specs_fields import NOT_FORMALISED, SPECS, WITNESSES

ROOT = Path(__file__).resolve().parents[2]
CHECKS = ROOT / "lean/fields_checks"


def judson_statements() -> dict:
    concepts = {}
    for line in (ROOT / "data/concepts_fields/judson_concepts.jsonl").read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            concepts[row["id"]] = row
    judson_nodes = {}
    for line in (ROOT / "data/judson_fields/nodes.jsonl").read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            judson_nodes[row["id"]] = row
    out = {}
    for cid in list(SPECS) + list(WITNESSES):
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
    header = "import Mathlib"

    CHECKS.mkdir(exist_ok=True)
    for old in CHECKS.glob("*.lean"):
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

    # witness files: theorem check_<id>_witness<statement> := by exact <witness>
    for cid, spec in sorted(WITNESSES.items()):
        kind = spec[0]
        name, stmt = names.get(cid, (cid, ""))
        comment_lines = "\n".join(
            "-- " + line for line in (f"Judson ({name}): {stmt[:600]}").splitlines()
        )
        if kind == "exact":
            theorem_name = f"check_{cid.replace('-', '_')}_witness"
            body = f"theorem {theorem_name}{spec[2]} := by\n  exact {spec[1]}\n"
        else:
            raise ValueError(f"unknown witness kind {kind}")
        wtext = (
            header
            + "\n\n"
            + comment_lines
            + f"\n\n-- witness check ({kind})\n"
            + body
        )
        (CHECKS / f"{cid}__witness.lean").write_text(wtext, encoding="utf-8", newline="\n")
        count += 1
    print(f"wrote {count} check files to {CHECKS.relative_to(ROOT)} (+{len(NOT_FORMALISED)} not-formalised)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
