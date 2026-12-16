"""Generate lean/ring_checks/*.lean from check_specs_rings (Brief 4).

Same file format as gen_checks.py: umbrella imports, Judson statement comment,
then theorem check_<id> ... := by exact?. Witness files compile `exact <witness>`
for construction/instance-valued goals.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.alignment.gen_checks_rings
"""

from __future__ import annotations

import json
from pathlib import Path

from .check_specs_rings import NOT_FORMALISED, SPECS, WITNESSES

ROOT = Path(__file__).resolve().parents[2]
CHECKS = ROOT / "lean/ring_checks"


def judson_statements() -> dict:
    concepts = {}
    for line in (ROOT / "data/concepts_rings/judson_concepts.jsonl").read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            concepts[row["id"]] = row
    judson_nodes = {}
    for line in (ROOT / "data/judson_rings/nodes.jsonl").read_text(encoding="utf-8").splitlines():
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
        for line in (ROOT / "lean/MathAtlas/RingUmbrella.lean").read_text(encoding="utf-8").splitlines()
        if line.startswith("import ")
    ]
    header = "\n".join(f"import {m}" for m in imports)

    CHECKS.mkdir(exist_ok=True)
    # the directory holds only generated files — clear it fully so stale specs
    # from earlier versions cannot be re-run (bit us on first-iso/CRT)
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

    # witness files: one per concept. three kinds — see check_specs_rings.WITNESSES.
    for cid, spec in sorted(WITNESSES.items()):
        kind = spec[0]
        name, stmt = names.get(cid, (cid, ""))
        comment_lines = "\n".join(
            "-- " + line for line in (f"Judson ({name}): {stmt[:600]}").splitlines()
        )
        if kind == "decl":
            body = f"#check @{spec[1]}\n"
        elif kind == "instance":
            binders, target = spec[1], spec[2]
            witness_def = f"check_{cid.replace('-', '_')}_instance"
            prefix = (binders + " ") if binders else ""
            # noncomputable def: instance types are Type-valued (not propositions,
            # so theorem is rejected) and underlying constructions may be
            # noncomputable (division algorithms use classical choice). the def
            # compiles iff typeclass resolution finds the instance — the whole test.
            body = f"noncomputable def {witness_def} {prefix}: {target} := inferInstance\n"
        elif kind == "exact":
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
        wpath = CHECKS / f"{cid}__w.lean"
        wpath.write_text(wtext, encoding="utf-8", newline="\n")
        count += 1
    print(f"generated {count} check files for {len(SPECS)} spec + {len(WITNESSES)} witness concepts; not formalised: {len(NOT_FORMALISED)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
