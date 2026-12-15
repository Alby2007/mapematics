"""Interactive search helper over mathlib node names (for alignment authoring)."""
import json
import re
import sys
from pathlib import Path

_CACHE = Path("cache/mathlib_index.json")

def load():
    rows = []
    with open("data/mathlib/nodes.jsonl", encoding="utf-8") as f:
        for line in f:
            n = json.loads(line)
            rows.append({"id": n["id"], "kind": n["kind"], "tier": n.get("tier"), "flags": n.get("flags", []),
                         "statement": (n.get("statement") or "")[:150]})
    return rows

def main():
    pattern = sys.argv[1]
    kind_filter = sys.argv[2] if len(sys.argv) > 2 else None
    rows = load()
    hits = [r for r in rows if re.search(pattern, r["id"], re.IGNORECASE)]
    if kind_filter:
        hits = [r for r in hits if r["kind"] == kind_filter]
    print(f"{len(hits)} hits")
    for r in hits[:40]:
        twin = "T" if any(f.startswith("to_additive_target") or f == "additive_twin" for f in r["flags"]) else " "
        print(f"  {r['id'][:74]:76s} {r['kind'][:4]:5s} {str(r['tier'])[:4]:5s}{twin}")

if __name__ == "__main__":
    main()
