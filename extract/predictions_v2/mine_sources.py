"""C1 source mining: for each frozen dictionary pair, find in-scope mathlib
results whose statement mentions the side-A realization head, junk-filtered.
Outputs a menu per pair for the agent's hand-selection. Mechanical step only —
selection and translation are manual."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent

JUNK_PAT = re.compile(
    r"(le_span''|ofRankEqZero|_eq_\d+$|\.mk'\b|@|\bautoParam\b|proof_\d+|match_\d+|^List\.|^Array\.|^String\.|^Lean\.)"
)

def load_jsonl(p):
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]

def main():
    dictionary = load_jsonl(ROOT / "data/predictions_v2/dictionary.jsonl")
    groups = load_jsonl(ROOT / "data/mathlib/nodes.jsonl")
    rings = load_jsonl(ROOT / "data/mathlib_rings/nodes.jsonl")
    fields = load_jsonl(ROOT / "data/mathlib_fields1/nodes.jsonl")

    # dependent counts: how many in-scope statements reference a declaration
    depcount = {}
    for rows in (groups, rings):
        for r in rows:
            st = r.get("statement") or ""
            for m in re.finditer(r"[A-Z][A-Za-z0-9_.']+", st):
                depcount[m.group(0)] = depcount.get(m.group(0), 0) + 1

    out = {}
    for pair in dictionary:
        pid = pair["pair_id"]
        heads = pair["realizations_a"]
        side = "field" if pair["tier"] == 2 else "group"
        pool = fields if side == "field" else groups
        hits = []
        for r in pool:
            if r.get("kind") not in ("theorem", "lemma", None):
                continue
            st = r.get("statement") or ""
            if not st or len(st) < 15:
                continue
            if JUNK_PAT.search(r["id"]) or JUNK_PAT.search(st[:60]):
                continue
            if any(h in st or h in r["id"] for h in heads):
                hits.append({
                    "id": r["id"],
                    "statement": st[:400],
                    "dependents": min(depcount.get(r["id"], 0), 200),
                })
        hits.sort(key=lambda h: -h["dependents"])
        out[pid] = {"n_hits": len(hits), "menu": hits[:40]}

    with open(ROOT / "data/predictions_v2/source_menus.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
    for pid, d in out.items():
        print(f"{pid}: {d['n_hits']} source hits")

if __name__ == "__main__":
    main()
