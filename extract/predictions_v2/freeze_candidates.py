"""Freeze 2: rank all well-formed non-circular candidates with the pre-registered
formula, apply diversity caps, emit candidates_v2/top_v2/baseline_v2.

Ranking (pre-registered in decisions.md before generation):
    score = 10 * pair_score + 2 * ln(1 + dependents) + centrality_bonus
"""
import hashlib
import json
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "extract" / "predictions_v2"))
sys.path.insert(0, str(ROOT / "extract" / "predictions_v2" / "authored"))

OUT = ROOT / "data" / "predictions_v2"


def load_jsonl(p):
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def dependents_index():
    """Number of in-scope statements referencing each declaration id."""
    import re
    idx = {}
    for f in ("data/mathlib/nodes.jsonl", "data/mathlib_rings/nodes.jsonl",
              "data/mathlib_fields1/nodes.jsonl"):
        for line in open(ROOT / f, encoding="utf-8"):
            st = json.loads(line).get("statement") or ""
            for m in re.finditer(r"[A-Z][A-Za-z0-9_.']+", st):
                idx[m.group(0)] = idx.get(m.group(0), 0) + 1
    return idx


def main():
    from translation_maps import ENTRIES
    pair_scores = {}
    for e in ENTRIES:
        if e["tier"] == 1:
            pair_scores[e["pair_id"]] = e["evidence"]["best_score"]
        else:
            pair_scores[e["pair_id"]] = 0.85  # pre-registered constant for tier 2

    # centrality: realizations of merged-layer concepts
    concepts = {json.loads(l)["id"]: json.loads(l)
                for l in open(ROOT / "data/concepts_fields/concepts.jsonl", encoding="utf-8")}
    layer_realizations = set()
    for c in concepts.values():
        for rz in c.get("realizations", []):
            if rz.get("source") == "mathlib":
                layer_realizations.add(rz["node_id"])

    deps = dependents_index()

    import batch1_kernel_hom, batch2_quotient_iso, batch3_subgroup_units
    import batch4_tier2a, batch5_tier2b, batch6_structural, batch7_unification
    ALL = (batch1_kernel_hom.CANDIDATES + batch2_quotient_iso.CANDIDATES +
           batch3_subgroup_units.CANDIDATES + batch4_tier2a.CANDIDATES +
           batch5_tier2b.CANDIDATES + batch6_structural.CANDIDATES +
           batch7_unification.CANDIDATES)

    gates = json.load(open(ROOT / "data/predictions_v2/gate_results.json"))

    rows = []
    untranslatable = []
    circular = []
    for c in ALL:
        g = gates.get(c["id"])
        if g is None:
            # structural/unification not yet gated — handled separately
            continue
        if not g["ok"]:
            untranslatable.append({"id": c["id"], "error": (g["errors"] or ["?"])[0][:300]})
            continue
        if g.get("circular"):
            circular.append({"id": c["id"], "reason": g.get("circular_reason")})
            continue
        src = c.get("source_decl")
        dep = min(deps.get(src, 0), 200) if src else 0
        ps = pair_scores.get(c.get("pair_id") or "", 0.85)
        cent = 3 if src in layer_realizations else 0
        score = 10 * ps + 2 * math.log1p(dep) + cent
        rows.append({
            "id": c["id"],
            "generator": c.get("generator", "transfer"),
            "pair_id": c.get("pair_id"),
            "tier": next((e["tier"] for e in ENTRIES if e["pair_id"] == c.get("pair_id")), None),
            "source_decl": src,
            "natural_language": c["natural_language"],
            "lean_stmt": c["lean_stmt"],
            "translation_note": c["translation_note"],
            "score_parts": {"pair_score": ps, "dependents": dep, "centrality": cent},
            "score": round(score, 4),
        })

    rows.sort(key=lambda r: (-r["score"], r["id"]))
    for i, r in enumerate(rows, 1):
        r["rank"] = i

    # top list with diversity caps
    top = []
    pair_count = {}
    transfers = [r for r in rows if r["generator"] == "transfer"]
    structs = [r for r in rows if r["generator"] == "structural"]
    unifs = [r for r in rows if r["generator"] == "unification"]
    for r in transfers:
        if len([t for t in top if t["generator"] == "transfer"]) >= 40:
            break
        pc = pair_count.get(r["pair_id"], 0)
        if pc >= 4:
            continue
        pair_count[r["pair_id"]] = pc + 1
        top.append(r)
    nstruct = 0
    for r in structs:
        if nstruct >= 20:
            break
        top.append(r)
        nstruct += 1
    if len(unifs) <= 20:
        top.extend(unifs)
    top_ids = {r["id"] for r in top}

    # baseline: seed 8 pre-registered
    rng = random.Random(8)
    base_pool_t = [r for r in transfers if r["id"] not in top_ids]
    base_pool_s = [r for r in structs if r["id"] not in top_ids]
    baseline = rng.sample(base_pool_t, min(20, len(base_pool_t))) + \
        rng.sample(base_pool_s, min(10, len(base_pool_s)))

    OUT.mkdir(exist_ok=True)
    for name, data in [("candidates_v2.jsonl", rows), ("top_v2.jsonl", top),
                       ("baseline_v2.jsonl", baseline)]:
        with open(OUT / name, "w", encoding="utf-8", newline="\n") as f:
            for r in data:
                f.write(json.dumps(r, sort_keys=True) + "\n")
        print(f"{name}: {len(data)} rows sha256 {hashlib.sha256((OUT / name).read_bytes()).hexdigest()[:16]}")

    attrition = {"untranslatable": untranslatable, "circular_rejected": circular}
    with open(OUT / "attrition_v2.json", "w", encoding="utf-8") as f:
        json.dump(attrition, f, indent=1)
    print(f"attrition: {len(untranslatable)} untranslatable, {len(circular)} circular_rejected")
    print(f"generators in candidates: transfer {len(transfers)}, structural {len(structs)}, unification {len(unifs)}")


if __name__ == "__main__":
    main()
