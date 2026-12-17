"""Order-theory bridges (Brief 10 D2): run the frozen v3 correspondence
detection shapes and the statement/proof-reuse analogy detectors between
order_theory and each of the four algebra disciplines.

The detection shapes, junk filter, family normalization and scoring formula
are imported unchanged from correspondences_v3 (frozen). The only additions:
order nodes (data/mathlib_order/nodes.jsonl) join the pool tagged
order_theory, the discipline set gains order_theory, and candidates are
filtered to order-involving bridges. Null comparison: discipline-label
permutation over the order+algebra node pool, fixed seed, 25 trials, as in
the structural-analogy null of Brief 6/9.

Usage: python -m extract.bridges.order_bridges
"""

from __future__ import annotations

import json
import random
from collections import defaultdict
from pathlib import Path

from extract.bridges.correspondences_v3 import (
    DISCIPLINES, SHAPE_SCORE, detect_shapes, family_key, is_junk,
)
from extract.mathlib.tag_disciplines_fields import discipline_for
from extract.scoring.lift import load_jsonl

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data/bridges_order"
ALL_DISCIPLINES = DISCIPLINES + ("order_theory",)


def load_pool():
    """Replicates v3's node loading, then adds the order extraction."""
    nodes = load_jsonl(ROOT / "data/mathlib_fields1/nodes.jsonl")
    by_id = {n["id"]: n for n in nodes}
    boundary_rows = []
    for bp in ("boundary_types.jsonl", "boundary_types2.jsonl", "boundary_types3.jsonl"):
        p = ROOT / "data/mathlib_fields1" / bp
        if p.exists():
            boundary_rows.extend(load_jsonl(p))
    for row in boundary_rows:
        nid = row["name"]
        if nid in by_id:
            by_id[nid]["statement"] = row.get("statement") or ""
            by_id[nid]["_module"] = row.get("module") or ""
        else:
            row["id"] = nid
            row["discipline"] = "boundary"
            row["_module"] = row.get("module") or ""
            by_id[nid] = row
    # order extraction joins as order_theory
    n_order = 0
    opath = ROOT / "data/mathlib_order/nodes.jsonl"
    for row in load_jsonl(opath):
        nid = row.get("name") or row.get("id")
        if not nid or nid in by_id:
            continue
        by_id[nid] = {
            "id": nid,
            "statement": row.get("statement") or row.get("type") or "",
            "kind": row.get("kind") or "",
            "discipline": "order_theory",
            "_module": row.get("module") or "",
        }
        n_order += 1
    print(f"order nodes added: {n_order}")
    return by_id


def resolve_disciplines(by_id):
    def resolve_module(n):
        return n.get("_module") or n.get("module") or ""
    for n in by_id.values():
        if n.get("discipline") in ALL_DISCIPLINES:
            n["_discipline_resolved"] = n["discipline"]
        else:
            n["_discipline_resolved"] = discipline_for(resolve_module(n))
        n["_discipline_v3"] = n["_discipline_resolved"]


def detect(by_id, disc_perm=None):
    """Run the frozen shapes; disc_perm optionally permutes discipline labels
    for the null comparison."""
    def disc_of(tok):
        n = by_id.get(tok)
        if n is None:
            return None
        d = n.get("_discipline_resolved")
        return disc_perm.get(d, d) if disc_perm else d

    def head_kind(tok):
        n = by_id.get(tok)
        return n.get("kind") if n else None

    candidates = []
    for n in by_id.values():
        nid = n["id"]
        if not n.get("statement") or is_junk(nid):
            continue
        res = detect_shapes(n, disc_of, head_kind, disc_of)
        if not res:
            continue
        shapes, token_dics, own_d = res
        if not shapes:
            continue
        own_eff = disc_perm.get(own_d, own_d) if disc_perm else own_d
        discs = set(token_dics)
        if own_eff in ALL_DISCIPLINES:
            discs.add(own_eff)
        # D2 detection rule (fixed before running): order-theoretic content in
        # mathlib statements is carried by notation (≃o, ↪o, odual) that never
        # surfaces as an identifier token, so token resolution alone cannot
        # see it. The order_correspondence shape firing is therefore counted
        # as order_theory involvement, exactly as an OrderIso token would be.
        if "order_correspondence" in shapes:
            discs.add("order_theory")
        if len(discs) < 2 and "property_transfer" not in shapes:
            continue
        # order-involving bridges only
        if "order_theory" not in discs:
            continue
        candidates.append({
            "mathlib_node": nid,
            "kind": n.get("kind"),
            "own_discipline": own_eff,
            "disciplines": sorted(discs),
            "n_disciplines": len(discs),
            "shapes": shapes,
            "statement": (n.get("statement") or "")[:500],
        })
    return candidates


def score_families(candidates):
    families = defaultdict(list)
    for c in candidates:
        families[family_key(c["mathlib_node"])].append(c)
    rows = []
    for fkey, members in families.items():
        all_shapes = sorted({s for m in members for s in m["shapes"]}, key=lambda s: -SHAPE_SCORE[s])
        shape_score = max(SHAPE_SCORE[s] for s in all_shapes)
        n_disc = max(m["n_disciplines"] for m in members)
        kinds = {m["kind"] for m in members}
        kind_bonus = 5 if "theorem" in kinds else (3 if "definition" in kinds else 0)
        score = shape_score + 8 * (n_disc - 1) + kind_bonus
        discs = sorted({d for m in members for d in m["disciplines"]})
        rows.append({
            "family": fkey,
            "score": score,
            "shapes": all_shapes,
            "disciplines": discs,
            "members": [{"node": m["mathlib_node"], "statement": m["statement"][:240]} for m in members[:4]],
        })
    rows.sort(key=lambda r: -r["score"])
    return rows


def main() -> int:
    OUT.mkdir(exist_ok=True)
    by_id = load_pool()
    resolve_disciplines(by_id)
    candidates = detect(by_id)
    print(f"order-bridge candidates: {len(candidates)}")
    rows = score_families(candidates)
    print(f"families: {len(rows)}")
    by_shape = defaultdict(int)
    for r in rows:
        for s in r["shapes"]:
            by_shape[s] += 1
    print("per shape:", dict(by_shape))

    # per algebra-discipline breakdown
    per_pair = defaultdict(int)
    for r in rows:
        for d in r["disciplines"]:
            if d != "order_theory":
                per_pair[f"order_theory-{d}"] += 1
    print("per pair:", dict(per_pair))

    # null comparison: permute the four algebra labels among themselves plus
    # order, keeping the partition sizes fixed; count order-involving families
    rng = random.Random(20261217)
    labels = list(ALL_DISCIPLINES)
    null_counts = []
    for _ in range(25):
        perm = dict(zip(labels, rng.sample(labels, len(labels))))
        nc = len(score_families(detect(by_id, disc_perm=perm)))
        null_counts.append(nc)
    null_counts.sort()
    real = len(rows)
    mean = sum(null_counts) / len(null_counts)
    print(f"null family counts: mean {mean:.1f}, max {max(null_counts)}, real {real}")

    with open(OUT / "correspondences_order.jsonl", "w", encoding="utf-8", newline="\n") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    with open(OUT / "null_comparison.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump({
            "trials": 25, "seed": 20261217,
            "method": "discipline-label permutation over the five discipline labels, partition sizes fixed",
            "null_mean": mean, "null_max": max(null_counts), "real_families": real,
            "null_counts": null_counts,
        }, f, indent=2)
    print(f"wrote {len(rows)} rows + null comparison")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
