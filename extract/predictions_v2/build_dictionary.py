"""Brief 8 Part B — dictionary v2 builder (freeze 1 input).

Implements the pre-registered admission mechanics from decisions.md:
consolidate statement-level cross-author evidence to concept pairs, map to
the merged concept layer, apply the gates, emit candidates for hand-authored
translation maps. The translation maps themselves live in
extract/predictions_v2/translation_maps.py — the frozen artifact is the join.
"""
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))


def load_jsonl(p):
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def concept_key(cid):
    c = re.sub(r"-(example|theorem|lemma|corollary|proposition|exercise|definition|remark).*$", "", cid)
    c = re.sub(r"-\d+$", "", c)
    return c


TWIN_SETS = [
    {"MonoidHom", "AddMonoidHom"},
    {"Subgroup", "AddSubgroup"},
    {"IsCyclic", "IsAddCyclic"},
    {"MonoidHom.ker", "AddMonoidHom.ker"},
    {"QuotientGroup.Quotient.group", "QuotientAddGroup.Quotient.addGroup"},
]


def twins(a, b):
    for s in TWIN_SETS:
        if a in s and b in s:
            return True
    return False


def consolidate():
    """Evidence pairs -> consolidated concept pairs with evidence records."""
    out = {}
    for f, run in [("data/bridges/cross_jg_er/statement.jsonl", "cross_jg_er"),
                   ("data/bridges/cross_eg_jr/statement.jsonl", "cross_eg_jr")]:
        rows = load_jsonl(ROOT / f)
        rows.sort(key=lambda r: -float(r["score"]))
        top = rows[:200]
        pairs = defaultdict(list)
        for r in top:
            g, rr = r["group_concept"], r["ring_concept"]
            pairs[(concept_key(g), concept_key(rr))].append((float(r["score"]), g, rr))
        for (g, rr), hits in pairs.items():
            best = max(hits)
            if best[0] < 0.80:
                continue
            key = (g, rr)
            rec = out.setdefault(key, {"runs": [], "best_score": 0.0, "n_hits": 0})
            rec["runs"].append(run)
            rec["best_score"] = max(rec["best_score"], best[0])
            rec["n_hits"] += len(hits)
    # proof-reuse pairs: every one is admissible evidence
    for r in load_jsonl(ROOT / "data/bridges/analogies_proofreuse.jsonl"):
        key = (concept_key(r["group_concept"]), concept_key(r["ring_concept"]))
        rec = out.setdefault(key, {"runs": [], "best_score": 0.0, "n_hits": 0})
        if "proofreuse" not in rec["runs"]:
            rec["runs"].append("proofreuse")
        rec["best_score"] = max(rec["best_score"], float(r.get("similarity", r.get("score", 0))))
        rec["n_hits"] += 1
    return out


def main():
    evidence = consolidate()
    concepts = {c["id"]: c for c in load_jsonl(ROOT / "data/concepts_fields/concepts.jsonl")}

    # evidence-id -> merged concept id resolution: exact, then prefix/suffix match
    def resolve(eid):
        if eid in concepts:
            return eid
        # evidence ids sometimes carry chapter prefixes; try containment both ways
        cands = [k for k in concepts if k == eid or k.endswith("-" + eid) or eid.endswith("-" + k)]
        return cands[0] if len(cands) == 1 else None

    rows = []
    rejected = defaultdict(list)
    for (g, r), ev in sorted(evidence.items(), key=lambda kv: -kv[1]["best_score"]):
        gc, rc = resolve(g), resolve(r)
        if not gc or not rc:
            rejected["unmapped"].append((g, r))
            continue
        if gc == rc:
            rejected["same_concept"].append((g, r))
            continue
        a, b = concepts[gc], concepts[rc]
        if a.get("discipline") == b.get("discipline"):
            rejected["same_discipline"].append((g, r))
            continue
        if a.get("kind") != b.get("kind"):
            rejected["kind_mismatch"].append((g, r))
            continue
        ra = [x["node_id"] for x in a.get("realizations", []) if x.get("source") == "mathlib"]
        rb = [x["node_id"] for x in b.get("realizations", []) if x.get("source") == "mathlib"]
        if set(ra) & set(rb):
            rejected["shared_realization"].append((g, r))
            continue
        if any(twins(x, y) for x in ra for y in rb):
            rejected["additive_twin"].append((g, r))
            continue
        rows.append({
            "concept_a": gc, "concept_b": rc,
            "discipline_a": a.get("discipline"), "discipline_b": b.get("discipline"),
            "kind": a.get("kind"),
            "realizations_a": ra, "realizations_b": rb,
            "evidence": {"runs": ev["runs"], "best_score": round(ev["best_score"], 4), "n_hits": ev["n_hits"]},
        })

    print(f"consolidated evidence pairs: {len(evidence)}")
    print(f"admitted candidates pre-map: {len(rows)}")
    for why, lst in sorted(rejected.items()):
        print(f"  rejected {why}: {len(lst)}")
    print()
    for row in rows[:40]:
        print(f"  {row['evidence']['best_score']:.3f} [{row['kind']}] {row['concept_a']} ({row['discipline_a']}) <-> {row['concept_b']} ({row['discipline_b']})")
        print(f"       A: {row['realizations_a'][:2]}  B: {row['realizations_b'][:2]}")

    out = ROOT / "data/predictions_v2/dictionary_candidates.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + "\n")
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
