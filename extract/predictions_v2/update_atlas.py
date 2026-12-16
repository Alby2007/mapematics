"""Update the atlas prediction layer with v2 candidates colored by outcome.
Keeps the Brief-7 layer untouched; adds v2 links alongside with generator
and tier metadata."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def load_jsonl(p):
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def main():
    atlas = json.load(open(ROOT / "viewer/data/atlas.json", encoding="utf-8"))
    cands = load_jsonl(ROOT / "data/predictions_v2/candidates_v2.jsonl")
    d1 = json.load(open(ROOT / "data/predictions_v2/d1_results.json"))
    d2p = ROOT / "data/predictions_v2/d2_outcomes.json"
    d2 = json.load(open(d2p)) if d2p.exists() else {}

    node_ids = {n["id"] for n in atlas["nodes"]}

    # drop any prior v2 links (idempotent regeneration)
    atlas["links"] = [l for l in atlas["links"]
                      if not str(l.get("evidence", {}).get("prediction_id", "")).startswith(("t-", "s-", "u-"))
                      or l.get("evidence", {}).get("version") != 2]

    added = 0
    finals = {}
    fp = ROOT / "data/predictions_v2/final_outcomes.jsonl"
    if fp.exists():
        for line in open(fp, encoding="utf-8"):
            r = json.loads(line)
            finals[r["id"]] = r
    for c in cands:
        outcome = finals.get(c["id"], {}).get("final_outcome") or d1.get(c["id"], {}).get("outcome", "untested")
        if c["id"] in d2:
            outcome = d2[c["id"]].get("outcome", outcome)
        pair = c.get("pair_id")
        # anchor nodes: use the pair's layer concepts where they exist, else discipline hubs
        if pair:
            src_key = pair
        else:
            src_key = c.get("hole") or c.get("gap") or c["id"]
        link = {
            "src": src_key,
            "dst": f"prediction:{c['id']}",
            "type": "prediction",
            "disciplines": ["group_theory" if (c.get("tier") == 1) else "field_theory", "ring_theory"],
            "outcome": outcome,
            "version": 2,
            "evidence": {
                "kind": "prediction",
                "version": 2,
                "prediction_id": c["id"],
                "generator": c["generator"],
                "tier": c.get("tier"),
                "nl_statement": c["natural_language"][:200],
                "rank": c["rank"],
            },
        }
        atlas["links"].append(link)
        added += 1

    atlas["stats"]["predictions_v2"] = {
        "candidates": len(cands),
        "outcomes": {},
    }
    for c in cands:
        o = d1.get(c["id"], {}).get("outcome", "untested")
        if c["id"] in d2:
            o = d2[c["id"]].get("outcome", o)
        atlas["stats"]["predictions_v2"]["outcomes"][o] = \
            atlas["stats"]["predictions_v2"]["outcomes"].get(o, 0) + 1

    with open(ROOT / "viewer/data/atlas.json", "w", encoding="utf-8") as f:
        json.dump(atlas, f, ensure_ascii=False)
    print(f"atlas updated: {added} v2 prediction links, outcomes {atlas['stats']['predictions_v2']['outcomes']}")


if __name__ == "__main__":
    main()
