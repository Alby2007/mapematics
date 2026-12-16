"""Consolidate D1/D2 outcomes into the final outcome tables per tier and
generator. D2 agent/disproof outcomes are manual work products in
lean/predictions_v2/agent/ registered in data/predictions_v2/d2_manual.jsonl."""
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def load_jsonl(p):
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def main():
    cands = load_jsonl(ROOT / "data/predictions_v2/candidates_v2.jsonl")
    d1 = json.load(open(ROOT / "data/predictions_v2/d1_results.json"))
    d2auto_p = ROOT / "data/predictions_v2/d2_automation.json"
    d2auto = json.load(open(d2auto_p)) if d2auto_p.exists() else {}
    d2man_p = ROOT / "data/predictions_v2/d2_manual.jsonl"
    d2man = {r["id"]: r for r in load_jsonl(d2man_p)} if d2man_p.exists() else {}

    outcomes = {}
    for c in cands:
        rid = c["id"]
        o = {"id": rid, "generator": c["generator"], "pair_id": c.get("pair_id"),
             "tier": c.get("tier"), "rank": c["rank"]}
        d1r = d1.get(rid, {})
        o["d1_outcome"] = d1r.get("outcome", "untested")
        o["d1_lemma"] = d1r.get("lemma")
        # D2 layering
        final = o["d1_outcome"]
        auto_closed = any(v.get("closed") for k, v in d2auto.items() if k.startswith(rid + "|"))
        if final not in ("known_in_mathlib", "circular"):
            if auto_closed:
                final = "proved_not_in_mathlib"
                o["proof_method"] = "automation"
            elif rid in d2man:
                final = d2man[rid]["outcome"]
                o["proof_method"] = d2man[rid].get("method")
                o["proof_file"] = d2man[rid].get("file")
            else:
                final = "open" if final == "not_known" else final
        o["final_outcome"] = final
        outcomes[rid] = o

    json.dump(outcomes, open(ROOT / "data/predictions_v2/d2_outcomes.json", "w"), indent=1)

    # retrodiction tables per tier and generator
    def table(rows):
        c = Counter(r["final_outcome"] if r["final_outcome"] != "not_known" else "not_known" for r in rows)
        total = len(rows)
        return {**c, "total": total,
                "retrodiction": round(c.get("known_in_mathlib", 0) / total, 3) if total else 0}

    by_tier = {}
    for tier in (1, 2, None):
        rows = [o for o in outcomes.values() if o["tier"] == tier]
        if rows:
            by_tier[str(tier)] = table(rows)
    by_gen = {}
    for gen in ("transfer", "structural", "unification"):
        rows = [o for o in outcomes.values() if o["generator"] == gen]
        by_gen[gen] = table(rows)

    print("retrodiction by tier:", json.dumps(by_tier, indent=1))
    print("retrodiction by generator:", json.dumps(by_gen, indent=1))
    summary = {"by_tier": by_tier, "by_generator": by_gen,
               "overall": table(list(outcomes.values()))}
    json.dump(summary, open(ROOT / "data/predictions_v2/retrodiction_summary.json", "w"), indent=1)


if __name__ == "__main__":
    main()
