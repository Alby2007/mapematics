"""D3: near-duplicate search for proved_not_in_mathlib candidates.
exact? misses reformulations, so for each such candidate list the 5 nearest
mathlib declarations by name/docstring/statement similarity, with a one-line
comparison. No novelty claims — output feeds independent review."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def tokenize(text):
    return set(re.findall(r"[A-Za-z][A-Za-z0-9_']+", text.lower())) - {
        "type", "the", "for", "and", "iff", "forall", "exists", "theorem", "with"}


def similarity(a_tokens, b_tokens):
    if not a_tokens or not b_tokens:
        return 0.0
    return len(a_tokens & b_tokens) / len(a_tokens | b_tokens)


def load_scope():
    rows = []
    for f in ("data/mathlib/nodes.jsonl", "data/mathlib_rings/nodes.jsonl",
              "data/mathlib_fields1/nodes.jsonl"):
        for line in open(ROOT / f, encoding="utf-8"):
            r = json.loads(line)
            if r.get("statement"):
                rows.append({"id": r["id"], "statement": r["statement"],
                             "tokens": tokenize(r["id"].replace(".", " ") + " " + r["statement"])})
    return rows


def nearest(cand, scope, k=5):
    ctoks = tokenize(cand["natural_language"] + " " + re.sub(r"[{}\[\]()]", " ", cand["lean_stmt"]))
    scored = []
    for r in scope:
        s = similarity(ctoks, r["tokens"])
        if s > 0:
            scored.append((s, r))
    scored.sort(key=lambda x: -x[0])
    out = []
    for s, r in scored[:k]:
        out.append({"declaration": r["id"], "similarity": round(s, 3),
                    "statement": r["statement"][:200],
                    "comparison": ""})  # comparison lines written by agent in the report
    return out


def main():
    d2p = ROOT / "data/predictions_v2/d2_outcomes.json"
    outcomes = json.load(open(d2p)) if d2p.exists() else {}
    proved = [rid for rid, r in outcomes.items() if r.get("outcome") == "proved_not_in_mathlib"]
    if not proved:
        print("no proved_not_in_mathlib candidates — nothing to do")
        return
    cands = {r["id"]: r for r in
             (json.loads(l) for l in open(ROOT / "data/predictions_v2/candidates_v2.jsonl", encoding="utf-8"))}
    scope = load_scope()
    result = {}
    for rid in proved:
        result[rid] = nearest(cands[rid], scope)
        print(f"{rid}: nearest = {[n['declaration'] for n in result[rid]]}")
    json.dump(result, open(ROOT / "data/predictions_v2/d3_nearest.json", "w"), indent=1)


if __name__ == "__main__":
    main()
