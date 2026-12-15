"""Measure how well the stripped-input layer-2 extraction recovers layer-1 xref edges.

Metrics (written as JSON to data/judson/selfcheck.json):
- recall_pairs / recall_exact: fraction of recoverable xref edges whose (src, dst)
  pair, or exact (src, dst, relation) triple, appears among the stripped-run LLM edges.
- llm_on_xref_pairs: fraction of stripped-run LLM edges landing on xref pairs.
- miss/hit lists for qualitative review.
"""

from __future__ import annotations

import json
from pathlib import Path

DATA = Path("data/judson")


def load_jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> int:
    nodes = load_jsonl(DATA / "nodes.jsonl")
    theorem_like_kinds = {"theorem", "proposition", "lemma", "corollary"}
    theorem_like_ids = {n["id"] for n in nodes if n["kind"] in theorem_like_kinds}

    xref_edges = load_jsonl(DATA / "edges.xref.jsonl")
    stripped = load_jsonl(DATA / "edges.llm.without_xrefs.agent.SWE-2.1-Max.jsonl")
    visible = load_jsonl(DATA / "edges.llm.with_xrefs.agent.SWE-2.1-Max.jsonl")

    llm_pairs = {(e["src"], e["dst"]) for e in stripped}
    llm_triples = {(e["src"], e["dst"], e["relation"]) for e in stripped}
    vis_pairs = {(e["src"], e["dst"]) for e in visible}
    vis_triples = {(e["src"], e["dst"], e["relation"]) for e in visible}
    xref_pair_set = {(e["src"], e["dst"]) for e in xref_edges}

    recoverable = [e for e in xref_edges if e["src"] in theorem_like_ids]
    nonrecoverable = [e for e in xref_edges if e["src"] not in theorem_like_ids]

    def recall(edges, pairs, triples):
        hits_pair = [e for e in edges if (e["src"], e["dst"]) in pairs]
        hits_exact = [e for e in edges if (e["src"], e["dst"], e["relation"]) in triples]
        misses = [e for e in edges if (e["src"], e["dst"]) not in pairs]
        return hits_pair, hits_exact, misses

    s_pair, s_exact, s_miss = recall(recoverable, llm_pairs, llm_triples)
    v_pair, v_exact, v_miss = recall(recoverable, vis_pairs, vis_triples)

    on_xref = [e for e in stripped if (e["src"], e["dst"]) in xref_pair_set]

    # relation mismatches: pair recovered but with the other relation
    rel_mismatch = [e for e in s_pair if (e["src"], e["dst"], e["relation"]) not in llm_triples]

    result = {
        "xref_edges_total": len(xref_edges),
        "xref_edges_recoverable_theorem_like_src": len(recoverable),
        "xref_edges_from_examples_not_recoverable": len(nonrecoverable),
        "stripped_run": {
            "llm_edges": len(stripped),
            "recall_pairs": f"{len(s_pair)}/{len(recoverable)}",
            "recall_pairs_frac": round(len(s_pair) / len(recoverable), 4) if recoverable else None,
            "recall_exact_relation": f"{len(s_exact)}/{len(recoverable)}",
            "recall_exact_frac": round(len(s_exact) / len(recoverable), 4) if recoverable else None,
            "relation_mismatch_pairs": [
                {"src": e["src"], "dst": e["dst"], "xref_relation": e["relation"]} for e in rel_mismatch
            ],
            "missed_xref_edges": [
                {"src": e["src"], "dst": e["dst"], "relation": e["relation"]} for e in s_miss
            ],
            "llm_edges_on_xref_pairs": f"{len(on_xref)}/{len(stripped)}",
            "llm_edges_on_xref_pairs_frac": round(len(on_xref) / len(stripped), 4) if stripped else None,
        },
        "with_xrefs_run": {
            "llm_edges": len(visible),
            "recall_pairs": f"{len(v_pair)}/{len(recoverable)}",
            "recall_pairs_frac": round(len(v_pair) / len(recoverable), 4) if recoverable else None,
            "recall_exact_relation": f"{len(v_exact)}/{len(recoverable)}",
            "recall_exact_frac": round(len(v_exact) / len(recoverable), 4) if recoverable else None,
            "missed_xref_edges": [
                {"src": e["src"], "dst": e["dst"], "relation": e["relation"]} for e in v_miss
            ],
        },
        "nonrecoverable_xref_edges": [
            {"src": e["src"], "dst": e["dst"], "relation": e["relation"]} for e in nonrecoverable
        ],
    }
    out = DATA / "selfcheck.json"
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({k: v for k, v in result.items() if not isinstance(v, list)}, indent=2)[:1200])
    print("stripped recall:", result["stripped_run"]["recall_pairs"], "exact:", result["stripped_run"]["recall_exact_relation"])
    print("visible recall:", result["with_xrefs_run"]["recall_pairs"], "exact:", result["with_xrefs_run"]["recall_exact_relation"])
    print("on-xref-pairs:", result["stripped_run"]["llm_edges_on_xref_pairs"])
    print("missed:", json.dumps(result["stripped_run"]["missed_xref_edges"], indent=1))
    print("visible missed:", json.dumps(result["with_xrefs_run"]["missed_xref_edges"], indent=1))
    print("nonrecoverable:", json.dumps(result["nonrecoverable_xref_edges"], indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
