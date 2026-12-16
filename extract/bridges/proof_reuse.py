"""B3 (Brief 5): cross-discipline proof reuse detector.

A ring concept whose PROOF cites a group concept, where the two statements are
also similar, is a candidate analogy. Judson-only: Ernst is inquiry-based and
has almost no proofs, so this detector cannot run on Ernst — stated in the
output metadata as the brief requires.

Method: take every judson proof_uses cross-discipline edge (ring -> group),
compute the masked statement similarity of the pair (same masking and embedding
as E2.1), and score = similarity + CITATION_BOOST (the citation is evidence on
its own: the author himself reused the group argument for the ring proof).

Output: data/bridges/analogies_proofreuse.jsonl sorted desc.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.proof_reuse
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

CITATION_BOOST = 0.15
RING_CHAPTERS = ("rings", "poly", "domains")


def chapter_of_node(nid: str) -> str:
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


def main() -> int:
    from extract.bridges.masking import mask_text
    from extract.bridges.statement_similarity import embed_texts

    edges = [json.loads(l) for l in open(ROOT / "data/judson_rings/edges.jsonl", encoding="utf-8") if l.strip()]
    nodes = {n["id"]: n for n in (json.loads(l) for l in open(ROOT / "data/judson_rings/nodes.jsonl", encoding="utf-8") if l.strip())}
    concepts = [json.loads(l) for l in open(ROOT / "data/concepts_rings/judson_concepts.jsonl", encoding="utf-8") if l.strip()]

    node_to_concept = {}
    for c in concepts:
        for r in c.get("realizations", []):
            if r["source"] == "judson":
                node_to_concept.setdefault(r["node_id"], c["id"])

    cross_proof = [
        e for e in edges
        if e.get("cross_discipline") and e["relation"] == "proof_uses"
    ]
    print(f"cross-discipline proof_uses edges: {len(cross_proof)}")

    pairs = []
    for e in cross_proof:
        src_c = node_to_concept.get(e["src"])
        dst_c = node_to_concept.get(e["dst"])
        if not src_c or not dst_c:
            continue
        # assign disciplines by chapter, not by edge direction: the forward
        # reference (cyclic-theorem-6 citing the zeros corollary) runs backwards
        src_ring = chapter_of_node(e["src"]) in RING_CHAPTERS
        dst_ring = chapter_of_node(e["dst"]) in RING_CHAPTERS
        if src_ring == dst_ring:
            continue
        if src_ring:
            gc, rc = dst_c, src_c
        else:
            gc, rc = src_c, dst_c
        src_stmt = (nodes.get(e["src"]) or {}).get("statement") or ""
        dst_stmt = (nodes.get(e["dst"]) or {}).get("statement") or ""
        pairs.append({
            "group_concept": gc,
            "ring_concept": rc,
            "src_node": e["src"],
            "dst_node": e["dst"],
            "src_masked": mask_text(src_stmt)[:220],
            "dst_masked": mask_text(dst_stmt)[:220],
        })

    if pairs:
        texts = [p["src_masked"] for p in pairs] + [p["dst_masked"] for p in pairs]
        embs = embed_texts(texts, already_masked=True)
        n = len(pairs)
        for i, p in enumerate(pairs):
            a, b = embs[i], embs[n + i]
            sim = float(sum(x * y for x, y in zip(a, b)) / max(
                (sum(x * x for x in a) ** 0.5) * (sum(y * y for y in b) ** 0.5), 1e-9))
            p["similarity"] = round(sim, 5)
            p["score"] = round(min(sim + CITATION_BOOST, 1.0), 5)
        pairs.sort(key=lambda p: -p["score"])

    out = ROOT / "data/bridges/analogies_proofreuse.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for p in pairs:
            fh.write(json.dumps(p, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(pairs)} cited pairs; scores:")
    for p in pairs:
        print(f"  {p['score']:.4f} (sim {p['similarity']:.4f})  {p['group_concept']} <-> {p['ring_concept']}")
    print("note: judson-only detector — Ernst has almost no proofs (inquiry-based)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
