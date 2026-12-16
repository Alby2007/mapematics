"""E2.1: statement-similarity analogy detector.

Embeds every concept's defining Judson statement with field-specific vocabulary
masked (extract/bridges/masking.py) and ranks cross-field concept pairs by
cosine similarity of the masked embeddings.

Output: data/bridges/analogies_statement.jsonl
  {group_concept, ring_concept, score, group_text, ring_text} sorted by score desc.

Deterministic: fastembed all-MiniLM-L6-v2 on CPU, fixed model, no randomness.

Usage: PYTHONIOENCODING=utf-8 .venv/Scripts/python -m extract.bridges.statement_similarity
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np

from .masking import mask_text

ROOT = Path(__file__).resolve().parents[2]

RING_CHAPTERS = ("rings", "poly", "domains")


def chapter_of_node(nid: str) -> str:
    s = nid.split("-")
    if len(s) > 1 and s[0] in ("term", "judson", "example"):
        return s[1]
    return s[0]


def load_concepts() -> tuple[dict, dict]:
    """Return (group_concepts, ring_concepts) as {id: text} from defining statements."""
    concepts = [json.loads(l) for l in open(ROOT / "data/concepts_rings/judson_concepts.jsonl", encoding="utf-8") if l.strip()]
    judson_nodes = {n["id"]: n for n in [json.loads(l) for l in open(ROOT / "data/judson_rings/nodes.jsonl", encoding="utf-8") if l.strip()]}

    group, ring = {}, {}
    for c in concepts:
        defining = None
        for r in c.get("realizations", []):
            if r["source"] == "judson" and r["role"] == "defines":
                defining = r["node_id"]
                break
        if not defining:
            continue
        node = judson_nodes.get(defining) or {}
        statement = (node.get("statement") or "").strip()
        if not statement:
            continue
        chapter = chapter_of_node(defining)
        text = c.get("name", "") + ". " + statement
        if chapter in RING_CHAPTERS:
            ring[c["id"]] = text
        else:
            group[c["id"]] = text
    return group, ring


_MODEL = None


def embed_texts(texts: list[str], already_masked: bool = False):
    """Embed texts with the fixed model (BAAI/bge-small-en-v1.5), L2-normalised.
    Shared by the statement detector and the proof-reuse detector (B3)."""
    import numpy as np
    global _MODEL
    if _MODEL is None:
        from fastembed import TextEmbedding
        _MODEL = TextEmbedding(model_name="BAAI/bge-small-en-v1.5")
    masked = [t[:1200] if already_masked else mask_text(t)[:1200] for t in texts]
    vecs = list(_MODEL.embed(masked))
    arr = np.array(vecs)
    norms = np.linalg.norm(arr, axis=1, keepdims=True)
    norms[norms == 0] = 1.0
    return arr / norms


def main() -> int:
    group, ring = load_concepts()
    print(f"concepts with statements: {len(group)} group, {len(ring)} ring")

    def embed(texts: list[str]):
        return embed_texts(texts)

    gids = sorted(group)
    rids = sorted(ring)
    print("embedding group concepts...")
    gv = embed([group[i] for i in gids])
    print("embedding ring concepts...")
    rv = embed([ring[i] for i in rids])

    sims = gv @ rv.T  # (n_group, n_ring)

    pairs = []
    for gi, gid in enumerate(gids):
        for ri, rid in enumerate(rids):
            score = float(sims[gi, ri])
            pairs.append({
                "group_concept": gid,
                "ring_concept": rid,
                "score": round(score, 4),
                "group_masked": mask_text(group[gid])[:220],
                "ring_masked": mask_text(ring[rid])[:220],
            })
    pairs.sort(key=lambda p: -p["score"])

    out = ROOT / "data/bridges/analogies_statement.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        for p in pairs:
            fh.write(json.dumps(p, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(pairs)} pairs to {out.relative_to(ROOT)}")
    print("top 10:")
    for p in pairs[:10]:
        print(f"  {p['score']:.3f}  {p['group_concept']} <-> {p['ring_concept']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
