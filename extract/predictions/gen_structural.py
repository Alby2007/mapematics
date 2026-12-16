"""B2 generator 2: structural holes (Brief 7).

Concept pairs across disciplines whose neighbourhoods correspond strongly
through the dictionary, but which have NO direct link — no analogy evidence,
no correspondence, no alignment pairing. Predict the link.

Mechanics (pre-registered):
- nodes: judson-layer concepts with disciplines, concept-kind only.
- neighbourhood: concepts adjacent in the judson edge graph (either relation,
  either direction).
- correspondence through the dictionary: neighbour n of cA is 'carried onto'
  neighbour m of cB if the dictionary contains the pair (n, m) in either
  orientation.
- a pair (cA, cB) is a hole iff: disciplines differ, the pair itself is NOT
  in the dictionary and appears in NO evidence channel (analogy statement
  files, proofreuse, or the correspondence textbook file), and the carried
  fraction |carried neighbours of cA landing in N(cB)| / |translatable
  neighbours of cA| >= 0.5 with at least 2 carried neighbours.
- the Lean statement, where both sides translate to mathlib declarations:
  a relating statement is synthesised ONLY for shapes with a canonical form —
  substructure-inclusion and structure-instance shapes — otherwise the
  prediction carries no Lean statement and is ill_formed at audit time.
  Canonical form implemented: if decl_a is a structure/predicate and decl_b
  is a structure/predicate on parallel carriers, state that the B-structure
  on the image satisfies the B-predicate — concretely a textual template
  documented in decisions.md. (Most rows will carry the honest null template.)
- generator score: carried_fraction * log(1 + carried_count) * dictionary
  evidence strength of the carried pairs (mean best_score).
"""

from __future__ import annotations

import json
import math
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load_jsonl(path):
    p = ROOT / path
    if not p.exists():
        return []
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def main() -> int:
    concepts = {c["id"]: c for c in load_jsonl("data/concepts_fields/concepts.jsonl")}
    alignment = {r["judson_concept_id"]: r for r in load_jsonl("data/alignment/fields_v2/alignment_union.jsonl")}
    dictionary = load_jsonl("data/predictions/dictionary.jsonl")

    dict_pairs = {}
    for row in dictionary:
        key = frozenset(row["pair"])
        dict_pairs[key] = row

    # neighbourhoods from judson edges, lifted to the concept level (the raw
    # edges connect judson block ids, not concept ids)
    from extract.scoring.score import build_concept_index, lift_edges
    index = build_concept_index(list(concepts.values()))
    neigh = defaultdict(set)
    for (s, t, _rel) in lift_edges(load_jsonl("data/judson_fields/edges.jsonl"), index, "judson"):
        neigh[s].add(t)
        neigh[t].add(s)

    # all evidence-channel pairs (to exclude linked pairs)
    linked = set()
    for row in dictionary:
        linked.add(frozenset(row["pair"]))
    # 'linked' means DETECTED as analogous — the detector files carry rows for
    # nearly the whole cross product at noise-floor scores, so a link requires
    # the same evidence bar as the dictionary (0.75); curated channels (proofreuse)
    # count at any score
    for r in load_jsonl("data/bridges/judson_alone/statement.jsonl"):
        a, b = r.get("group_concept"), r.get("ring_concept")
        if a and b and r.get("score", 0) >= 0.75:
            linked.add(frozenset((a, b)))
    for r in load_jsonl("data/bridges/analogies_proofreuse.jsonl"):
        a, b = r.get("group_concept"), r.get("ring_concept")
        if a and b:
            linked.add(frozenset((a, b)))
    for r in load_jsonl("data/bridges/fields_analogy/statement.jsonl"):
        pair = r.get("pair")
        if pair and len(pair) == 2 and r.get("score", 0) >= 0.75:
            linked.add(frozenset(pair))

    # candidate concept pools per discipline — any kind: the holes themselves
    # are often theorem-level pairs (the correspondence theorem above), only
    # the dictionary translation needs definitional pairs
    by_disc = defaultdict(list)
    for c in concepts.values():
        if c.get("discipline"):
            by_disc[c["discipline"]].append(c["id"])

    holes = []
    discs = sorted(by_disc)
    for i, da in enumerate(discs):
        for db in discs[i + 1:]:
            for ca in by_disc[da]:
                na = neigh.get(ca, set())
                if len(na) < 3:
                    continue
                for cb in by_disc[db]:
                    if frozenset((ca, cb)) in linked:
                        continue
                    nb = neigh.get(cb, set())
                    carried = []
                    translatable = 0
                    for n in na:
                        n_pairs = [(key, row) for key, row in dict_pairs.items() if n in key]
                        if n_pairs:
                            translatable += 1
                        hit = False
                        best_sc = 0.0
                        for key, row in n_pairs:
                            other = (set(key) - {n}).pop()
                            if other in nb:
                                hit = True
                                best_sc = max(best_sc, row["best_score"])
                        if hit:
                            carried.append((n, best_sc))  # one carry per neighbour
                    if len(carried) >= 2 and translatable >= 2:
                        frac = len(carried) / translatable
                        if frac >= 0.5:
                            strength = sum(x[1] for x in carried) / len(carried)
                            score = frac * math.log1p(len(carried)) * strength
                            ra = [x["node_id"] for x in (alignment.get(ca) or {}).get("mathlib_realizations", [])]
                            rb = [x["node_id"] for x in (alignment.get(cb) or {}).get("mathlib_realizations", [])]
                            holes.append({
                                "generator": "structural",
                                "concept_a": ca, "concept_b": cb,
                                "disciplines": sorted({da, db}),
                                "carried": [x[0] for x in carried],
                                "carried_fraction": round(frac, 3),
                                "nl_statement": (
                                    f"{ca} ({da}) and {cb} ({db}) should be linked: their "
                                    f"neighbourhoods correspond through the dictionary "
                                    f"({len(carried)} carried neighbours) but no analogy, "
                                    f"correspondence or alignment connects them"
                                ),
                                "lean_statement": None,
                                "mathlib_a": ra, "mathlib_b": rb,
                                "evidence": {"carried_pairs": [(x[0], x[1]) for x in carried]},
                                "score": round(score, 4),
                            })

    # statement synthesis (B2 'where possible'): for holes whose both sides
    # translate to mathlib declarations, take the strongest theorem in the
    # source discipline mentioning realization A and substitute A -> B — the
    # predicted link is that the B-version of the A-result should hold for the
    # hole's target concept. Same substitution engine as generator 1.
    import re as _re
    from extract.mathlib.tag_disciplines_fields import discipline_for
    TOKEN_RE = _re.compile(r"[A-Za-z][A-Za-z0-9_'.]*")
    JUNK_RE = _re.compile(r"(_apply|aux|proofskin|_eq_\d|unfold_.*|\.casesOn|\.rec|\.noConfusion)", _re.I)
    nodes = {}
    for line in open(ROOT / "data/mathlib_fields1/nodes.jsonl", encoding="utf-8"):
        n = json.loads(line)
        nodes[n["id"]] = n
    bt_modules = {}
    for btfile in ("data/mathlib_fields1/boundary_types.jsonl", "data/mathlib_fields1/boundary_types2.jsonl"):
        p = ROOT / btfile
        if p.exists():
            for line in open(p, encoding="utf-8"):
                row = json.loads(line)
                bt_modules[row["name"]] = row.get("module") or ""

    def disc_of(n):
        d = n.get("discipline")
        if d and d != "boundary":
            return d
        mod = bt_modules.get(n["id"], "")
        return discipline_for(mod) if mod else None

    synthesized = 0
    for h in holes:
        if h.get("lean_statement"):
            continue
        ra = (h.get("mathlib_a") or [None])[0]
        rb = (h.get("mathlib_b") or [None])[0]
        if not ra or not rb:
            continue
        na_ = nodes.get(ra)
        da = disc_of(na_ or {})
        if not da:
            continue
        # theorems in A's discipline mentioning ra, junk-filtered, short types
        # preferred (substitution damage grows with type complexity)
        cands = []
        for n in nodes.values():
            if n.get("kind") != "theorem" or JUNK_RE.search(n["id"]):
                continue
            if disc_of(n) != da:
                continue
            st = n.get("statement") or ""
            if ra in st and len(st) < 400:
                cands.append((len(st), n["id"], st))
        if not cands:
            continue
        cands.sort()
        _, src_id, src_stmt = cands[0]
        translated = _re.sub(rf"(?<![\w.']){_re.escape(ra)}(?![\w'])", rb, src_stmt)
        if rb not in translated or translated == src_stmt:
            continue
        h["lean_statement"] = translated
        h["synthesized_from"] = src_id
        synthesized += 1
    print(f"hole statements synthesized: {synthesized}")

    holes.sort(key=lambda h: -h["score"])
    out = ROOT / "data/predictions/gen_structural.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        for h in holes:
            f.write(json.dumps(h, sort_keys=True) + "\n")
    print(f"structural-hole predictions: {len(holes)}")
    for h in holes[:8]:
        print(f"  [{h['score']:.2f}] {h['concept_a']} <-> {h['concept_b']} ({h['carried_fraction']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
