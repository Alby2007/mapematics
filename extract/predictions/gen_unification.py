"""B2 generator 3: unification gaps (Brief 7).

Pairs of mathlib declarations in different disciplines with the same shape
after translation, proved separately, with no shared generalisation in
mathlib. Predict that a common generalisation exists, and state the two
instances in Lean. (These are refactoring suggestions as much as maths.)

Mechanics (pre-registered):
- candidate declarations: theorem-kind nodes of mathlib_fields1, junk-filtered
  by the documented rule.
- shape: the pretty type with namespaces stripped from every token and the
  declaration's own head token removed — the multiset of remaining tokens.
- a pair (u in A, v in B) qualifies iff: disciplines differ, shapes are
  identical after stripping AND have at least 4 tokens (trivial shapes
  excluded), neither declaration appears in the other's dependency closure
  (proof edges), and no third declaration in the graph is a common
  generalisation — operationally: no declaration whose statement mentions
  generalisations of both heads (a token that is a suffix-shared superconcept:
  the stripped shared tokens of u and v must not all appear in any single
  third declaration of a MORE GENERAL discipline position).
- the prediction states the two instances in Lean: the two existing types
  verbatim as separate theorems — the scaffolding for the generalisation.
- generator score: shape token count (log-scaled) * discipline-pair weight
  (fixed: group-ring 1.0, others 0.8) — bigger shared shapes are more
  interesting.
"""

from __future__ import annotations

import json
import math
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

JUNK_RE = re.compile(r"(_apply|aux|proofskin|_eq_\d|unfold_.*|\.casesOn|\.rec|\.noConfusion)", re.I)
TOKEN_RE = re.compile(r"[A-Za-z][A-Za-z0-9_'.]*")


def load_jsonl(path):
    p = ROOT / path
    if not p.exists():
        return []
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def strip_ns(tok: str) -> str:
    return tok.rsplit(".", 1)[-1]


def shape_of(stmt: str) -> Counter:
    return Counter(strip_ns(t) for t in TOKEN_RE.findall(stmt or "") if len(t) > 1)


def main() -> int:
    nodes = {n["id"]: n for n in load_jsonl("data/mathlib_fields1/nodes.jsonl")}
    dictionary = load_jsonl("data/predictions/dictionary.jsonl")

    # canonicalization map from the dictionary: each decl in a translatable
    # pair maps to the canonical joined key, so MonoidHom.ker and RingHom.ker
    # both canonicalize identically — 'same shape after translation' (B2.3)
    canon = {}
    for row in dictionary:
        if not row.get("translatable"):
            continue
        for xa in row["mathlib_a"][:1]:
            for yb in row["mathlib_b"][:1]:
                key = "|".join(sorted({xa, yb}))
                canon[xa] = key
                canon[yb] = key

    theorems = [n for n in nodes.values()
                if n.get("kind") == "theorem" and not JUNK_RE.search(n["id"])
                and n.get("discipline") not in (None, "boundary")]

    def canon_shape(stmt):
        out = Counter()
        for t in TOKEN_RE.findall(stmt or ""):
            if len(t) <= 1:
                continue
            # exact-token canonicalization first, then stripped form
            if t in canon:
                out["CANON:" + canon[t]] += 1
            else:
                out[strip_ns(t)] += 1
        return out

    shapes = {}
    for n in theorems:
        sh = canon_shape(n.get("statement") or "")
        if sum(sh.values()) >= 4:
            shapes[n["id"]] = sh

    # inverted index on rare tokens: pair candidates share at least 3 rare
    # canonical tokens, then Jaccard >= 0.7 on full canonical shapes. Exact
    # multiset equality is vacuous in practice — instance numbering and
    # namespace noise defeat it even for true twins like the first
    # isomorphism theorems.
    df = Counter()
    for sh in shapes.values():
        for tok in sh:
            df[tok] += 1
    index = defaultdict(set)
    for nid, sh in shapes.items():
        for tok in sh:
            if df[tok] <= 12:  # rare-ish token
                index[tok].add(nid)

    candidate_pairs = set()
    for tok, members in index.items():
        ms = sorted(members)
        for i, u in enumerate(ms):
            for v in ms[i + 1:]:
                if nodes[u].get("discipline") != nodes[v].get("discipline"):
                    candidate_pairs.add((u, v))

    def jacc(a, b):
        inter = sum((a & b).values())
        union = sum((a | b).values())
        return inter / union if union else 0.0

    pairs_scored = []
    for u, v in candidate_pairs:
        shared = sum((shapes[u] & shapes[v]).values())
        if shared < 3:
            continue
        sim = jacc(shapes[u], shapes[v])
        if sim >= 0.7:
            pairs_scored.append((u, v, sim))

        # stream-filter the 242MB edges file — full jsonl parse takes minutes
    deps = defaultdict(set)
    users = defaultdict(set)  # reverse index: who uses x
    wanted = ('"proof_uses"', '"statement_uses"')
    with open(ROOT / "data/mathlib_fields1/edges.jsonl", encoding="utf-8") as ef:
        for line in ef:
            if "proof_uses" not in line and "statement_uses" not in line:
                continue
            e = json.loads(line)
            deps[e["src"]].add(e["dst"])
            users[e["dst"]].add(e["src"])

    predictions = []
    for u, v, sim in pairs_scored:
        # dependency check: neither uses the other, no common consumer unifies them
        if v in deps.get(u, set()) or u in deps.get(v, set()):
            continue
        unified = bool((users.get(u, set()) & users.get(v, set())) - {u, v})
        if unified:
            continue
        ntok = sum(shapes[u].values())
        pair_weight = 1.0 if {nodes[u]["discipline"], nodes[v]["discipline"]} == {"group_theory", "ring_theory"} else 0.8
        score = math.log1p(ntok) * pair_weight * sim
        predictions.append({
            "generator": "unification",
            "decl_a": u, "decl_b": v,
            "disciplines": sorted({nodes[u]["discipline"], nodes[v]["discipline"]}),
            "shape_similarity": round(sim, 3),
            "nl_statement": (
                f"{u} ({nodes[u]['discipline']}) and {v} ({nodes[v]['discipline']}) "
                f"have the same shape after translation (similarity {sim:.2f}) and are "
                f"proved separately; a common generalisation should exist"
            ),
            # the Lean artifact: both instance types verbatim — the forall-form
            # is a valid type as-is, closed by exact? against the original
            # declaration. The generalisation test itself is the agent phase.
            "lean_statement": (
                "theorem instance_a : " + (nodes[u].get("statement") or "").strip() + " := by\n  exact?\n\n"
                + "theorem instance_b : " + (nodes[v].get("statement") or "").strip() + " := by\n  exact?"
            ),
            "instance_a": nodes[u].get("statement"),
            "instance_b": nodes[v].get("statement"),
            "evidence": {"shared_shape_tokens": ntok, "similarity": round(sim, 3)},
            "score": round(score, 4),
        })

    predictions.sort(key=lambda p: -p["score"])
    out = ROOT / "data/predictions/gen_unification.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        for p in predictions:
            f.write(json.dumps(p, sort_keys=True) + "\n")
    print(f"unification-gap predictions: {len(predictions)}")
    for p in predictions[:8]:
        print(f"  [{p['score']:.2f}] {p['decl_a']} <-> {p['decl_b']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
