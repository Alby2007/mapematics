"""Correspondence bridge detection — two independent signals (Brief 6 Part C).

A correspondence is a theorem that translates the structures of one discipline
into another's: a bijection, an isomorphism, an order-reversing map, or an
equality between invariants from two disciplines.

Signal 1 (textbook): result concepts whose statements depend on concepts from
two or more disciplines, AND whose statement text asserts one of the
correspondence forms. Form detection is a documented regular-expression
classification of the defining realization's statement text:

  bijection:    'bijection', 'one-to-one correspondence', '1-1 correspondence',
                'correspondence between'
  isomorphism:  'isomorphic', 'isomorphism', '\\cong'
  order-reversal: 'order-reversing', 'reverse(s) (the) inclusion',
                'inclusion-reversing'
  equality-of-invariants: an equality between a group-style cardinality
                expression |...| or 'order of' and a field/linear-algebra
                invariant expression [..:..], 'dimension', or 'degree' —
                e.g. |G(E/F)| = [E:F]

Signal 2 (mathlib): declarations whose type relates objects from two
disciplines' declaration sets through an equivalence shape — the type contains
'≃' (covers ≃, ≃o, ≃*, ≃ₐ, ≃+ pretty-printed forms), 'OrderIso',
'GaloisConnection', or 'GaloisInsertion' — or an equality between invariants
(the statement contains '=' together with at least one invariant head
constant: Nat.card, Fintype.card, Module.finrank, natDegree, Module.rank).
Cross-discipline means: the declarations named in the type include at least
one node of a different discipline (discipline tags from
tag_disciplines_fields; boundary nodes count as the discipline of the module
they live in only when tagged so, otherwise as 'boundary' and ignored for the
discipline count). Candidates map back to concepts through the alignment.

Ranking (documented, no right/wrong labels): entries in BOTH signals first;
then by number of distinct disciplines involved; then theorem-kind entries
before others; then by statement length as a substantiveness proxy.

Usage: python -m extract.bridges.correspondences
"""

from __future__ import annotations

import json
import re
from collections import defaultdict
from pathlib import Path

from extract.scoring.lift import build_concept_index, lift_edges, load_jsonl

ROOT = Path(__file__).resolve().parents[2]

BIJECTION_RE = re.compile(
    r"bijection|one-to-one correspondence|1-1 correspondence|correspondence between", re.I
)
ISOMORPHISM_RE = re.compile(r"isomorphi|\\\\cong|≅", re.I)
ORDER_REVERSE_RE = re.compile(
    r"order.?revers|reverses?\b[^.]{0,40}inclusion|inclusion.?revers|reverse\b[^.]{0,30}inclusion", re.I
)
# invariant equality: a cardinality/order expression equated with a degree/dimension expression
CARD_EXPR = re.compile(r"\|[^|=]{1,60}\||order of")
DIM_EXPR = re.compile(r"\[[^\]]{1,30}:[^\]]{1,30}\]|dimension|degree of|\bdim\b")

INVARIANT_HEADS = ("Nat.card", "Fintype.card", "Module.finrank", "natDegree", "Module.rank", "finrank")
EQUIV_TOKENS = ("≃", "OrderIso", "GaloisConnection", "GaloisInsertion")

DISCIPLINES = ("group_theory", "ring_theory", "field_theory", "linear_algebra")


def classify_form(statement: str) -> list[str]:
    forms = []
    if BIJECTION_RE.search(statement):
        forms.append("bijection")
    if ISOMORPHISM_RE.search(statement):
        forms.append("isomorphism")
    if ORDER_REVERSE_RE.search(statement):
        forms.append("order_reversal")
    if "=" in statement:
        # crude but documented: both an order/cardinality expression and a
        # degree/dimension expression appear in an equational statement
        if CARD_EXPR.search(statement) and DIM_EXPR.search(statement):
            forms.append("equality_of_invariants")
    return forms


def textbook_signal(concepts, judson_edges, judson_nodes):
    index = build_concept_index(concepts)
    lifted = lift_edges(judson_edges, index, "judson")
    # concept -> disciplines of its statement-level dependencies
    deps = defaultdict(set)
    dep_concepts = defaultdict(set)
    cmap = {c["id"]: c for c in concepts}
    for (src, dst, rel), backing in lifted.items():
        if rel != "statement_uses":
            continue
        d = cmap.get(dst, {}).get("discipline")
        if d:
            deps[src].add(d)
            dep_concepts[src].add(dst)

    out = []
    for concept in concepts:
        if concept.get("kind") != "result":
            continue
        own = concept.get("discipline")
        dep_discs = deps.get(concept["id"], set())
        all_discs = ({own} if own else set()) | dep_discs
        if len(all_discs) < 2:
            continue
        # the statement text of the defining realization
        stmt = ""
        for rz in concept.get("realizations", []):
            if rz.get("source") == "judson" and rz.get("role") == "defines":
                stmt = judson_nodes.get(rz["node_id"], {}).get("statement") or ""
                break
        forms = classify_form(stmt)
        if not forms:
            continue
        out.append({
            "concept_id": concept["id"],
            "name": concept.get("name"),
            "discipline": own,
            "disciplines": sorted(all_discs),
            "n_disciplines": len(all_discs),
            "forms": forms,
            "statement": stmt[:500],
            "statement_deps": sorted(dep_concepts.get(concept["id"], set())),
            "evidence": "textbook statement depends on concepts from "
                        + ", ".join(sorted(all_discs))
                        + "; form classification: " + ", ".join(forms),
        })
    return out


# declaration references in a pretty-printed type: dotted paths (Module.finrank)
# AND standalone capitalized names (IntermediateField, Subgroup, IsGalois) —
# the single-segment names carry most of the discipline information.
NAME_TOKEN_RE = re.compile(
    r"[A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)+|[A-Z][A-Za-z0-9_']{2,}"
)


def mathlib_signal(ml_nodes, ml_edges, alignment_rows):
    by_id = {n["id"]: n for n in ml_nodes}
    # Discipline detection: declarations whose names literally appear in the
    # pretty-printed type. Deliberately NOT graph edges: the elaborated type
    # pulls in instance-implicit structure (fields are rings are groups), which
    # swamps the cross-discipline count with foundational noise. The type as
    # printed is what the mathematician reads as relating the objects.
    stmt_deps = defaultdict(set)
    for node in ml_nodes:
        stmt = node.get("statement") or ""
        if not stmt:
            continue
        for tok in NAME_TOKEN_RE.findall(stmt):
            if tok in by_id and tok != node["id"]:
                stmt_deps[node["id"]].add(tok)

    # concept lookup: mathlib node -> aligned concepts
    node_to_concept = defaultdict(list)
    for row in alignment_rows:
        for rz in row.get("mathlib_realizations", []):
            node_to_concept[rz["node_id"]].append(row["judson_concept_id"])

    out = []
    for node in ml_nodes:
        own = node.get("discipline")
        if own not in DISCIPLINES:
            continue
        stmt = node.get("statement") or ""
        if not stmt:
            continue
        has_equiv = any(tok in stmt for tok in EQUIV_TOKENS)
        has_inv_eq = "=" in stmt and any(h in stmt for h in INVARIANT_HEADS)
        if not (has_equiv or has_inv_eq):
            continue
        dep_discs = set()
        for dst in stmt_deps.get(node["id"], ()):
            d = (by_id.get(dst) or {}).get("discipline")
            if d in DISCIPLINES:
                dep_discs.add(d)
        all_discs = {own} | dep_discs
        if len(all_discs) < 2:
            continue
        form = []
        if has_equiv:
            form.append("equivalence_type")
        if has_inv_eq:
            form.append("equality_of_invariants")
        out.append({
            "mathlib_node": node["id"],
            "kind": node.get("kind"),
            "discipline": own,
            "disciplines": sorted(all_discs),
            "n_disciplines": len(all_discs),
            "forms": form,
            "statement": stmt[:500],
            "aligned_concepts": sorted(set(node_to_concept.get(node["id"], []))),
            "evidence": "mathlib type has equivalence/invariant-equality shape and "
                        "statement-dependencies in " + ", ".join(sorted(all_discs)),
        })
    return out


def combined_ranking(textbook, mathlib):
    """Merge the two signals into one ranking, keyed by concept where possible.

    Score: +100 if the concept appears in both signals; +10 per discipline
    beyond the first; +5 for theorem/lemma-kind mathlib entries or named
    textbook results; +len(statement)/500 as a substantiveness tiebreak.
    """
    entries = {}

    def key_for_textbook(t):
        return ("concept", t["concept_id"])

    def key_for_mathlib(m):
        if m["aligned_concepts"]:
            return ("concept", m["aligned_concepts"][0])
        return ("mathlib", m["mathlib_node"])

    for t in textbook:
        key = key_for_textbook(t)
        e = entries.setdefault(key, {
            "key": key[1], "key_kind": key[0],
            "in_textbook": False, "in_mathlib": False,
            "disciplines": set(), "forms": set(),
            "textbook": None, "mathlib": [],
        })
        e["in_textbook"] = True
        e["textbook"] = t
        e["disciplines"] |= set(t["disciplines"])
        e["forms"] |= set(t["forms"])

    for m in mathlib:
        key = key_for_mathlib(m)
        e = entries.setdefault(key, {
            "key": key[1], "key_kind": key[0],
            "in_textbook": False, "in_mathlib": False,
            "disciplines": set(), "forms": set(),
            "textbook": None, "mathlib": [],
        })
        e["in_mathlib"] = True
        e["mathlib"].append(m)
        e["disciplines"] |= set(m["disciplines"])
        e["forms"] |= set(m["forms"])

    rows = []
    for e in entries.values():
        score = 0.0
        if e["in_textbook"] and e["in_mathlib"]:
            score += 100
        score += 10 * (len(e["disciplines"]) - 1)
        theoremish = False
        if e["textbook"]:
            theoremish = True  # textbook candidates are all result concepts
        if any(m["kind"] in ("theorem", "lemma") for m in e["mathlib"]):
            theoremish = True
        if theoremish:
            score += 5
        stmt_len = len((e["textbook"] or {}).get("statement", "") or "")
        score += stmt_len / 500.0
        rows.append({
            "key": e["key"],
            "key_kind": e["key_kind"],
            "score": round(score, 2),
            "in_textbook_signal": e["in_textbook"],
            "in_mathlib_signal": e["in_mathlib"],
            "disciplines": sorted(e["disciplines"]),
            "n_disciplines": len(e["disciplines"]),
            "forms": sorted(e["forms"]),
            "textbook_evidence": (e["textbook"] or {}).get("evidence"),
            "mathlib_nodes": [m["mathlib_node"] for m in e["mathlib"]][:6],
            "textbook_statement": (e["textbook"] or {}).get("statement"),
            "mathlib_statement": (e["mathlib"][0]["statement"] if e["mathlib"] else None),
            "name": (e["textbook"] or {}).get("name"),
        })
    rows.sort(key=lambda r: (-r["score"], r["key"]))
    return rows


def main() -> int:
    concepts = load_jsonl(ROOT / "data/concepts_fields/concepts.jsonl")
    judson_edges = load_jsonl(ROOT / "data/judson_fields/edges.jsonl")
    judson_nodes = {n["id"]: n for n in load_jsonl(ROOT / "data/judson_fields/nodes.jsonl")}
    ml_nodes = load_jsonl(ROOT / "data/mathlib_fields1/nodes.jsonl")
    ml_edges = load_jsonl(ROOT / "data/mathlib_fields1/edges.jsonl")
    alignment = load_jsonl(ROOT / "data/alignment/fields_v1/alignment.jsonl")

    textbook = textbook_signal(concepts, judson_edges, judson_nodes)
    mathlib = mathlib_signal(ml_nodes, ml_edges, alignment)
    combined = combined_ranking(textbook, mathlib)

    outdir = ROOT / "data/bridges"
    outdir.mkdir(parents=True, exist_ok=True)
    for name, rows in (
        ("correspondences_textbook.jsonl", textbook),
        ("correspondences_mathlib.jsonl", mathlib),
        ("correspondences_combined.jsonl", combined),
    ):
        with (outdir / name).open("w", encoding="utf-8", newline="\n") as fh:
            for row in rows:
                fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    print(json.dumps({
        "textbook_candidates": len(textbook),
        "mathlib_candidates": len(mathlib),
        "combined_entries": len(combined),
        "both_signals": sum(1 for c in combined if c["in_textbook_signal"] and c["in_mathlib_signal"]),
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
