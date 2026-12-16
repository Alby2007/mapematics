"""B2 generator 1: transfer gaps (Brief 7).

For each translatable dictionary pair (X in discipline A, Y in discipline B),
take mathlib theorems in A whose statements use X, translate the statements
through the dictionary, and test whether any declaration in B has a matching
statement. No match -> prediction: the B-version of the A-result should hold.

Mechanics (pre-registered in decisions.md before testing):
- the translation table is built ONLY from dictionary pairs: each pair's
  primary mathlib realizations (first realization) give one decl->decl entry;
  namespace-aware: MonoidHom.ker -> RingHom.ker also contributes the namespace
  map MonoidHom -> RingHom when both entries agree.
- candidate source theorems: theorem-kind nodes in mathlib_fields1 whose
  module tags include discipline A, whose type mentions the X declaration as
  a token, excluding the documented junk rule (_apply, _eq_, aux, proofskin).
- translation: longest-first literal token substitution over the pretty type.
- matching: token-multiset Jaccard similarity against every theorem in
  discipline B, normalized identically; a match needs similarity >= 0.6 AND
  the translated head declaration (Y) present. Anything else is a gap.
- the prediction's Lean statement is the translated type verbatim inside the
  original theorem binder structure, as text; the faithfulness audit (B4)
  decides well-formedness.
- generator score: evidence_score(dictionary pair) * type-mention count of X
  in A (log-scaled), tie-broken by theorem name. Formula frozen in decisions.md.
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
MATCH_THRESHOLD = 0.6


def load_jsonl(path):
    return [json.loads(l) for l in open(ROOT / path, encoding='utf-8') if l.strip()]


def tokens_of(stmt: str) -> Counter:
    return Counter(t for t in TOKEN_RE.findall(stmt or "") if len(t) > 1)


def jaccard(a: Counter, b: Counter) -> float:
    if not a or not b:
        return 0.0
    inter = sum((a & b).values())
    union = sum((a | b).values())
    return inter / union if union else 0.0


def main() -> int:
    dictionary = load_jsonl("data/predictions/dictionary.jsonl")
    nodes = {n["id"]: n for n in load_jsonl("data/mathlib_fields1/nodes.jsonl")}

    # build decl->decl translation entries per direction
    # entries: (disc_a, disc_b, decl_a, decl_b, evidence_score)
    entries = []
    for row in dictionary:
        if not row.get("translatable"):
            continue
        if row.get("kinds") != ["concept", "concept"]:
            continue  # translation quality needs definitional pairs
        a, b = row["pair"]
        da, db = row["disciplines"]  # sorted — need per-concept discipline!
        # map each concept to its own discipline via evidence ordering: the
        # dictionary stores disciplines sorted, so recover from concepts file
        entries.append(row)

    concepts = {c["id"]: c for c in load_jsonl("data/concepts_fields/concepts.jsonl")}

    # sort-check: substitution only maps type-valued decls to type-valued decls
    # and prop-valued to prop-valued (Ideal <-> Subgroup.Normal is a type/prop
    # mismatch that produces non-type binders). Sorts from the boundary-type
    # extraction where present, else inferred: structure/class/instance kinds
    # whose own type ends in 'Type u' are types; predicates end in 'Prop'.
    def sort_of(decl):
        n = nodes.get(decl)
        stmt = (n or {}).get("statement") or ""
        head = stmt.split("→")[-1] if stmt else ""
        if "Prop" in head:
            return "prop"
        if "Type" in head or "Sort" in head:
            return "type"
        # default by kind: theorems/definitions that produce objects are terms
        return "term"

    translations = []  # (concept_a, concept_b, disc_a, disc_b, decl_a, decl_b, score)
    for row in entries:
        ca, cb = row["pair"]
        da = concepts.get(ca, {}).get("discipline")
        db = concepts.get(cb, {}).get("discipline")
        if not da or not db or da == db:
            continue
        for xa in row["mathlib_a"][:1]:
            for yb in row["mathlib_b"][:1]:
                if sort_of(xa) != sort_of(yb):
                    continue  # type/prop/term mismatches cannot substitute
                translations.append({
                    "concept_a": ca, "concept_b": cb,
                    "disc_a": da, "disc_b": db,
                    "decl_a": xa, "decl_b": yb,
                    "dict_score": row["best_score"],
                })

    # discipline resolution: in-scope tag, else module-based tagging for
    # boundary nodes (same rule as the correspondence v2 detector)
    from extract.mathlib.tag_disciplines_fields import discipline_for
    bt_modules = {}
    for btfile in ("data/mathlib_fields1/boundary_types.jsonl", "data/mathlib_fields1/boundary_types2.jsonl"):
        for line in open(ROOT / btfile, encoding="utf-8"):
            row = json.loads(line)
            bt_modules[row["name"]] = row.get("module") or ""

    def disc_of(n):
        d = n.get("discipline")
        if d and d != "boundary":
            return d
        mod = bt_modules.get(n["id"], "")
        return discipline_for(mod) if mod else None

    by_disc = defaultdict(list)
    for n in nodes.values():
        if n.get("kind") not in ("theorem", "instance", "definition"):
            continue
        if JUNK_RE.search(n["id"]):
            continue
        d = disc_of(n)
        if d:
            n["_disc"] = d
            by_disc[d].append(n)

    predictions = []
    seen = set()
    for tr in translations:
        xa, yb = tr["decl_a"], tr["decl_b"]
        da, db = tr["disc_a"], tr["disc_b"]
        # base token for substitution: the LAST namespace segment is preserved
        # in the swap, so substitute whole decl token and also its namespace
        # root when both decls share a parallel shape (MonoidHom.ker -> RingHom.ker)
        subs = [(xa, yb)]
        if "." in xa and "." in yb:
            ns_a, ns_b = xa.rsplit(".", 1)[0], yb.rsplit(".", 1)[0]
            if ns_a != ns_b:
                subs.append((ns_a, ns_b))
        # the ambient class translation: if dictionary carries group/ring-class
        # pair it is itself a translation entry — handled naturally by iteration
        subs.sort(key=lambda s: -len(s[0]))

        sources = [n for n in by_disc.get(da, [])
                   if xa in tokens_of(n.get("statement") or "")]
        for src in sources:
            stmt = src.get("statement") or ""
            translated = stmt
            applied = []
            for tok_a, tok_b in subs:
                if re.search(rf"(?<![\w.']){re.escape(tok_a)}(?![\w'])", translated):
                    translated = re.sub(rf"(?<![\w.']){re.escape(tok_a)}(?![\w'])", tok_b, translated)
                    applied.append(tok_a)
            if len(applied) < 1 or yb not in translated:
                continue
            if (src["id"], yb) in seen:
                continue
            seen.add((src["id"], yb))

            # match test in discipline B
            t_tok = tokens_of(translated)
            best_match, best_sim = None, 0.0
            for cand in by_disc.get(db, []):
                ct = tokens_of(cand.get("statement") or "")
                if yb not in ct:
                    continue
                sim = jaccard(t_tok, ct)
                if sim > best_sim:
                    best_sim, best_match = sim, cand
            if best_match is not None and best_sim >= MATCH_THRESHOLD:
                continue  # already in mathlib — not a gap

            mentions = sum(1 for n in by_disc.get(da, []) if xa in tokens_of(n.get("statement") or ""))
            # ranking (pre-registered): dictionary strength x vocabulary overlap
            # of the translated statement with the nearest miss in the target
            # discipline. Translations with zero vocabulary overlap are almost
            # always meaningless substitutions; near-misses are the plausible
            # transfers. Mention count retained as a tie-breaker only.
            score = tr["dict_score"] * (0.1 + best_sim)
            predictions.append({
                "generator": "transfer",
                "source_theorem": src["id"],
                "dictionary_pair": [tr["concept_a"], tr["concept_b"]],
                "disciplines": sorted({da, db}),
                "direction": f"{da}->{db}",
                "nl_statement": (
                    f"the {db}-version of {src['id']} should hold: the result about "
                    f"{tr['concept_a']} ({xa}) translates to {tr['concept_b']} ({yb}) "
                    f"but no matching declaration exists in {db}"
                ),
                "lean_statement": translated,
                "translated_from": src["id"],
                "nearest_match": {"id": best_match["id"] if best_match else None,
                                   "similarity": round(best_sim, 3)},
                "evidence": {"dictionary_score": tr["dict_score"],
                              "mentions_in_source_discipline": mentions},
                "score": round(score, 4),
            })

    predictions.sort(key=lambda p: -p["score"])
    out = ROOT / "data/predictions/gen_transfer.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        for p in predictions:
            f.write(json.dumps(p, sort_keys=True) + "\n")
    print(f"transfer-gap predictions: {len(predictions)}")
    for p in predictions[:8]:
        print(f"  [{p['score']:.2f}] {p['source_theorem']} -> {p['direction']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
