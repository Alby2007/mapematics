"""Correspondence detector v2 (Brief 7 A1) — implements the pre-registered
specification in decisions.md exactly. Do not tune after running: the shapes,
junk filter, family normalization and ranking formula are frozen.

Differences from v1:
- three new shapes detected explicitly: invariant_equality, order_correspondence
  (≃o / order embeddings / Galois connections / insertions / order-dual),
  property_transfer (cross-discipline predicate application, instances included);
  plain equivalences kept as a fourth shape so v1 content is not lost
- boundary nodes included, with types/modules from the supplementary extraction
  data/mathlib_fields1/boundary_types.jsonl
- junk filter (documented, name-based)
- variant grouping into families before ranking; the ranking is over families
  with members shown

Usage: python -m extract.bridges.correspondences_v2
"""

from __future__ import annotations

import json
import re
from collections import defaultdict
from pathlib import Path

from extract.bridges.correspondences import NAME_TOKEN_RE, textbook_signal
from extract.mathlib.tag_disciplines_fields import discipline_for
from extract.scoring.lift import load_jsonl

ROOT = Path(__file__).resolve().parents[2]

DISCIPLINES = ("group_theory", "ring_theory", "field_theory", "linear_algebra")

INVARIANT_HEADS = ("Nat.card", "Fintype.card", "Module.finrank", "natDegree", "Module.rank", "finrank")
ORDER_TOKENS = ("≃o", "↪o", "OrderIso", "OrderEmbedding", "GaloisConnection", "GaloisInsertion")

SHAPE_SCORE = {
    "order_correspondence": 30,
    "invariant_equality": 25,
    "property_transfer": 20,
    "equivalence": 15,
}


def is_junk(name: str) -> bool:
    """Pre-registered junk filter: last segment apply/apply_N, any segment
    containing 'aux' (case-insensitive) or matching proof_<digits>, or the
    name contains '._eq_'. Name-based only."""
    segments = name.split(".")
    last = segments[-1].lower()
    if re.fullmatch(r"apply(_\d+)?", last):
        return True
    for seg in segments:
        low = seg.lower()
        if "aux" in low:
            return True
        if re.fullmatch(r"proof_\d+", low):
            return True
    if "._eq_" in name:
        return True
    return False


def family_key(name: str) -> str:
    """Pre-registered normalization: strip trailing primes; replace lift_rank
    and finrank tokens with rank; strip trailing 'Group' from the first
    namespace component; lowercase the final segment."""
    n = name.rstrip("'")
    n = n.replace("lift_rank", "rank").replace("liftRank", "rank")
    n = re.sub(r"finrank", "rank", n)
    n = re.sub(r"finrank", "rank", n)
    parts = n.split(".")
    if len(parts) > 1 and parts[0].endswith("Group"):
        parts[0] = parts[0][:-len("Group")]
    parts[-1] = parts[-1].lower()
    return ".".join(parts)


def top_level_split_conclusion(stmt: str) -> str:
    """Extract the conclusion of a pretty-printed type: text after the last
    top-level comma (forall form) or the last top-level arrow."""
    flat = " ".join(stmt.split())
    depth = 0
    last_comma = -1
    last_arrow = -1
    i = 0
    while i < len(flat):
        ch = flat[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif depth == 0:
            if ch == ",":
                last_comma = i
            elif ch == "→" or (ch == "-" and flat[i:i+2] == "->"):
                last_arrow = i
        i += 1
    if flat.startswith("∀") and last_comma != -1:
        return flat[last_comma + 1:].strip()
    if last_arrow != -1:
        cut = last_arrow + (2 if flat[last_arrow:last_arrow+2] == "->" else 1)
        return flat[cut:].strip()
    return flat.strip()


def detect_shapes(node, disc_of, head_kind):
    """Detect the four pre-registered shapes for one declaration. Returns a
    dict with shapes list and the disciplines involved."""
    stmt = node.get("statement") or ""
    if not stmt:
        return None
    tokens = NAME_TOKEN_RE.findall(stmt)
    token_dics = set()
    for tok in tokens:
        d = disc_of(tok)
        if d in DISCIPLINES:
            token_dics.add(d)
    own = node.get("discipline")
    own_d = own if own in DISCIPLINES else disc_of(node["id"]) if False else None
    # own discipline: in-scope tag, else module-tag from the boundary extraction
    own_d = node.get("_discipline_resolved")
    shapes = []
    # invariant equality
    if "=" in stmt and any(h in stmt for h in INVARIANT_HEADS):
        shapes.append("invariant_equality")
    # order correspondence
    if any(tok in stmt for tok in ORDER_TOKENS):
        shapes.append("order_correspondence")
    elif "≃" in stmt and "ᵒᵈ" in stmt:
        shapes.append("order_correspondence")
    # equivalence (non-order)
    if "≃" in stmt and "order_correspondence" not in shapes:
        shapes.append("equivalence")
    # property transfer
    conclusion = top_level_split_conclusion(stmt)
    head_tok = None
    m = re.match(r"[A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*", conclusion)
    if m:
        head_tok = m.group(0)
    if head_tok:
        head_d = disc_of(head_tok)
        head_is_pred = (
            head_tok.split(".")[-1].startswith("Is")
            or head_kind(head_tok) == "class"
            or node.get("kind") == "instance"
        )
        if head_is_pred and head_d in DISCIPLINES:
            # argument tokens of the conclusion with a different discipline
            arg_diff = False
            for tok in NAME_TOKEN_RE.findall(conclusion):
                if tok == head_tok:
                    continue
                d = disc_of(tok)
                if d in DISCIPLINES and d != head_d:
                    arg_diff = True
                    break
            own_diff = own_d in DISCIPLINES and own_d != head_d
            if arg_diff or own_diff:
                shapes.append("property_transfer")
    return shapes, token_dics, own_d


def main() -> int:
    nodes = load_jsonl(ROOT / "data/mathlib_fields1/nodes.jsonl")
    by_id = {n["id"]: n for n in nodes}

    # overlay boundary types from the supplementary extraction
    boundary_path = ROOT / "data/mathlib_fields1/boundary_types.jsonl"
    n_overlay = 0
    if boundary_path.exists():
        for row in load_jsonl(boundary_path):
            nid = row["name"]
            if nid in by_id:
                by_id[nid]["statement"] = row.get("statement") or ""
                by_id[nid]["_module"] = row.get("module") or ""
                by_id[nid]["kind"] = row.get("kind") or by_id[nid].get("kind")
                n_overlay += 1
            else:
                row["id"] = nid
                row["discipline"] = "boundary"
                row["_module"] = row.get("module") or ""
                by_id[nid] = row
                n_overlay += 1
    print(f"boundary types overlaid: {n_overlay}")

    # resolve disciplines: in-scope tag, else module-based tagging
    def resolve_module(n):
        return n.get("_module") or n.get("module") or ""

    for n in by_id.values():
        if n.get("discipline") in DISCIPLINES:
            n["_discipline_resolved"] = n["discipline"]
        else:
            n["_discipline_resolved"] = discipline_for(resolve_module(n))

    def disc_of(tok):
        n = by_id.get(tok)
        if n is None:
            return None
        return n.get("_discipline_resolved")

    # head-kind lookup for the class rule
    def head_kind(tok):
        n = by_id.get(tok)
        return n.get("kind") if n else None

    # alignment membership for the aligned bonus
    aligned_nodes = set()
    for row in load_jsonl(ROOT / "data/alignment/fields_v1/alignment_union.jsonl"):
        for rz in row.get("mathlib_realizations", []):
            aligned_nodes.add(rz["node_id"])

    # detect candidates
    candidates = []
    n_junk = 0
    for n in by_id.values():
        nid = n["id"]
        if not n.get("statement"):
            continue
        if is_junk(nid):
            n_junk += 1
            continue
        res = detect_shapes(n, disc_of, head_kind)
        if not res:
            continue
        shapes, token_dics, own_d = res
        if not shapes:
            continue
        # fill in head-kind retroactively for the class rule (cheap pass)
        discs = set(token_dics)
        if own_d in DISCIPLINES:
            discs.add(own_d)
        if len(discs) < 2:
            continue
        candidates.append({
            "mathlib_node": nid,
            "kind": n.get("kind"),
            "own_discipline": own_d,
            "disciplines": sorted(discs),
            "n_disciplines": len(discs),
            "shapes": shapes,
            "statement": (n.get("statement") or "")[:500],
            "aligned": nid in aligned_nodes,
        })
    print(f"candidates: {len(candidates)} (junk filtered: {n_junk})")
    by_shape = defaultdict(int)
    for c in candidates:
        for s in c["shapes"]:
            by_shape[s] += 1
    print("per shape:", dict(by_shape))

    # group into families
    families = defaultdict(list)
    for c in candidates:
        families[family_key(c["mathlib_node"])].append(c)
    print(f"families: {len(families)}")

    # score families per the pre-registered formula
    rows = []
    for fkey, members in families.items():
        all_shapes = sorted({s for m in members for s in m["shapes"]},
                            key=lambda s: -SHAPE_SCORE[s])
        shape_score = max(SHAPE_SCORE[s] for s in all_shapes)
        n_disc = max(m["n_disciplines"] for m in members)
        kinds = {m["kind"] for m in members}
        kind_bonus = 5 if "theorem" in kinds else (3 if "definition" in kinds else 0)
        aligned_bonus = 5 if any(m["aligned"] for m in members) else 0
        score = shape_score + 8 * (n_disc - 1) + kind_bonus + aligned_bonus
        discs = sorted({d for m in members for d in m["disciplines"]})
        rows.append({
            "family": fkey,
            "members": sorted(m["mathlib_node"] for m in members),
            "shapes": all_shapes,
            "disciplines": discs,
            "n_disciplines": n_disc,
            "score": score,
            "aligned": aligned_bonus > 0,
            "statement": members[0]["statement"],
            "evidence": f"family of {len(members)}; shapes {all_shapes}; "
                        f"disciplines {discs}",
        })
    rows.sort(key=lambda r: (-r["score"], -r["n_disciplines"], r["family"]))

    out = ROOT / "data/bridges/correspondences_v2_mathlib.jsonl"
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        for r in rows:
            f.write(json.dumps(r, sort_keys=True) + "\n")
    print(f"wrote {out}: {len(rows)} families")
    print("top 8:")
    for r in rows[:8]:
        print(f"  [{r['score']}] {r['family']} :: {r['shapes']} :: {'x'.join(r['disciplines'])}")
    # where do the review's two buried declarations sit now?
    for probe in ("IsGalois.intermediateFieldEquivSubgroup", "IsGalois.normalAutEquivQuotient"):
        for i, r in enumerate(rows):
            if probe in r["members"]:
                print(f"  {probe}: family rank {i+1} (score {r['score']})")
                break
        else:
            print(f"  {probe}: NOT DETECTED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
