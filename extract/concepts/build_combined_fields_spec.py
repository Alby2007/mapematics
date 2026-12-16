"""Combine the group/ring/field concept specs for the 18-chapter build (Brief 6).

Produces extract/concepts/judson_concepts_combined_fields.yaml (a generated
artifact) by merging the three hand-authored specs. Cross-chapter
restatements of notions already defined in earlier chapters are merged as
mentions onto the EXISTING concept entries — the frozen per-discipline spec
files are not modified; this combined spec is a new input artifact for the
new data/concepts_fields output.

Cross-chapter merges applied here:
- term-vect-linear-transformation  -> mention of group-spec 'linear-transformation'
  (the matrix-groups chapter already defines the same notion)
- term-galois-nth-roots-of-unity   -> mention of 'roots-of-unity'
- term-galois-primitive-nth-root-of-unity -> mention of 'primitive-root-of-unity'

Sense splits preserved:
- 'conjugate-elements' (group conjugation xgx^-1) stays distinct from
  'conjugate-elements-field' (shared minimal polynomial).
"""

import yaml
from pathlib import Path

G = Path("extract/concepts/judson_concepts.yaml")
R = Path("extract/concepts/judson_concepts_rings.yaml")
F = Path("extract/concepts/judson_concepts_fields.yaml")
OUT = Path("extract/concepts/judson_concepts_combined_fields.yaml")

CROSS_CHAPTER_MENTIONS = {
    "linear-transformation": [
        ["term-vect-linear-transformation", "same notion restated in the vector space chapter"],
    ],
    "roots-of-unity": [
        ["term-galois-nth-roots-of-unity", "field-theoretic restatement in the galois chapter"],
    ],
    "primitive-root-of-unity": [
        ["term-galois-primitive-nth-root-of-unity", "field-theoretic restatement in the galois chapter"],
    ],
    "ring-characteristic": [
        ["term-finite-characteristic", "recalled verbatim in the finite fields chapter"],
    ],
}

RENAMES = {
    "conjugate-elements": "conjugate-elements-field",
}


def main() -> int:
    group = yaml.safe_load(G.read_text(encoding="utf-8"))
    rings = yaml.safe_load(R.read_text(encoding="utf-8"))
    fields = yaml.safe_load(F.read_text(encoding="utf-8"))

    concepts = {}
    for spec in (group, rings):
        for cid, entry in (spec.get("concepts") or {}).items():
            concepts[cid] = entry

    for cid, entry in (fields.get("concepts") or {}).items():
        target = RENAMES.get(cid, cid)
        if target != cid:
            entry = dict(entry)
        # drop cross-chapter restatements that merge onto earlier concepts instead
        if cid == "nth-roots-of-unity-galois" or cid == "primitive-nth-root-galois":
            continue
        if cid == "linear-transformation":
            continue
        if target in concepts:
            raise ValueError(f"concept id collision at {target!r}")
        concepts[target] = entry

    for cid, extra in CROSS_CHAPTER_MENTIONS.items():
        entry = dict(concepts[cid])
        mentions = [list(m) for m in (entry.get("mentions") or [])]
        mentions.extend(extra)
        entry["mentions"] = mentions
        concepts[cid] = entry

    combined = {
        "concepts": concepts,
        "result_ids": {},
        "example_ids": {},
        "concept_names": {},
    }
    for spec in (group, rings, fields):
        for key in ("result_ids", "example_ids", "concept_names"):
            combined[key].update(spec.get(key) or {})

    with OUT.open("w", encoding="utf-8", newline="\n") as fh:
        yaml.safe_dump(combined, fh, sort_keys=True, allow_unicode=True, width=120)
    print(f"combined spec: {len(concepts)} concepts, {len(combined['result_ids'])} result ids -> {OUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
