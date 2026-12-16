"""Reparse raw exact? outputs in d1_results.json to extract full suggestions
and classify existential-witness hits correctly. Idempotent, offline."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent

TWIN_SETS = [
    {"MonoidHom", "AddMonoidHom"}, {"Subgroup", "AddSubgroup"},
    {"IsCyclic", "IsAddCyclic"}, {"MonoidHom.ker", "AddMonoidHom.ker"},
    {"QuotientGroup.Quotient.group", "QuotientAddGroup.Quotient.addGroup"},
    {"Units", "AddUnits"}, {"IsUnit", "IsAddUnit"},
]


def twins_of(name):
    for ts in TWIN_SETS:
        if name in ts:
            return ts - {name}
    return set()


def reparse():
    res = json.load(open(ROOT / "data/predictions_v2/d1_results.json"))
    cands = {r["id"]: r for r in
             (json.loads(l) for l in open(ROOT / "data/predictions_v2/candidates_v2.jsonl", encoding="utf-8"))}
    changed = 0
    for rid, r in res.items():
        raw = r.get("raw_tail", "")
        mf = re.search(r"Try this:\s*\n\s*(?:\[[a-z]+\]\s*)?exact\s+(.+)", raw)
        if not mf:
            if r.get("exact_hit"):
                # hit registered but suggestion truncated out of the tail; keep as-is
                pass
            continue
        full = mf.group(1).strip().splitlines()[0][:200]
        r["lemma_full"] = full
        # substantive lemma: for Exists.intro witness-proofs, the witness head
        head = full.split()[0].lstrip("@")
        if head in ("Exists.intro", "⟨", "Subtype.mk", "Iff.symm", "Iff.intro", "fun") or head.startswith("Classical.") or head.startswith("("):
            m2 = re.search(r"[( ](@?[A-Z][A-Za-z0-9_.']+)", full) or re.search(r"=>\s*(@?[a-zA-Z][A-Za-z0-9_.'₀-₉]+)", full) or re.search(r"\((@?[a-zA-Z][A-Za-z0-9_.']+)", full)
            substantive = m2.group(1).lstrip("@") if m2 else head
            r["lemma"] = substantive
            r["witness_note"] = f"compound proof; substantive head extracted; full: {full[:120]}"
        else:
            r["lemma"] = head
        # reclassify
        src = cands[rid].get("source_decl")
        lemma = r["lemma"]
        if src and (lemma == src or lemma in twins_of(src) or src in twins_of(lemma)):
            new = "circular"
        else:
            new = "known_in_mathlib"
        if r["outcome"] != new:
            changed += 1
            r["outcome"] = new
    json.dump(res, open(ROOT / "data/predictions_v2/d1_results.json", "w"), indent=1)
    print(f"reparsed {len(res)}, reclassified {changed}")


if __name__ == "__main__":
    reparse()
