"""Mechanical verification of dictionary entries against the pre-registered
gates and evidence rules. Run before freeze 1; failures block the freeze."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "extract" / "predictions_v2"))
from translation_maps import ENTRIES

TWIN_SETS = [
    {"MonoidHom", "AddMonoidHom"}, {"Subgroup", "AddSubgroup"},
    {"IsCyclic", "IsAddCyclic"}, {"MonoidHom.ker", "AddMonoidHom.ker"},
    {"QuotientGroup.Quotient.group", "QuotientAddGroup.Quotient.addGroup"},
]
SHARED_AMBIENT_OK = {"vectorspace-module", "dimension-rank", "galoisgroup-algebraautomorphisms"}


def load_jsonl(p):
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def concept_key(cid):
    c = re.sub(r"-(example|theorem|lemma|corollary|proposition|exercise|definition|remark).*$", "", cid)
    return re.sub(r"-\d+$", "", c)


def evidence_index():
    idx = {}
    for f, run in [("data/bridges/cross_jg_er/statement.jsonl", "cross_jg_er"),
                   ("data/bridges/cross_eg_jr/statement.jsonl", "cross_eg_jr")]:
        rows = load_jsonl(ROOT / f)
        rows.sort(key=lambda r: -float(r["score"]))
        for rank, r in enumerate(rows[:200], 1):
            key = (concept_key(r["group_concept"]), concept_key(r["ring_concept"]))
            rec = idx.setdefault(key, {"score": 0, "rank": 999, "runs": set()})
            rec["score"] = max(rec["score"], float(r["score"]))
            rec["rank"] = min(rec["rank"], rank)
            rec["runs"].add(run)
    return idx


def main():
    failures = []
    idx = evidence_index()

    # node scope for realization-existence checks
    nodes = set()
    import io
    for line in io.open(ROOT / "data/mathlib_fields1/nodes.full.jsonl", encoding="utf-8"):
        nodes.add(json.loads(line)["id"])

    for e in ENTRIES:
        pid = e["pair_id"]
        ra, rb = e.get("realizations_a", []), e.get("realizations_b", [])

        # gate: realizations exist in the pinned extraction
        for nid in ra + rb:
            if nid not in nodes:
                failures.append(f"{pid}: realization {nid} not in extraction scope")

        # gate 3a: distinct realizations (unless documented shared-ambient pair)
        if set(ra) & set(rb) and pid not in SHARED_AMBIENT_OK:
            failures.append(f"{pid}: shared realization {set(ra) & set(rb)}")

        # gate 3b: not additive twins
        for x in ra:
            for y in rb:
                for ts in TWIN_SETS:
                    if x in ts and y in ts:
                        failures.append(f"{pid}: additive twins {x}/{y}")

        # gate 3c: neither defined in terms of the other (textual head check)
        for x in ra:
            for y in rb:
                if x.startswith(y + ".") or y.startswith(x + "."):
                    failures.append(f"{pid}: namespace containment {x}/{y}")

        # tier rules
        if e["tier"] == 1:
            ev = e.get("evidence", {})
            det = ev.get("detail", "")
            if ev.get("channel") == "proofreuse":
                pr = load_jsonl(ROOT / "data/bridges/analogies_proofreuse.jsonl")
                gkey = det.split(" <-> ")[0]
                if not any(gkey in r["group_concept"] or r["group_concept"] in gkey or concept_key(r["group_concept"]) in gkey or gkey in concept_key(r["group_concept"]) for r in pr):
                    failures.append(f"{pid}: proofreuse evidence not found: {det}")
            else:
                parts = det.split(" <-> ")
                if len(parts) >= 2:
                    gkey, rkey = parts[0], parts[1].split(" (")[0]
                    hit = idx.get((gkey, rkey)) or idx.get((rkey, gkey))
                    if not hit:
                        failures.append(f"{pid}: evidence pair not in top-200: {gkey} <-> {rkey}")
                    elif hit["score"] < 0.80:
                        failures.append(f"{pid}: evidence score {hit['score']} < 0.80")
        elif e["tier"] == 2:
            if not e.get("justification"):
                failures.append(f"{pid}: tier-2 entry missing justification")
            da = e.get("discipline_pair", ("field", "ring"))
        else:
            failures.append(f"{pid}: bad tier {e['tier']}")

    print(f"entries: {len(ENTRIES)}, failures: {len(failures)}")
    for f in failures:
        print("  FAIL", f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
