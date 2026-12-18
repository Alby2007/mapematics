"""Family consolidation + final outcome assignment + findings numbers.

Groups survivors by (x, prop, c): same constant across hypotheses = one mathematical
fact, reported at its strongest hypothesis. Assigns final outcome tags and emits
the machine-readable summary feeding findings-15 and the candidates sheet."""
import json, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))

HYP_STRENGTH = ["none", "even_order", "odd_order", "smallest_prime_2", "smallest_prime_3",
                "smallest_prime_5", "p_group", "nilpotent", "solvable", "supersolvable",
                "squarefree", "cubefree"]


def consolidate(atlas):
    surv = [e for e in atlas
            if "vacuous" not in e["junk_labels"] and "duplicate" not in e["junk_labels"]
            and not e["falsified"]]
    from collections import defaultdict
    fams = defaultdict(list)
    for e in surv:
        fams[(e["x"], e["prop"], e["c"])].append(e)
    out = []
    for (x, p, c), grp in sorted(fams.items()):
        grp.sort(key=lambda e: HYP_STRENGTH.index(e["hyp"]) if e["hyp"] in HYP_STRENGTH else 99)
        best = grp[0]
        outcomes = {e["known_check"]["outcome"] for e in grp}
        # family outcome: refuted dominates (a false statement is false);
        # then known if any member is mechanically known; implied if any implied;
        # else needs_review/candidate
        if "refuted" in outcomes:
            fam_outcome = "refuted"
        elif "known" in outcomes:
            fam_outcome = "known"
        elif "implied" in outcomes:
            fam_outcome = "implied"
        else:
            fam_outcome = "needs_review"
        out.append({
            "x": x, "prop": p, "c": c,
            "strongest_hyp": best["hyp"],
            "n_variants": len(grp),
            "coverage": best["coverage"],
            "revised_cov": best.get("revised_coverage"),
            "extremal": best["extremal"],
            "n_extremal": len(best["extremal"]),
            "stable": all(e.get("revised_c") == e["c"] for e in grp),
            "outcome": fam_outcome,
            "variants": [f"{e['hyp']}" for e in grp],
            "cite": best["known_check"].get("cite"),
            "how": best["known_check"].get("how"),
        })
    return out, surv


def main():
    atlas = json.load(open("data/threshold_atlas/known_checked.json"))
    fams, surv = consolidate(atlas)
    nondup = [e for e in atlas
              if "vacuous" not in e["junk_labels"] and "duplicate" not in e["junk_labels"]]
    falsified = [e for e in nondup if e["falsified"]]
    summary = {
        "total_triples": len(atlas),
        "nonvac_nondup": len(nondup),
        "surviving_statements": len(surv),
        "falsified": len(falsified),
        "families": len(fams),
        "family_outcomes": {},
    }
    from collections import Counter
    oc = Counter(f["outcome"] for f in fams)
    summary["family_outcomes"] = dict(oc)
    stmt_oc = Counter(e["known_check"]["outcome"] for e in surv)
    summary["statement_outcomes"] = dict(stmt_oc)
    with open("data/threshold_atlas/families.json", "w") as f:
        json.dump({"summary": summary, "families": fams}, f)
    print("families:", len(fams))
    print("family outcomes:", dict(oc))
    print("statement outcomes:", dict(stmt_oc))
    # pre-registered Part E comparison inputs
    linkage = json.load(open("data/threshold_atlas/linkage.json"))["linked"]
    rows = []
    for e in surv:
        key = f"{e['x']}|{e['prop']}|{e['hyp']}"
        rows.append({"linked": linkage.get(key, False), "outcome": e["known_check"]["outcome"]})
    lc = Counter((r["linked"], r["outcome"]) for r in rows)
    print("PartE linked x outcome:", dict(lc))


if __name__ == "__main__":
    main()
