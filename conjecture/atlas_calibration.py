"""Formal calibration for Brief 15 — the 7 frozen published-threshold rows.

Each row: exact / different value (explained) / not found.
Reported BEFORE any candidate list, per protocol.
"""
import json
from fractions import Fraction

ROWS = [
    {"name": "cp > 5/8 => abelian (Gustafson 1973)", "x": "cp", "prop": "abelian",
     "hyp": "none", "expect": "5/8", "extremal_note": "D8, Q8 + isoclinic"},
    {"name": "cp > 1/2 => nilpotent", "x": "cp", "prop": "nilpotent",
     "hyp": "none", "expect": "1/2", "extremal_note": "S3"},
    {"name": "cp > 1/3 => supersolvable (Barry-MacHale-NiShe 2006)", "x": "cp",
     "prop": "supersolvable", "hyp": "none", "expect": "1/3", "extremal_note": "A4"},
    {"name": "cp > 1/12 => solvable", "x": "cp", "prop": "solvable",
     "hyp": "none", "expect": "1/12", "extremal_note": "A5"},
    {"name": "odd order: cp > 11/75 => supersolvable (BMNS)", "x": "cp",
     "prop": "supersolvable", "hyp": "odd_order", "expect": "11/75",
     "extremal_note": "(C5 x C5) : C3, order 75"},
    {"name": "psi_ratio > 7/11 => cyclic (Herzog-Longobardi-Maj)", "x": "psi_ratio",
     "prop": "cyclic", "hyp": "none", "expect": "7/11", "extremal_note": "C2k x C2 family"},
    {"name": "inv_ratio > 3/4 => elementary abelian (Miller/Wall)", "x": "inv_ratio",
     "prop": "elementary_abelian", "hyp": "none", "expect": "3/4",
     "extremal_note": "D8 x E family approaches 3/4 from below"},
]


def calibration(atlas_path="data/threshold_atlas/atlas_train.json"):
    atlas = json.load(open(atlas_path))

    def find(x, prop, hyp):
        for e in atlas:
            if e["x"] == x and e["prop"] == prop and e["hyp"] == hyp:
                return e
        return None

    out = []
    nexact = 0
    for row in ROWS:
        e = find(row["x"], row["prop"], row["hyp"])
        rec = {"name": row["name"], "expect": row["expect"]}
        if e is None:
            rec["status"] = "not found"
            rec["reason"] = "triple absent from atlas (drop rules)"
        elif e["c"] == row["expect"]:
            rec["status"] = "exact"
            rec["c"] = e["c"]
            rec["extremal"] = e["extremal"][:8]
            nexact += 1
        else:
            rec["status"] = "different value"
            rec["c"] = e["c"]
            rec["expect"] = row["expect"]
            rec["extremal"] = e["extremal"][:8]
            # the Miller row has a known structural explanation — checked in findings
            rec["reason"] = "see findings-15 analysis"
        out.append(rec)
    verdict = {"n_exact": nexact, "n_rows": len(ROWS),
               "gate_pass": nexact >= 5,
               "rows": out}
    with open("data/threshold_atlas/calibration.json", "w") as f:
        json.dump(verdict, f, indent=1)
    return verdict


if __name__ == "__main__":
    v = calibration()
    print(f"calibration: {v['n_exact']}/{v['n_rows']} exact — gate {'PASS' if v['gate_pass'] else 'FAIL'}")
    for r in v["rows"]:
        print(f"  {r['status']}: {r['name']}")
