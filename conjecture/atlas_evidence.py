"""Generate per-candidate evidence packages: exact statement, extremal groups,
near-misses, literature search record, ledger tags — feeding findings and review sheet."""
import json, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))


def fmt_statement(e):
    hyp = "true" if e["hyp"] == "none" else e["hyp"].replace("_", " ")
    return f"for groups with {hyp}: if {e['x']}(G) > {e['c']} then G is {e['prop'].replace('_', ' ')}"


def evidence_package(e, rows):
    """full evidence for one survivor"""
    from atlas_report import near_misses
    pkg = {
        "statement": fmt_statement(e),
        "x": e["x"], "prop": e["prop"], "hyp": e["hyp"],
        "threshold": e["c"],
        "extremal_groups": e["extremal"],
        "n_extremal": len(e["extremal"]),
        "coverage_train": e["coverage"],
        "revised_threshold": e.get("revised_c"),
        "threshold_stable": e.get("revised_c") == e["c"],
        "near_misses": near_misses(rows, e),
        "known_check": e.get("known_check"),
        "falsified": e["falsified"],
    }
    return pkg


def main():
    from atlas_pipeline import load_all_rows
    rows, stats = load_all_rows()
    print("rows for evidence:", stats, flush=True)
    atlas = json.load(open("data/threshold_atlas/known_checked.json"))
    survivors = [e for e in atlas
                 if "vacuous" not in e["junk_labels"] and "duplicate" not in e["junk_labels"]
                 and not e["falsified"]]
    pkgs = []
    for e in survivors:
        pkgs.append(evidence_package(e, rows))
    with open("data/threshold_atlas/evidence_packages.json", "w") as f:
        json.dump(pkgs, f)
    print(f"evidence packages: {len(pkgs)}", flush=True)


if __name__ == "__main__":
    main()
