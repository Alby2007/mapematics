"""Brief 15 analysis pipeline:
1. load training + extended + stress + isoclinic data (whatever exists)
2. junk filters per freeze 2
3. falsification of every threshold statement on extended data
4. revised thresholds on train+extended (post-hoc labelled)
5. outputs to data/threshold_atlas/
"""
import json, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))
from atlas import enrich, load_enriched, compute_threshold, RATIOS, PROPERTIES, HYPOTHESES


def load_all_rows():
    """training + brief14 test + extended + stress, deduped by (order, idx, source-priority)"""
    from assemble import load_training, load_test, load_stress
    import csv
    rows = []
    seen = set()
    train = load_enriched(load_training)
    for r in train:
        r["_source"] = "train"
        seen.add((r["order"], r["idx"]))
        rows.append(r)
    test = load_enriched(load_test)
    for r in test:
        if (r["order"], r["idx"]) in seen:
            continue
        r["_source"] = "test14"
        seen.add((r["order"], r["idx"]))
        rows.append(r)
    # extended raw
    ext_rows = []
    d = os.path.join(os.path.dirname(__file__), "..", "data", "groups", "ext_raw")
    if os.path.isdir(d):
        for fn in sorted(os.listdir(d)):
            if not fn.endswith(".csv"):
                continue
            with open(os.path.join(d, fn), encoding="utf-8") as f:
                for row in csv.DictReader(f):
                    ext_rows.append(row)
    # convert exactly like assemble does — reuse its loader on the raw files
    from assemble import load_rows
    paths = []
    if os.path.isdir(d):
        paths = [os.path.join(d, fn) for fn in sorted(os.listdir(d)) if fn.endswith(".csv")]
    ext_conv = load_rows(paths, "ext15")
    n_ext_new = 0
    for r in ext_conv:
        if not r.get("order"):
            continue
        if (r["order"], r["idx"]) in seen:
            continue
        r = enrich(r)
        r["_source"] = "ext15"
        seen.add((r["order"], r["idx"]))
        rows.append(r)
        n_ext_new += 1
    stress = load_enriched(load_stress)
    for r in stress:
        r["_source"] = "stress"
        rows.append(r)  # stress uses synthetic ids — never collide
    # isoclinism direct products — synthetic idx space 100000+
    iso_rows = []
    diso = os.path.join(os.path.dirname(__file__), "..", "data", "groups", "iso_raw")
    if os.path.isdir(diso):
        paths = [os.path.join(diso, fn) for fn in sorted(os.listdir(diso)) if fn.endswith(".csv")]
        iso_rows = load_rows(paths, "iso15")
    n_iso = 0
    iso_seen = set()
    for r in iso_rows:
        if not r.get("order"):
            continue
        key = (r["order"], r["idx"])
        if key in iso_seen:
            continue
        iso_seen.add(key)
        r = enrich(r)
        r["_source"] = "iso15"
        rows.append(r)
        n_iso += 1
    return rows, {"train": len(train), "test14": len(test), "ext15_new": n_ext_new,
                  "stress": len(stress), "iso15": n_iso, "total": len(rows)}


def falsify(rows, entry):
    """find smallest counterexample: satisfies H, x > c, fails P — excluding training rows
    (training-valid by construction). Returns (smallest (order, idx, source), count)."""
    x, p, h = entry["x"], entry["prop"], entry["hyp"]
    c = Fraction(entry["c"])
    hits = []
    for r in rows:
        if r["_source"] == "train":
            continue
        if not r["_hyps"][h]:
            continue
        v = r[x]
        if v is None:
            continue
        if v > c and not r["_props"][p]:
            hits.append((r["order"], r["idx"], r["_source"]))
    if not hits:
        return None, 0
    hits.sort()
    return hits[0], len(hits)


def junk_labels(rows, entry):
    """pre-registered junk filters"""
    labels = []
    if entry["coverage"] == 0:
        labels.append("vacuous")
    extremal = entry["extremal"]
    if extremal and all(o <= 8 for o, _ in extremal):
        labels.append("tiny-witness")
    return labels


def duplicate_detect(entries):
    """label duplicates: identical (c, extremal-set, hyp-implied statement) pairs arising
    from invariants that coincide under H. Simple exact rule per freeze: same hyp, same prop,
    same c AND identical extremal set -> the lexicographically-later invariant is duplicate."""
    by_key = {}
    for e in entries:
        key = (e["prop"], e["hyp"], e["c"], tuple(sorted(tuple(x) for x in e["extremal"])))
        by_key.setdefault(key, []).append(e)
    dups = set()
    for key, group in by_key.items():
        if len(group) > 1:
            group.sort(key=lambda e: e["x"])
            for e in group[1:]:
                dups.add((e["x"], e["prop"], e["hyp"]))
    return dups


def main():
    rows, stats = load_all_rows()
    print("rows:", stats, flush=True)
    atlas = json.load(open("data/threshold_atlas/atlas_train.json"))
    dups = duplicate_detect(atlas)
    out = []
    for e in atlas:
        entry = dict(e)
        labels = junk_labels(rows, entry)
        if (e["x"], e["prop"], e["hyp"]) in dups:
            labels.append("duplicate")
        entry["junk_labels"] = labels
        ce, nhits = falsify(rows, entry)
        entry["falsified"] = nhits > 0
        if ce:
            entry["smallest_ce"] = list(ce)
            entry["n_ce"] = nhits
        out.append(entry)
    # revised thresholds on all rows (post-hoc)
    print("computing revised thresholds on train+extended...", flush=True)
    for entry in out:
        triple = {"x": entry["x"], "prop": entry["prop"], "hyp": entry["hyp"]}
        rev = compute_threshold(rows, triple)
        if rev is not None:
            entry["revised_c"] = rev["c"]
            entry["revised_extremal_count"] = len(rev["extremal"])
            entry["revised_coverage"] = rev["coverage"]
    with open("data/threshold_atlas/atlas_evaluated.json", "w") as f:
        json.dump(out, f)
    # funnel summary
    total = len(out)
    nonvac = [e for e in out if "vacuous" not in e["junk_labels"]]
    nondup = [e for e in nonvac if "duplicate" not in e["junk_labels"]]
    survivors = [e for e in nondup if not e["falsified"]]
    print(f"triples {total} -> non-vacuous {len(nonvac)} -> non-duplicate {len(nondup)} "
          f"-> survive extended falsification {len(survivors)}", flush=True)
    falsified = [e for e in nondup if e["falsified"]]
    print(f"falsified on extended data: {len(falsified)}", flush=True)


if __name__ == "__main__":
    main()
