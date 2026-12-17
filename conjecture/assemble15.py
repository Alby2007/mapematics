"""Assemble Brief 15 extended invariant tables + threshold atlas for HF upload."""
import csv, glob, json, os

OUT = "data/groups"


def assemble(pattern, out_name):
    paths = sorted(glob.glob(pattern))
    rows = []
    hdr = None
    for p in paths:
        try:
            with open(p, newline="") as f:
                for r in csv.DictReader(f):
                    if hdr is None:
                        hdr = list(r.keys())
                    rows.append(r)
        except Exception:
            pass
    out_path = os.path.join(OUT, out_name)
    with open(out_path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=hdr)
        w.writeheader()
        w.writerows(rows)
    print(f"{out_name}: {len(rows)} rows from {len(paths)} chunks")
    return len(rows)


def main():
    assemble("data/groups/ext_raw/*.csv", "ext15_table.csv")
    assemble("data/groups/iso_raw/*.csv", "iso15_table.csv")
    # threshold atlas: the evaluated + known-checked master table
    atlas = json.load(open("data/threshold_atlas/known_checked.json"))
    keep = []
    for e in atlas:
        keep.append({k: v for k, v in e.items() if k in (
            "x", "prop", "hyp", "c", "coverage", "extremal", "junk_labels",
            "falsified", "smallest_ce", "revised_c", "revised_coverage", "known_check")})
    with open("data/threshold_atlas/atlas_table.json", "w") as f:
        json.dump(keep, f, indent=1)
    print(f"atlas_table.json: {len(keep)} triples")


if __name__ == "__main__":
    main()
