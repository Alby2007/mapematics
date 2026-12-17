"""Materialize the Brief 15 extended-data ID lists per FREEZE15_1.md.

Odd orders 257-2000: all groups. Even orders: per-order seeded uniform sample.
Writes chunk files to data/groups/ext_ids/ and a manifest.
"""
import csv, json, os, random

EXCLUDED = {512, 768, 1024, 1280, 1536}
MASTER_SEED = 20261217


def load_counts():
    counts = {}
    for fn in ["order_counts.csv", "order_counts2.csv", "order_counts3.csv"]:
        p = f"data/groups/{fn}"
        if not os.path.exists(p):
            continue
        with open(p) as f:
            for row in csv.DictReader(f):
                v = row["count"]
                counts[int(row["order"])] = int(v) if v not in ("NA", "", None) else None
    return counts


def main():
    counts = load_counts()
    rows = []  # (order, idx, kind) kind in {odd, even}
    # odd orders: all groups, 257-2000
    for o in sorted(counts):
        if o % 2 == 0 or o < 257 or o > 2000 or o in EXCLUDED:
            continue
        c = counts[o]
        if not c:
            continue
        for i in range(1, c + 1):
            rows.append((o, i, "odd"))
    # even orders: seeded uniform sample
    for o in sorted(counts):
        if o % 2 == 1 or o < 256 or o > 2000 or o in EXCLUDED:
            continue
        c = counts[o]
        if not c or c <= 12:
            continue
        k = max(12, int(0.02 * c))
        k = min(k, 500, c)
        rng = random.Random(MASTER_SEED * 100003 + o)
        for i in sorted(rng.sample(range(1, c + 1), k)):
            rows.append((o, i, "even"))
    os.makedirs("data/groups/ext_ids", exist_ok=True)
    # chunks of 30
    nch = 0
    for ci in range(0, len(rows), 30):
        chunk = rows[ci:ci + 30]
        with open(f"data/groups/ext_ids/chunk_{nch}.csv", "w", newline="\n") as f:
            for o, i, _k in chunk:
                f.write(f"{o},{i}\n")
        nch += 1
    manifest = {
        "master_seed": MASTER_SEED,
        "rule": "odd orders 257-2000 exhaustive; even orders max(12, floor(2%)) cap 500 per-order Random(MASTER_SEED*100003+o).sample",
        "excluded_orders": sorted(EXCLUDED),
        "n_groups": len(rows),
        "n_odd": sum(1 for r in rows if r[2] == "odd"),
        "n_even": sum(1 for r in rows if r[2] == "even"),
        "n_chunks": nch,
    }
    with open("data/groups/ext_sample_manifest.json", "w") as f:
        json.dump(manifest, f, indent=1)
    print(json.dumps(manifest, indent=1))


if __name__ == "__main__":
    main()
