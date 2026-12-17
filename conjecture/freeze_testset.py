"""Freeze the test-set sample exactly per FREEZE1.md:
- eligible orders 256..2000 minus {512,768,1024,1280,1536}
- per order: all groups if count <= 12, else uniform sample of 12 via
  random.Random(20261217).sample applied per order in increasing order
  with a single persistent RNG stream.
Writes frozen ids files to data/groups/test_ids/ and a manifest json.
"""
import csv, json, os, random

SEED = 20261217
EXCLUDED = {512, 768, 1024, 1280, 1536}
PER_ORDER = 12


def load_counts():
    counts = {}
    for path in ["data/groups/order_counts.csv", "data/groups/order_counts2.csv",
                 "data/groups/order_counts3.csv"]:
        if not os.path.exists(path):
            continue
        with open(path) as f:
            for row in csv.DictReader(f):
                if row["count"] not in ("NA", ""):
                    counts[int(row["order"])] = int(row["count"])
    return counts


def main():
    counts = load_counts()
    eligible = sorted(o for o in counts if 256 <= o <= 2000 and o not in EXCLUDED)
    missing = [o for o in range(256, 2001)
               if o not in EXCLUDED and o not in counts and o != 1024]
    print(f"eligible orders with counts: {len(eligible)}; missing counts: {len(missing)}")
    if missing:
        print("missing examples:", missing[:8])
    rng = random.Random(SEED)
    rows = []
    total = 0
    for o in eligible:
        c = counts[o]
        if c <= PER_ORDER:
            picks = list(range(1, c + 1))
        else:
            picks = sorted(rng.sample(range(1, c + 1), PER_ORDER))
        # NOTE: for c <= PER_ORDER the rng stream is untouched — documented rule:
        # stream advances only on sampled orders, in increasing order.
        for i in picks:
            rows.append((o, i))
        total += len(picks)
    print(f"test-set size: {total} groups over {len(eligible)} orders")
    os.makedirs("data/groups/test_ids", exist_ok=True)
    # chunk by order: one ids file per order (small), or grouped chunks of ~40
    chunks = []
    cur = []
    for o, i in rows:
        cur.append((o, i))
        if len(cur) >= 40:
            chunks.append(cur)
            cur = []
    if cur:
        chunks.append(cur)
    for ci, chunk in enumerate(chunks):
        with open(f"data/groups/test_ids/chunk_{ci}.csv", "w", newline="\n") as f:
            for o, i in chunk:
                f.write(f"{o},{i}\n")
    with open("data/groups/test_sample_manifest.json", "w") as f:
        json.dump({"seed": SEED, "per_order": PER_ORDER, "excluded_orders": sorted(EXCLUDED),
                   "n_orders": len(eligible), "n_groups": total, "n_chunks": len(chunks),
                   "missing_count_orders": missing}, f, indent=1)
    print(f"{len(chunks)} chunks written")


if __name__ == "__main__":
    main()
