"""Launch the training-set invariant computation: all groups of order <= 255.

Chunks each order's groups into ids files of ~40, runs parallel GAP jobs in WSL.
Output: data/groups/train_raw/chunk_<o>_<c>.csv — concatenated later.
"""
import csv, os, sys, time
sys.path.insert(0, os.path.dirname(__file__))
from orchestrate import run_batch

WREPO = r"C:\Users\alber\CascadeProjects\maths"
CHUNK = 40
MAXPAR = 8  # 12 cores, leave headroom

def main():
    counts = {}
    with open(os.path.join(WREPO, "data", "groups", "order_counts.csv")) as f:
        for row in csv.DictReader(f):
            o = int(row["order"])
            if o <= 255 and row["count"] != "NA":
                counts[o] = int(row["count"])
    total = sum(counts.values())
    print(f"training set: {total} groups over {len(counts)} orders", flush=True)

    iddir = os.path.join(WREPO, "data", "groups", "train_ids")
    outdir = os.path.join(WREPO, "data", "groups", "train_raw")
    os.makedirs(iddir, exist_ok=True)
    os.makedirs(outdir, exist_ok=True)

    jobs = []
    for o in sorted(counts):
        ids = list(range(1, counts[o] + 1))
        for c, start in enumerate(range(0, len(ids), CHUNK)):
            chunk = ids[start:start + CHUNK]
            tag = f"o{o}_c{c}"
            idspath = os.path.join(iddir, f"{tag}.csv")
            with open(idspath, "w", newline="\n") as f:
                for i in chunk:
                    f.write(f"{o},{i}\n")
            outpath = os.path.join(outdir, f"{tag}.csv")
            if os.path.exists(outpath):
                os.remove(outpath)  # avoid append contamination
            jobs.append((None, None,
                         f"/mnt/c/Users/alber/CascadeProjects/maths/data/groups/train_raw/{tag}.csv",
                         f"/mnt/c/Users/alber/CascadeProjects/maths/data/groups/train_ids/{tag}.csv",
                         tag))
    print(f"{len(jobs)} chunk jobs", flush=True)
    t0 = time.time()
    done = run_batch(jobs, maxpar=MAXPAR, timeout_s=1200)
    dt = time.time() - t0
    print(f"all chunks done in {dt/60:.1f} min", flush=True)
    rows = 0
    files = 0
    for fn in os.listdir(outdir):
        if fn.endswith(".csv"):
            files += 1
            with open(os.path.join(outdir, fn)) as f:
                rows += max(0, sum(1 for _ in f) - 1)
    print(f"computed rows: {rows} / {total} in {files} files", flush=True)

if __name__ == "__main__":
    main()
