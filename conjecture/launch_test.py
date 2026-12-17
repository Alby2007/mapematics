"""Launch test-set invariant computation from frozen sample chunks."""
import os, sys, time
sys.path.insert(0, os.path.dirname(__file__))
from orchestrate import run_batch

WREPO = r"C:\Users\alber\CascadeProjects\maths"

def main():
    iddir = os.path.join(WREPO, "data", "groups", "test_ids")
    outdir = os.path.join(WREPO, "data", "groups", "test_raw")
    os.makedirs(outdir, exist_ok=True)
    chunks = sorted(fn for fn in os.listdir(iddir) if fn.startswith("chunk_"))
    jobs = []
    for fn in chunks:
        tag = fn.replace(".csv", "")
        outpath = os.path.join(outdir, f"{tag}.csv")
        if os.path.exists(outpath):
            os.remove(outpath)
        jobs.append((None, None,
                     f"/mnt/c/Users/alber/CascadeProjects/maths/data/groups/test_raw/{tag}.csv",
                     f"/mnt/c/Users/alber/CascadeProjects/maths/data/groups/test_ids/{fn}",
                     tag))
    print(f"{len(jobs)} test chunks", flush=True)
    t0 = time.time()
    run_batch(jobs, maxpar=8, timeout_s=2400)
    print(f"test compute done in {(time.time()-t0)/60:.1f} min", flush=True)
    rows = 0
    for fn in os.listdir(outdir):
        if fn.endswith(".csv"):
            with open(os.path.join(outdir, fn)) as f:
                rows += max(0, sum(1 for _ in f) - 1)
    print(f"test rows computed: {rows}", flush=True)

if __name__ == "__main__":
    main()
