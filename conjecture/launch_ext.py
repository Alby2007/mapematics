"""Launch Brief 15 extended-data compute — same orchestrate machinery as the test set."""
import os, sys, time
sys.path.insert(0, os.path.dirname(__file__))
from orchestrate import run_batch

WREPO = r"C:\Users\alber\CascadeProjects\maths"

def main():
    iddir = os.path.join(WREPO, "data", "groups", "ext_ids_todo")
    outdir = os.path.join(WREPO, "data", "groups", "ext_raw")
    os.makedirs(outdir, exist_ok=True)
    chunks = sorted((fn for fn in os.listdir(iddir) if fn.startswith("chunk_")),
                    key=lambda f: int(f.split("_")[1].split(".")[0]))
    jobs = []
    for fn in chunks:
        tag = fn.replace(".csv", "")
        outpath = os.path.join(outdir, f"{tag}.csv")
        if os.path.exists(outpath):
            os.remove(outpath)
        jobs.append((None, None,
                     f"/mnt/c/Users/alber/CascadeProjects/maths/data/groups/ext_raw/{tag}.csv",
                     f"/mnt/c/Users/alber/CascadeProjects/maths/data/groups/ext_ids_todo/{fn}",
                     tag))
    print(f"{len(jobs)} ext chunks", flush=True)
    t0 = time.time()
    run_batch(jobs, maxpar=8, timeout_s=2400)
    print(f"ext compute done in {(time.time()-t0)/60:.1f} min", flush=True)
    rows = 0
    for fn in os.listdir(outdir):
        if fn.endswith(".csv"):
            with open(os.path.join(outdir, fn)) as f:
                rows += max(0, sum(1 for _ in f) - 1)
    print(f"ext rows computed: {rows}", flush=True)

if __name__ == "__main__":
    main()
