"""Batch runner for the Brief 16 stress test — parallel WSL GAP execution."""
import os, subprocess, time

WREPO = r"C:\Users\alber\CascadeProjects\maths"
REPO = "/mnt/c/Users/alber/CascadeProjects/maths"
GAPDIR = f"{REPO}/conjecture/gap"
SPEC_DIR = os.path.join(WREPO, "conjecture", "gap", "stress_specs")
OUT_DIR = os.path.join(WREPO, "data", "threshold_atlas", "stress_raw")


def order_of_spec_estimate(spec):
    import sys
    sys.path.insert(0, os.path.dirname(__file__))
    from atlas_stress import order_of_spec_estimate as f
    return f(spec)


def write_run_driver(specfile_wsl, outfile_wsl, tag, latcap):
    lines = [
        "LATCAP := %d;" % latcap,
        'Read("%s/stress_lib.g");' % GAPDIR,
        "t0 := NanosecondsSinceEpoch();",
        'RunSpecs("%s", "%s");' % (specfile_wsl, outfile_wsl),
        'Print("done ' + tag + ' elapsed: ", (NanosecondsSinceEpoch()-t0)/1000000000., "\\n");',
        "quit;",
    ]
    path = os.path.join(WREPO, "conjecture", "gap", "stressrun_%s.g" % tag)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")
    return "%s/stressrun_%s.g" % (GAPDIR, tag)


def main_run(npar=5):
    specs = open(os.path.join(SPEC_DIR, "specs_all.txt")).read().strip().split("\n")
    small, large = [], []
    for s in specs:
        (small if order_of_spec_estimate(s) <= 2048 else large).append(s)
    print("small: %d large: %d" % (len(small), len(large)))
    os.makedirs(OUT_DIR, exist_ok=True)
    jobs = []

    def chunk(lst, n):
        return [lst[i::n] for i in range(n)]

    for cls, lat, cname in [(small, 8192, "s"), (large, 0, "l")]:
        for w, part in enumerate(chunk(cls, npar)):
            tag = "%s%d" % (cname, w)
            spath = os.path.join(SPEC_DIR, "batch_%s.txt" % tag)
            with open(spath, "w", newline="\n") as f:
                f.write("\n".join(part) + "\n")
            jobs.append((tag, spath, lat))

    running = []
    pend = list(jobs)
    done = []
    while pend or running:
        while pend and len(running) < npar:
            tag, spath, lat = pend.pop(0)
            spath_wsl = spath.replace(WREPO, REPO).replace("\\", "/")
            out_wsl = "%s/data/threshold_atlas/stress_raw/out_%s.csv" % (REPO, tag)
            drv = write_run_driver(spath_wsl, out_wsl, tag, lat)
            p = subprocess.Popen(
                ["wsl", "-d", "Ubuntu", "--", "bash", "-c",
                 "timeout 20000 gap -q '%s' < /dev/null > /dev/null 2>&1" % drv])
            running.append((p, tag, time.time()))
            print("launched %s latcap=%d" % (tag, lat), flush=True)
            time.sleep(0.5)
        time.sleep(10)
        still = []
        for p, tag, t0 in running:
            if p.poll() is None:
                still.append((p, tag, t0))
            else:
                done.append(tag)
                print("finished %s after %.0fs" % (tag, time.time() - t0), flush=True)
        running = still
    print("all batches done:", sorted(done))


if __name__ == "__main__":
    main_run()
