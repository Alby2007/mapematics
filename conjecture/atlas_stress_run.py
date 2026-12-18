"""Batch runner for the Brief 16 stress test — parallel WSL GAP execution.

Pass structure (post-freeze implementation detail, within frozen rules):
  fast:  all members, LATCAP 0 (no lattice) — element-enumeration fields
  lat:   members of order <= 2048 excluding 2-heavy orders, LATCAP 8192
  lat2:  2-heavy small members (512/768/1024/1536/2048), LATCAP 8192, slowest last
Resume: specs already present in stress_raw outputs are skipped.
"""
import os, subprocess, sys, time

WREPO = r"C:\Users\alber\CascadeProjects\maths"
REPO = "/mnt/c/Users/alber/CascadeProjects/maths"
GAPDIR = f"{REPO}/conjecture/gap"
SPEC_DIR = os.path.join(WREPO, "conjecture", "gap", "stress_specs")
OUT_DIR = os.path.join(WREPO, "data", "threshold_atlas", "stress_raw")

TWOHEAVY = {512, 768, 1024, 1280, 1536, 2048}


def order_of_spec_estimate(spec):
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


def completed_specs():
    done = set()
    if os.path.isdir(OUT_DIR):
        for fn in sorted(os.listdir(OUT_DIR)):
            if not fn.endswith(".csv"):
                continue
            with open(os.path.join(OUT_DIR, fn), encoding="utf-8", errors="replace") as fh:
                for line in fh:
                    if line.startswith("spec\t") or len(line) < 4:
                        continue
                    done.add(line.split("\t", 1)[0])
    return done


def launch(jobs, npar, label):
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
            print("[%s] launched %s latcap=%d" % (label, tag, lat), flush=True)
            time.sleep(0.4)
        time.sleep(8)
        still = []
        for p, tag, t0 in running:
            if p.poll() is None:
                still.append((p, tag, t0))
            else:
                done.append(tag)
                print("[%s] finished %s after %.0fs" % (label, tag, time.time() - t0), flush=True)
        running = still
    print("[%s] all done: %s" % (label, sorted(done)), flush=True)


def write_batches(specs, prefix, npar, nchunks):
    def chunk(lst, n):
        return [lst[i::n] for i in range(n)]
    jobs = []
    for w, part in enumerate(chunk(specs, nchunks)):
        if not part:
            continue
        tag = "%s%d" % (prefix, w)
        spath = os.path.join(SPEC_DIR, "batch_%s.txt" % tag)
        with open(spath, "w", newline="\n") as f:
            f.write("\n".join(part) + "\n")
        jobs.append((tag, spath))
    return jobs


def main_run(npar=10):
    specs = open(os.path.join(SPEC_DIR, "specs_all.txt")).read().strip().split("\n")
    done = completed_specs()
    todo = [s for s in specs if s not in done]
    print("total %d, already done %d, todo %d" % (len(specs), len(done), len(todo)))
    os.makedirs(OUT_DIR, exist_ok=True)

    # pass fast: everything, no lattice
    fast = sorted(todo, key=order_of_spec_estimate)
    jobs = [(t, p, 0) for (t, p) in write_batches(fast, "f", npar, npar)]
    launch(jobs, npar, "fast")

    # pass lat: <= 2048 non-2heavy with lattice
    lat = sorted([s for s in todo if order_of_spec_estimate(s) <= 2048
                  and order_of_spec_estimate(s) not in TWOHEAVY],
                 key=order_of_spec_estimate)
    jobs = [(t, p, 2048) for (t, p) in write_batches(lat, "L", npar, npar)]
    launch(jobs, npar, "lat")

    # pass lat2: 2heavy small with lattice
    lat2 = sorted([s for s in todo if order_of_spec_estimate(s) in TWOHEAVY
                   and order_of_spec_estimate(s) <= 2048],
                  key=order_of_spec_estimate)
    jobs = [(t, p, 2048) for (t, p) in write_batches(lat2, "H", npar, npar)]
    launch(jobs, npar, "lat2")
    print("ALL PASSES COMPLETE", flush=True)


if __name__ == "__main__":
    main_run()
