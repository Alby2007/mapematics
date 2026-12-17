"""Orchestrate parallel GAP invariant computation through WSL.

Writes per-order driver files, runs them in parallel (bounded), collects CSVs.
Output layout: data/groups/raw/order_<o>.csv (or chunk files for sampling).
"""
import os, subprocess, time

REPO = "/mnt/c/Users/alber/CascadeProjects/maths"
WREPO = r"C:\Users\alber\CascadeProjects\maths"
GAPDIR = f"{REPO}/conjecture/gap"


def write_driver(ostart, oend, outfile_wsl, idsfile_wsl=None, tag="x"):
    with open(os.path.join(WREPO, "conjecture", "gap", "driver_template.g"), encoding="utf-8") as f:
        tpl = f.read()
    idsline = f'IDSFILE := "{idsfile_wsl}";' if idsfile_wsl else ""
    body = (tpl.replace("__OSTART__", str(ostart) if ostart is not None else "0")
               .replace("__OEND__", str(oend) if oend is not None else "0")
               .replace("__OUTFILE__", outfile_wsl).replace("__IDSLINE__", idsline)
               .replace("__GPATH__", GAPDIR))
    path = os.path.join(WREPO, "conjecture", "gap", f"driver_{tag}.g")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(body)
    return f"{GAPDIR}/driver_{tag}.g"


def run_gap(driver_wsl, timeout_s=3600):
    return subprocess.Popen(
        ["wsl", "-d", "Ubuntu", "--", "bash", "-c",
         f"timeout {timeout_s} gap -q '{driver_wsl}' < /dev/null > /dev/null 2>&1"],
    )


def run_batch(jobs, maxpar=6, timeout_s=3600):
    """jobs: list of (ostart, oend, outfile, idsfile, tag). Bounded parallel."""
    running = []
    pending = list(jobs)
    done = []
    while pending or running:
        while pending and len(running) < maxpar:
            ostart, oend, outfile, idsfile, tag = pending.pop(0)
            drv = write_driver(ostart, oend, outfile, idsfile, tag)
            p = run_gap(drv, timeout_s)
            running.append((p, tag, time.time()))
            time.sleep(0.3)
        time.sleep(5)
        still = []
        for p, tag, t0 in running:
            if p.poll() is None:
                still.append((p, tag, t0))
            else:
                done.append((tag, time.time() - t0))
                print(f"  done {tag} in {time.time()-t0:.0f}s", flush=True)
        running = still
    return done
