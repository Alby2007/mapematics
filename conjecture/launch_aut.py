"""Bounded aut pass: orders <= 64, chunks of 10, tight per-chunk shell timeouts.
Failures are NA by absence — documented partial coverage."""
import os, subprocess, time

WREPO = r"C:\Users\alber\CascadeProjects\maths"
GAPDIR = "/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap"

def main():
    iddir = os.path.join(WREPO, "data", "groups", "aut_ids")
    outdir = os.path.join(WREPO, "data", "groups", "aut_raw")
    chunks = sorted(fn for fn in os.listdir(iddir) if fn.startswith("chunk_"))
    running = []
    pending = list(enumerate(chunks))
    done = 0
    while pending or running:
        while pending and len(running) < 4:  # low parallelism — test compute has priority
            ci, fn = pending.pop(0)
            tag = fn.replace(".csv", "")
            drv = os.path.join(WREPO, "conjecture", "gap", f"autdrv_{tag}.g")
            with open(drv, "w", newline="\n") as f:
                f.write(f'IDSFILE := "/mnt/c/Users/alber/CascadeProjects/maths/data/groups/aut_ids/{fn}";\n')
                f.write(f'OUTFILE := "/mnt/c/Users/alber/CascadeProjects/maths/data/groups/aut_raw/{tag}.csv";\n')
                f.write('Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/aut_lib.g");\n')
                f.write('QUIT;\n')
            outp = os.path.join(outdir, f"{tag}.csv")
            if os.path.exists(outp):
                os.remove(outp)
            p = subprocess.Popen(
                ["wsl", "-d", "Ubuntu", "--", "bash", "-c",
                 f"timeout 120 gap -q '/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/autdrv_{tag}.g' < /dev/null > /dev/null 2>&1"])
            running.append((p, tag))
            time.sleep(0.2)
        time.sleep(4)
        still = []
        for p, tag in running:
            if p.poll() is None:
                still.append((p, tag))
            else:
                done += 1
        running = still
    rows = 0
    for fn in os.listdir(outdir):
        if fn.endswith(".csv"):
            with open(os.path.join(outdir, fn)) as f:
                rows += max(0, sum(1 for _ in f) - 1)
    print(f"aut pass complete: {rows}/586 aut_order values computed", flush=True)

if __name__ == "__main__":
    main()
