"""Launch isoclinism stress compute — G x A families, 200 pairs per chunk, low parallelism
(uses cores idle while the main extended compute runs)."""
import os, subprocess, time

WREPO = r"C:\Users\alber\CascadeProjects\maths"
NCHUNK = 21  # ceil(4102/200)


def main():
    outdir = os.path.join(WREPO, "data", "groups", "iso_raw")
    os.makedirs(outdir, exist_ok=True)
    running = []
    pending = list(range(1, NCHUNK + 1))
    done = 0
    while pending or running:
        while pending and len(running) < 3:
            ci = pending.pop(0)
            tag = f"iso_{ci}"
            drv = os.path.join(WREPO, "conjecture", "gap", f"isodrv_{ci}.g")
            with open(drv, "w", newline="\n") as f:
                f.write(f'CHUNK := {ci};\n')
                f.write(f'OUTFILE := "/mnt/c/Users/alber/CascadeProjects/maths/data/groups/iso_raw/{tag}.csv";\n')
                f.write('Read("/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/isoclinic_driver.g");\n')
            outp = os.path.join(outdir, f"{tag}.csv")
            if os.path.exists(outp):
                os.remove(outp)
            p = subprocess.Popen(
                ["wsl", "-d", "Ubuntu", "--", "bash", "-c",
                 f"timeout 2400 gap -q '/mnt/c/Users/alber/CascadeProjects/maths/conjecture/gap/isodrv_{ci}.g' < /dev/null > /dev/null 2>&1"])
            running.append((p, tag))
            time.sleep(0.3)
        time.sleep(5)
        still = []
        for p, tag in running:
            if p.poll() is None:
                still.append((p, tag))
            else:
                done += 1
                print(f"iso chunk done ({done}/{NCHUNK}): {tag}", flush=True)
        running = still
    rows = 0
    for fn in os.listdir(outdir):
        if fn.endswith(".csv"):
            with open(os.path.join(outdir, fn)) as f:
                rows += max(0, sum(1 for _ in f) - 1)
    print(f"iso compute complete: {rows} rows", flush=True)


if __name__ == "__main__":
    main()
