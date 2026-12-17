"""Fit both arms on the training table; save fitted candidates for the funnel."""
import json, os, sys, time
sys.path.insert(0, os.path.dirname(__file__))
from assemble import load_training
from fitfast import Table, fit_candidate_v

def main():
    rows = load_training()
    tbl = Table(rows)
    print(f"table: {tbl.n} rows", flush=True)
    for arm in ["guided", "blind"]:
        cands = [json.loads(l) for l in open(f"conjecture/conjectures_{arm}.jsonl")]
        t0 = time.time()
        fitted = []
        for c in cands:
            r = fit_candidate_v(dict(c), tbl)
            if r is not None:
                fitted.append(r)
        dt = time.time() - t0
        out = f"conjecture/fitted_{arm}.jsonl"
        with open(out, "w", encoding="utf-8", newline="\n") as f:
            for r in fitted:
                f.write(json.dumps(r) + "\n")
        print(f"{arm}: {len(fitted)}/{len(cands)} fitted in {dt:.0f}s -> {out}", flush=True)

if __name__ == "__main__":
    main()
