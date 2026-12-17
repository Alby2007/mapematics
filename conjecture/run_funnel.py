"""Run the full funnel for both arms after fitting:
falsification (test+stress) -> triviality -> redundancy -> significance.
Writes funnel results to conjecture/funnel_<arm>.jsonl + funnel_summary.json
"""
import json, os, sys, time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(__file__))
from assemble import load_training, load_test, load_stress
from fitfast import (Table, eval_bound_v, eval_divisibility_v, eval_implication_v,
                     feat_matrix, hyp_mask)
from filtering import triviality_check, redundancy_filter, touch_stats
import numpy as np


def eval_fitted(c, tbl):
    if c["form"] == "B":
        scope, fails = eval_bound_v(tbl, c["target"], tuple(c["feat"]), tuple(c["hyp"]),
                                    c["direction"], Fraction(c["m"]), Fraction(c["b"]))
    elif c["form"] == "D":
        scope, fails = eval_divisibility_v(c, tbl)
    else:
        scope, fails = eval_implication_v(c, tbl)
    idxs = np.where(fails)[0]
    fail_list = [(int(tbl.order[i]), int(tbl.idx[i])) for i in idxs]
    return int(scope.sum()), fail_list


def run_arm(arm, train_rows, test_rows, stress_rows):
    fitted = [json.loads(l) for l in open(f"conjecture/fitted_{arm}.jsonl")]
    print(f"[{arm}] fitted: {len(fitted)}", flush=True)
    test_tbl = Table(test_rows + stress_rows)
    t0 = time.time()
    survivors = []
    falsified = []
    for c in fitted:
        n_scope, fails = eval_fitted(c, test_tbl)
        c["test_scope"] = n_scope
        c["test_fails"] = len(fails)
        if fails:
            c["fate"] = f"falsified at {min(fails)}"
            falsified.append(c)
        elif n_scope == 0:
            c["fate"] = "no test rows in domain"
            falsified.append(c)  # cannot survive — no evidence
        else:
            survivors.append(c)
    print(f"[{arm}] survived falsification: {len(survivors)} "
          f"(falsified {len(falsified)}) in {time.time()-t0:.0f}s", flush=True)
    # triviality — plus the vacuity gate (T4 mechanics): implications/divisibility
    # forms whose antecedent or scope never fires on ANY evaluation row are vacuous
    train_tbl = Table(train_rows)
    nontriv, triv = [], []
    for c in survivors:
        killed, rule = triviality_check(c)
        if not killed and c["form"] == "I":
            scope_all, _ = eval_implication_v(c, test_tbl)
            scope_tr, _ = eval_implication_v(c, train_tbl)
            if int(scope_all.sum()) + int(scope_tr.sum()) == 0:
                killed, rule = True, "T4: vacuous — antecedent never fires on any row"
        if not killed and c["form"] in ("B", "D"):
            # bounds/divisibility with tiny effective scope are not vacuous by design
            # (n_fitted >= 5 enforced at fitting) — no extra gate
            pass
        if killed:
            c["fate"] = f"definitional: {rule}"
            triv.append(c)
        else:
            nontriv.append(c)
    print(f"[{arm}] survived triviality: {len(nontriv)} (killed {len(triv)})", flush=True)
    # redundancy
    kept, dropped = redundancy_filter(nontriv, train_rows + test_rows)
    for c, _ in dropped:
        c["fate"] = "redundant"
    print(f"[{arm}] survived redundancy: {len(kept)} (dropped {len(dropped)})", flush=True)
    # significance
    for c in kept:
        ts = touch_stats(c, train_rows + test_rows)
        c["touch"] = ts["touch"]
        c["near"] = ts["near"]
    # write everything
    allout = survivors + falsified
    seen = set()
    with open(f"conjecture/funnel_{arm}.jsonl", "w", encoding="utf-8", newline="\n") as f:
        for c in fitted:
            f.write(json.dumps(c) + "\n")
    summary = {
        "generated": 3000,
        "fitted": len(fitted),
        "survived_falsification": len(survivors),
        "falsified": len(falsified),
        "survived_triviality": len(nontriv),
        "definitional_killed": len(triv),
        "survived_redundancy": len(kept),
        "redundant_dropped": len(dropped),
    }
    return summary, kept


def main():
    train_rows = load_training()
    test_rows = load_test()
    stress_rows = load_stress()
    print(f"train {len(train_rows)} test {len(test_rows)} stress {len(stress_rows)}", flush=True)
    summaries = {}
    kept = {}
    for arm in ["guided", "blind"]:
        s, k = run_arm(arm, train_rows, test_rows, stress_rows)
        summaries[arm] = s
        kept[arm] = k
        with open(f"conjecture/survivors_{arm}.jsonl", "w", encoding="utf-8", newline="\n") as f:
            for c in k:
                f.write(json.dumps(c) + "\n")
    with open("conjecture/funnel_summary.json", "w") as f:
        json.dump(summaries, f, indent=1)
    print(json.dumps(summaries, indent=1), flush=True)


if __name__ == "__main__":
    main()
