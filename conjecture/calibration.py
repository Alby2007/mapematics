"""Calibration analysis — did the pipeline rediscover the frozen known theorems?

Checks fitted candidates AND final survivors in both arms. Frozen criteria:
1. Gustafson: surviving/fitted implication (inv=comm_prob, prop=abelian, dir=gt)
   with c <= 5/8 — found; c in (5/8, 1) — weaker form.
2. k=n iff abelian: same family — reported as covered-in-weaker-form through (1)
   since the grammar cannot express the biconditional or the nonabelian side.
3. Even-order involution parity: divisibility (a=2, feat=id tau2, hyp includes
   even_order) — found; weaker: same without the hypothesis or with extra conjuncts.
4. Frobenius m=2: same mathematical content as (3) — reported as one statement.
5. |G/G'| divides n + abelian-iff-G'=1: EXPECTED killed as definitional — verify
   the funnel actually kills matching candidates and report that.
"""
import json
from fractions import Fraction


def scan(cands):
    """returns dict of calibration observations for one arm's candidate list"""
    obs = {"gustafson": [], "involutions_parity": [], "abelianization_div": [],
           "gprime_abelian": []}
    for c in cands:
        if c["form"] == "I" and c["inv"] == "comm_prob" and c["prop"] == "abelian" \
                and c["direction"] == "gt" and "c" in c:
            obs["gustafson"].append(c)
        if c["form"] == "D" and c["a"] == 2 and tuple(c["feat"]) == ("id", "tau2", None):
            obs["involutions_parity"].append(c)
        if c["form"] == "D" and c["a"] == "abelianization":
            obs["abelianization_div"].append(c)
        if c["form"] == "I" and c.get("prop") == "abelian" and c["inv"] in ("gprime", "comm_prob", "z"):
            obs["gprime_abelian"].append(c)
    return obs


def calibration_report(fitted_by_arm, survivors_by_arm, funnel_by_arm):
    """fitted/survivors: dict arm -> list of candidates"""
    out = {}
    for arm in ["guided", "blind"]:
        rep = {}
        surv = scan(survivors_by_arm.get(arm, []))
        fit = scan(fitted_by_arm.get(arm, []))
        # 1. gustafson
        best = None
        for c in surv["gustafson"]:
            cv = float(Fraction(c["c"]))
            if best is None or cv < best[0]:
                best = (cv, c, "survivor")
        for c in fit["gustafson"]:
            cv = float(Fraction(c["c"]))
            if best is None or cv < best[0]:
                best = (cv, c, "fitted-only")
        if best and best[0] <= 0.625 + 1e-9:
            rep["gustafson"] = {"status": "found", "c": best[0], "stage": best[2]}
        elif best:
            rep["gustafson"] = {"status": "weaker", "c": best[0], "stage": best[2]}
        else:
            rep["gustafson"] = {"status": "not found"}
        # 2. k=n iff abelian — structural note
        rep["k_eq_n"] = {"status": "weaker" if rep["gustafson"]["status"] == "found" else "not found",
                         "note": "grammar cannot express the biconditional; covered in weaker form by the comm_prob implication family"}
        # 3+4. involution parity / frobenius m=2
        inv_surv = [c for c in surv["involutions_parity"] if "even_order" in c.get("hyp", [])]
        inv_fit = [c for c in fit["involutions_parity"] if "even_order" in c.get("hyp", [])]
        if inv_surv:
            rep["involution_parity"] = {"status": "found", "stage": "survivor", "n": len(inv_surv)}
        elif inv_fit:
            rep["involution_parity"] = {"status": "found", "stage": "fitted-only", "n": len(inv_fit)}
        else:
            loose = surv["involutions_parity"] or fit["involutions_parity"]
            rep["involution_parity"] = {"status": "weaker" if loose else "not found"}
        rep["frobenius_m2"] = {"status": rep["involution_parity"]["status"],
                               "note": "identical mathematical content for m=2"}
        # 5. abelianization divisibility — expect killed as definitional
        killed = 0
        total = 0
        for c in funnel_by_arm.get(arm, []):
            if c["form"] == "D" and c.get("a") == "abelianization":
                total += 1
                if "definitional" in (c.get("fate") or ""):
                    killed += 1
        rep["abelianization_lagrange"] = {"expected": "killed as definitional",
                                          "total_in_funnel": total, "killed": killed,
                                          "status": "as expected" if total == killed or total == 0 else "UNEXPECTED SURVIVOR"}
        out[arm] = rep
    return out
