"""Final analysis: near-misses, interestingness ranking, family patterns,
and the inputs to findings-15. Runs after the full pipeline."""
import json, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))


def near_misses(rows, entry, n=3):
    """groups satisfying H failing P with x closest to (but not exceeding) c —
    the groups that nearly falsify at higher orders."""
    x, p, h = entry["x"], entry["prop"], entry["hyp"]
    c = Fraction(entry["c"])
    below = []
    for r in rows:
        if not r["_hyps"][h]:
            continue
        v = r[x]
        if v is None or r["_props"][p]:
            continue
        if v <= c:
            below.append((v, r["order"], r["idx"], r.get("_source", "?")))
    below.sort(key=lambda t: -t[0])
    out = []
    seen = set()
    for v, o, i, s in below:
        if v in seen:
            continue
        seen.add(v)
        out.append({"x_val": str(v), "order": o, "idx": i, "source": s})
        if len(out) >= n:
            break
    return out


def interestingness(entry):
    """pre-registered-ish ordering: rich coverage, threshold strictly between 0 and the
    trivial max, extremal family size, small denominator."""
    cov = entry.get("coverage", 0)
    ext_n = len(entry.get("extremal", []))
    den = entry.get("c_den", 10**6)
    score = cov * 2 + min(ext_n, 20) * 50 - min(den, 1000) * 0.5
    return score


def family_patterns(entries):
    """group surviving statements by (x, prop) and report threshold-vs-hypothesis patterns"""
    from collections import defaultdict
    fams = defaultdict(list)
    for e in entries:
        fams[(e["x"], e["prop"])].append(e)
    patterns = {}
    for key, group in fams.items():
        none_e = [e for e in group if e["hyp"] == "none"]
        row = {"n": len(group),
               "none_c": none_e[0]["c"] if none_e else None,
               "hyps": {e["hyp"]: e["c"] for e in group}}
        patterns[f"{key[0]}=>{key[1]}"] = row
    return patterns
