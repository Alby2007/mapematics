"""Vectorized fitting/evaluation core — same semantics as filtering.py but numpy-fast.

NA discipline identical: rows with undefined invariants/features are excluded
(masked out), never zero-filled.
"""
import math
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog

import grammar as G


class Table:
    def __init__(self, rows):
        self.rows = rows
        self.n = len(rows)
        self.cols = {}
        keys = set()
        for r in rows[:200]:
            keys |= set(r.keys())
        for r in rows:
            keys |= set(r.keys())
        for k in keys:
            if k in ("order", "idx", "set"):
                continue
            arr = np.full(self.n, np.nan)
            for i, r in enumerate(rows):
                v = r.get(k)
                if v is None:
                    continue
                if isinstance(v, bool):
                    arr[i] = 1.0 if v else 0.0
                elif isinstance(v, (int, float)):
                    arr[i] = float(v)
            self.cols[k] = arr
        self.order = np.array([r["order"] for r in rows])
        self.idx = np.array([r["idx"] for r in rows])

    def col(self, name):
        return self.cols.get(name)


def feat_matrix(tbl, feat):
    op, a, b = feat
    x = tbl.col(a)
    if x is None:
        return None
    x = x.astype(float)
    with np.errstate(divide="ignore", invalid="ignore"):
        if op == "id":
            v = x
        elif op in ("prod", "logprod", "sqrtprod"):
            y = tbl.col(b)
            if y is None:
                return None
            v = x * y
        elif op in ("ratio", "logratio", "sqrtratio"):
            y = tbl.col(b)
            if y is None:
                return None
            v = x / y  # div-by-zero -> inf/nan, masked below
        else:
            v = x
        if op in ("log", "logprod", "logratio"):
            v = np.where(v > 0, np.log(v), np.nan)
        elif op in ("sqrt", "sqrtprod", "sqrtratio"):
            v = np.where(v >= 0, np.sqrt(v), np.nan)
    v[~np.isfinite(v)] = np.nan
    # NA inputs must propagate: if either input is nan, output nan
    if op != "id" or True:
        pass
    return v


def hyp_mask(tbl, hyp):
    mask = np.ones(tbl.n, dtype=bool)
    for h in hyp:
        col = tbl.col(h)
        if col is None:
            return np.zeros(tbl.n, dtype=bool)
        mask &= col > 0.5
    return mask


def fit_bound_v(tbl, target, feat, hyp, direction):
    t = tbl.col(target)
    f = feat_matrix(tbl, feat)
    if t is None or f is None:
        return None
    hm = hyp_mask(tbl, hyp)
    mask = hm & np.isfinite(t) & np.isfinite(f)
    xs = f[mask]
    ts = t[mask]
    n = len(xs)
    if n < 5:
        return None
    if direction == "le":
        c = [xs.sum(), float(n)]
        A = np.column_stack([-xs, -np.ones(n)])
        bvec = -ts
    else:
        c = [-xs.sum(), -float(n)]
        A = np.column_stack([xs, np.ones(n)])
        bvec = ts
    res = linprog(c, A_ub=A, b_ub=bvec, bounds=[(-64, 64), (-64, 64)], method="highs")
    if not res.success:
        return None
    m = Fraction(float(res.x[0])).limit_denominator(16)
    if direction == "le":
        bfinal = max(Fraction(float(tt)).limit_denominator(10 ** 6) - m * Fraction(float(xx)).limit_denominator(10 ** 6)
                     for xx, tt in zip(xs, ts))
    else:
        bfinal = min(Fraction(float(tt)).limit_denominator(10 ** 6) - m * Fraction(float(xx)).limit_denominator(10 ** 6)
                     for xx, tt in zip(xs, ts))
    return (m, bfinal, n)


def eval_bound_v(tbl, target, feat, hyp, direction, m, b):
    """returns mask arrays: scope mask, fail mask"""
    t = tbl.col(target)
    f = feat_matrix(tbl, feat)
    if t is None or f is None:
        return np.zeros(tbl.n, dtype=bool), np.zeros(tbl.n, dtype=bool)
    hm = hyp_mask(tbl, hyp)
    scope = hm & np.isfinite(t) & np.isfinite(f)
    lhs = float(m) * f + float(b)
    if direction == "le":
        ok = t <= lhs + 1e-9
    else:
        ok = t >= lhs - 1e-9
    fails = scope & ~ok
    return scope, fails


def fit_candidate_v(c, tbl):
    if c["form"] == "B":
        res = fit_bound_v(tbl, c["target"], tuple(c["feat"]), tuple(c["hyp"]), c["direction"])
        if res is None:
            return None
        m, b, nfit = res
        if m == 0 and float(b) == 0:
            return None
        c2 = dict(c)
        c2["m"] = str(m)
        c2["b"] = str(b)
        c2["n_fitted"] = nfit
        return c2
    if c["form"] == "D":
        return fit_divisibility_v(c, tbl)
    if c["form"] == "I":
        res = G.fit_implication(tbl.rows, c["inv"], tuple(c["hyp"]), c["direction"], c["prop"])
        if res is None:
            return None
        cq, n_scope = res
        c2 = dict(c)
        c2["c"] = str(cq)
        c2["n_fitted"] = n_scope
        return c2
    return None


def fit_divisibility_v(c, tbl):
    f = feat_matrix(tbl, tuple(c["feat"]))
    if f is None:
        return None
    hm = hyp_mask(tbl, tuple(c["hyp"]))
    mask = hm & np.isfinite(f)
    if isinstance(c["a"], str):
        av = tbl.col(c["a"])
        if av is None:
            return None
        inscope = mask & np.isfinite(av) & (av != 0)
        avals = av[inscope]
    else:
        inscope = mask
        avals = np.full(inscope.sum(), float(c["a"]))
    if inscope.sum() < 5:
        return None
    vals = f[inscope]
    # divisibility meaningful for integer-valued features only
    intlike = np.abs(vals - np.round(vals)) < 1e-9
    if intlike.sum() < 0.95 * len(vals):
        return None  # non-integer feature — divisibility junk
    v = np.round(vals).astype(np.int64)
    ok = (v % avals.astype(np.int64)) == 0
    if ok.all():
        c2 = dict(c)
        c2["n_fitted"] = int(inscope.sum())
        return c2
    return None


def eval_divisibility_v(c, tbl):
    f = feat_matrix(tbl, tuple(c["feat"]))
    if f is None:
        return np.zeros(tbl.n, dtype=bool), np.zeros(tbl.n, dtype=bool)
    hm = hyp_mask(tbl, tuple(c["hyp"]))
    mask = hm & np.isfinite(f)
    if isinstance(c["a"], str):
        av = tbl.col(c["a"])
        if av is None:
            return np.zeros(tbl.n, dtype=bool), np.zeros(tbl.n, dtype=bool)
        mask &= np.isfinite(av) & (av != 0)
        avals = av
    else:
        avals = np.full(tbl.n, float(c["a"]))
    vals = f.copy()
    intlike = np.abs(vals - np.round(vals)) < 1e-9
    scope = mask & intlike
    v = np.round(np.where(np.isfinite(vals), vals, 0)).astype(np.int64)
    ok = (v % np.where(np.isfinite(avals), avals, 1).astype(np.int64)) == 0
    fails = scope & ~ok
    return scope, fails


def eval_implication_v(c, tbl):
    x = tbl.col(c["inv"])
    if x is None:
        return np.zeros(tbl.n, dtype=bool), np.zeros(tbl.n, dtype=bool)
    hm = hyp_mask(tbl, tuple(c["hyp"]))
    prop = tbl.col(c["prop"])
    cf = float(Fraction(c["c"]))
    if c["direction"] == "gt":
        ante = hm & np.isfinite(x) & (x > cf + 1e-12)
    else:
        ante = hm & np.isfinite(x) & (x < cf - 1e-12)
    fails = ante & (prop < 0.5)
    return ante, fails
