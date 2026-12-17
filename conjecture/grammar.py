"""Conjecture grammar implementation — frozen forms B, D, I.

NA/junk discipline: feature evaluation returns None when undefined
(log of nonpositive, zero denominator, NA input). Rows with None features
are outside the domain of discourse for that conjecture.
"""
import math
from fractions import Fraction

RAW_NUMERIC = ["n", "k", "z", "gprime", "abelianization", "exponent", "nr_subgroups",
               "nr_normal_subgroups", "nr_maximal_subgroups", "nr_cyclic_subgroups",
               "nr_involutions", "nr_element_orders", "psi", "d_g", "derived_length",
               "nil_class", "frattini_order", "fitting_order", "sylow_min", "sylow_max",
               "aut_order", "tau2"]
DERIVED = ["comm_prob", "psi_ratio", "subs_ratio"]
NUMERICS = RAW_NUMERIC + DERIVED
BOOLEANS = ["abelian", "cyclic", "nilpotent", "supersolvable", "solvable", "perfect",
            "simple", "p_group", "normal_sylow", "even_order"]
CONST_DIVISORS = [2, 3, 4, 6, 8, 12]

# feature = (op, inv1, inv2 or None); op in {'id','prod','ratio','log','sqrt','logprod','sqrtprod','logratio','sqrtratio'}
FEATURE_OPS = ["id", "prod", "ratio", "log", "sqrt", "logprod", "sqrtprod", "logratio", "sqrtratio"]


def eval_feature(feat, row):
    op, a, b = feat
    x = row.get(a)
    if x is None:
        return None
    y = row.get(b) if b else None
    if b and y is None:
        return None
    try:
        if op == "id":
            return float(x)
        if op in ("prod", "logprod", "sqrtprod"):
            v = float(x) * float(y)
        elif op in ("ratio", "logratio", "sqrtratio"):
            if float(y) == 0:
                return None
            v = float(x) / float(y)
        else:
            v = float(x)
        if op in ("log", "logprod", "logratio"):
            if v <= 0:
                return None
            return math.log(v)
        if op in ("sqrt", "sqrtprod", "sqrtratio"):
            if v < 0:
                return None
            return math.sqrt(v)
        return v
    except (ValueError, OverflowError):
        return None


def feature_str(feat):
    op, a, b = feat
    if op == "id":
        return a
    if op == "prod":
        return f"{a}*{b}"
    if op == "ratio":
        return f"{a}/{b}"
    if op == "log":
        return f"log({a})"
    if op == "sqrt":
        return f"sqrt({a})"
    if op == "logprod":
        return f"log({a}*{b})"
    if op == "sqrtprod":
        return f"sqrt({a}*{b})"
    if op == "logratio":
        return f"log({a}/{b})"
    if op == "sqrtratio":
        return f"sqrt({a}/{b})"
    return str(feat)


def hyp_str(hyp):
    return " & ".join(hyp) if hyp else "true"


def row_in_hyp(row, hyp):
    return all(row.get(h, False) for h in hyp)


def fit_bound(rows, target, feat, hyp, direction):
    """LP-fit m,b tightest valid on all in-domain training rows.
    direction: 'le' => target <= m*f+b; 'ge' => target >= m*f+b.
    Returns (m, b, n_fitted) or None if infeasible/too few rows.
    Uses scipy LP minimizing total slack.
    """
    from scipy.optimize import linprog
    import numpy as np
    xs, ts = [], []
    for row in rows:
        if not row_in_hyp(row, hyp):
            continue
        t = row.get(target)
        if t is None:
            continue
        fv = eval_feature(feat, row)
        if fv is None or not math.isfinite(fv):
            continue
        xs.append(fv)
        ts.append(float(t))
    if len(xs) < 5:
        return None
    xs = np.array(xs)
    ts = np.array(ts)
    # variables [m, b]; bound m,b in [-64,64]
    # le: m*x + b >= t for all => minimize sum(m*x+b - t) = m*sumx + n*b - sumt
    # ge: m*x + b <= t => slack t - m*x - b >= 0 => minimize sum(t - m*x - b) => maximize m*sumx + n*b
    n = len(xs)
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
    m, b = float(res.x[0]), float(res.x[1])
    # snap to rationals with denominator <= 16 within tolerance, then re-tighten b exactly
    mq = Fraction(m).limit_denominator(16)
    m2 = float(mq)
    if direction == "le":
        b2 = max(t - m2 * x for x, t in zip(xs, ts))
    else:
        b2 = min(t - m2 * x for x, t in zip(xs, ts))
    bq = Fraction(b2).limit_denominator(64)
    # ensure snapping keeps validity: recompute tight b with the snapped values exact-rationally
    if direction == "le":
        bfinal = max(Fraction(t).limit_denominator(10**6) - mq * Fraction(x).limit_denominator(10**6)
                     for x, t in zip(xs, ts))
    else:
        bfinal = min(Fraction(t).limit_denominator(10**6) - mq * Fraction(x).limit_denominator(10**6)
                     for x, t in zip(xs, ts))
    return (mq, bfinal, len(xs))


def check_bound(row, target, feat, hyp, direction, m, b):
    """None if out of domain; True/False otherwise."""
    if not row_in_hyp(row, hyp):
        return None
    t = row.get(target)
    if t is None:
        return None
    fv = eval_feature(feat, row)
    if fv is None or not math.isfinite(fv):
        return None
    lhs = float(m) * fv + float(b)
    if direction == "le":
        return float(t) <= lhs + 1e-9
    return float(t) >= lhs - 1e-9


def check_divisibility(row, a, target_feat, hyp):
    """conjecture: a divides fval where fval = eval_feature(target_feat).
    a is int constant or invariant name. None if out of domain."""
    if not row_in_hyp(row, hyp):
        return None
    fv = eval_feature(target_feat, row)
    if fv is None:
        return None
    if abs(fv - round(fv)) > 1e-9:
        return None  # divisibility only meaningful for integer values
    v = int(round(fv))
    if isinstance(a, str):
        av = row.get(a)
        if av is None:
            return None
    else:
        av = a
    if av == 0:
        return False  # 0 | v only if v=0; treat as failure to avoid junk
    return v % av == 0


def fit_implication(rows, inv, hyp, direction, prop):
    """c = extreme value among rows NOT satisfying prop (in-domain).
    direction 'gt': x > c => prop; c = max x over non-prop rows.
    direction 'lt': x < c => prop; c = min x over non-prop rows.
    Returns (c, n_scope) or None."""
    vals_bad = []
    n_scope = 0
    for row in rows:
        if not row_in_hyp(row, hyp):
            continue
        x = row.get(inv)
        if x is None:
            continue
        n_scope += 1
        if not row.get(prop, False):
            vals_bad.append(float(x))
    if n_scope < 5:
        return None
    if not vals_bad:
        return None  # vacuous: everything in scope already has prop — no content
    c = max(vals_bad) if direction == "gt" else min(vals_bad)
    # snap c to a simple rational on the valid side
    cq = Fraction(c).limit_denominator(16)
    return (cq, n_scope)


def check_implication(row, inv, hyp, direction, prop, c):
    if not row_in_hyp(row, hyp):
        return None
    x = row.get(inv)
    if x is None:
        return None
    x = float(x)
    cf = float(c)
    if direction == "gt":
        if x > cf + 1e-12:
            return bool(row.get(prop, False))
        return None  # antecedent false — no constraint
    else:
        if x < cf - 1e-12:
            return bool(row.get(prop, False))
        return None
