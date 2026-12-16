"""Small-sample statistics for rate reporting (Brief 7 A4).

Rule: any rate computed on fewer than 20 items must be reported with
- an exact one-sided binomial p-value against its null rate
  (P(X >= k) under the null, since confirmation claims are upper-tail), and
- a Clopper-Pearson exact 95% confidence interval,
and gets no interpretive claim in the findings.

Implemented with exact integer arithmetic via math.comb — no dependencies.
"""

from __future__ import annotations


def binomial_pvalue_ge(k: int, n: int, p0: float) -> float:
    """Exact one-sided p-value: P(X >= k) for X ~ Binomial(n, p0)."""
    if n <= 0:
        return 1.0
    total = 0.0
    for x in range(k, n + 1):
        total += comb_pmf(x, n, p0)
    return min(1.0, total)


def comb_pmf(x: int, n: int, p: float) -> float:
    from math import comb
    return comb(n, x) * (p ** x) * ((1 - p) ** (n - x))


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact Clopper-Pearson two-sided interval. Uses the beta-distribution
    relationship computed through the binomial sums by bisection inversion —
    dependency-free."""
    if n == 0:
        return (0.0, 1.0)

    def cdf_le(x, p):
        return sum(comb_pmf(i, n, p) for i in range(0, x + 1))

    def cdf_ge(x, p):
        return sum(comb_pmf(i, n, p) for i in range(x, n + 1))

    # lower bound: largest p_low such that P(X >= k | p_low) > alpha/2
    if k == 0:
        lo = 0.0
    else:
        lo = _invert(lambda p: cdf_ge(k, p) - alpha / 2)
    # upper bound: smallest p_high such that P(X <= k | p_high) > alpha/2
    if k == n:
        hi = 1.0
    else:
        hi = _invert(lambda p: cdf_le(k, p) - alpha / 2)
    return (lo, hi)


def _invert(f, lo=0.0, hi=1.0, iters=60):
    """Bisection root-finding for monotone f on [0,1]."""
    flo = f(lo)
    fhi = f(hi)
    if flo * fhi > 0:
        return lo if abs(flo) < abs(fhi) else hi
    for _ in range(iters):
        mid = (lo + hi) / 2
        fm = f(mid)
        if flo * fm <= 0:
            hi = mid
            fhi = fm
        else:
            lo = mid
            flo = fm
    return (lo + hi) / 2


def binomial_pvalue_le(k: int, n: int, p0: float) -> float:
    """Exact one-sided p-value: P(X <= k) for X ~ Binomial(n, p0)."""
    if n <= 0:
        return 1.0
    return min(1.0, sum(comb_pmf(x, n, p0) for x in range(0, k + 1)))


def annotate_rate(hits: int, total: int, null_rate: float) -> dict:
    """The standard annotation for a rate with its null (Brief 7 A4).

    The p-value tests deviation in the direction observed: rates at or above
    the null use the upper tail P(X >= k), rates below the null use the lower
    tail P(X <= k) — the field->linear-algebra 0/9 case from the review is a
    lower-tail test and reproduces the reviewer's ~29% chance calculation."""
    rate = hits / total if total else None
    out = {
        "hits": hits,
        "total": total,
        "rate": round(rate, 4) if rate is not None else None,
        "null_rate": null_rate,
    }
    if total is not None and total < 20 and null_rate is not None:
        out["small_sample"] = True
        if rate is not None and rate >= null_rate:
            out["p_value"] = round(binomial_pvalue_ge(hits, total, null_rate), 4)
            out["tail"] = "upper"
        else:
            out["p_value"] = round(binomial_pvalue_le(hits, total, null_rate), 4)
            out["tail"] = "lower"
        lo, hi = clopper_pearson(hits, total)
        out["ci95"] = [round(lo, 4), round(hi, 4)]
        out["no_interpretation"] = True
    return out
