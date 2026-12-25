# EVIDENCE ONLY (Brief 98 WS5). The grid upper bounds D0, D1 for the switched densities
# delta_1(alpha, beta), delta_2(beta), computed exactly (fractions) by the scheme of
# SwitchedMass.lean (gridSum, cover0, cover1), and the margin with them in place of the
# exact densities (mpmath quadrature, floating point). Nothing here is a proof.
#
# Scheme at resolution 1/R (R a multiple of 200), threshold T/R = 201/200 of
# four_mul_add_three_lt_of (a cover needs a + 2b >= 201/200):
#   T1 (j = 0): columns a_i = (A0 + i)/R for A0 = floor(alpha R) .. ceil(beta R) - 1;
#               rows b_k = (B0 + k)/R from B0 = floor(beta R); column i has
#               K_i = ceil((T - (A0 + i))/2) - B0 rows (p2 below x^{(1 - a_i)/2 + ...}).
#   T2 (j = 1): columns from B0 to ceil(T/3) - 1 (3 a >= T excludes p1 above), rows as T1,
#               K_i = ceil((T - a_i)/2) - B0 (the per-column form of cover1).
# gridSum = sum_i sum_{k < K_i} (a_{i+1}/a_i - 1)(b_{k+1}/b_k - 1)/(1 - a_{i+1} - b_{k+1}),
# and every box must have a_{i+1} + b_{k+1} <= 7/10 (switchedW_le_grid).
import os, sys
from fractions import Fraction as F
from math import floor, ceil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import margin_evidence as ev
from mpmath import mpf, nstr

def cdiv(p, q): return -((-p) // q)

def grid_sum(cols, B0, Kfun, R):
    s = F(0)
    for a in cols:
        K = Kfun(a)
        for k in range(K):
            b = B0 + k
            assert F(a + 1, R) + F(b + 1, R) <= F(7, 10), (a, b, R)
            s += (F(a + 1, a) - 1) * (F(b + 1, b) - 1) / (1 - F(a + 1, R) - F(b + 1, R))
    return s

def grids(alpha, beta, R):
    T = 201 * R // 200
    A0 = floor(alpha * R); A1 = ceil(beta * R); B0 = floor(beta * R)
    K = lambda a: max(0, cdiv(T - a, 2) - B0)
    D0 = grid_sum(range(A0, A1), B0, K, R)
    D1 = grid_sum(range(B0, cdiv(T, 3)), B0, K, R)
    return D0, D1

def tri_D1(beta, R):
    """T2 with rows starting at the column's own a_i (p2 >= p1 >= x^{a_i}): not the frozen
    gridSum shape (its rows are shared), so it needs a grid theorem with per-column rows."""
    T = 201 * R // 200; B0 = floor(beta * R)
    s = F(0)
    for a in range(B0, cdiv(T, 3)):
        for b in range(a, cdiv(T - a, 2)):
            assert F(a + 1, R) + F(b + 1, R) <= F(7, 10), (a, b, R)
            s += (F(a + 1, a) - 1) * (F(b + 1, b) - 1) / (1 - F(a + 1, R) - F(b + 1, R))
    return s

def report(alpha, beta, R, th=F(499, 1000), triangular=False):
    D0, D1 = grids(alpha, beta, R)
    if triangular:
        D1 = tri_D1(beta, R)
        print("  [triangular T2 rows]")
    al, be, t = mpf(alpha.numerator) / alpha.denominator, mpf(beta.numerator) / beta.denominator, mpf(th.numerator) / th.denominator
    d1, d2 = ev.d1(al, be), ev.d2(be)
    _, S1, S2, Tex = ev.M(al, be, t)
    c = al / t
    A = S1 - S2
    Mex = A - c * (d1 / 2 + d2)
    Mgr = A - c * (mpf(D0.numerator) / D0.denominator / 2 + mpf(D1.numerator) / D1.denominator)
    print(f"alpha={alpha} beta={beta} R={R}: D0={float(D0):.6f} (delta1={nstr(d1, 7)}, "
          f"overshoot {float(D0) / float(d1) - 1:+.1%}); D1={float(D1):.6f} (delta2={nstr(d2, 7)})")
    print(f"   half D0 + D1 = {float(D0 / 2 + D1):.4f} against exact {nstr(d1 / 2 + d2, 5)}; "
          f"positivity needs < {nstr(A / c, 5)}, the 1/200 budget < {nstr((A - mpf(1) / 200) / c, 5)}")
    print(f"   margin: exact {nstr(Mex, 6)}, with the grids {nstr(Mgr, 6)}")
    return D0, D1

if __name__ == '__main__':
    print("check against the frozen grids (SwitchedMass: D0 sum 0.574705..., D1 sum 0.001391...):")
    report(F(1, 10), F(997, 3000), 200)
    print()
    for R in (200, 400, 800):
        report(F(1, 8), F(3, 10), R)
    print()
    for R in (200, 400, 800):
        report(F(1, 8), F(3, 10), R, triangular=True)
