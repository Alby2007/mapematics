# Brief 101, WS1. The exponent frontier of the project's Chen weight at level x^{1/2}.
# Generalises grid8_evidence.py to any admissible (alpha, beta).
#
# Labels (as in the brief):
#   RIGOROUS BY INTERVAL COMPUTATION: mpmath.iv with outward rounding; every integral is
#     a closed form or a monotone Riemann enclosure; grid sums are exact rationals or
#     interval sums. Nothing here is checked by Lean.
#   EVIDENCE: floating point (the beta searches and the alpha scan).
#
# The margin, in the units of chenMarginGen alpha beta (1/1000) (theta = 499/1000):
#   M = f0(theta/alpha) - 1/2 int_alpha^beta F0((theta - t)/alpha) dt/t
#       - 6 alpha F0(6 theta) (delta1/2 + delta2).
# For 1/8 <= alpha < theta/2 every function is on its simple branch (our analysis):
#   s = theta/alpha in (2, 4]          => f0(s) = log(s - 1)/s;
#   u = (theta - t)/alpha <= 3 on [alpha, beta] (alpha >= theta/4) => F0(u) = 1/u, so
#     int_alpha^beta F0((theta - t)/alpha)/t dt = (alpha/theta) log(beta (theta - alpha)/(alpha (theta - beta)));
#   6 theta = 2.994 <= 3               => 6 alpha F0(6 theta) = alpha/theta.
# The grid margin replaces delta1, delta2 by the grid sums D0, D1 of
# SwitchedMassGen.gridSumCol (the per-column grid theorem switchedWGen_le_gridCol):
#   box weight (a_{i+1}/a_i - 1)(b_{i,k+1}/b_{i,k} - 1)/(1 - a_{i+1} - b_{i,k+1}),
#   every box with a_{i+1} + b_{i,k+1} <= 7/10.
# Covers (as cover8_zero, cover8_one):
#   T1: columns from alpha to beta; column i has rows from beta to (Tc - a_i)/2;
#   T2: columns from beta to Tc/3; column i has rows from its own a_i to (Tc - a_i)/2;
#   Tc = 201/200 is four_mul_add_three_lt_of's threshold (any Tc > 1 holds eventually, but
#   another value needs a new lemma). In both grids the last row of column i ends exactly at
#   (Tc - a_i)/2 and the last T2 column at Tc/3: the per-column rows of switchedWGen_le_gridCol
#   allow real boundaries.
import os, sys
from fractions import Fraction as F
from math import ceil, floor, log as flog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpmath import iv, mp, mpf, nstr
import margin_interval as mi

iv.dps = 40
mp.dps = 60   # so that lo_/hi_ convert interval endpoints to mpf exactly

def lo_(x): return mpf(iv.mpf(x).a._mpi_[0])
def hi_(x): return mpf(iv.mpf(x).b._mpi_[1])
TH = F(499, 1000)
TC = F(201, 200)

def ivq(q): return iv.mpf(q.numerator) / q.denominator

# ---- admissibility (ChenAdmissible, notes 52.0, plus the switched theorem's 1/10 <= alpha <= 1/6)
def beta_range(al, th=TH):
    lo = max((TC - al) / 3, F(2, 5) - al, al)
    hi = min(F(1, 3), th - al)
    return lo, hi

def admissible(al, be, th=TH):
    lo, hi = beta_range(al, th)
    return F(1, 10) <= al <= F(1, 6) and th <= 6 * al and lo <= be <= hi

# ---- the bracket (rigorous, closed forms on the simple branches)
def simple_branches(al, be, th=TH):
    return 2 < th / al <= 4 and (th - al) / al <= 3 and (th - be) / al > 0 and 6 * th <= 3

def S1(al, th=TH):
    s = ivq(th / al); return iv.log(s - 1) / s

def S2half(al, be, th=TH):
    a, b, t = ivq(al), ivq(be), ivq(th)
    return (a / t) * iv.log(b * (t - a) / (a * (t - b))) / 2

def coef(al, th=TH): return ivq(al) / ivq(th)

def bracket(al, be, th=TH):
    assert simple_branches(al, be, th)
    return S1(al, th) - S2half(al, be, th)

def exact_margin(al, be, n=4000, th=TH):
    """RIGOROUS enclosure of chenMarginGen al be (1/1000)."""
    d1 = mi.d1enc(mpf(al.numerator) / al.denominator, mpf(be.numerator) / be.denominator,
                  mpf(be.numerator) / be.denominator, n)
    d2 = mi.d2enc(mpf(be.numerator) / be.denominator, n)
    br = bracket(al, be, th)
    sw = coef(al, th) * (d1 / 2 + d2)
    return br - sw, d1, d2

# ---- the grids
def bounds_uniform(lo, hi, R):
    """lo, multiples of 1/R strictly between, hi."""
    out = [lo]; m = floor(lo * R) + 1
    while F(m, R) < hi:
        out.append(F(m, R)); m += 1
    out.append(hi); return out

def bounds_geometric(lo, hi, g):
    """lo, lo(1+g), lo(1+g)^2, ... (rounded to 1/100000), hi."""
    out = [lo]; x = lo
    while True:
        x = F(round(float(x) * (1 + g) * 100000), 100000)
        if x >= hi: break
        if x > out[-1]: out.append(x)
    out.append(hi); return out

def make_bounds(lo, hi, spec):
    kind, v = spec
    return bounds_uniform(lo, hi, v) if kind == 'u' else bounds_geometric(lo, hi, v)

def grid_cells(al, be, spec, tc=TC, snap=False):
    """The two grids as lists of columns (a_i, a_{i+1}, [row bounds]). With snap (uniform
    grids only) the last row and the last T2 column end at a multiple of 1/R, as in
    SwitchedGrid8; without it they end exactly at the cover bound."""
    def end(x):
        return F(ceil(x * spec[1]), spec[1]) if snap else x
    T1 = []
    cols = make_bounds(al, be, spec)
    for i in range(len(cols) - 1):
        T1.append((cols[i], cols[i + 1], make_bounds(be, end((tc - cols[i]) / 2), spec)))
    T2 = []
    cols2 = make_bounds(be, end(tc / 3), spec)
    for i in range(len(cols2) - 1):
        T2.append((cols2[i], cols2[i + 1], make_bounds(cols2[i], end((tc - cols2[i]) / 2), spec)))
    return T1, T2

def check_boxes(G):
    for a0, a1, rows in G:
        assert a1 + rows[-1] <= F(7, 10), (a0, a1, rows[-1])

def grid_sum_float(G):
    s = 0.0
    for a0, a1, rows in G:
        u = float(a1) / float(a0) - 1; ca = 1 - float(a1)
        for k in range(len(rows) - 1):
            b0, b1 = float(rows[k]), float(rows[k + 1])
            s += u * (b1 / b0 - 1) / (ca - b1)
    return s

def grid_sum_exact(G):
    s = F(0)
    for a0, a1, rows in G:
        u = a1 / a0 - 1
        for k in range(len(rows) - 1):
            s += u * (rows[k + 1] / rows[k] - 1) / (1 - a1 - rows[k + 1])
    return s

def grid_sum_iv(G):
    """RIGOROUS enclosure of the grid sum."""
    s = iv.mpf(0)
    for a0, a1, rows in G:
        u = ivq(a1) / ivq(a0) - 1; ca = 1 - ivq(a1)
        for k in range(len(rows) - 1):
            s += u * (ivq(rows[k + 1]) / ivq(rows[k]) - 1) / (ca - ivq(rows[k + 1]))
    return s

def grid_size(G):
    return len(G), sum(len(r) - 1 for _, _, r in G)

# ---- margins
def grid_margin_float(al, be, spec, tc=TC):
    T1, T2 = grid_cells(al, be, spec, tc)
    D0, D1 = grid_sum_float(T1), grid_sum_float(T2)
    th = float(TH); a, b = float(al), float(be)
    s = th / a
    br = flog(s - 1) / s - (a / th) * flog(b * (th - a) / (a * (th - b))) / 2
    return br - (a / th) * (D0 / 2 + D1), D0, D1

def grid_margin_iv(al, be, spec, tc=TC, snap=False):
    """RIGOROUS lower bound of the margin computed with the grid sums."""
    T1, T2 = grid_cells(al, be, spec, tc, snap)
    check_boxes(T1); check_boxes(T2)
    D0, D1 = grid_sum_iv(T1), grid_sum_iv(T2)
    m = bracket(al, be) - coef(al) * (D0 / 2 + D1)
    return lo_(m), D0, D1, grid_size(T1), grid_size(T2)

def best_beta(al, spec, step=F(1, 1000), tc=TC):
    """EVIDENCE: the admissible beta (a multiple of step) with the largest float grid margin;
    spec None uses the float exact margin."""
    lo, hi = beta_range(al)
    k0, k1 = ceil(lo / step), floor(hi / step)
    best = None
    for k in range(k0, k1 + 1):
        be = k * step
        if not admissible(al, be): continue
        if spec is None:
            em, _, _ = exact_margin(al, be, n=400); v = float(lo_(em))
        else:
            v = grid_margin_float(al, be, spec, tc)[0]
        if best is None or v > best[1]: best = (be, v)
    return best

def budget_ratio(c):
    """K_alpha/K = c/(1/200) under Brief 100's eta split (notes 56.1)."""
    return float(c) * 200

SPECS = [('u', 400), ('u', 800), ('u', 1600), ('g', 0.01), ('g', 0.005)]

def name(spec): return f"1/{spec[1]}" if spec[0] == 'u' else f"geo {spec[1]}"

def lean_lines(cols):
    """Our estimate from SwitchedGrid8.lean (593 lines, 84 columns at 1/400): about 250 lines of
    definitions, covers and the margin, and 4 lines per column lemma."""
    return 250 + 4 * cols

def row(al, be, spec, tc=TC):
    m, D0, D1, s1, s2 = grid_margin_iv(al, be, spec, tc)
    cols, cells = s1[0] + s2[0], s1[1] + s2[1]
    return m, D0, D1, cols, cells

def table(alphas=(F(1, 8), F(2, 15), F(1, 7), F(29, 200), F(3, 20)), specs=SPECS, tc=TC):
    print(f"Table (cover threshold Tc = {tc}); beta = the admissible multiple of 1/1000 with the "
          f"largest grid margin at 1/1600 (evidence); margins RIGOROUS BY INTERVAL COMPUTATION.")
    for al in alphas:
        be = best_beta(al, ('u', 1600), tc=tc)[0]
        em, d1, d2 = exact_margin(al, be)
        print(f"alpha = {al} ({float(al):.4f}), beta = {be}: exact margin in "
              f"[{nstr(lo_(em), 5)}, {nstr(hi_(em), 5)}]; delta1 <= {nstr(hi_(d1), 6)}, delta2 <= {nstr(hi_(d2), 6)}")
        for spec in specs:
            m, D0, D1, cols, cells = row(al, be, spec, tc)
            c = m
            print(f"   {name(spec):>9}: D0 <= {nstr(hi_(D0), 6)}, D1 <= {nstr(hi_(D1), 6)}, grid margin >= "
                  f"{nstr(m, 5):>11}; budget {'full' if c >= mpf(1)/200 else ('none' if c <= 0 else 'partial')}, "
                  f"K_a/K = {max(0.0, budget_ratio(c)):.3f}; {cols} columns, {cells} cells, ~{lean_lines(cols)} lines",
                  flush=True)

def verify(points):
    """RIGOROUS check of the scan's threshold points (alpha, resolution, Tc)."""
    for al, R, tc in points:
        be = best_beta(al, ('u', R), tc=tc)[0]
        m, D0, D1, cols, cells = row(al, be, ('u', R), tc)
        print(f"   alpha = {al} ({float(al):.4f}), 1/{R}, Tc = {tc}, beta = {be}: grid margin >= "
              f"{nstr(m, 6)}, K_a/K = {max(0.0, budget_ratio(m)):.4f}; {cols} columns, {cells} cells", flush=True)

def scan(tcs=(TC, F(2001, 2000)), Rs=(400, 800, 1600), lo=F(1, 8), hi=F(152, 1000), qmax=100):
    """EVIDENCE: for each rational alpha in [lo, hi] with denominator <= qmax, the float grid
    margin at the best beta among the four smallest admissible multiples of 1/1000."""
    cands = sorted({F(p, q) for q in range(1, qmax + 1) for p in range(1, q) if lo <= F(p, q) <= hi})
    out = {}
    for tc in tcs:
        for R in Rs:
            vals = {}
            for al in cands:
                k0 = ceil(beta_range(al)[0] * 1000)
                vals[al] = max(grid_margin_float(al, F(k, 1000), ('u', R), tc)[0]
                               for k in range(k0, k0 + 4) if admissible(al, F(k, 1000)))
            full = max(a for a in cands if vals[a] >= 0.005)
            pos = max(a for a in cands if vals[a] > 0)
            out[(tc, R)] = (full, pos)
            print(f"   Tc = {tc}, 1/{R}: largest alpha with the full budget {full} ({float(full):.4f}); "
                  f"largest with a positive budget {pos} ({float(pos):.4f})", flush=True)
    return out

# ---- Brief 103, WS3: three separate levels (margin_levels.py, notes 51.2), with grid densities.
# theta1: the lower sieve for S1; theta2: the upper sieve for the S2 pieces; theta3: the upper sieve
# for the switched sums. Each is (level - 1/1000). The switched coefficient is alpha/theta3, as in
# Brief 96: for theta3 <= 1/2 this is 6 alpha F0(6 theta3); for theta3 > 1/2 it assumes the switched
# sequence is sifted at z = D^{1/3} = x^{theta3/3} instead of x^{1/6} (our analysis, not from a
# source; the Lean switched theorem has 1/10 <= alpha <= 1/6 and sifts at x^{1/6}).
# The bracket uses margin_interval's general enclosures (f0 on (2, 6], F0 on [1, 5]), so no simple
# branch is assumed. Labels as above: RIGOROUS BY INTERVAL COMPUTATION for *_lv_iv, EVIDENCE for
# the beta and alpha searches. Nothing here is checked by Lean; the levels are hypotheses.
def admissible_lv(al, be, t1, t2):
    lo = max((TC - al) / 3, al); hi = min(F(1, 3), t2 - al)
    return lo <= be <= hi and t1 / al <= 6 and (t2 - al) / al <= 5 and t1 / al > 2

def _m(q): return mpf(q.numerator) / q.denominator

def bracket_lv_iv(al, be, t1, t2, n=800):
    """RIGOROUS lower bound of f0(t1/al) - 1/2 int_al^be F0((t2 - t)/al) dt/t."""
    return iv.mpf(lo_(mi.f0enc(_m(t1) / _m(al)) - mi.S2enc(_m(al), _m(be), _m(t2), n) / 2))

def exact_margin_lv_iv(al, be, t1, t2, t3, n=800):
    """RIGOROUS lower bound of the three-level margin with the exact densities."""
    d1 = mi.d1enc(_m(al), _m(be), _m(be), n) if be > al else iv.mpf(0)
    d2 = mi.d2enc(_m(be), n)
    return lo_(bracket_lv_iv(al, be, t1, t2, n) - ivq(al) / ivq(t3) * (d1 / 2 + d2))

def grid_margin_lv_iv(al, be, t1, t2, t3, spec, tc=TC, n=800):
    """RIGOROUS lower bound of the three-level margin with the per-column grid sums."""
    T1, T2 = grid_cells(al, be, spec, tc) if be > al else ([], grid_cells(al, be, spec, tc)[1])
    check_boxes(T1); check_boxes(T2)
    D0, D1 = grid_sum_iv(T1), grid_sum_iv(T2)
    return lo_(bracket_lv_iv(al, be, t1, t2, n) - ivq(al) / ivq(t3) * (D0 / 2 + D1)), D0, D1

def grid_margin_lv_float(al, be, t1, t2, t3, spec, tc=TC):
    """EVIDENCE: float version (bracket from a coarse enclosure midpoint)."""
    T1, T2 = grid_cells(al, be, spec, tc) if be > al else ([], grid_cells(al, be, spec, tc)[1])
    D0, D1 = grid_sum_float(T1), grid_sum_float(T2)
    b = mi.f0enc(_m(t1) / _m(al)) - mi.S2enc(_m(al), _m(be), _m(t2), 60) / 2
    return float(b.mid) - float(al / t3) * (D0 / 2 + D1)

def best_beta_lv(al, t1, t2, t3, spec, step=F(1, 1000)):
    """EVIDENCE: the admissible beta (al itself or a multiple of step) with the largest float margin."""
    lo, hi = max((TC - al) / 3, al), min(F(1, 3), t2 - al)
    cands = [lo] + [F(k, 1000) for k in range(ceil(lo * 1000), floor(hi * 1000) + 1)]
    best = None
    for be in cands:
        if not admissible_lv(al, be, t1, t2): continue
        v = grid_margin_lv_float(al, be, t1, t2, t3, spec) if spec else \
            float(exact_margin_lv_iv(al, be, t1, t2, t3, 100))
        if best is None or v > best[1]: best = (be, v)
    return best

LEVELS = {'(4/7, 4/7, 1/2)': (F(4, 7), F(4, 7), F(1, 2)),
          '(4/7, 4/7, 4/7)': (F(4, 7), F(4, 7), F(4, 7)),
          '(3/5, 3/5, 1/2)': (F(3, 5), F(3, 5), F(1, 2))}

def thetas(lv): return tuple(x - F(1, 1000) for x in lv)

def table103(al=F(3, 11), specs=(('u', 400), ('u', 800), ('u', 1600))):
    print(f"Three-level table at alpha = {al}: theta_i = level - 1/1000; margins RIGOROUS BY INTERVAL "
          f"COMPUTATION at the evidence-best beta; full budget = 1/200.")
    for name_, lv in LEVELS.items():
        t1, t2, t3 = thetas(lv)
        be = best_beta_lv(al, t1, t2, t3, None)[0]
        em = exact_margin_lv_iv(al, be, t1, t2, t3, 1600)
        print(f"  levels {name_}: beta = {be} ({float(be):.5f}); exact margin >= {nstr(em, 6)}", flush=True)
        for spec in specs:
            bg = best_beta_lv(al, t1, t2, t3, spec)[0]
            gm, D0, D1 = grid_margin_lv_iv(al, bg, t1, t2, t3, spec)
            print(f"     grid {name(spec):>7}: beta = {bg}, D0 <= {nstr(hi_(D0), 6)}, D1 <= {nstr(hi_(D1), 6)},"
                  f" grid margin >= {nstr(gm, 6)}", flush=True)

def alpha_max_lv(lv, spec, target, lo=F(1, 8), hi=F(3, 10), qmax=120):
    """EVIDENCE: the largest alpha = p/q (q <= qmax) in [lo, hi] whose best grid margin (spec; None
    for exact densities) is at least target (target 0 means positive)."""
    t1, t2, t3 = thetas(lv)
    cands = sorted({F(p, q) for q in range(1, qmax + 1) for p in range(1, q) if lo <= F(p, q) <= hi},
                   reverse=True)
    for al in cands:
        b = best_beta_lv(al, t1, t2, t3, spec, step=F(1, 500))
        if b is not None and b[1] > float(target) and (target > 0 or b[1] > 0):
            return al, b
    return None

if __name__ == '__main__':
    print("Regression at (1/8, 3/10), resolution 1/400, exact rationals:")
    T1, T2 = grid_cells(F(1, 8), F(3, 10), ('u', 400), snap=True)
    D0, D1 = grid_sum_exact(T1), grid_sum_exact(T2)
    print(f"  D0 = {float(D0):.7f} (SwitchedGrid8: 0.5784423..), D1 = {float(D1):.7f} (0.0277629..)")
    print(f"  sizes T1 {grid_size(T1)}, T2 {grid_size(T2)} (SwitchedGrid8: 70 and 14 columns)")
    m, *_ = grid_margin_iv(F(1, 8), F(3, 10), ('u', 400), snap=True)
    print(f"  grid margin >= {nstr(m, 8)} (notes 53.5: 0.00645)")
    m2, E0, E1, *_ = grid_margin_iv(F(1, 8), F(3, 10), ('u', 400))
    print(f"  unsnapped rows: D0 <= {nstr(hi_(E0), 7)}, D1 <= {nstr(hi_(E1), 7)}, grid margin >= {nstr(m2, 8)}")
    em, d1, d2 = exact_margin(F(1, 8), F(3, 10))
    print(f"  exact margin in [{nstr(lo_(em), 8)}, {nstr(hi_(em), 8)}] (chenMargin8_ge: >= 1/200)")
    print()
    table()
    print()
    table(alphas=(F(2, 15), F(1, 7), F(29, 200), F(3, 20)), specs=[('u', 400), ('u', 800), ('u', 1600)],
          tc=F(2001, 2000))
    print()
    print("Scan of alpha = p/q, q <= 100 (EVIDENCE):")
    res = scan()
    print("Verification of the scan's points (RIGOROUS BY INTERVAL COMPUTATION):")
    verify([(a, R, tc) for (tc, R), pair in res.items() for a in pair])
