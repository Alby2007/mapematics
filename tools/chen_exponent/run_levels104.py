# Brief 104, WS1. Choosing H: the minimal sieve level theta* at alpha = 3/11, with the switched
# sums at level 1/2 (theta_3 = 499/1000), the Pareto frontier of (theta_lower, theta_upper), and
# robustness checks. Run from the repository root: python3 tools/chen_exponent/run_levels104.py
#
# Conventions as in run_levels103.py: a "level" L is the exponent of the hypothesis, and the
# margin is evaluated at theta = L - 1/1000 (the epsilon of the hypothesis), in the units of
# chenMarginGen (full budget 1/200).
# Labels: every margin printed with ">=" is RIGOROUS BY INTERVAL COMPUTATION (a lower bound);
# the bisection, the beta choices, the "fails below" side and the alpha scans are EVIDENCE
# (floating point). Nothing here is checked by Lean; levels above 1/2 are hypotheses (notes 59.1).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from frontier import *

AL = F(3, 11)
T3 = F(499, 1000)            # switched sums at level 1/2 (Siegel-Walfisz / Bombieri-Vinogradov)
EPS = F(1, 1000)
FULL = F(1, 200)

def best(al, L1, L2, spec):
    """EVIDENCE: best beta and its float margin at levels (L1, L2) for the two sieves."""
    return best_beta_lv(al, L1 - EPS, L2 - EPS, T3, spec)

def rig(al, be, L1, L2, spec):
    """RIGOROUS lower bound of the grid margin (spec) or of the exact margin (spec None)."""
    if spec is None:
        return exact_margin_lv_iv(al, be, L1 - EPS, L2 - EPS, T3, 1600)
    return grid_margin_lv_iv(al, be, L1 - EPS, L2 - EPS, T3, spec)[0]

def minimal_level(target, spec, lo=F(560, 1000), hi=F(620, 1000), den=1000, al=AL, upper=None):
    """EVIDENCE bisection on levels k/den: the least L with best margin > target (target 0:
    positive), common level for both sieves, or L for the lower sieve with the upper fixed."""
    def ok(L):
        L2 = L if upper is None else upper
        b = best(al, L, L2, spec)
        return b is not None and b[1] > float(target) and (target > 0 or b[1] > 0)
    a, b = int(lo * den), int(hi * den)
    if not ok(F(b, den)): return None
    while b - a > 1:
        m = (a + b) // 2
        if ok(F(m, den)): b = m
        else: a = m
    return F(b, den), F(a, den)

def report_common():
    print(f"1. Common level for both sieves, alpha = {AL}, switched sums at theta_3 = {T3}:")
    out = {}
    for spec in (('u', 400), ('u', 800), None):
        for target, lab in ((FULL, 'full budget 1/200'), (F(0), 'positive budget')):
            r = minimal_level(target, spec)
            if r is None:
                print(f"   {('exact' if spec is None else name(spec)):>6} {lab}: none below 0.62"); continue
            L, Lbad = r
            be, v = best(AL, L, L, spec)
            m = rig(AL, be, L, L, spec)
            vb = best(AL, Lbad, Lbad, spec)
            print(f"   {('exact' if spec is None else name(spec)):>6} {lab}: theta* = {L} ({float(L):.4f}); "
                  f"beta = {be}; margin >= {nstr(m, 6)} (rigorous); at {Lbad}: float margin "
                  f"{vb[1]:.6f} (evidence)", flush=True)
            out[(spec, target)] = L
    return out

def scan_common(spec=('u', 400)):
    print(f"   Scan (evidence), grid {name(spec)}, best beta:")
    for k in range(560, 606, 5):
        L = F(k, 1000)
        b = best(AL, L, L, spec)
        print(f"     level {float(L):.3f}: beta = {b[0]}, float margin {b[1]: .6f}")

def pareto(spec=('u', 400), target=FULL):
    print(f"2. Pareto frontier for the {('full budget' if target else 'positive budget')}, grid {name(spec)}:"
          f" for each lower-sieve level, the least upper-sieve level (EVIDENCE bisection, "
          f"then RIGOROUS margin at the point):")
    rows = []
    for k in range(550, 621, 5):
        L1 = F(k, 1000)
        def ok(L2):
            b = best(AL, L1, L2, spec)
            return b is not None and b[1] > float(target)
        a, b = 500, 700
        if not ok(F(b, 1000)):
            print(f"     lower {float(L1):.3f}: no upper level <= 0.700 suffices"); continue
        while b - a > 1:
            m = (a + b) // 2
            if ok(F(m, 1000)): b = m
            else: a = m
        L2 = F(b, 1000)
        be, v = best(AL, L1, L2, spec)
        mm = rig(AL, be, L1, L2, spec)
        print(f"     lower {float(L1):.3f}: upper >= {float(L2):.3f}; beta = {be}; margin >= {nstr(mm, 6)}",
              flush=True)
        rows.append((L1, L2))
    return rows

def robustness(Ls):
    print("3. Robustness:")
    a2 = AL - F(1, 1000)
    for L in Ls:
        for spec in (('u', 400), None):
            b = best(a2, L, L, spec)
            if b is None: print(f"   alpha = 3/11 - 1/1000 at level {L}: not admissible"); continue
            m = rig(a2, b[0], L, L, spec)
            print(f"   alpha = 3/11 - 1/1000, level {L}, {('exact' if spec is None else name(spec))}: "
                  f"beta = {b[0]}, margin >= {nstr(m, 6)}", flush=True)
    for L in (F(10, 17), F(3, 5)):
        lv = (L, L, F(1, 2))
        for spec in (('u', 400), None):
            for target, lab in ((FULL, 'full budget'), (F(0), 'positive')):
                r = alpha_max_lv(lv, spec, target, lo=F(1, 5), hi=F(3, 10))
                if r is None:
                    print(f"   level {L}: {lab}, none in [1/5, 3/10]"); continue
                al, (be, v) = r
                t1, t2, t3 = thetas(lv)
                m = (exact_margin_lv_iv(al, be, t1, t2, t3, 1600) if spec is None
                     else grid_margin_lv_iv(al, be, t1, t2, t3, spec)[0])
                print(f"   level {L} ({float(L):.4f}), {('exact' if spec is None else name(spec))}, {lab}: "
                      f"largest alpha = {al} ({float(al):.4f}), beta = {be}, margin >= {nstr(m, 6)}",
                      flush=True)

if __name__ == '__main__':
    res = report_common()
    scan_common()
    print()
    pareto()
    print()
    pareto(target=F(0))
    print()
    Ls = sorted({v for (s, t), v in res.items() if s == ('u', 400) and t == FULL})
    robustness(Ls + [F(10, 17)])
