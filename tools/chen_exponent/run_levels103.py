# Brief 103, WS3. Three-level margins at alpha = 3/11 with exact and grid densities, and the largest
# alpha per level choice. Run from the repository root: python3 tools/chen_exponent/run_levels103.py
# Labels: margins RIGOROUS BY INTERVAL COMPUTATION; beta choices and the alpha scan EVIDENCE.
# Nothing here is checked by Lean; the levels above 1/2 are hypotheses (notes 58.3).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from frontier import *

print("Regression (Brief 96, R3/R4 at levels 0.571):")
a = F(3, 11); t = F(571, 1000); th = F(499, 1000)
print("  R4 exact margin >=", nstr(exact_margin_lv_iv(a, a + F(1, 10000), t, t, th, 800), 7), "(0.000963)")
print("  R3 exact margin >=", nstr(exact_margin_lv_iv(a, a + F(1, 10000), t, t, t, 800), 7), "(R3)")
print()
table103()
print()
print("Largest alpha = p/q (q <= 120), beta a multiple of 1/500 or the bottom of its range (EVIDENCE),")
print("then the margin at that point RIGOROUS BY INTERVAL COMPUTATION:")
for name_, lv in LEVELS.items():
    t1, t2, t3 = thetas(lv)
    for spec in (None, ('u', 400)):
        for target, lab in ((F(1, 200), 'full budget'), (F(0), 'positive')):
            r = alpha_max_lv(lv, spec, target)
            if r is None:
                print(f"  {name_} {('exact' if spec is None else name(spec)):>6} {lab}: none in [1/8, 3/10]"); continue
            al, (be, v) = r
            m = (exact_margin_lv_iv(al, be, t1, t2, t3, 1600) if spec is None
                 else grid_margin_lv_iv(al, be, t1, t2, t3, spec)[0])
            print(f"  {name_} {('exact' if spec is None else name(spec)):>6} {lab}: alpha = {al} "
                  f"({float(al):.4f}), beta = {be}, margin >= {nstr(m, 6)}", flush=True)
