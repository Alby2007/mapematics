# Brief 110, WS1. Regression for the j = 1 grid at (alpha, beta) = (3/11, 3/11), resolution 1/400,
# cover threshold Tc = 201/200 (frontier.py's default, the frozen four_mul_add_three_lt_of).
# Checks that frontier.py's exact grid sum equals the sum of the per-column formulas used in
# SwitchedGrid311.lean, that the box condition and the cover ends hold, and prints the exact
# sum, the per-column upper bounds (9 decimals) and the bound D1 used in Lean.
# Run from the repository root:  python3 tools/chen_exponent/run_grid311.py
import os, sys
from fractions import Fraction as F
from math import ceil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frontier as fr

AL = F(3, 11)
T1, T2 = fr.grid_cells(AL, AL, ('u', 400))
assert T1 == [(AL, AL, [AL])] or len(T1) <= 1
ncols, ncells = fr.grid_size(T2)
fr.check_boxes(T2)
S = fr.grid_sum_exact(T2)

def a(i): return max(F(3, 11), F(109 + i, 400))
def b(i, k): return min(max(a(i), F(109 + i + k, 400)), (F(201, 200) - a(i)) / 2)
def K(i): return (76 - 3 * i) // 2

cols = []
for i in range(25):
    c = sum(((a(i + 1) / a(i) - 1) * (b(i, k + 1) / b(i, k) - 1) / (1 - a(i + 1) - b(i, k + 1))
             for k in range(K(i))), F(0))
    cols.append(c)
mine = sum(cols)
assert ncols == 25 and ncells == sum(K(i) for i in range(25)) == 494
assert mine == S, (float(mine), float(S))
assert a(25) == F(201, 600) and all(b(i, K(i)) == (F(201, 200) - a(i)) / 2 for i in range(25))
ub = [F(ceil(c * 10**9), 10**9) for c in cols]
D1 = F(8484, 100000)
assert sum(ub) <= D1
print("columns", ncols, "cells", ncells)
print("max box a_{i+1} + b_{i,k+1} =", float(max(a(i + 1) + b(i, K(i)) for i in range(25))))
print("exact grid sum  =", float(S))
print("sum of column bounds =", float(sum(ub)), " D1 used in Lean =", float(D1))
print("required for c = 1/100:  D1 <= 0.090827 (reviewer's mpmath)")
