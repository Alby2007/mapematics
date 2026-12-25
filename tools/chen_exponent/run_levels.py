# Brief 96, WS2. RIGOROUS BY INTERVAL COMPUTATION (see margin_levels.py). Not Lean.
# Run from the repository root: python3 tools/chen_exponent/run_levels.py (several minutes).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from margin_levels import *
from mpmath import mpf, nstr
th = mpf('0.499'); a = mpf(3)/11; e = mpf(1)/10000; t = mpf('0.571')
print('Regression, Brief 94 point alpha=1/10, beta=(1-alpha)/3+1e-4, all levels 0.499: M >=',
      nstr(Mlow(mpf(1)/10, (1-mpf(1)/10)/3 + e, th, th, th, 600), 8), '(Brief 94: 0.017685)')
print('R1 alpha=1/8, beta=1/3, all levels 0.499: M >=', nstr(Mlow(mpf(1)/8, mpf(1)/3, th, th, th, 600), 8))
print('R2 alpha=1/8, beta=7/24+1e-4, all levels 0.499: M >=', nstr(Mlow(mpf(1)/8, mpf(7)/24 + e, th, th, th, 600), 8))
print('R3 alpha=3/11, beta=3/11+1e-4, levels (0.571, 0.571, 0.571): M >=', nstr(Mlow(a, a + e, t, t, t, 800), 8))
print('R4 alpha=3/11, beta=3/11+1e-4, levels (0.571, 0.571, 0.499): M >=', nstr(Mlow(a, a + e, t, t, th, 800), 8))
print('R5 alpha=3/11, all beta, all levels <= 0.565: M <=', nstr(Mup_allbeta(a, mpf('0.565'), mpf('0.565'), mpf('0.565'), 60, 300), 8))
print('R6 alpha=3/11, all beta, levels <= (1/2, 0.6, 0.6): M <=', nstr(Mup_allbeta(a, mpf(1)/2, mpf('0.6'), mpf('0.6'), 60, 300), 8))
