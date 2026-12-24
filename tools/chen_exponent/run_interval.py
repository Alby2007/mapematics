import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from margin_interval import *
from mpmath import mpf, nstr
th = mpf('0.499')
print("M(1/10, 997/3000) >= ", nstr(Mlower(mpf(1)/10, mpf(997)/3000, th), 8))
for a in ['1/10','11/100','3/25','2/15','7/50','3/20']:
    num,den = map(int,a.split('/')); al = mpf(num)/den; be = (1-al)/3 + mpf(1)/10000
    print(f"alpha={a}: beta=(1-alpha)/3+1e-4  M >= {nstr(Mlower(al, be, th, 600), 8)}")
for a in ['1/5','9/50','17/100','4/25']:
    num,den = map(int,a.split('/')); al = mpf(num)/den
    print(f"alpha={a}: sup over theta<=1/2, beta in [(1-alpha)/3,1/3] of M <= {nstr(Mupper_allbeta(al), 8)}")
