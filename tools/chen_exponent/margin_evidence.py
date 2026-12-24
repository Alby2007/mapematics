# EVIDENCE ONLY (floating point, mpmath quad). Generalised Chen margin in w-units.
from mpmath import mp, mpf, log, quad, findroot
mp.dps = 30
def I(s):  # I(s) = int_2^{s-1} log(t-1)/t dt, s>=3
    return quad(lambda t: log(t-1)/t, [2, s-1]) if s > 3 else mpf(0)
def F0(s): return (1 + I(max(s, 3)))/s          # valid s<=5
def f0(s):
    if s <= 2: return mpf(0)
    if s <= 4: return log(s-1)/s
    return (log(s-1) + quad(lambda t: I(t)/t, [3, s-1]))/s   # valid s<=6
def inner(a1, lo, hi):  # int_lo^hi da2/(a2(c-a2)), c=1-a1
    c = 1 - a1
    if hi <= lo: return mpf(0)
    return (log(hi/(c-hi)) - log(lo/(c-lo)))/c
def d1(al, be): return quad(lambda a: inner(a, be, (1-a)/2)/a, [al, be])
def d2(be):     return quad(lambda a: inner(a, a, (1-a)/2)/a, [be, mpf(1)/3])
def M(al, be, th=mpf('0.499')):
    S1 = f0(th/al)
    S2 = quad(lambda t: F0((th-t)/al)/t, [al, be])/2
    T = (al/th)*(d1(al, be)/2 + d2(be))
    return S1 - S2 - T, S1, S2, T
if __name__ == '__main__':
    for al in ['0.1','0.105','0.11','0.12','0.125','0.13','0.14','0.15','0.2']:
        al = mpf(al); best=None
        lo = (1-al)/3
        for k in range(0, 41):
            be = lo + (mpf(1)/3 - lo)*k/40 + mpf('1e-9')
            if be > mpf(1)/3: be = mpf(1)/3
            if 0.499 - be < al: continue
            v = M(al, be)
            if best is None or v[0] > best[1][0]: best = (be, v)
        be, v = best
        print(f"alpha={float(al):.3f} best beta={float(be):.5f} M={float(v[0]):+.5f} S1={float(v[1]):.5f} S2/2={float(v[2]):.5f} T={float(v[3]):.5f}")
