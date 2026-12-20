import numpy as np
from functools import lru_cache
ln2, ln3 = np.log(2), np.log(3)

def make_Hlower(nexact):
    def Hlower(N):
        if N < 1: return 0.0
        total = 0.0
        for r in (1, 5):
            if N < r: continue
            nterms = (N - r)//6 + 1
            nex = min(nexact, nterms)
            total += sum(1.0/(r + 6*j) for j in range(nex))
            if nterms > nex:
                b0 = r + 6*nex
                amax = r + 6*(nterms - 1)
                total += (np.log(float(amax) + 6) - np.log(float(b0)))/6.0
        return total
    return Hlower

def make_Wlower(nexact):
    def Wlower(y):
        # y positive real, chain terms a <= floor(y)
        N = int(np.floor(y))
        total = 0.0
        for r in (1, 5):
            if N < r: continue
            nterms = (N - r)//6 + 1
            nex = min(nexact, nterms)
            for j in range(nex):
                a = r + 6*j
                total += np.log(y/float(a))/float(a)
            if nterms > nex:
                s = r + 6*nex
                v = max(np.log(y/s), 0.0)
                total += v*v/12.0
        return total
    return Wlower

def simulate(nexact, cH, kmax=80):
    Hlower = make_Hlower(nexact)
    Wlower = make_Wlower(nexact)
    def Tlower(N):
        # row assembly at integer N: inner harmonic at N div a, log ratio N/a
        # W part uses real N; H part integer
        return Wlower(float(N))/3.0 + cH*Hlower(N)
    @lru_cache(maxsize=None)
    def B(N):
        if N < 1: return 0.0
        return Tlower(N) + (2.0/3.0)*B(N//3)
    def achieved(k):
        total = 0.0
        for a in range(0, k):
            total += (0.5**a)*B(2**(k-a))
        total += 0.5**k*1.0
        return total
    return achieved

if __name__ == '__main__':
    for nexact in (2, 4, 8):
        achieved = simulate(nexact, 0.46)
        ks = list(range(16, 25))
        Ls = np.array([k*ln2 for k in ks])
        achs = np.array([achieved(k) for k in ks])
        resid = achs - Ls**2/3
        A = np.vstack([Ls, np.ones_like(Ls)]).T
        c1, c0 = np.linalg.lstsq(A, resid, rcond=None)[0]
        print(f"nexact={nexact}: c1={c1:.4f} c0={c0:.4f} D7={achieved(7):.3f} D19={achieved(19):.3f}")
