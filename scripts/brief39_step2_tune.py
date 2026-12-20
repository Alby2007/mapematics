import numpy as np
from functools import lru_cache
ln2, ln3 = np.log(2), np.log(3)

def make_Hlower(nexact):
    """Harmonic lower construction: in each class chain r in {1,5},
    keep the first nexact chain terms exact, telescope the rest."""
    def Hlower(N):
        if N < 1: return 0.0
        total = 0.0
        for r in (1, 5):
            chain = []
            b = r
            while b <= N:
                chain.append(b)
                b += 6
            if not chain: continue
            nex = min(nexact, len(chain))
            total += sum(1.0/b for b in chain[:nex])
            if len(chain) > nex:
                b0 = chain[nex]          # first telescoped term
                amax = chain[-1]
                total += (np.log(amax + 6) - np.log(b0)) / 6.0
        return total
    return Hlower

def make_Wlower(nexact):
    """Weighted lower construction: per class chain, first nexact terms exact,
    telescope tail starting at the (nexact+1)-th chain term."""
    def Wlower(y):
        total = 0.0
        for r in (1, 5):
            chain = []
            a = r
            while a <= y:
                chain.append(a)
                a += 6
            if not chain: continue
            nex = min(nexact, len(chain))
            for a in chain[:nex]:
                total += np.log(y/a)/a
            if len(chain) > nex:
                s = chain[nex]
                v = max(np.log(y/s), 0.0)
                total += v*v/12.0
        return total
    return Wlower

def simulate(nexact, cH):
    Hlower = make_Hlower(nexact)
    Wlower = make_Wlower(nexact)
    def Tlower(y):
        return Wlower(y)/3.0 + cH*Hlower(int(np.floor(y)))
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
    ks = list(range(16, 25))
    Ls = np.array([k*ln2 for k in ks])
    achs = np.array([achieved(k) for k in ks])
    resid = achs - Ls**2/3
    A = np.vstack([Ls, np.ones_like(Ls)]).T
    c1, c0 = np.linalg.lstsq(A, resid, rcond=None)[0]
    return achieved, c1, c0

for nexact in (1, 2, 3, 4):
    # cH limited by small-N slack; measure it
    Hlower = make_Hlower(nexact)
    slacks = [Hlower(N) - np.log(N+1)/3.0 for N in range(1, 4000)]
    cHmax = min(slacks)
    for cH in (round(cHmax, 3),):
        achieved, c1, c0 = simulate(nexact, cH)
        print(f"nexact={nexact}: cHmax={cHmax:.4f} -> achieved linear c1={c1:.4f}, c0={c0:.4f}, "
              f"D7={achieved(7):.3f} D12={achieved(12):.3f} D19={achieved(19):.3f}")
