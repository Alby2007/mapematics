import numpy as np
from functools import lru_cache
ln2, ln3 = np.log(2), np.log(3)
exec(open('scripts/brief39_step2_tune.py').read().split('for nexact in')[0])

nexact = 8
cH = 0.46
achieved, c1asym, c0asym = simulate(nexact, cH)
# achieved values over a wide k range as validity constraints
KS = list(range(0, 80))
AV = {k: achieved(k) for k in KS}

def valid(f2, f1, f0):
    for k in KS:
        L = k*ln2
        if f2*L*L + f1*L + f0 > AV[k] + 1e-12:
            return False
    return True

# for fixed f2,f1: best f0 = min_k AV[k] - f2 L^2 - f1 L
def bestf0(f2, f1):
    return min(AV[k] - f2*(k*ln2)**2 - f1*(k*ln2) for k in KS)

# cover evaluation given D-form (reuse the cover machinery)
import subprocess, itertools
LO, HI = 0.6931471803, 0.6931471808
def piece(k, a, b, f2, f1, f0):
    Lk = k*LO  # lower bound for k*ln2 inside D (D in denominator: use lower D => conservative upper)
    # hmm careful: D lower bound uses ln2 lower: D >= f2 (k ln2)^2 ... with ln2 >= LO
    D = f2*(k*LO)**2 + f1*(k*LO) + f0
    main = (b*HI)**2 / D
    err = (4.0**k) * (2*k*HI + 1)**5 * (b*HI)**2 / 2.0**a
    height = (2.0**k + 1) * (b*HI)**2 / 2.0**a
    return main + err + height

def cover_const(f2, f1, f0):
    # simple greedy: scan a0 and use same dynamic programming as before? cheap approximate:
    # reuse the dp from brief39_cover_study by importing? reimplement compactly.
    best = None
    for a0 in range(30, 46):
        small = (a0*HI)**2/10 + 6
        # dp over partitions of [a0, 99)
        # cost of piece (k, a, b)
        INF = float('inf')
        # precompute best k for each interval [a,b): minimize piece value
        idx = list(range(a0, 100))
        # dp[b] = min max cost covering [a0, b)
        dp = {a0: 0.0}
        parent = {}
        for b in range(a0+1, 100):
            bestv = INF; besta = None; bestk = None
            for a in range(a0, b):
                if a not in dp: continue
                # choose k minimizing piece for interval [a,b)
                kv = INF; kk = None
                for k in range(3, 30):
                    v = piece(k, a, b, f2, f1, f0)
                    if v < kv: kv, kk = v, k
                cand = max(dp[a], kv)
                if cand < bestv: bestv, besta, bestk = cand, a, kk
            dp[b] = bestv
            parent[b] = (besta, bestk)
        tot = max(dp[99], small, 48.0)  # tail 48 for x >= 2^99
        if best is None or tot < best[0]:
            best = (tot, a0)
    return best

# grid search
results = []
for f2 in (0.3333, 0.33, 0.325, 0.32, 0.31):
    for f1 in (0.15, 0.2, 0.25, 0.3, 0.4, 0.5, 0.7):
        f0 = bestf0(f2, f1)
        if f0 < -5: continue
        tot, a0 = cover_const(f2, f1, f0)
        results.append((tot, f2, f1, f0, a0))
        print(f"f2={f2:.4f} f1={f1:.2f} f0={f0:+.3f} -> cover {tot:.2f} (a0={a0})")
results.sort()
print(f"\nbest: cover {results[0][0]:.2f} with f2={results[0][1]} f1={results[0][2]} f0={results[0][3]:+.3f}")
