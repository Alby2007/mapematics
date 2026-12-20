import numpy as np
ln2 = np.log(2)
exec(open('scripts/brief39_step2_fast.py').read().split("if __name__")[0])

LO, HI = 0.6931471803, 0.6931471808
achieved = simulate(8, 0.46)
KS = list(range(0, 90))
AV = {k: achieved(k) for k in KS}

def bestf0(f2, f1):
    return min(AV[k] - f2*(k*ln2)**2 - f1*(k*ln2) for k in KS)

def piece(k, a, b, f2, f1, f0):
    D = f2*(k*LO)**2 + f1*(k*LO) + f0
    main = (b*HI)**2 / D
    err = (4.0**k) * (2*k*HI + 1)**5 * (b*HI)**2 / 2.0**a
    height = (2.0**k + 1) * (b*HI)**2 / 2.0**a
    return main + err + height

def cover_const(f2, f1, f0):
    best = None
    for a0 in range(32, 44):
        small = (a0*HI)**2/10 + 6
        dp = {a0: 0.0}
        for b in range(a0+1, 100):
            bestv = float('inf')
            for a in range(a0, b):
                if a not in dp: continue
                kv = min(piece(k, a, b, f2, f1, f0) for k in range(3, 30))
                cand = max(dp[a], kv)
                if cand < bestv: bestv = cand
            dp[b] = bestv
        tot = max(dp[99], small, 48.0)
        if best is None or tot < best[0]:
            best = (tot, a0)
    return best

results = []
for f2 in (0.3333333, 0.332, 0.331, 0.33, 0.328, 0.325, 0.32):
    for f1x in (0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.5):
        f0 = bestf0(f2, f1x)
        tot, a0 = cover_const(f2, f1x, f0)
        results.append((tot, f2, f1x, f0, a0))
results.sort()
for tot, f2, f1x, f0, a0 in results[:12]:
    print(f"cover {tot:.2f}: f2={f2:.4f} f1={f1x:.2f} f0={f0:+.3f} a0={a0}")
# baseline: the original target form
f0t = bestf0(1/3, 0.4)
print(f"\noriginal target (1/3, 0.4, c0): max valid c0 = {f0t:+.4f} (was 0.4 in the fit)")
