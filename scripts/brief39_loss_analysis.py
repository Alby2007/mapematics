import numpy as np
from functools import lru_cache
ln2, ln3 = np.log(2), np.log(3)

def cop6_upto(N):
    return [n for n in range(1, N + 1) if np.gcd(n, 6) == 1]
def tau(n):
    c = 0
    for j in range(1, int(n) + 1):
        if n % j == 0: c += 1
    return c
def H_cop6(N):
    return sum(1.0/b for b in cop6_upto(N))
def W_cop6(y):
    return sum(np.log(y/a)/a for a in cop6_upto(int(np.floor(y))))
def T_cop6(y):
    return sum(tau(n)/n for n in cop6_upto(int(np.floor(y))))
def Hlower(N):
    if N < 1: return 0.0
    total = 0.0
    for r in (1, 5):
        if N < r: continue
        total += 1.0/r
        b0 = r + 6
        if N >= b0:
            amax = b0 + 6*((N - b0)//6)
            total += (np.log(amax+6) - np.log(b0))/6.0
    return total
def Wlower(y):
    total = 0.0
    for r in (1, 5):
        if y < r: continue
        total += np.log(y/r)/r
        s = r + 6
        v = max(np.log(y/s), 0.0)
        total += v*v/12.0
    return total

cH = 0.46
def Tlower(y):
    return Wlower(y)/3.0 + cH*Hlower(int(np.floor(y)))

print("component losses at y = 10000:")
y = 10000
print(f"  H: true {H_cop6(y):.4f} lower {Hlower(y):.4f} loss {H_cop6(y)-Hlower(y):.4f}")
print(f"  W: true {W_cop6(y):.4f} lower {Wlower(y):.4f} loss {W_cop6(y)-Wlower(y):.4f}")
print(f"  T: true {T_cop6(y):.4f} lower {Tlower(y):.4f} loss {T_cop6(y)-Tlower(y):.4f}")
# how much of T loss comes from W-loss vs the harmonic-pointwise substitution?
# row assembly with TRUE harmonic values:
def T_rows_trueH(y):
    return sum((1.0/a)*H_cop6(int(y//a)) for a in cop6_upto(int(np.floor(y))))
# row assembly with TRUE W and true H (should equal true T)
print(f"  T rows with true inner H: {T_rows_trueH(y):.4f} (equals true T exactly)")
# rows with lower-bound H pointwise:
def Hlower_pt(u):
    # uniform pointwise bound used in assembly: (1/3)log(u+1) + cH
    return np.log(u+1)/3.0 + cH
def T_rows_Hpt(y):
    return sum((1.0/a)*Hlower_pt(y/a) for a in cop6_upto(int(np.floor(y))))
def T_rows_Wtrue(y):
    return W_cop6(y)/3.0 + cH*H_cop6(int(np.floor(y)))
print(f"  T rows with pointwise-H: {T_rows_Hpt(y):.4f}  (loss vs true {T_cop6(y)-T_rows_Hpt(y):.4f})")
print(f"  T rows true-W + true-H:  {T_rows_Wtrue(y):.4f}")
print(f"  T rows lower-W + lower-H:{Tlower(y):.4f}")
print()
print("W-loss breakdown at y=10000 (true minus construction), per class chain piece:")
# per-chain comparison
for r in (1,5):
    chain = [a for a in cop6_upto(y) if a % 6 == r and a > r]
    tru = sum(np.log(y/a)/a for a in chain)
    s = r + 6
    v = max(np.log(y/s), 0.0)
    low = v*v/12.0
    print(f"  class {r} tail: true {tru:.3f} telescoped {low:.3f} loss {tru-low:.3f}")
