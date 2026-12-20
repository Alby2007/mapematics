import numpy as np
from functools import lru_cache
ln2, ln3 = np.log(2), np.log(3)
exec(open('scripts/brief39_step2_tune.py').read().split('for nexact in')[0])

# asymptotic linear coefficient of achieved for larger nexact
for nexact in (4, 6, 8, 12):
    achieved, c1, c0 = simulate(nexact, 0.46)
    print(f"nexact={nexact}: c1={c1:.4f} c0={c0:.4f}  D7={achieved(7):.3f} D12={achieved(12):.3f}")

# true asymptotic ceilings: fit true W cop6 linear coefficient
def cop6_upto(N):
    return [n for n in range(1, N + 1) if np.gcd(n, 6) == 1]
def Wtrue(y):
    return sum(np.log(y/a)/a for a in cop6_upto(int(np.floor(y))))
def Htrue(N):
    return sum(1.0/b for b in cop6_upto(N))
ys = np.logspace(3, 6, 30)
wlin = [(Wtrue(y) - np.log(y)**2/6)/np.log(y) for y in ys]
print(f"\ntrue W linear coefficient convergence: {wlin[0]:.4f} -> {wlin[-1]:.4f}")
hcon = [Htrue(int(y)) - np.log(y)/3 for y in ys]
print(f"true H constant convergence: {hcon[0]:.4f} -> {hcon[-1]:.4f}")

# what does the B/C layer amplification do to arbitrary t1? sensitivity check:
# f1 = 6*t1 - shiftcost : verify with the sim by injecting artificial boost
