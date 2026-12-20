"""End-to-end honest simulation of the planned construction, including floors."""
import numpy as np
from functools import lru_cache
ln2, ln3 = np.log(2), np.log(3)

def cop6_upto(N):
    return [n for n in range(1, N + 1) if np.gcd(n, 6) == 1]

def Hlower(N):
    if N < 1:
        return 0.0
    total = 0.0
    for r in (1, 5):
        if N < r:
            continue
        total += 1.0 / r
        b0 = r + 6
        if N >= b0:
            amax = b0 + 6 * ((N - b0) // 6)
            total += (np.log(amax + 6) - np.log(b0)) / 6.0
    return total

def Wlower(y):
    # y positive real; rows use integer a with a <= y
    total = 0.0
    for r in (1, 5):
        if y < r:
            continue
        total += np.log(y / r) / r
        s = r + 6
        v = max(np.log(y / s), 0.0)
        total += v * v / 12.0
    return total

cH = 0.46  # target uniform constant for the harmonic bound

def Tlower(y):
    # what the row assembly delivers: (1/3)W6(y) + cH*H6(y),
    # using the telescoped lower bounds for each
    return Wlower(y) / 3.0 + cH * Hlower(int(np.floor(y)))

# true cop6 tau sum for comparison
def tau(n):
    c = 0
    for j in range(1, int(n) + 1):
        if n % j == 0:
            c += 1
    return c

@lru_cache(maxsize=None)
def B(N):
    # layer B: what the strip-3 strong induction delivers:
    # B(N) = Tlower(N) + (2/3)B(floor(N/3)), base 0
    if N < 1:
        return 0.0
    return Tlower(N) + (2.0 / 3.0) * B(N // 3)

# layer C dyadic: S(2^k) >= B(2^k) + (1/2)S(2^{k-1}) unfolded ==>
# achieved(k) = sum_{a=0}^{k-1} 2^{-a} B(2^{k-a}) + 2^{-k}*base(1)
def achieved(k):
    total = 0.0
    for a in range(0, k):
        total += (0.5 ** a) * B(2 ** (k - a))
    total += 0.5 ** k * 1.0  # sgHIccSum(1) = 1 base
    return total

# comparison: true H_A sum from the scan data
import csv
scan = {}
with open('data/brief39_denominator_tables.csv') as f:
    for row in csv.DictReader(f):
        scan[int(row['k'])] = float(row['HA'])

print(" k   achieved   trueHA    target(1/3,2/5,2/5)   ach-target   true-target")
for k in range(1, 25):
    L = k * ln2
    target = L**2/3 + 2*L/5 + 2/5
    ach = achieved(k)
    print(f"{k:2d}  {ach:9.3f}  {scan[k]:9.3f}   {target:9.3f}   {ach-target:9.3f}   {scan[k]-target:9.3f}")

# fit achieved against (L)^2/3 + c1 L + c0 at large k
ks = list(range(14, 25))
Ls = np.array([k*ln2 for k in ks])
achs = np.array([achieved(k) for k in ks])
resid = achs - Ls**2/3
A = np.vstack([Ls, np.ones_like(Ls)]).T
c1, c0 = np.linalg.lstsq(A, resid, rcond=None)[0]
print(f"\nachieved - L^2/3 ~= {c1:.4f} L + {c0:.4f}   (target: 0.4 L + 0.4)")
