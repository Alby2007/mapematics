"""Brief 75 WS1: numerical sanity check of the main term of
`switchedDistribution_obligation`. Evidence only; no Lean proof depends on it.

For x in {10^6, 10^7} and j in {1, 2}:
  a_j(m) = number of prime triples (p1, p2, p3) with p1*p2*p3 = m satisfying the
           constraints of `chenTriplesSmall` (j = 1) or `chenTriplesLarge` (j = 2)
           with z = ceil(x^(1/10)), y = ceil(x^(997/3000)), N = 4x + 3;
  W_j     = sum of a_j(m) over 2x + 3 <= m < 4x + 3;
  for each squarefree r <= 200:
    class_r = sum of a_j(m) over m = 1 (mod 2r)           (that is, r | n + 1, m = 2n + 3)
    Wcop_r  = sum of a_j(m) over m coprime to r
    main_r  = Wcop_r / phi(2r)                             (the registered main term)
  and, for comparison, the wrong main term Wcop_r / phi(r).

Prints, per (x, j): W_j, W_j / (2x / log x), the largest relative discrepancy
|class_r - main_r| / main_r over r, the total sum_r |class_r - main_r| against
W_j, and the same two numbers for the wrong main term.

Run from the repository root: python3 scripts/brief75_switched_sanity.py
"""
import math

import numpy as np


def primes_upto(n):
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    return np.nonzero(sieve)[0]


def phi(n):
    result, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            result -= result // p
        p += 1
    if m > 1:
        result -= result // m
    return result


def squarefree(n):
    p = 2
    while p * p <= n:
        if n % (p * p) == 0:
            return False
        p += 1
    return True


def triple_counts(x):
    z = math.ceil(x ** (1 / 10))
    y = math.ceil(x ** (997 / 3000))
    N = 4 * x + 3
    lo, hi = 2 * x + 3, 4 * x + 3  # values m in [lo, hi)
    ps = primes_upto(hi)
    counts = {1: np.zeros(hi - lo, dtype=np.int64), 2: np.zeros(hi - lo, dtype=np.int64)}
    small = ps[(ps >= z) & (ps < y)]
    large_start = np.searchsorted(ps, y)
    for j in (1, 2):
        p1s = small if j == 1 else ps[large_start:]
        for p1 in p1s:
            p1 = int(p1)
            if j == 2 and p1 * p1 * p1 > N:
                break
            # p2 range: j = 1: p2 >= y; j = 2: p2 >= p1; and p1 * p2^2 <= N
            p2_lo = y if j == 1 else p1
            p2_max = math.isqrt(N // p1)
            i0 = np.searchsorted(ps, p2_lo)
            i1 = np.searchsorted(ps, p2_max, side="right")
            for p2 in ps[i0:i1]:
                p2 = int(p2)
                q = p1 * p2
                # p3 >= z and lo <= q * p3 < hi
                p3_lo = max(z, -(-lo // q))
                p3_hi = (hi - 1) // q
                k0 = np.searchsorted(ps, p3_lo)
                k1 = np.searchsorted(ps, p3_hi, side="right")
                if k1 <= k0:
                    continue
                ms = q * ps[k0:k1] - lo
                np.add.at(counts[j], ms, 1)
    return lo, hi, counts


def main():
    rs = [r for r in range(1, 201) if squarefree(r)]
    for x in (10**6, 10**7):
        lo, hi, counts = triple_counts(x)
        m = np.arange(lo, hi, dtype=np.int64)
        for j in (1, 2):
            a = counts[j]
            W = int(a.sum())
            print(f"x = {x:.0e}, j = {j}: W_j = {W}, W_j/(2x/log x) = {W / (2 * x / math.log(x)):.5f}")
            worst, total, worst_bad, total_bad = 0.0, 0.0, 0.0, 0.0
            worst_r = None
            for r in rs:
                cls = int(a[(m % (2 * r)) == 1].sum())
                cop = int(a[np.gcd(m, r) == 1].sum())
                main_r = cop / phi(2 * r)
                bad_r = cop / phi(r)
                if main_r > 0:
                    rel = abs(cls - main_r) / main_r
                    if rel > worst:
                        worst, worst_r = rel, r
                total += abs(cls - main_r)
                if bad_r > 0:
                    worst_bad = max(worst_bad, abs(cls - bad_r) / bad_r)
                total_bad += abs(cls - bad_r)
            print(f"   main term Wcop/phi(2r): max relative discrepancy {worst:.4f} (at r = {worst_r}),"
                  f" sum_r |class - main| = {total:.1f} = {total / W:.4f} W_j")
            print(f"   wrong main Wcop/phi(r): max relative discrepancy {worst_bad:.4f},"
                  f" sum_r |class - main| = {total_bad:.1f} = {total_bad / W:.4f} W_j")


if __name__ == "__main__":
    main()
