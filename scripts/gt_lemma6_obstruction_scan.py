"""Exact scan support for section 15 of docs/gt_lemma6_sharpness.md.

The nonabelian centraliser-index obstruction (Theorem O) in integer form:
a valid tau-regime index n must satisfy n >= l^(ord_r(l)) for every prime
factor l of n. This script scans all valid indices n = kr+1 (k even, k < q,
composite, prime factors in [q, r)) and applies the obstruction test, then
computes the exact adversarial drop D = prod g(l,j) of section 12.1 for the
survivors and compares against the uniform proof bound E = (q+1)^2/q^4.

Everything is exact integer/Fraction arithmetic.
"""
from sympy import primerange, factorint, isprime
from fractions import Fraction as F


def ord_mod(l, r):
    """Multiplicative order of l modulo r (both prime, l < r)."""
    x = l % r
    k = 1
    while x != 1:
        x = (x * l) % r
        k += 1
    return k


def gdrop(l, j):
    """Exact adversarial drop factor g(l,j) = l^j (l+1)/(l^(2j+1)+1)."""
    return F(l ** j * (l + 1), l ** (2 * j + 1) + 1)


def valid_indices(q, r):
    """All valid tau-regime indices for the pair (q, r)."""
    out = []
    for k in range(2, q, 2):  # n odd composite, n = kr+1 < qr
        n = k * r + 1
        f = factorint(n)
        if len(f) == 1 and list(f.values())[0] == 1:
            continue  # prime, not composite
        if all(q <= p < r for p in f):
            out.append((n, dict(f)))
    return out


def passes_obstruction(n, f, r):
    """Integer obstruction test of Theorem O."""
    return all(n >= p ** ord_mod(p, r) for p in f)


def main():
    print("=== section 15.3/15.4: survivors of the obstruction scan ===")
    print("range: 5 <= q <= 200, q^2 < r < 3000 (Theorem Q forces r > q^2)")
    survivors = []
    total_valid = 0
    for q in primerange(5, 201):
        for r in primerange(q * q + 1, 3000):
            for n, f in valid_indices(q, r):
                total_valid += 1
                if passes_obstruction(n, f, r):
                    D = F(1)
                    for l, j in f.items():
                        D *= gdrop(l, j)
                    survivors.append((q, r, n, f, D))
    print(f"valid indices with r in range: {total_valid}")
    print(f"total surviving indices in scan: {len(survivors)}")

    worst_ratio = None
    per_q = {}
    for q, r, n, f, D in survivors:
        Eq = F((q + 1) ** 2, q ** 4)
        ratio = D / Eq
        if worst_ratio is None or ratio > worst_ratio[0]:
            worst_ratio = (ratio, q, r, n, f, D)
        if q not in per_q or D > per_q[q][2]:
            per_q[q] = (r, n, D, f)
    if worst_ratio:
        ratio, q, r, n, f, D = worst_ratio
        print(f"worst ratio D/E overall: {float(ratio):.6f}   at (q,r)=({q},{r}), n = {n} = {f}")
    print()
    print("| q | worst surviving shape | drop D | D*q^3 |")
    for q in sorted(per_q):
        r, n, D, f = per_q[q]
        fac = " * ".join(f"{p}^{j}" if j > 1 else str(p) for p, j in sorted(f.items()))
        print(f"q={q}: n = {n} = {fac} at r = {r}, D = {float(D):.4e}, D*q^3 = {float(D * q ** 3):.4f}")

    print()
    print("=== multiplicative orders at the survivor primes ===")
    for q, r, n, f, D in survivors:
        for p in f:
            print(f"ord_{r}({p}) = {ord_mod(p, r)}   exponent in n: {f[p]}")

    print()
    print("=== section 15.4: pure-power survivor structure, q^j - 1 windows ===")
    for q, j in [(5, 3), (17, 3), (41, 3), (7, 5)]:
        val = q ** j - 1
        big = [p for p in factorint(val) if p > q ** (j - 1)]
        print(f"q={q} j={j}: q^j - 1 = {val} = {dict(factorint(val))}; "
              f"prime divisors in window (q^(j-1), q^j): {big}")


if __name__ == "__main__":
    main()
