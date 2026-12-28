#!/usr/bin/env python3
"""GT Brief 16, Workstream 0: exact-arithmetic checks of the numerical steps.

Every comparison is made in integers or `fractions.Fraction`; no floating point
decides anything.  The grid checks are finite evidence, not proofs.  The
polynomial identity for theta is exact: two polynomials of degree at most d that
agree at more than d points are equal.  Nothing here is machine-checked in Lean.

Run from the repository root:  python3 scripts/gt_supersolvable_check.py
Exits non-zero if any check fails.
"""

from fractions import Fraction as F
import sys

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)


def smallest_factor_table(n):
    spf = list(range(n + 1))
    for i in range(2, int(n**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


N = 200_000
SPF = smallest_factor_table(N)
PRIMES = [p for p in range(2, N + 1) if SPF[p] == p]
ODD_PRIMES = PRIMES[1:]


def factor(n):
    out = {}
    while n > 1:
        p = SPF[n]
        out[p] = out.get(p, 0) + 1
        n //= p
    return out


def psi_pp(p, b):
    """psi of a cyclic group of order p^b."""
    num = p ** (2 * b + 1) + 1
    assert num % (p + 1) == 0
    return num // (p + 1)


def theta(q):
    return F(2 * q**3 + q + 1, 2 * q**3) / (q * q + 3 * q + 3) + F(q + 1, q**4)


def check_psi_formula():
    """psi(p^b) = 1 + sum of phi(p^i) p^i, and the strict bound of S2."""
    count = 0
    for p in PRIMES[:200]:
        for b in range(1, 9):
            direct = 1 + sum((p**i - p ** (i - 1)) * p**i for i in range(1, b + 1))
            check(direct == psi_pp(p, b), f"psi formula at {p}^{b}")
            check(psi_pp(p, b) * (p + 1) > p ** (2 * b + 1), f"strict bound at {p}^{b}")
            count += 1
    print(f"psi(p^b) formula and strict bound: {count} prime powers")


def check_strict_product():
    """S2: n^2 < Pi psi(n) for 1 < n <= N, with equality at n = 1."""
    for n in range(2, N + 1):
        f = factor(n)
        num = den = psi = 1
        for p, b in f.items():
            num *= p + 1
            den *= p
            psi *= psi_pp(p, b)
        check(n * n * den < num * psi, f"n^2 < Pi psi(n) fails at n = {n}")
    print(f"n^2 < Pi psi(n): all 1 < n <= {N}")


def check_pi_bound(limit=1500):
    """S2: Pi <= r/q for the worst set, all primes from q to r."""
    ps = [p for p in ODD_PRIMES if p <= limit]
    count = 0
    for i, q in enumerate(ps):
        num, den = q + 1, q
        for r in ps[i + 1:]:
            num *= r + 1
            den *= r
            check(num * q <= r * den, f"Pi <= r/q fails at q = {q}, r = {r}")
            count += 1
    print(f"Pi <= r/q, all primes in [q, r]: {count} pairs with r <= {limit}")


def check_index_step():
    """S3: a power of q below q^2 (q+1)/q = q^2 + q is at most q^2."""
    for q in ODD_PRIMES:
        check(F(q * q * (q + 1), q) == q * q + q, f"q^2 Pi at {q}")
        check(q * q < q * q + q <= q**3, f"S3 step at {q}")
    print(f"S3 step: {len(ODD_PRIMES)} odd primes q <= {N}")


def check_theta():
    """theta(q) < 1/q^2, with the closed form of the difference."""
    for q in ODD_PRIMES:
        check(theta(q) * q * q < 1, f"theta(q) < 1/q^2 fails at {q}")
    # After clearing 2 q^4 (q^2+3q+3), both sides have degree at most 6.
    for q in range(1, 41):
        lhs = (F(1, q * q) - theta(q)) * 2 * q**4 * (q * q + 3 * q + 3)
        check(lhs == (q + 1) * (4 * q * q - 7 * q - 6), f"theta identity at {q}")
    for v in range(0, 11):
        q = v + 3
        check(4 * q * q - 7 * q - 6 == 4 * v * v + 17 * v + 9, f"shift at {v}")
    print(f"theta(q) < 1/q^2: {len(ODD_PRIMES)} odd primes q <= {N}, and the identity")


def main():
    check_psi_formula()
    check_strict_product()
    check_pi_bound()
    check_index_step()
    check_theta()
    print(f"failures: {len(FAILURES)}")
    for msg in FAILURES[:20]:
        print("  " + msg)
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
