#!/usr/bin/env python3
"""GT Brief 14, Workstream 0: exact-arithmetic checks of M1-M7.

Every comparison is made in integers or `fractions.Fraction`; no floating point
decides anything (floats appear only in printed summaries).  The grid checks are
finite evidence, not proofs.  The polynomial identities are exact: two
polynomials of degree at most d that agree at more than d points are equal.

Run from the repository root:  python3 scripts/gt_cube_obstruction_check.py
Exits non-zero if any check fails.
"""

from fractions import Fraction as F
from itertools import product
import sys

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(n + 1) if sieve[i]]


ODD_PRIMES = primes_upto(5000)[1:]


def psi_pp(p, b):
    """Sum of element orders of the cyclic group of order p^b."""
    num = p ** (2 * b + 1) + 1
    assert num % (p + 1) == 0
    return num // (p + 1)


def z0(q):
    return F(psi_pp(q, 1), psi_pp(q, 2))


def tau_cube(q):
    return (1 + F(q + 1, 2 * q**3)) / (q * q + 3 * q + 3) + F(q + 1, q**4)


def tau_v4(q):
    return (1 + F((q + 1) ** 2, 2 * q**3)) / (q * q + 3 * q + 3) + F((q + 1) ** 2, q**4)


# ---------------------------------------------------------------- identities
def identities():
    pts = range(2, 40)  # far more points than any degree below
    for q in pts:
        check(psi_pp(q, 2) == q**4 - q**3 + q * q - q + 1, f"psi(q^2) form q={q}")
        num = 4 * q**7 - 7 * q**6 - 4 * q**5 + 4 * q**4 - 2 * q * q - 7 * q - 6
        den = 2 * q**4 * (q * q + 3 * q + 3) * (q**4 - q**3 + q * q - q + 1)
        check(z0(q) - tau_cube(q) == F(num, den), f"M5 difference q={q}")
        v = q - 3
        shifted = sum(
            c * v**k
            for k, c in enumerate([2952, 8999, 11041, 7248, 2779, 626, 77, 4][:])
        )
        check(shifted == num, f"M5 shift polynomial q={q}")
        # u(p) = p/psi(p): value of C_p x| C_{q^2} is z0 + u (1 - z0)
        for p in (7, 11, 13):
            psi_group = psi_pp(p, 1) * psi_pp(q, 1) + p * q**3 * (q - 1)
            u = F(p, psi_pp(p, 1))
            check(
                F(psi_group, psi_pp(p, 1) * psi_pp(q, 2)) == z0(q) + u * (1 - z0(q)),
                f"M5 configuration value q={q} p={p}",
            )
        for w in range(0, 12):
            r = q + 4 + w
            lhs = r * r * (q - 1) - q * q * (r + 1)
            rhs = (q - 1) * w * w + (q * q + 6 * q - 8) * w + (2 * q * q + 8 * q - 16)
            check(lhs == rhs, f"M6 identity q={q} w={w}")
            if q >= 3:
                check(rhs > 0, f"M6 positivity q={q} w={w}")
    for q in ODD_PRIMES:
        check(z0(q) > tau_cube(q), f"M5 z0 > tauCube q={q}")
        check(z0(q) * q * q > 1, f"M6 1/z0 < q^2 q={q}")
        check(F(q + 3, q * q * (q + 2)) > z0(q), f"old Step 1 threshold > z0 q={q}")


# ---------------------------------------------------------------------- M2
def cubes(limit=5000):
    ps = [p for p in ODD_PRIMES if p <= limit]
    pairs = 0
    for i, ell in enumerate(ps):
        for r in ps[i + 1 :]:
            pairs += 1
            check(ell % r != 1, f"M2 l^1 = 1 mod r at l={ell} r={r}")
            check(ell * ell % r != 1, f"M2 l^2 = 1 mod r at l={ell} r={r}")
    return pairs


# ---------------------------------------------------------------------- M3
def weighted_factor(ell, b, j):
    return F(ell**j * psi_pp(ell, b - j), psi_pp(ell, b))


def drop(max_ell=199, max_b=14):
    ells = [p for p in ODD_PRIMES if p <= max_ell]
    count = 0
    for ell in ells:
        for b in range(3, max_b + 1):
            for j in range(3, b + 1):
                count += 1
                g = weighted_factor(ell, b, j)
                check(g <= F(ell + 1, ell ** (j + 1)), f"M3 factor l={ell} b={b} j={j}")
                for q in ells:
                    if q > ell:
                        break
                    check(g <= F(q + 1, q**4) < 1, f"M3 bound q={q} l={ell} b={b} j={j}")
    return count


# ---------------------------------------------------------------------- M6
def step1(max_q=500, max_r=5000):
    pairs = twins = 0
    tightest = F(0)
    for i, q in enumerate(ODD_PRIMES):
        if q > max_q:
            break
        primes_prod = F(q + 1, q)  # primes in [q, r], the bound M6 starts from
        odd_prod, last_odd = F(q + 1, q), q  # all odd k in [q, r], the telescoped form
        for r in ODD_PRIMES[i + 1 :]:
            if r > max_r:
                break
            pairs += 1
            primes_prod *= F(r + 1, r)
            while last_odd < r:
                last_odd += 2
                odd_prod *= F(last_odd + 1, last_odd)
            actual = primes_prod / z0(q)  # sup of the averaging bound
            check(actual < q * r, f"M6 bound q={q} r={r}")
            tightest = max(tightest, actual / (q * r))
            if r == q + 2:
                twins += 1
                check(F(q * (q + 1) * (q + 3), q + 2) < q * r, f"M6 twin case q={q}")
            else:
                check(odd_prod**2 < F(r + 1, q - 1), f"M6 telescoping q={q} r={r}")
                check(F(q**4 * (r + 1), q - 1) <= q * q * r * r, f"M6 square q={q} r={r}")
    return pairs, twins, tightest


# ------------------------------------------------------------- actual groups
def companion_of_order(p, r):
    """A 3x3 matrix over F_p of multiplicative order r (prime)."""
    identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

    def mul(a, b):
        return tuple(
            tuple(sum(a[i][k] * b[k][j] for k in range(3)) % p for j in range(3))
            for i in range(3)
        )

    for c0, c1, c2 in product(range(p), repeat=3):
        m = ((0, 0, c0), (1, 0, c1), (0, 1, c2))
        acc = identity
        for _ in range(r):
            acc = mul(acc, m)
        if m != identity and acc == identity:
            return m
    raise ValueError(f"no element of order {r} in GL_3(F_{p})")


def semidirect_psi(p, r, a=1):
    """psi(C_p^3 x| C_{r^a}), the generator acting through a matrix of order r.

    Computed element by element from the group law.  Returns (psi, n_r)."""
    m = companion_of_order(p, r)

    def act(v):
        return tuple(sum(m[i][k] * v[k] for k in range(3)) % p for i in range(3))

    tables = [{v: v for v in product(range(p), repeat=3)}]
    for _ in range(r - 1):
        tables.append({v: act(tables[-1][v]) for v in tables[-1]})
    big = r**a
    zero = (0, 0, 0)
    total = 0
    # the order of (v, k) depends on k only through gcd(k, r^a) and k mod r
    cache = {}
    for k in range(big):
        g = next(r**e for e in range(a, -1, -1) if k % r**e == 0)
        key = (g, k % r)
        if key not in cache:
            subtotal = 0
            for v in tables[0]:
                w, j, order = v, k, 1
                while w != zero or j != 0:
                    w = tuple((x + y) % p for x, y in zip(w, tables[j % r][v]))
                    j = (j + k) % big
                    order += 1
                subtotal += order
            cache[key] = subtotal
        total += cache[key]
    fixed = sum(1 for v in tables[0] if act(v) == v)
    return total, p**3 // fixed


def groups():
    rows = []
    for p, r, a in ((3, 13, 1), (5, 31, 1), (5, 31, 2)):
        total, n_r = semidirect_psi(p, r, a)
        ratio = F(total, psi_pp(p, 3) * psi_pp(r, a))
        check(1 < n_r < p * r, f"group ({p},{r},{a}) not in the M4 regime")
        check(ratio <= tau_cube(p), f"group ({p},{r},{a}) exceeds tauCube")
        sharper = F(p + 1, p**4) + F(1, p**4 + 3 * p * p + 3)
        check(r > p * p, f"group ({p},{r},{a}) r <= q^2")
        check(ratio <= sharper, f"group ({p},{r},{a}) exceeds the WS4 bound")
        rows.append((p, r, a, n_r, ratio, tau_cube(p), sharper))
    # WS4: the example showing r > q^2 needs n_r < q r
    check(pow(7, 3, 19) == 1 and 19 < 49 and 7**3 >= 7 * 19, "C_7^3 x| C_19 data")
    return rows


# ------------------------------------------ claims quoted in Workstream 3
def paper_claims():
    vals = {q: tau_v4(q) * q * q for q in ODD_PRIMES if q >= 5}
    first_below = next(q for q, v in vals.items() if v < 2)
    least = min(vals, key=vals.get)
    return first_below, least, vals[least], vals[ODD_PRIMES[-1]]


def main():
    identities()
    print("identities (M5, M6): checked")
    print(f"M2: {cubes()} pairs l < r of odd primes up to 5000")
    print(f"M3: {drop()} triples (l, b, j)")
    pairs, twins, tightest = step1()
    print(f"M6: {pairs} pairs (q, r), {twins} with r = q + 2; "
          f"largest bound/(qr) = {float(tightest):.6f}")
    for p, r, a, n_r, ratio, tc, sharp in groups():
        print(f"C_{p}^3 x| C_{r}^{a}: n_r={n_r} psi'={ratio} = {float(ratio):.8f}  "
              f"tauCube={float(tc):.8f}  WS4 bound={float(sharp):.8f}")
    first_below, least, val, tail = paper_claims()
    print(f"tau(q) q^2 first below 2 at q={first_below}; least value on the grid at "
          f"q={least} ({float(val):.6f}); at q={ODD_PRIMES[-1]} it is {float(tail):.6f}")
    for msg in FAILURES[:20]:
        print("FAIL:", msg)
    print(f"{len(FAILURES)} failure(s)")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
