#!/usr/bin/env python3
"""GT Brief 15, Workstream 0: exact-arithmetic checks of P1-P6.

Every comparison is made in integers or `fractions.Fraction`; no floating point
decides anything.  The grid checks are finite evidence, not proofs.  The
polynomial identities are exact: two polynomials of degree at most d that agree
at more than d points are equal.  Nothing here is machine-checked in Lean.

Run from the repository root:  python3 scripts/gt_pow_extension_check.py
Exits non-zero if any check fails.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd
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


PRIMES = primes_upto(20000)
PRIME_SET = set(PRIMES)
ODD_PRIMES = PRIMES[1:]


@lru_cache(maxsize=None)
def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


@lru_cache(maxsize=None)
def divisors(n):
    out = [1]
    for p, e in factor(n).items():
        out = [d * p**i for d in out for i in range(e + 1)]
    return sorted(out)


def totient(n):
    for p in factor(n):
        n = n // p * (p - 1)
    return n


@lru_cache(maxsize=None)
def psi(n):
    """psi(C_n) from the definition: the sum of d * phi(d) over d | n."""
    return sum(d * totient(d) for d in divisors(n))


def psi_pp(p, b):
    """psi(C_{p^b}) from the closed form (p^(2b+1) + 1)/(p + 1)."""
    num = p ** (2 * b + 1) + 1
    assert num % (p + 1) == 0
    return num // (p + 1)


def R(l, b):
    return F(l ** (2 * b - 1) + 1, l ** (2 * b + 1) + 1)


def u(p, a=1):
    return F(p**a, psi_pp(p, a))


def V(l, b, p):
    return (1 - u(p)) * R(l, b) + u(p)


def tau_cube(q):
    return (1 + F(q + 1, 2 * q**3)) / (q * q + 3 * q + 3) + F(q + 1, q**4)


def hlm_f(x):
    return F(x**4 + x**3 - x * x + 1, x**5 + 1)


@lru_cache(maxsize=None)
def least_prime_one_mod(l):
    return next(p for p in range(2 * l + 1, 10**9, 2 * l)
                if all(p % s for s in range(3, int(p**0.5) + 1, 2)))


@lru_cache(maxsize=None)
def config_max(q, k):
    """The largest value over both families, by exhausting the tail.

    V(l, 1, p) <= 2/l (repository lemma `sg_tail_le_two_div`), and each family
    is largest at its least admissible prime."""
    best = V(q, k, least_prime_one_mod(q))
    for l in PRIMES:
        if l <= q:
            continue
        if F(2, l) < best:
            return best
        best = max(best, V(l, 1, least_prime_one_mod(l)))
    raise ValueError("prime table too short")


# --------------------------------------------------------------- definitions
def definitions(max_p=60, max_b=5):
    for p in primes_upto(max_p):
        for b in range(max_b + 1):
            if p**b < 10**7:
                check(psi(p**b) == psi_pp(p, b), f"psi({p}^{b}) closed form")
    for l in ODD_PRIMES[:200]:
        for b in range(1, 12):
            check(R(l, b) == F(psi_pp(l, b - 1), psi_pp(l, b)), f"R({l},{b})")
    n = 0
    for l in ODD_PRIMES[:60]:
        for p in ODD_PRIMES:
            if p > 3000:
                break
            if (p - 1) % l:
                continue
            n += 1
            up = F(p, psi(p))
            q_config = (1 - up) * F(psi_pp(l, 1), psi_pp(l, 2)) + up
            sg_config = (1 - up) / psi_pp(l, 1) + up
            check(V(l, 2, p) == q_config, f"V({l},2,{p}) = qConfigValue")
            check(V(l, 1, p) == sg_config, f"V({l},1,{p}) = sgConfigValue")
    return n


# ------------------------------------------------------------------------ P1
def cyclic_drop(max_s=6000):
    triples = equalities = 0
    for s in range(1, max_s + 1):
        for d in divisors(s):
            for l in factor(s // d):
                for b in range(1, factor(s)[l] + 1):
                    triples += 1
                    lhs, rhs = F(psi(d), psi(s)), R(l, b)
                    check(lhs <= rhs, f"P1 bound s={s} d={d} l={l} b={b}")
                    predicted = factor(s)[l] == b and d * l == s
                    check((lhs == rhs) == predicted, f"P1 equality s={s} d={d} l={l} b={b}")
                    equalities += lhs == rhs
    for x in range(2, 40):  # monotonicity identity: degree 4 in l, linear in X
        for X in range(1, 5):
            check((X + 1) * (x**4 * X + 1) - (x * x * X + 1) ** 2 == X * (x * x - 1) ** 2,
                  f"P1 monotonicity identity l={x} X={X}")
    return triples, equalities


# ------------------------------------------------------------------------ P2
def numerical_input(max_q=2000, max_k=40):
    for q in range(2, 60):
        rhs = F((q + 1) * (4 * q * q - 7 * q - 6), 2 * q**4 * (q * q + 3 * q + 3))
        check(F(1, q * q) - tau_cube(q) == rhs, f"P2 identity q={q}")
        v = q - 3
        check(4 * q * q - 7 * q - 6 == 4 * v * v + 17 * v + 9, f"P2 shift q={q}")
        for k in range(1, 6):
            check(q * q * (q ** (2 * k - 1) + 1) - (q ** (2 * k + 1) + 1) == q * q - 1,
                  f"P2 second identity q={q} k={k}")
    pairs = 0
    for q in ODD_PRIMES:
        if q > max_q:
            break
        check(F(1, q * q) > tau_cube(q), f"P2 1/q^2 > tauCube q={q}")
        for k in range(1, max_k + 1):
            pairs += 1
            check(R(q, k) > F(1, q * q), f"P2 R > 1/q^2 q={q} k={k}")
            if k >= 3:
                check(R(q, k) < R(q, 2), f"R(q,k) < z0 q={q} k={k}")
    maxima = 0
    for q in ODD_PRIMES[:60]:
        for k in range(1, 9):
            maxima += 1
            check(config_max(q, k) > R(q, k), f"P2 c > R q={q} k={k}")
    return pairs, maxima


# ------------------------------------------------------------------------ P3
def step1(max_q=300, max_r=3000):
    pairs = 0
    for i, q in enumerate(ODD_PRIMES):
        if q > max_q:
            break
        prod = F(q + 1, q)
        for r in ODD_PRIMES[i + 1 :]:
            if r > max_r:
                break
            pairs += 1
            prod *= F(r + 1, r)
            check(prod <= F(r, q), f"P3 product q={q} r={r}")
            # index <= prod/c < prod * q^2, so prod * q^2 <= q r suffices
            check(prod * q * q <= q * r, f"P3 index bound q={q} r={r}")
    return pairs


# ------------------------------------------------------------------------ P4
def exceptional(max_r=20000, max_k=5):
    n = 0
    for r in ODD_PRIMES:
        if r > max_r:
            break
        check(hlm_f(r) < u(r), f"P4 hlmF < u r={r}")
        for l in factor(r - 1):
            if l == 2:
                continue
            for b in range(1, max_k + 1):
                n += 1
                check(u(r) < V(l, b, r), f"P4 u < V r={r} l={l} b={b}")
    return n


# --------------------------------------------------------- P5, last inequality
def squeeze(max_s=400, max_r=200, max_a=3):
    n = equalities = 0
    for s in range(3, max_s + 1, 2):
        for d in divisors(s):
            for l in factor(s // d):
                for r in ODD_PRIMES:
                    if r > max_r:
                        break
                    if (r - 1) % l or s % r == 0:
                        continue
                    for a in range(1, max_a + 1):
                        for b in range(1, factor(s)[l] + 1):
                            n += 1
                            ratio = (1 - u(r, a)) * F(psi(d), psi(s)) + u(r, a)
                            check(ratio <= V(l, b, r), f"P5 s={s} d={d} l={l} r={r} a={a} b={b}")
                            eq = a == 1 and factor(s)[l] == b and d * l == s
                            check((ratio == V(l, b, r)) == eq,
                                  f"P5 equality s={s} d={d} l={l} r={r} a={a} b={b}")
                            equalities += ratio == V(l, b, r)
    return n, equalities


# ------------------------------------------------------------------------ P6
def k_equals_one(max_l=3000):
    top = F(85, 301)
    check(V(3, 1, 7) == top, "P6 V(3,1,7)")
    check(config_max(3, 1) == top, "P6 maximum at q=3")
    ceiling = F(1, 21) + F(11, 111)
    check(R(5, 1) == F(1, 21) and u(11) == F(11, 111), "P6 the two summands")
    check(ceiling < top, "P6 ceiling < 85/301")
    n = 0
    for l in ODD_PRIMES:
        if l > max_l:
            break
        for p in ODD_PRIMES:
            if (p - 1) % l:
                continue
            n += 1
            check(p >= 2 * l + 1, f"P6 p >= 2l+1 l={l} p={p}")
            if l >= 5:
                check(V(l, 1, p) <= ceiling, f"P6 ceiling l={l} p={p}")
            elif p != 7:
                check(V(3, 1, p) < top, f"P6 only p=7 attains 85/301, p={p}")
    return n


# ------------------- the statement itself, on split metacyclic groups
def metacyclic(max_n):
    """Test the bound and the equality case on every non-nilpotent split
    extension C_M x|_t C_N of odd order MN <= max_n, for every k from 1 to the
    exact exponent of the least prime.  psi is computed from the group law."""
    groups = cases = equalities = 0
    exponents = set()
    for M in range(3, max_n // 3 + 1, 2):
        for N in range(3, max_n // M + 1, 2):
            n = M * N
            q = min(factor(n))
            for t in range(2, M):
                if gcd(t, M) != 1 or pow(t, N, M) != 1:
                    continue
                nilpotent = all(
                    pow(t, p ** factor(N).get(p, 0), p**e) == 1 for p, e in factor(M).items())
                if nilpotent:
                    continue
                total = 0
                for b in range(N):
                    o = N // gcd(N, b)
                    x, acc, pw = pow(t, b, M), 0, 1
                    for _ in range(o):
                        acc, pw = (acc + pw) % M, pw * x % M
                    g = gcd(M, acc)
                    total += o * g * psi(M // g)
                groups += 1
                ratio = F(total, psi(n))
                derived = M // gcd(M, t - 1)
                order = next(d for d in divisors(N) if pow(t, d, M) == 1)
                for k in range(1, factor(n)[q] + 1):
                    cases += 1
                    c = config_max(q, k)
                    check(ratio <= c, f"bound M={M} N={N} t={t} k={k}")
                    extremal = False
                    if gcd(M, N) == 1 and derived in PRIME_SET and order in PRIME_SET:
                        b = k if order == q else 1
                        extremal = factor(N)[order] == b and V(order, b, derived) == c
                    check((ratio == c) == extremal, f"equality M={M} N={N} t={t} k={k}")
                    if ratio == c:
                        equalities += 1
                        exponents.add((q, k))
    return groups, cases, equalities, sorted(exponents)


def main():
    print(f"definitions: {definitions()} pairs (l, p) for the two configuration formulas")
    t, e = cyclic_drop()
    print(f"P1: {t} quadruples (s, d, l, b) with s <= 6000 (even s included), {e} equalities")
    pairs, maxima = numerical_input()
    print(f"P2: identities exact; {pairs} pairs (q, k) with q <= 2000, k <= 40; "
          f"c > R at {maxima} maxima")
    print(f"P3: {step1()} pairs q < r with q <= 300, r <= 3000")
    print(f"P4: {exceptional()} triples (r, l, b) with r < 20000, b <= 5")
    n, e = squeeze()
    print(f"P5 final inequality: {n} cases, {e} equalities")
    print(f"P6: {k_equals_one()} pairs (l, p); 1/21 + 11/111 = {F(1, 21) + F(11, 111)} < 85/301")
    g, c, e, ex = metacyclic(1500)
    print(f"statement on split metacyclic groups of odd order <= 1500: {g} actions, "
          f"{c} cases, {e} equalities; (q, k) attained: {ex}")
    for msg in FAILURES[:20]:
        print("FAIL:", msg)
    print(f"{len(FAILURES)} failure(s)")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
