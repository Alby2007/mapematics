"""Exact-arithmetic checks of the numerical claims in GT Brief 17 (M5, M6, M8, M9).

Every comparison uses integers or `Fraction`.  This is a finite check of the
claims at small primes, not a proof; the proofs are in the Lean files.

    python3 scripts/gt_threshold_check.py
"""

from fractions import Fraction as Fr


def primes_from(lo, hi):
    return [n for n in range(max(lo, 2), hi)
            if all(n % r for r in range(2, int(n ** 0.5) + 1))]


def prime_factors(n):
    out, r = [], 2
    while r * r <= n:
        if n % r == 0:
            out.append(r)
            while n % r == 0:
                n //= r
        r += 1
    return out + ([n] if n > 1 else [])


def order_mod(p, l):
    x, d = p % l, 1
    while x != 1:
        x, d = x * p % l, d + 1
    return d


def psi_pp(p, a):
    return (p ** (2 * a + 1) + 1) // (p + 1)


def g(p, d, l):
    bracket = p ** d + Fr((p ** d - 1) * (p - 1), l * l - l + 1)
    return bracket * (p + 1) / (p ** (2 * d + 1) + 1)


def upper(p, d, q=3):
    """The bound of M8 on g(p, d, l), for every prime l >= q."""
    return (1 + Fr(p - 1, q * q - q + 1)) * Fr(p + 1, p ** (d + 1))


def threshold(q):
    """The exact maximum: scan (p, d), stopping where `upper` rules pairs out."""
    if q == 3:
        best = g(5, 2, 3)
    else:
        d = next(d for d in primes_from((q - 1) // 2 + 1, q - 1))
        l = min(l for l in prime_factors(sum(q ** i for i in range(d))))
        assert order_mod(q, l) == d and l >= 2 * d + 1 > q
        best = g(q, d, l)
        assert best > Fr(1, q ** d) >= Fr(1, q ** (q - 2))
        for p in primes_from(q, 40 * q):  # a better start keeps the scan short
            for d in range(2, 5):
                for l in prime_factors(p ** d - 1):
                    if l >= q and l != p and order_mod(p, l) == d:
                        best = max(best, g(p, d, l))
    winners = []
    limit = q + 1
    while upper(limit, 2, q) >= best:
        limit *= 2
    for p in primes_from(q, limit + 1):
        d = 2
        while upper(p, d, q) >= best:
            for l in prime_factors(p ** d - 1):
                if l >= q and l != p and order_mod(p, l) == d:
                    v = g(p, d, l)
                    if v > best:
                        best, winners = v, []
                    if v == best:
                        winners.append((p, d, l))
            d += 1
    return best, winners


def check_m6():
    for p in primes_from(3, 60):
        for l in primes_from(3, 60):
            if l == p:
                continue
            z = Fr(1, l * l - l + 1)
            for k in range(2, 7):
                assert k == 2 or g(p, k, l) < g(p, k - 1, l)
                previous = None
                for a in range(k, k + 5):
                    b = a - k
                    s1 = sum(min(o, p ** b) * n for o, n in orders(p, a))
                    s2 = sum((min(o, p ** (b + 1)) - min(o, p ** b)) * n
                             for o, n in orders(p, a))
                    assert s1 == (p ** a - p ** b) * p ** b + psi_pp(p, b)
                    assert s2 == (p ** a - p ** b) * (p ** (b + 1) - p ** b)
                    t = (s1 + z * s2) / psi_pp(p, a)
                    alpha = (Fr(p + 1, p ** k) - Fr(1, p ** (2 * k))
                             + Fr((p + 1) * (p - 1), p ** k) * z * (1 - Fr(1, p ** k)))
                    x = p ** (2 * a)
                    assert alpha < p and t == (alpha * x + 1) / (p * x + 1)
                    assert t == g(p, k, l) if a == k else t < previous
                    previous = t


def orders(p, a):
    return [(1, 1)] + [(p ** i, p ** i - p ** (i - 1)) for i in range(1, a + 1)]


def check_m5_m9():
    top = Fr(271, 3647)
    assert g(5, 2, 3) == top
    assert Fr(6, 125) < top and Fr(4, 81) < Fr(494, 10000) < top
    assert Fr(4, 27) * Fr(14, 169) < Fr(123, 10000)
    assert Fr(4, 81) + Fr(4, 27) * Fr(14, 169) < Fr(62, 1000) < top
    assert 26 * 24 * 18 == 2 ** 5 * 3 ** 3 * 13
    assert (1 + Fr(2, 157)) * Fr(4, 81) < Fr(51, 1000)
    assert (1 + Fr(2, 7)) * Fr(4, 243) < top
    assert (1 + Fr(4, 7)) * Fr(6, 625) < Fr(16, 1000)
    assert upper(7, 2) < Fr(44, 1000)
    for p in primes_from(3, 200):
        for d in range(2, 8):
            assert upper(p, d) <= Fr(2, p ** (d - 1))
            assert upper(p, d + 1) < upper(p, d) and upper(p + 1, d) < upper(p, d)


if __name__ == "__main__":
    check_m6()
    check_m5_m9()
    print("M5, M6, M8, M9: numerical claims hold on the tested ranges")
    for q in primes_from(3, 24):
        c, w = threshold(q)
        shown = str(c) if len(str(c)) < 60 else "(long fraction)"
        print(f"q = {q}: c = {shown} ~ {float(c):.6g}, attained by (p, d, l) in {w}")
        assert len(w) >= 1
    assert threshold(3) == (Fr(271, 3647), [(5, 2, 3)])
