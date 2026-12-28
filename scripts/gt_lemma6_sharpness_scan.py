#!/usr/bin/env python3
"""Scoping experiments for the sharpness of Lemma 6' of the odd-order paper.

Exact integer/rational arithmetic throughout.  These are scoping computations
for docs/gt_lemma6_sharpness.md: they quantify how the arithmetic constraints
on the indices t_y and n_r (congruent to 1 mod r, odd, composite, all prime
factors in [q, r)) interact with the worst cases used in the proof of Lemma 6'.
Nothing here is part of any proof.

Usage: python3 scripts/gt_lemma6_sharpness_scan.py
"""

from fractions import Fraction


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i in range(n + 1) if sieve[i]]


def factorize(n, primes):
    f = {}
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def valid_index(t, q, r, primes):
    """t odd composite, all prime factors in [q, r); congruence is the caller's."""
    f = factorize(t, primes)
    if len(f) == 1 and list(f.values()) == [1]:
        return False
    return all(q <= p < r for p in f)


def scan_valid(q, r, primes, kcap):
    """valid composites t = kr+1 in increasing order (k even <=> t odd).

    Returns list of (t, k, factorisation) up to the first few hits."""
    hits = []
    k = 2
    while k <= kcap and len(hits) < 3:
        t = k * r + 1
        if valid_index(t, q, r, primes):
            hits.append((t, k, factorize(t, primes)))
        k += 2
    return hits


def psi_prime_power(p, a):
    """psi of the cyclic group of order p^a, exact."""
    return Fraction(p ** (2 * a + 1) + 1, p + 1)


def drop_factor(t, q, r, primes):
    """the quantity t*psi(s/t)/psi(s) in the worst-case factorisation, taking
    every exponent b in s equal to the exponent j in t (the maximal-drop case):
    product over primes ell of t of ell^j psi(ell^{b-j})/psi(ell^b) with b=j,
    i.e. ell^j * psi(1)/psi(ell^j) = ell^j / psi(ell^j).  This is the maximal
    value the drop product can take for the given factorisation shape, since
    the proof's per-prime factor ell^j psi(ell^{b-j})/psi(ell^b) increases as b
    decreases and b >= j."""
    f = factorize(t, primes)
    out = Fraction(1)
    for ell, j in f.items():
        out *= Fraction(ell**j) / psi_prime_power(ell, j)
    return out


def main():
    small = primes_upto(4_000_000)
    qlist = [p for p in primes_upto(100) if p >= 5]
    rlist = [p for p in primes_upto(300) if p >= 7]

    print("=== experiment 1: T(q,r) vs 2r+1, and existence of valid n_r < qr ===")
    rows = []
    vacuous = 0
    total = 0
    worstcase_realised = 0
    for q in qlist:
        for r in rlist:
            if r <= q:
                continue
            total += 1
            hits = scan_valid(q, r, small, 20000)
            if not hits:
                continue
            t0, k0, f0 = hits[0]
            in_tau = [h for h in hits if h[0] < q * r]
            if t0 == 2 * r + 1:
                worstcase_realised += 1
            rows.append((q, r, t0, Fraction(t0, 2 * r + 1), bool(in_tau),
                         in_tau[0][0] if in_tau else None))
            if not in_tau:
                vacuous += 1
    print(f"pairs with a valid composite found: {len(rows)} of {total}")
    print(f"pairs where T == 2r+1 exactly (proof worst case realised): {worstcase_realised}")
    print(f"pairs with NO valid n_r < qr (tau-regime arithmetically vacuous): {vacuous}")
    ex = [x for x in rows if not x[4]][:10]
    for q, r, t0, rat, _, _ in ex:
        print(f"  vacuous example q={q} r={r}: smallest valid composite is {t0} >= q*r={q*r}")
    ex2 = [x for x in rows if x[4]][:6]
    for q, r, t0, rat, _, nr in ex2:
        print(f"  non-vacuous example q={q} r={r}: smallest valid n_r = {nr}, qr = {q*r}")

    print()
    print("=== experiment 2: the drop worst case is never the proof's bound ===")
    # the proof's per-prime worst case is t = q^2, giving factor (q+1)/q^3
    # in the maximal-exponent alignment.  q^2 == 1 mod r is impossible for r > q
    # (r | (q-1)(q+1) forces r <= q+1).  Compare the realizable worst drop at the
    # smallest valid composite with the proof's uniform bound (q+1)^2/q^4.
    for q, r in [(5, 17), (5, 29), (7, 13), (5, 7), (7, 19), (11, 13), (5, 47)]:
        hits = scan_valid(q, r, small, 20000)
        if not hits:
            print(f"q={q} r={r}: no valid composite in scan range")
            continue
        t0, k0, f0 = hits[0]
        d = drop_factor(t0, q, r, small)
        bound = Fraction((q + 1) ** 2, q**4)
        qsq = Fraction(q + 1, q**3)
        print(f"q={q} r={r}: T={t0} factors={f0}")
        print(f"  realizable drop at T: {float(d):.6f};  proof uniform bound (q+1)^2/q^4 = {float(bound):.6f};  ratio {float(d/bound):.4f}")
        print(f"  unattainable single-prime worst (q+1)/q^3 = {float(qsq):.6f}")


if __name__ == "__main__":
    main()
