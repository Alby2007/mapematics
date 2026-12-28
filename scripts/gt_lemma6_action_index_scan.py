#!/usr/bin/env python3
"""Exact action-compatibility scan for all tau-regime indices.

For primes 5 <= q <= 100 and q < r <= 300, enumerate every odd composite
n_r = kr+1 < qr with prime factors in [q,r), and test the abelian prime-order
action obstruction: each exponent j of a prime ell must satisfy
j >= ord_r(ell).  Exact integer arithmetic throughout; scoping only.
"""

from sympy import primerange


def factor(n):
    out = {}
    x = n
    for p in primerange(2, int(n**0.5) + 1):
        while x % p == 0:
            out[p] = out.get(p, 0) + 1
            x //= p
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def valid(f, q, r):
    return sum(f.values()) >= 2 and all(q <= p < r for p in f)


def multiplicative_order(a, m):
    x = 1
    for k in range(1, m + 1):
        x = x * a % m
        if x == 1:
            return k
    raise AssertionError


def main():
    total_indices = 0
    compatible_indices = 0
    multiple_indices = 0
    compatible_pairs = []
    nonvacuous_pairs = 0
    total_pairs = 0
    for q in primerange(5, 101):
        for r in primerange(q + 1, 301):
            total_pairs += 1
            compatible_here = []
            any_hit = False
            for k in range(2, q, 2):
                t = k * r + 1
                f = factor(t)
                if not valid(f, q, r):
                    continue
                any_hit = True
                total_indices += 1
                detail = [(ell, j, multiplicative_order(ell, r)) for ell, j in sorted(f.items())]
                necessary = all(j >= o for _, j, o in detail)
                multiple = all(j % o == 0 for _, j, o in detail)
                if necessary:
                    compatible_indices += 1
                    compatible_here.append((t, f, detail))
                if multiple:
                    multiple_indices += 1
            if any_hit:
                nonvacuous_pairs += 1
            if compatible_here:
                compatible_pairs.append((q, r, compatible_here))
    print("range: primes 5 <= q <= 100, q < r <= 300")
    print(f"pairs: {total_pairs}; arithmetically non-vacuous pairs: {nonvacuous_pairs}")
    print(f"valid tau-regime indices total: {total_indices}")
    print(f"indices passing the abelian necessary exponent bound: {compatible_indices}")
    print(f"indices with all exponents multiples of the orders: {multiple_indices}")
    print(f"pairs with any compatible index: {len(compatible_pairs)}")
    for q, r, rows in compatible_pairs:
        print(f"compatible pair q={q} r={r}:")
        for t, f, detail in rows:
            print(f"  n={t} factors={f} exponent/order rows={detail}")


if __name__ == "__main__":
    main()
