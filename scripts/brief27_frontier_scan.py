#!/usr/bin/env python3
"""Scan the numerical frontier predicate for primes below one million."""

import bisect

import sympy as sp

BOUND = 1_000_000


def main() -> None:
    prime_set = set(sp.primerange(0, 4 * BOUND + 30))
    primes = list(sp.primerange(5, BOUND))
    sophie_germain = sorted(
        ell
        for ell in prime_set
        if ell <= 2 * BOUND + 10 and 2 * ell + 1 in prime_set
    )

    sg_count = 0
    extra_count = 0
    extra_without_sg = []
    sg_failures = []

    for q in primes:
        pos = bisect.bisect_right(sophie_germain, q)
        interval = pos < len(sophie_germain) and sophie_germain[pos] < 2 * q
        sg = (2 * q + 1 in prime_set) or (4 * q + 1 in prime_set) or interval
        extra = (q + 2 in prime_set) and (4 * q + 9 in prime_set)

        sg_count += int(sg)
        extra_count += int(extra)
        if extra and not sg:
            extra_without_sg.append(q)
        if not sg:
            sg_failures.append(q)

    print(f"bound={BOUND}")
    print(f"primes={len(primes)}")
    print(f"sg_condition={sg_count}")
    print(f"extra_clause={extra_count}")
    print(f"extra_without_sg={len(extra_without_sg)}")
    print(f"sg_failures={sg_failures[:50]}")
    print(f"extra_without_sg_values={extra_without_sg[:50]}")


if __name__ == "__main__":
    main()
