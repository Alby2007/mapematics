#!/usr/bin/env python3
"""Exact cross-family tie scan for family-A and family-B configuration values.

Values are compared as exact rational numbers.  The default range enumerates
more than one million configurations on each side:

* primes 5 <= q <= 2000, p = 2kq+1 prime, p <= 10^7;
* primes 5 <= ell <= 5000, p' = 2j ell+1 prime, p' <= 10^7.

The scan is a finite observation only; it is not part of the Lean proof.
"""
import csv
from fractions import Fraction
from math import isqrt
from pathlib import Path

Q_MAX = 2_000
L_MAX = 5_000
P_MAX = 10_000_000


def primes_upto(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i in range(n + 1) if sieve[i]]


def phi6(x: int) -> int:
    return x * x - x + 1


def phi10(x: int) -> int:
    return x**4 - x**3 + x * x - x + 1


def family_a_value(q: int, p: int) -> Fraction:
    return Fraction(
        p * phi10(q) + (p - 1) ** 2 * phi6(q),
        phi10(q) * phi6(p),
    )


def family_b_value(ell: int, p: int) -> Fraction:
    return Fraction(
        p * phi6(ell) + (p - 1) ** 2,
        phi6(ell) * phi6(p),
    )


def main() -> None:
    primes_list = primes_upto(P_MAX)
    primes = set(primes_list)
    odd_primes = sorted(x for x in primes_list if x >= 5)

    a_values: dict[Fraction, tuple[int, int]] = {}
    a_count = 0
    for q in (x for x in odd_primes if x <= Q_MAX):
        for k in range(1, (P_MAX - 1) // (2 * q) + 1):
            p = 2 * k * q + 1
            if p in primes:
                a_count += 1
                a_values.setdefault(family_a_value(q, p), (q, p))

    ties = []
    b_count = 0
    for ell in (x for x in odd_primes if x <= L_MAX):
        for j in range(1, (P_MAX - 1) // (2 * ell) + 1):
            p = 2 * j * ell + 1
            if p in primes:
                b_count += 1
                value = family_b_value(ell, p)
                if value in a_values:
                    ties.append((a_values[value], (ell, p), value))

    out = Path("data/brief28_tie_scan.csv")
    out.parent.mkdir(exist_ok=True)
    with out.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["key", "value"])
        writer.writerow(["q_max", Q_MAX])
        writer.writerow(["ell_max", L_MAX])
        writer.writerow(["p_max", P_MAX])
        writer.writerow(["family_a_configurations", a_count])
        writer.writerow(["distinct_family_a_values", len(a_values)])
        writer.writerow(["family_b_configurations", b_count])
        writer.writerow(["exact_ties", len(ties)])

    witness = Path("data/brief28_tie_witnesses.csv")
    with witness.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["q", "p", "ell", "p_prime", "value"])
        for (q, p), (ell, pp), value in ties:
            writer.writerow([q, p, ell, pp, str(value)])

    print(
        f"A={a_count} distinct_A={len(a_values)} B={b_count} "
        f"ties={len(ties)} range=q<={Q_MAX},ell<={L_MAX},p<={P_MAX}"
    )


if __name__ == "__main__":
    main()
