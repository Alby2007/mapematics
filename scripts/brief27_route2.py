#!/usr/bin/env python3
"""Frequency of the Phi_10-prime no-tie route at the best family-A prime.

For each prime q < 1,000,000 this computes k(q), factors Phi_10(q), and tests
whether it has a prime divisor P = 2 mod 3 not dividing k(q).  Since
p_A - 1 = 2 k q and P never divides 2q, this is exactly the condition in
`familyA_ne_familyB_of_phi10_prime`.
"""
import csv
import multiprocessing as mp
import time
from pathlib import Path

import sympy as sp

BOUND = 1_000_000


def prime_index(q: int) -> int:
    k = 1
    while not sp.isprime(2 * k * q + 1):
        k += 1
    return k


def row(q: int):
    k = prime_index(q)
    n = q**4 - q**3 + q**2 - q + 1
    fac = sp.factorint(n)
    witnesses = sorted(p for p in fac if p % 3 == 2 and k % p != 0)
    return {
        "q": q,
        "k": k,
        "applies": bool(witnesses),
        "witnesses": ";".join(map(str, witnesses)),
        "factorization": ";".join(f"{p}^{e}" if e != 1 else str(p) for p, e in sorted(fac.items())),
    }


def main():
    primes = list(sp.primerange(5, BOUND))
    t0 = time.time()
    with mp.Pool() as pool:
        rows = pool.map(row, primes, chunksize=16)
    elapsed = time.time() - t0

    applies = [r for r in rows if r["applies"]]
    failures = [r for r in rows if not r["applies"]]
    five_witness = [r for r in applies if "5" in r["witnesses"].split(";")]

    out = Path("data/brief27_route2.csv")
    out.parent.mkdir(exist_ok=True)
    with out.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["kind", "key", "value"])
        w.writerow(["summary", "bound", BOUND])
        w.writerow(["summary", "primes", len(rows)])
        w.writerow(["summary", "route2_applies", len(applies)])
        w.writerow(["summary", "route2_failures", len(failures)])
        w.writerow(["summary", "five_is_a_witness", len(five_witness)])
        w.writerow(["summary", "runtime_seconds", f"{elapsed:.3f}"])
        w.writerow(["failure", "count", len(failures)])
        for r in failures:
            w.writerow(["failure_q", r["q"], f"k={r['k']}; Phi10={r['factorization']}"])
        for r in applies[:20]:
            w.writerow(["example_q", r["q"], f"k={r['k']}; witnesses={r['witnesses']}"])

    detail = Path("data/brief27_route2_by_prime.csv")
    with detail.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["q", "k", "applies", "witnesses", "factorization"])
        w.writeheader()
        w.writerows(rows)

    print(f"bound={BOUND} primes={len(rows)} applies={len(applies)} failures={len(failures)}")
    print(f"five_witness={len(five_witness)} runtime={elapsed:.3f}s")
    if failures:
        print("first_failures=", [r["q"] for r in failures[:20]])


if __name__ == "__main__":
    main()
