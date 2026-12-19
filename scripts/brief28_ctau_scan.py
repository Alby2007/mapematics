#!/usr/bin/env python3
"""Scan exact `c(q)/tau(q)` ratios using the Brief 26 finite-candidate rule."""

import argparse
import csv
import time
from fractions import Fraction

from brief26_transition import sieve_primes, scan_q


def tau_fraction(q: int) -> Fraction:
    den = q * q + 3 * q + 3
    first = (Fraction(1, 1) + Fraction((q + 1) ** 2, 2 * q ** 3)) / den
    second = Fraction((q + 1) ** 2, q ** 4)
    return first + second


def scan(bound: int, summary_path: str, maxima_path: str) -> dict:
    started = time.time()
    _sieve, primes = sieve_primes(bound)
    qs = [q for q in primes if q >= 5]

    min_ratio = None
    min_rec = None
    max_ratio = None
    max_rec = None
    updates = []

    for q in qs:
        rec = scan_q(q)
        best = rec["best"]
        n, d = best[-1]
        c = Fraction(n, d)
        tau = tau_fraction(q)
        ratio = c / tau
        row = {
            "q": q,
            "k": rec["k"],
            "winner": best[0],
            "j": best[1],
            "ell": best[2],
            "p": best[3],
            "ratio": ratio,
        }
        if min_ratio is None or ratio < min_ratio:
            min_ratio = ratio
            min_rec = row
            updates.append({"kind": "min", **row})
        if max_ratio is None or ratio > max_ratio:
            max_ratio = ratio
            max_rec = row

    runtime = time.time() - started
    with open(maxima_path, "w", newline="", encoding="utf-8") as f:
        fieldnames = ["kind", "q", "k", "winner", "j", "ell", "p", "ratio"]
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        for row in updates:
            out = dict(row)
            out["ratio"] = str(out["ratio"])
            writer.writerow(out)

    rows = [
        {"metric": "bound", "value": str(bound), "q": "", "winner": "", "details": ""},
        {"metric": "prime_count", "value": str(len(qs)), "q": "", "winner": "", "details": ""},
        {"metric": "seconds", "value": f"{runtime:.6f}", "q": "", "winner": "", "details": ""},
    ]
    for name, rec, ratio in (("min_c_over_tau", min_rec, min_ratio),
                             ("max_c_over_tau", max_rec, max_ratio)):
        if rec is not None:
            rows.append({
                "metric": name,
                "value": str(ratio),
                "q": str(rec["q"]),
                "winner": rec["winner"],
                "details": (
                    f"k={rec['k']} j={rec['j']} ell={rec['ell']} p={rec['p']} "
                    f"decimal={float(ratio):.15g}"
                ),
            })
    with open(summary_path, "w", newline="", encoding="utf-8") as f:
        fieldnames = ["metric", "value", "q", "winner", "details"]
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)

    return {
        "prime_count": len(qs),
        "runtime": runtime,
        "min_ratio": min_ratio,
        "min_rec": min_rec,
        "max_ratio": max_ratio,
        "max_rec": max_rec,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bound", type=int, default=1_000_000)
    ap.add_argument("--summary", default="data/brief28_ctau_summary.csv")
    ap.add_argument("--updates", default="data/brief28_ctau_updates.csv")
    args = ap.parse_args()
    result = scan(args.bound, args.summary, args.updates)
    print(f"primes={result['prime_count']} runtime={result['runtime']:.3f}s")
    print(f"min c/tau={result['min_ratio']} at {result['min_rec']}")
    print(f"max c/tau={result['max_ratio']} at {result['max_rec']}")


if __name__ == "__main__":
    main()
