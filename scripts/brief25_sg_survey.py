#!/usr/bin/env python3
"""Survey the SGCondition prime alternatives up to a large bound.

Uses exact integer arithmetic and a sieve.  The report is empirical only for
the stated finite range; no general Sophie Germain interval claim is made.
"""

from pathlib import Path

BOUND = 1_000_000


def sieve(n: int) -> list[bool]:
    prime = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        prime[0] = 0
    if n >= 1:
        prime[1] = 0
    p = 2
    while p * p <= n:
        if prime[p]:
            start = p * p
            prime[start:n + 1:p] = b"\x00" * (((n - start) // p) + 1)
        p += 1
    return list(prime)


def main() -> None:
    prime = sieve(4 * BOUND + 2)
    primes = [n for n in range(5, BOUND + 1) if prime[n]]
    rows = []
    failures = []
    interval_rows = []
    counts = {"2q+1": 0, "4q+1": 0, "interval": 0}
    for q in primes:
        if prime[2 * q + 1]:
            rows.append((q, "2q+1", 2 * q + 1, ""))
            counts["2q+1"] += 1
        elif prime[4 * q + 1]:
            rows.append((q, "4q+1", 4 * q + 1, ""))
            counts["4q+1"] += 1
        else:
            witness = None
            for ell in range(q + 1, 2 * q):
                if prime[ell] and prime[2 * ell + 1]:
                    witness = ell
                    break
            if witness is None:
                failures.append(q)
                rows.append((q, "failure", "", ""))
            else:
                rows.append((q, "interval", witness, f"{witness / q:.12f}"))
                interval_rows.append((q, witness, witness / q))
                counts["interval"] += 1

    out = Path("data/brief25_sg_survey.csv")
    out.parent.mkdir(exist_ok=True)
    with out.open("w", encoding="utf-8") as f:
        f.write("q,case,witness,ell_over_q\n")
        for row in rows:
            f.write(",".join(map(str, row)) + "\n")

    maxrow = max(interval_rows, key=lambda x: x[2]) if interval_rows else None
    doc = Path("docs/brief25_sg_survey.md")
    doc.parent.mkdir(exist_ok=True)
    with doc.open("w", encoding="utf-8") as f:
        f.write("# Brief 25 SGCondition survey\n\n")
        f.write(f"Surveyed all {len(primes)} primes q with 5 <= q <= {BOUND}.\n\n")
        f.write("| case | count |\n|---|---:|\n")
        for key in ("2q+1", "4q+1", "interval"):
            f.write(f"| `{key}` | {counts[key]} |\n")
        f.write("\n")
        f.write(f"Failures in this range: {len(failures)}")
        if failures:
            f.write(": " + ", ".join(map(str, failures)))
        f.write(".\n\n")
        if maxrow is not None:
            f.write(
                "Largest ratio ell/q among cases using the interval witness: "
                f"{maxrow[2]:.12f}, at q = {maxrow[0]}, ell = {maxrow[1]}.\n"
            )
        f.write(
            "\nThe table is a finite computation only.  It does not prove or disprove "
            "any general statement about Sophie Germain primes in intervals.\n"
        )

    print(f"bound={BOUND} primes={len(primes)} failures={len(failures)}")
    print(counts)
    if maxrow is not None:
        print(f"max_interval_ratio={maxrow[2]:.12f} q={maxrow[0]} ell={maxrow[1]}")


if __name__ == "__main__":
    main()
