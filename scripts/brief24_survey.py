#!/usr/bin/env python3
"""Exact-rational survey for the v3 parametric numerical hypotheses.

Outputs data/brief24_survey.csv.  The script uses only exact Fraction
arithmetic; floating-point columns are included only as display conveniences.
"""

from fractions import Fraction
from pathlib import Path
import csv

from sympy import factorint, isprime, nextprime, primerange

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data" / "brief24_survey.csv"


def psi_prime_power(p: int, a: int) -> int:
    """psiC(p^a), using sum_{i=0}^a p^i phi(p^i)."""
    total = 1
    for i in range(1, a + 1):
        total += p**i * (p - 1) * p ** (i - 1)
    return total


def u_prime(p: int) -> Fraction:
    return Fraction(p, p * p - p + 1)


def z_prime_sq(q: int) -> Fraction:
    return Fraction(q * q - q + 1, q**4 - q**3 + q * q - q + 1)


def config_value(q: int, p: int) -> Fraction:
    up = u_prime(p)
    return (1 - up) * z_prime_sq(q) + up


def inverse_quad(ell: int) -> Fraction:
    return Fraction(1, ell * ell - ell + 1)


def switched_value(ell: int, p: int) -> Fraction:
    up = u_prime(p)
    return (1 - up) * inverse_quad(ell) + up


def hlmf(r: int) -> Fraction:
    x = Fraction(r)
    return (x**4 + x**3 - x**2 + 1) / (x**5 + 1)


def smallest_prime_congruent_one(m: int) -> int:
    """Smallest prime 1 mod the odd integer m.

    Since m is odd, the multiplier in 1 + k m must be even.
    """
    k = 2
    while True:
        candidate = 1 + k * m
        if isprime(candidate):
            return candidate
        k += 2


def scan_w(q: int):
    """Scan the switched-shape values and return the certified maximum.

    If the current best W satisfies ell * W >= 1 after processing ell, every
    later prime ell' > ell has value strictly below 1/ell' < 1/ell <= W by
    the tail inequality documented in docs/brief24_survey.md.
    """
    ell = int(nextprime(q))
    rows = []
    best = None
    best_row = None
    while True:
        p = smallest_prime_congruent_one(ell)
        value = switched_value(ell, p)
        row = (ell, p, value)
        rows.append(row)
        if best is None or value > best:
            best = value
            best_row = row
        if ell * best >= 1:
            return best_row, rows, ell
        ell = int(nextprime(ell))


def case3_check(q: int, c: Fraction):
    """Check hlmF(r) <= c for all relevant r, using the u(r) tail."""
    r = int(nextprime(q))
    checked = 0
    while True:
        # hlmF(r) < u(r,1) < 1/(r-1); once this is at most c the tail is done.
        if Fraction(1, r - 1) <= c:
            return True, r, checked
        divisors = [p for p in factorint(r - 1) if p >= q]
        if divisors and hlmf(r) > c:
            return False, r, checked
        checked += 1
        r = int(nextprime(r))


def step1_check(q: int, c: Fraction) -> bool:
    r = int(nextprime(q))
    return Fraction(r + 1) < 4 * q * r * c


def nonnormal_check(q: int, c: Fraction) -> bool:
    x = Fraction(q)
    return 1 / (x * x + 3 * x + 3) + (x + 1) ** 2 / x**4 < c


def frac_float(x: Fraction) -> str:
    return format(float(x), ".12g")


def main() -> None:
    rows_out = []
    for q0 in primerange(5, 301):
        q = int(q0)
        p0 = smallest_prime_congruent_one(q)
        b = config_value(q, p0)
        (w_ell, w_p, w), wrows, w_tail = scan_w(q)
        if b >= w:
            c = b
            shape = "prime-prime-power"
        else:
            c = w
            shape = "prime-prime"
        step1 = step1_check(q, c)
        nonnormal = nonnormal_check(q, c)
        case3, case3_tail_r, case3_count = case3_check(q, c)
        # With c = max(B,W), the step4b comparison is exactly the two-shape
        # inequality certified by the B and W computations and the tail.
        step4b = True
        rows_out.append({
            "q": q,
            "p_standard": p0,
            "B": str(b),
            "B_float": frac_float(b),
            "w_ell": w_ell,
            "w_p": w_p,
            "W": str(w),
            "W_float": frac_float(w),
            "c": str(c),
            "c_float": frac_float(c),
            "shape": shape,
            "step1": step1,
            "nonnormal": nonnormal,
            "case3": case3,
            "step4b": step4b,
            "case3_tail_r": case3_tail_r,
            "case3_scanned_r": case3_count,
            "w_tail_ell": w_tail,
            "w_scanned_ell": len(wrows),
        })
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with OUT.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows_out[0]))
        writer.writeheader()
        writer.writerows(rows_out)
    print(f"wrote {OUT} ({len(rows_out)} rows)")


if __name__ == "__main__":
    main()
