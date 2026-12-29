#!/usr/bin/env python3
"""Exact second-family witness search for gt-brief-11.

No output files are written. The primality test is the deterministic
Miller-Rabin base set for n < 2^64:
[2, 325, 9375, 28178, 450775, 9780504, 1795265022].
"""

import argparse
import math
import os
import platform
import sys
import time
from fractions import Fraction

MR_U64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime_u64(n: int) -> bool:
    """Deterministic primality test for 0 <= n < 2^64."""
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a0 in MR_U64_BASES:
        a = a0 % n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n: int) -> int:
    if n < 2:
        return 2
    x = n + 1
    if x == 2:
        return 2
    if x % 2 == 0:
        x += 1
    while not is_prime_u64(x):
        x += 2
    return x


def primes_upto(n: int):
    """Yield primes <= n by an odd-only Eratosthenes sieve."""
    if n >= 2:
        yield 2
    size = n // 2 + 1
    sieve = bytearray(b"\x01") * size
    if size:
        sieve[0] = 0
    r = math.isqrt(n)
    for i in range(1, (r + 1) // 2 + 1):
        if sieve[i]:
            p = 2 * i + 1
            start = (p * p) // 2
            block_len = (size - start + p - 1) // p
            sieve[start::p] = b"\x00" * block_len
    for i in range(1, size):
        if sieve[i]:
            yield 2 * i + 1


def tau_exact(q: int) -> Fraction:
    """Closed form proved by tau_eq_closed in GeneralQ/TauArithmetic.lean."""
    return Fraction(
        4 * q**4 + 11 * q**3 + 22 * q**2 + 19 * q + 6,
        2 * q**4 * (q * q + 3 * q + 3),
    )


def sg_config_value_exact(ell: int, p: int) -> Fraction:
    """Formula of sgConfigValue in GeneralQ/Main.lean for primes ell,p."""
    u = Fraction(p, p * p - p + 1)
    return (1 - u) / Fraction(ell * ell - ell + 1, 1) + u


def certify_witness(q: int, ell: int, p: int, constant: int,
                    require_q_prime: bool = True) -> dict:
    """Check every side condition and the exact rational comparison."""
    checks = {
        "q_prime": is_prime_u64(q) if require_q_prime else None,
        "ell_prime": is_prime_u64(ell),
        "p_prime": is_prime_u64(p),
        "ell_gt_q": ell > q,
        "ell_divides_p_minus_1": (p - 1) % ell == 0,
        "size_bound": constant * p <= q * q,
    }
    value = sg_config_value_exact(ell, p)
    tau = tau_exact(q)
    checks["value_gt_tau"] = value > tau
    ok = all(v for v in checks.values() if v is not None)
    return {
        "ok": ok,
        "checks": checks,
        "value": value,
        "tau": tau,
        "value_minus_tau": value - tau,
    }


def find_first_witness(q: int, constant: int, max_ell_tries: int):
    """Natural search: ell=nextprime(q), then p=2*j*ell+1."""
    plimit = (q * q) // constant
    ell = next_prime(q)
    ell_tries = 0
    candidate_tests = 0
    while 2 * ell + 1 <= plimit and ell_tries < max_ell_tries:
        ell_tries += 1
        max_j = (plimit - 1) // (2 * ell)
        for j in range(1, max_j + 1):
            p = 2 * j * ell + 1
            candidate_tests += 1
            if is_prime_u64(p):
                cert = certify_witness(q, ell, p, constant)
                return {
                    "q": q,
                    "ell": ell,
                    "j": j,
                    "p": p,
                    "ell_tries": ell_tries,
                    "candidate_tests_for_q": candidate_tests,
                    "certificate": cert,
                }
        ell = next_prime(ell)
    return None


def frac_float(x: Fraction) -> float:
    return x.numerator / x.denominator


def scan_range(limit: int, constant: int, min_q: int, max_ell_tries: int):
    started = time.time()
    count = 0
    failures = []
    worst_j = None
    worst_ell_tries = None
    total_candidate_tests = 0
    total_certified = 0
    last = None
    for q in primes_upto(limit):
        if q < min_q:
            continue
        count += 1
        row = find_first_witness(q, constant, max_ell_tries)
        if row is None:
            failures.append(q)
            continue
        total_candidate_tests += row["candidate_tests_for_q"]
        if row["certificate"]["ok"]:
            total_certified += 1
        else:
            failures.append(q)
        last = row
        if worst_j is None or row["j"] > worst_j["j"]:
            worst_j = row
        if worst_ell_tries is None or row["ell_tries"] > worst_ell_tries["ell_tries"]:
            worst_ell_tries = row
    return {
        "limit": limit,
        "constant": constant,
        "min_q": min_q,
        "prime_q_count": count,
        "certified_count": total_certified,
        "failure_count": len(failures),
        "failures": failures,
        "worst_j": worst_j,
        "worst_ell_tries": worst_ell_tries,
        "last": last,
        "total_candidate_primality_tests": total_candidate_tests,
        "runtime_seconds": time.time() - started,
    }


def compact_row(row):
    if row is None:
        return "none"
    return (
        f"q={row['q']} ell={row['ell']} j={row['j']} p={row['p']} "
        f"ell_tries={row['ell_tries']} exact_ok={row['certificate']['ok']}"
    )


def print_range_report(report):
    print("range report")
    print(f"  primes q with {report['min_q']} <= q <= {report['limit']}: {report['prime_q_count']}")
    print(f"  exact-certified witnesses: {report['certified_count']}")
    print(f"  failures: {report['failure_count']} {report['failures'][:20]}")
    print(f"  worst j: {compact_row(report['worst_j'])}")
    print(f"  most ell tries: {compact_row(report['worst_ell_tries'])}")
    print(f"  last q: {compact_row(report['last'])}")
    print(f"  candidate primality tests: {report['total_candidate_primality_tests']}")
    print(f"  runtime_seconds: {report['runtime_seconds']:.3f}")


def near_sixth_witness(q: int, constant: int, ell_count: int, j_window: int):
    """Find a large-ell witness close to p=q^2/6, with j=1.

    Starting near ell=q^2/12 makes p=2*ell+1 start near q^2/6.  This is the
    scale of the reviewer's five demonstrations.  The scan advances through at
    most ell_count primes ell; j_window is retained in the command-line interface
    for compatibility but is not used by this j=1 reconstruction.
    """
    del j_window
    qq = q * q
    start = ((qq // 6) - 1) // 2
    ell = next_prime(start)
    tested = 0
    best = None
    for ell_index in range(1, ell_count + 1):
        p = 2 * ell + 1
        if constant * p <= qq:
            tested += 1
            if is_prime_u64(p):
                best = {
                    "q": q,
                    "ell": ell,
                    "ell_index": ell_index,
                    "j": 1,
                    "p": p,
                    "dist": abs(6 * p - qq),
                }
                break
        ell = next_prime(ell)
    if best is not None:
        best["certificate"] = certify_witness(
            q, best["ell"], best["p"], constant, require_q_prime=False
        )
        best["scan"] = {
            "ell_count": ell_count,
            "j_window": 1,
            "tested": tested,
        }
    return best


def print_reviewer_points(constant: int, ell_count: int, j_window: int):
    print("reviewer five-point reproduction/correction")
    print("  near-sixth scan is deterministic but bounded; q=1000000 is composite,")
    print("  so its row is formal algebra, not an instance of the prime-q theorem.")
    for q in (101, 1009, 10007, 100003, 1000000):
        first = find_first_witness(q, constant, max_ell_tries=1000)
        near = near_sixth_witness(q, constant, ell_count, j_window)
        cert = near["certificate"]
        scaled = cert["value"] * (q * q)
        tau_scaled = cert["tau"] * (q * q)
        ratio = Fraction(near["p"], q * q)
        print(
            f"  q={q}: first=({first['ell']},{first['p']},j={first['j']}); "
            f"near-sixth=(ell={near['ell']},p={near['p']},j={near['j']})"
        )
        print(
            f"    p/q^2={frac_float(ratio):.12f}; "
            f"value*q^2={frac_float(scaled):.12f}; "
            f"tau*q^2={frac_float(tau_scaled):.12f}; "
            f"q_prime={is_prime_u64(q)}; exact_ok={cert['ok']}; "
            f"distance |6p-q^2|={near['dist']}"
        )


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=10**7,
                    help="upper bound for prime q in the range scan")
    ap.add_argument("--min-q", type=int, default=13)
    ap.add_argument("--constant", type=int, default=2,
                    help="C in the integer size constraint C*p <= q^2")
    ap.add_argument("--max-ell-tries", type=int, default=1000)
    ap.add_argument("--reviewer-points", action="store_true")
    ap.add_argument("--reviewer-ell-count", type=int, default=100)
    ap.add_argument("--reviewer-j-window", type=int, default=64)
    ap.add_argument("--no-range", action="store_true")
    args = ap.parse_args(argv)

    print("gt_tau_witness exact search")
    print(f"  python: {sys.version.split()[0]}")
    print(f"  platform: {platform.platform()}")
    print(f"  processor: {os.environ.get('PROCESSOR_IDENTIFIER', platform.processor())}")
    print(f"  cpus: {os.cpu_count()}")
    print(f"  constant C: {args.constant}; size constraint C*p <= q^2")
    print("  primality: deterministic Miller-Rabin for n < 2^64")

    if not args.no_range:
        report = scan_range(args.limit, args.constant, args.min_q, args.max_ell_tries)
        print_range_report(report)
    if args.reviewer_points:
        print_reviewer_points(args.constant, args.reviewer_ell_count,
                              args.reviewer_j_window)


if __name__ == "__main__":
    main()
