#!/usr/bin/env python3
"""Exact upgraded arithmetic scans for the sharpness of Lemma 6'.

This is a scoping computation supporting docs/gt_lemma6_sharpness.md.  It is
not part of any proof.  The drop optimisation uses exact rational arithmetic
throughout: dynamic-programming weights are stored as unreduced numerator /
denominator pairs of Python integers and compared by integer
cross-multiplication.

Usage:
    python3 scripts/gt_lemma6_sharpness_exact.py --workers 8

The default work is:
  * exact drop optimisation for primes 5 <= q <= 100, q < r <= 300;
  * the abelian action-constraint table for the same pairs;
  * the extended vacuity scan for primes 5 <= q < r <= 1000.
"""

from __future__ import annotations

import argparse
import math
import multiprocessing as mp
import time
from fractions import Fraction
from math import gcd, lcm


def primes_upto(n: int) -> list[int]:
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i in range(n + 1) if sieve[i]]


PRIMES_1000 = primes_upto(1000)


def factorize_small(n: int) -> dict[int, int]:
    """Factor n exactly; intended for n at most about 10^6 in the vacuity scan."""
    out: dict[int, int] = {}
    for p in PRIMES_1000:
        if p * p > n:
            break
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def valid_index_factorization(f: dict[int, int], q: int, r: int) -> bool:
    """Composite with all prime factors in [q,r)."""
    return sum(f.values()) >= 2 and all(q <= p < r for p in f)


def multiplicative_order(a: int, m: int) -> int:
    x = 1
    for k in range(1, m + 1):
        x = (x * a) % m
        if x == 1:
            return k
    raise ValueError(f"no multiplicative order for {a} mod {m}")


def psi_prime_power(p: int, a: int) -> Fraction:
    return Fraction(p ** (2 * a + 1) + 1, p + 1)


def exact_drop_factor(f: dict[int, int]) -> Fraction:
    """Maximal cyclic divisor drop for shape f, attained at b=j."""
    out = Fraction(1)
    for ell, j in f.items():
        out *= Fraction(ell**j) / psi_prime_power(ell, j)
    return out


def raw_g(ell: int, j: int) -> tuple[int, int]:
    """ell^j / psiC(ell^j), as an unreduced exact numerator/denominator pair."""
    return (ell**j * (ell + 1), ell ** (2 * j + 1) + 1)


def raw_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] * y[0], x[1] * y[1])


def raw_gt(x: tuple[int, int], y: tuple[int, int]) -> bool:
    return x[0] * y[1] > y[0] * x[1]


def scan_first_valid(q: int, r: int, kcap: int = 20000):
    """First valid composite in increasing integer order in the original scan."""
    for k in range(2, kcap + 1, 2):
        t = k * r + 1
        f = factorize_small(t)
        if valid_index_factorization(f, q, r):
            return t, f
    return None


def exact_drop_dp(pair: tuple[int, int]):
    """Exact finite dynamic program for the maximal realisable drop.

    Exponent vectors are capped at ord_r(ell).  The reduction proving that this
    finite cap suffices is documented in docs/gt_lemma6_sharpness.md.  The DP
    tracks whether the total number of prime factors (with multiplicity) is
    zero, one, or at least two, so the final state is exactly compositeness.
    """
    q, r = pair
    primes = [p for p in PRIMES_1000 if q <= p < r]
    orders = {p: multiplicative_order(p, r) for p in primes}

    # dp[omega][residue] = (raw weight, exponent vector), omega capped at 2.
    dp: list[list[tuple[tuple[int, int], tuple[tuple[int, int], ...]] | None]] = [
        [None] * r for _ in range(3)
    ]
    dp[0][1] = ((1, 1), ())

    for ell in primes:
        order = orders[ell]
        weights = [(1, 1)] + [raw_g(ell, j) for j in range(1, order + 1)]
        powers = [1] * (order + 1)
        for j in range(1, order + 1):
            powers[j] = (powers[j - 1] * ell) % r

        ndp: list[list[tuple[tuple[int, int], tuple[tuple[int, int], ...]] | None]] = [
            [None] * r for _ in range(3)
        ]
        for omega in range(3):
            for residue in range(r):
                current = dp[omega][residue]
                if current is None:
                    continue
                w0, vector0 = current

                # exponent zero: carry the state forward unchanged
                old = ndp[omega][residue]
                if old is None or raw_gt(w0, old[0]):
                    ndp[omega][residue] = (w0, vector0)

                for j in range(1, order + 1):
                    omega2 = min(2, omega + j)
                    residue2 = (residue * powers[j]) % r
                    w2 = raw_mul(w0, weights[j])
                    old = ndp[omega2][residue2]
                    if old is None or raw_gt(w2, old[0]):
                        ndp[omega2][residue2] = (w2, vector0 + ((ell, j),))
        dp = ndp

    final = dp[2][1]
    if final is None:
        raise AssertionError(f"DP found no valid composite for q={q}, r={r}")
    raw, vector = final
    drop = Fraction(raw[0], raw[1])
    factorization: dict[int, int] = {}
    for ell, j in vector:
        factorization[ell] = factorization.get(ell, 0) + j
    t = 1
    for ell, j in factorization.items():
        t *= ell**j

    # Independent exact check of the factorization, congruence, compositeness,
    # factor range, and drop value of the DP witness.
    assert factorization and valid_index_factorization(factorization, q, r)
    assert t % r == 1
    assert exact_drop_factor(factorization) == drop

    uniform = Fraction((q + 1) ** 2, q**4)
    first = scan_first_valid(q, r)

    # The abelian action obstruction for the target centralizer-index shape:
    # necessary: every positive exponent is at least ord_r(ell);
    # sufficient by elementary abelian construction: every positive exponent is
    # a multiple of ord_r(ell).  The intermediate cases are open in the brief.
    action_rows = []
    for ell, j in sorted(factorization.items()):
        order = orders[ell]
        action_rows.append(
            {
                "ell": ell,
                "exponent": j,
                "order": order,
                "necessary_pass": j >= order,
                "multiple": (j % order == 0),
                "lower_prime_power": ell**order,
            }
        )

    min_action = min(((ell, orders[ell], ell ** orders[ell]) for ell in primes), key=lambda z: z[2])
    return {
        "q": q,
        "r": r,
        "drop": drop,
        "ratio": drop / uniform,
        "uniform": uniform,
        "t": t,
        "factorization": factorization,
        "vector": vector,
        "first": first,
        "first_equals_best": bool(first and first[0] == t),
        "orders": orders,
        "min_action_prime": min_action[0],
        "min_action_order": min_action[1],
        "min_action_order_of_M": min_action[2],
        "action_rows": action_rows,
        "action_necessary_pass": all(row["necessary_pass"] for row in action_rows),
        "action_multiple_pass": all(row["multiple"] for row in action_rows),
    }


def is_prime_exact(n: int) -> bool:
    """Deterministic primality test below 2^64; conservatively false above it.

    The coverage cross-tabulation must never overstate SmallGroups coverage.
    Since the very large quotients occurring in this scan are not needed for
    the small documented examples, numbers at least 2^64 are treated as
    non-prime here rather than relying on a probabilistic test.
    """
    if n < 2:
        return False
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    if n >= 2**64:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def smallgroups_conservative_cover(n: int) -> tuple[bool, str]:
    """Coverage by the opened GAP SmallGrp 1.1 overview, conservatively coded.

    This implements the explicit families relevant to odd orders.  It is not a
    replacement for SmallGroupsAvailable, especially because GAP is absent here.
    """
    if n <= 2000 and n != 1024:
        return True, "order at most 2000 except 1024"
    f = factorize_small(n)
    omega = sum(f.values())
    distinct = len(f)
    exponents = sorted(f.values())
    if omega <= 3:
        return True, "order factorises into at most 3 primes"
    if all(e == 1 for e in f.values()):
        return True, "squarefree order"
    if all(e <= 2 for e in f.values()) and n <= 50000:
        return True, "cubefree order at most 50000"
    if distinct == 1:
        p, e = next(iter(f.items()))
        if e <= 6:
            return True, "prime power p^n, n<=6"
        if e == 7 and p in (3, 5, 7, 11):
            return True, "p^7 for p in {3,5,7,11}"
    # q^n * p with q^n dividing 3^6, 5^5, or 7^4, p != q.  Brute-force the
    # finite possibilities rather than attempting a clever factorization test.
    for base, maxe in ((3, 6), (5, 5), (7, 4)):
        for e in range(1, maxe + 1):
            qn = base**e
            if n % qn == 0:
                p = n // qn
                if p != base and is_prime_exact(p):
                    return True, "q^n*p library family"
    return False, "not in the conservatively coded coverage"


def vacuity_scan(bound: int = 1000):
    primes = [p for p in PRIMES_1000 if 5 <= p <= bound]
    rows = []
    total = 0
    for qi, q in enumerate(primes):
        for r in primes[qi + 1 :]:
            if r > bound:
                continue
            total += 1
            hit = None
            # k even makes t odd; t < qr is exactly k < q - 1/r, so k < q.
            for k in range(2, q, 2):
                t = k * r + 1
                if t >= q * r:
                    break
                f = factorize_small(t)
                if valid_index_factorization(f, q, r):
                    hit = (t, f)
                    break
            if hit is not None:
                n, f = hit
                lower = r * lcm(n, q * q)
                covered, cover_reason = smallgroups_conservative_cover(lower)
                rows.append(
                    {
                        "q": q,
                        "r": r,
                        "n": n,
                        "factorization": f,
                        "lower": lower,
                        "covered": covered,
                        "cover_reason": cover_reason,
                    }
                )
    return {"total": total, "rows": rows, "vacuous": total - len(rows)}

def fmt_frac(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def fmt_float(x: Fraction) -> str:
    return f"{float(x):.8g}"


def fmt_factorization(f: dict[int, int]) -> str:
    return "*".join(f"{p}^{j}" if j != 1 else str(p) for p, j in sorted(f.items()))


def run_drop(qmax: int, rmax: int, workers: int):
    qlist = [p for p in primes_upto(qmax) if p >= 5]
    rlist = [p for p in primes_upto(rmax) if p >= 7]
    pairs = [(q, r) for q in qlist for r in rlist if r > q]
    start = time.time()
    if workers == 1:
        rows = [exact_drop_dp(pair) for pair in pairs]
    else:
        with mp.Pool(workers) as pool:
            rows = pool.map(exact_drop_dp, pairs, chunksize=4)
    elapsed = time.time() - start
    rows.sort(key=lambda x: (x["q"], x["r"]))
    return rows, elapsed, len(pairs)


def print_drop_report(rows, elapsed: float, total_pairs: int, qmax: int, rmax: int):
    print("=== exact drop optimisation ===")
    print(f"range: primes 5 <= q <= {qmax}, q < r <= {rmax}; pairs {total_pairs}")
    print(f"runtime_seconds {elapsed:.3f}")
    first_known = [x for x in rows if x["first"] is not None]
    first_same = sum(1 for x in first_known if x["first_equals_best"])
    print(f"first valid found in original k-scan: {len(first_known)}; best equals first in {first_same}")
    exceptions = [x for x in first_known if not x["first_equals_best"]]
    print("best differs from first at:")
    for x in exceptions:
        print(
            f"  q={x['q']} r={x['r']} first={x['first'][0]} best_t={x['t']} "
            f"best_factors={fmt_factorization(x['factorization'])}"
        )
    ratios = sorted(((x["ratio"], x) for x in rows), key=lambda z: z[0])
    print("highest realisable/uniform drop ratios (least arithmetic improvement):")
    for ratio, x in ratios[-12:]:
        print(
            f"  q={x['q']} r={x['r']} ratio={fmt_float(ratio)} exact_ratio={fmt_frac(ratio)} "
            f"t={x['t']} factors={fmt_factorization(x['factorization'])} drop={fmt_frac(x['drop'])}"
        )
    print("lowest realisable/uniform drop ratios (greatest arithmetic improvement):")
    for ratio, x in ratios[:12]:
        print(
            f"  q={x['q']} r={x['r']} ratio={fmt_float(ratio)} "
            f"t_digits={len(str(x['t']))} factors={fmt_factorization(x['factorization'])}"
        )
    thresholds = [Fraction(9, 10), Fraction(1, 2), Fraction(1, 10), Fraction(1, 100)]
    print("ratio distribution:")
    for threshold in thresholds:
        count = sum(1 for x in rows if x["ratio"] >= threshold)
        print(f"  ratio >= {threshold}: {count} of {len(rows)}")
    print("sample pairs:")
    wanted = {(5, 17), (5, 29), (7, 13), (5, 7), (7, 19), (5, 47), (5, 277), (11, 13), (97, 101)}
    for x in rows:
        if (x["q"], x["r"]) in wanted:
            firstdesc = "none-in-kcap" if x["first"] is None else str(x["first"][0])
            print(
                f"  q={x['q']} r={x['r']} best_t={x['t']} factors={fmt_factorization(x['factorization'])} "
                f"drop={fmt_frac(x['drop'])} ratio={fmt_float(x['ratio'])} first={firstdesc}"
            )
    print()

def print_action_report(rows):
    print("=== abelian action-constraint computation ===")
    print("same pair range as the exact drop scan")
    necpass = sum(1 for x in rows if x["action_necessary_pass"])
    multpass = sum(1 for x in rows if x["action_multiple_pass"])
    print(f"best-drop index passes the necessary exponent lower bound: {necpass} of {len(rows)}")
    print(f"best-drop index has every exponent a multiple of the corresponding order: {multpass} of {len(rows)}")
    print("sample pairs:")
    wanted = {(5, 17), (5, 19), (5, 31), (5, 47), (7, 19), (5, 277), (11, 13)}
    for x in rows:
        if (x["q"], x["r"]) in wanted:
            orderdesc = ",".join(f"{p}:{o}" for p, o in sorted(x["orders"].items()))
            shapedesc = ",".join(
                f"{a['ell']}^{a['exponent']}/ord{a['order']}" for a in x["action_rows"]
            )
            print(
                f"  q={x['q']} r={x['r']} orders({orderdesc}) "
                f"minM={x['min_action_order_of_M']} at ell={x['min_action_prime']} "
                f"shape({shapedesc}) necessary={x['action_necessary_pass']} multiple={x['action_multiple_pass']}"
            )
    print("smallest minimum-action orders in the scan:")
    for x in sorted(rows, key=lambda z: (z["min_action_order_of_M"].bit_length(), z["min_action_order_of_M"]))[:12]:
        print(
            f"  q={x['q']} r={x['r']} minM={x['min_action_order_of_M']} "
            f"ell={x['min_action_prime']} ord={x['min_action_order']}"
        )
    print()


def action_tau_index_scan():
    """Scan every tau-regime index for the abelian exponent obstruction."""
    total_pairs = 0
    nonvacuous_pairs = 0
    total_indices = 0
    compatible_indices = 0
    multiple_indices = 0
    compatible_pairs = []
    for q in [p for p in PRIMES_1000 if 5 <= p <= 100]:
        for r in [p for p in PRIMES_1000 if q < p <= 300]:
            total_pairs += 1
            compatible_here = []
            any_hit = False
            for k in range(2, q, 2):
                t = k * r + 1
                f = factorize_small(t)
                if not valid_index_factorization(f, q, r):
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
    return {
        "total_pairs": total_pairs,
        "nonvacuous_pairs": nonvacuous_pairs,
        "total_indices": total_indices,
        "compatible_indices": compatible_indices,
        "multiple_indices": multiple_indices,
        "compatible_pairs": compatible_pairs,
    }


def print_action_tau_index_report():
    x = action_tau_index_scan()
    print("=== all tau-regime indices versus the abelian action obstruction ===")
    print("range: primes 5 <= q <= 100, q < r <= 300")
    print(f"pairs: {x['total_pairs']}; arithmetically non-vacuous pairs: {x['nonvacuous_pairs']}")
    print(f"valid tau-regime indices total: {x['total_indices']}")
    print(f"indices passing the abelian necessary exponent bound: {x['compatible_indices']}")
    print(f"indices with all exponents multiples of the orders: {x['multiple_indices']}")
    print(f"pairs with any compatible index: {len(x['compatible_pairs'])}")
    for q, r, rows in x["compatible_pairs"]:
        print(f"compatible pair q={q} r={r}:")
        for t, f, detail in rows:
            print(f"  n={t} factors={fmt_factorization(f)} exponent/order rows={detail}")
    print()


def print_vacuity_report(vac, elapsed: float, bound: int):
    rows = vac["rows"]
    print("=== extended vacuity scan ===")
    print(f"range: primes 5 <= q < r <= {bound}; pairs {vac['total']}")
    print(f"runtime_seconds {elapsed:.3f}")
    print(f"non-vacuous pairs {len(rows)}; arithmetically vacuous pairs {vac['vacuous']}")
    orig = [x for x in rows if x["q"] <= 100 and x["r"] <= 300]
    orig_total = len([1 for q in primes_upto(100) if q >= 5 for r in primes_upto(300) if r >= 7 and r > q])
    print(f"within original range: non-vacuous {len(orig)} of {orig_total}; vacuous {orig_total-len(orig)}")
    covered = [x for x in rows if x["covered"]]
    print(f"lower-order bound in conservatively coded SmallGroups coverage: {len(covered)} of {len(rows)} non-vacuous")
    le2000 = [x for x in rows if x["lower"] <= 2000 and x["lower"] != 1024]
    print(f"lower-order bound <=2000 (except 1024): {len(le2000)}")
    print("smallest forced-order lower bounds:")
    for x in sorted(rows, key=lambda z: z["lower"])[:20]:
        print(
            f"  q={x['q']} r={x['r']} n_r={x['n']} factors={fmt_factorization(x['factorization'])} "
            f"forced|G|>={x['lower']} coverage={'yes' if x['covered'] else 'no'} ({x['cover_reason']})"
        )
    print("coverage by reason among non-vacuous pairs:")
    counts: dict[str, int] = {}
    for x in rows:
        counts[x["cover_reason"]] = counts.get(x["cover_reason"], 0) + 1
    for reason, count in sorted(counts.items(), key=lambda z: (-z[1], z[0])):
        print(f"  {reason}: {count}")
    print()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=max(1, min(8, mp.cpu_count() - 1)))
    parser.add_argument("--drop-qmax", type=int, default=100)
    parser.add_argument("--drop-rmax", type=int, default=300)
    parser.add_argument("--vacuity-bound", type=int, default=1000)
    parser.add_argument("--skip-drop", action="store_true")
    parser.add_argument("--skip-vacuity", action="store_true")
    args = parser.parse_args()

    if not args.skip_drop:
        rows, elapsed, total_pairs = run_drop(args.drop_qmax, args.drop_rmax, args.workers)
        print_drop_report(rows, elapsed, total_pairs, args.drop_qmax, args.drop_rmax)
        print_action_report(rows)
    print_action_tau_index_report()
    if not args.skip_vacuity:
        start = time.time()
        vac = vacuity_scan(args.vacuity_bound)
        elapsed = time.time() - start
        print_vacuity_report(vac, elapsed, args.vacuity_bound)


if __name__ == "__main__":
    main()
