#!/usr/bin/env python3
"""Extremal-family transition survey for Brief 26.

The scan uses the proved finite-candidate rule.  All value comparisons are
exact integer cross-multiplications; no floating point is used for winners,
ties, or margins.
"""

from fractions import Fraction
import argparse
import csv
import math
import time
from collections import Counter


def sieve_primes(n):
    sieve = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    r = int(n ** 0.5)
    for p in range(2, r + 1):
        if sieve[p]:
            start = p * p
            sieve[start:n + 1:p] = b"\x00" * (((n - start) // p) + 1)
    return sieve, [x for x in range(2, n + 1) if sieve[x]]


def is_prime(n):
    """Deterministic Miller-Rabin for the range used in this survey."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Valid far beyond the values occurring here (in particular below
    # 341,550,071,728,321 already for the first seven bases).
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def prime_index(q):
    k = 1
    while not is_prime(2 * k * q + 1):
        k += 1
    return k


def value_A(q, p):
    z = q * q - q + 1
    w = q ** 4 - q ** 3 + q * q - q + 1
    dp = p * p - p + 1
    return (p - 1) * (p - 1) * z + p * w, dp * w


def value_B(ell, p):
    zl = ell * ell - ell + 1
    dp = p * p - p + 1
    return (p - 1) * (p - 1) + p * zl, dp * zl


def cmp_values(v1, v2):
    n1, d1 = v1
    n2, d2 = v2
    x = n1 * d2
    y = n2 * d1
    return (x > y) - (x < y)


def find_b_candidate(q, j, p_a):
    # q is odd, so primes above q are odd and may be scanned in steps of two.
    ell = q + 2
    while 2 * j * ell + 1 < p_a:
        if is_prime(ell):
            p = 2 * j * ell + 1
            if is_prime(p):
                return ell, p
        ell += 2
    return None


def scan_q(q):
    k = prime_index(q)
    p_a = 2 * k * q + 1
    av = value_A(q, p_a)
    candidates = [("A", 0, 0, p_a, av)]
    for j in range(1, k):
        hit = find_b_candidate(q, j, p_a)
        if hit is not None:
            ell, p = hit
            candidates.append(("B", j, ell, p, value_B(ell, p)))
    best = candidates[0]
    second = None
    ties = []
    for cand in candidates[1:]:
        cmp = cmp_values(cand[-1], best[-1])
        if cmp > 0:
            second = best
            best = cand
            ties = []
        elif cmp == 0:
            ties.append(cand)
        else:
            if second is None or cmp_values(cand[-1], second[-1]) > 0:
                second = cand
    if ties:
        exact_tie = True
        second = ties[0]
    else:
        exact_tie = False
    return {
        "q": q,
        "k": k,
        "p_a": p_a,
        "best": best,
        "second": second,
        "candidates": candidates,
        "exact_tie": exact_tie,
    }


def brute_force_value(q, p_a, av):
    """Independent finite brute force over all competing shape-B configurations."""
    best = av
    bestdesc = ("A", 0, 0, p_a)
    ell = q + 2
    # Already j = 1 is too large from this point onward.
    while 2 * ell + 1 < p_a:
        if is_prime(ell):
            j = 1
            while 2 * j * ell + 1 < p_a:
                p = 2 * j * ell + 1
                if is_prime(p):
                    bv = value_B(ell, p)
                    if cmp_values(bv, best) > 0:
                        best = bv
                        bestdesc = ("B", j, ell, p)
                    break
                j += 1
        ell += 2
    return best, bestdesc



def next_sg_prime(q):
    ell = q + 2
    while True:
        if is_prime(ell) and is_prime(2 * ell + 1):
            return ell
        ell += 2


def frac_less(f1, f2):
    return f1 < f2


def margin_fraction(bestval, secondval):
    nb, db = bestval
    ns, ds = secondval
    return Fraction(nb * ds - ns * db, nb * ds)


def survey(bound, brute_bound, csv_path):
    started = time.time()
    sieve, primes = sieve_primes(bound)
    qs = [p for p in primes if p >= 5]

    rows = []

    def add(row_type, key, q="", k="", winner="", j="", ell="", p="", detail=""):
        rows.append({
            "row_type": row_type, "key": key, "q": q, "k": k,
            "winner": winner, "j": j, "ell": ell, "p": p,
            "detail": detail,
        })

    kdist = Counter()
    winnerdist = Counter()
    a_index_ge2 = []
    b_j_ge2 = []
    ties = []
    min_margin = None
    min_margin_rec = None
    max_ratio = None
    max_ratio_rec = None
    max_ratio29 = None
    max_ratio29_rec = None
    mismatch_count = 0
    brute_checked = 0
    index_ge2_count = 0

    # Independent brute-force cross-check of the finite-candidate rule.
    for q in qs:
        if q >= brute_bound:
            break
        r = scan_q(q)
        brute, brutedesc = brute_force_value(q, r["p_a"], value_A(q, r["p_a"]))
        brute_checked += 1
        if cmp_values(brute, r["best"][-1]) != 0:
            mismatch_count += 1
            add("exception", "bruteforce_mismatch", q, r["k"], r["best"][0],
                r["best"][1], r["best"][2], r["best"][3],
                f"candidate={r['best'][:4]} brute={brutedesc}")

    for pos, q in enumerate(qs, 1):
        r = scan_q(q)
        k = r["k"]
        best = r["best"]
        second = r["second"]
        kdist[k] += 1
        winnerdist[best[0]] += 1
        if k >= 2:
            index_ge2_count += 1
            ell1 = next_sg_prime(q)
            den = k * q - 2 * (k * k - 1)
            if den > 0:
                ratio = Fraction(ell1, den)
                if max_ratio is None or ratio > max_ratio:
                    max_ratio = ratio
                    max_ratio_rec = (q, k, ell1, den, ratio)
                if q >= 29 and (max_ratio29 is None or ratio > max_ratio29):
                    max_ratio29 = ratio
                    max_ratio29_rec = (q, k, ell1, den, ratio)
        if best[0] == "A" and k >= 2:
            a_index_ge2.append(r)
            add("exception", "a_wins_index_ge2", q, k, "A", 0, 0, best[3],
                f"second={second[:4] if second else 'none'}")
        if best[0] == "B" and best[1] >= 2:
            b_j_ge2.append(r)
            add("exception", "b_j_ge2_winner", q, k, "B", best[1], best[2], best[3],
                f"second={second[:4] if second else 'none'}")
        if r["exact_tie"]:
            ties.append(r)
            add("exception", "exact_tie", q, k, best[0], best[1], best[2], best[3],
                f"second={second[:4] if second else 'none'}")
        elif second is not None:
            margin = margin_fraction(best[-1], second[-1])
            if min_margin is None or margin < min_margin:
                min_margin = margin
                min_margin_rec = (q, k, best[:4], second[:4], margin)

    add("summary", "bound", detail=str(bound))
    add("summary", "prime_count", detail=str(len(qs)))
    add("summary", "runtime_seconds", detail=f"{time.time() - started:.3f}")
    add("summary", "winner_distribution", detail=str(dict(sorted(winnerdist.items()))))
    add("summary", "k_distribution", detail=str(dict(sorted(kdist.items()))))
    add("summary", "k_max", detail=str(max(kdist)))
    add("summary", "index_ge2_count", detail=str(index_ge2_count))
    add("summary", "a_wins_index_ge2_count", detail=str(len(a_index_ge2)))
    add("summary", "b_j_ge2_winner_count", detail=str(len(b_j_ge2)))
    add("summary", "exact_tie_count", detail=str(len(ties)))
    add("summary", "bruteforce_bound", detail=str(brute_bound))
    add("summary", "bruteforce_checked", detail=str(brute_checked))
    add("summary", "bruteforce_mismatch_count", detail=str(mismatch_count))
    if min_margin_rec is not None:
        q, k, bdesc, sdesc, margin = min_margin_rec
        add("summary", "min_relative_margin", q, k, bdesc[0], bdesc[1], bdesc[2], bdesc[3],
            f"margin={margin} decimal={float(margin):.12g} second={sdesc}")
    if max_ratio_rec is not None:
        q, k, ell1, den, ratio = max_ratio_rec
        add("summary", "max_transition_ratio", q, k, "", 1, ell1, "",
            f"ell1/(kq-2(k^2-1))={ratio} decimal={float(ratio):.12g} denominator={den}")
    if max_ratio29_rec is not None:
        q, k, ell1, den, ratio = max_ratio29_rec
        add("summary", "max_transition_ratio_qge29", q, k, "", 1, ell1, "",
            f"ell1/(kq-2(k^2-1))={ratio} decimal={float(ratio):.12g} denominator={den}")

    with open(csv_path, "w", newline="", encoding="utf-8") as f:
        fieldnames = ["row_type", "key", "q", "k", "winner", "j", "ell", "p", "detail"]
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)

    return {
        "rows": rows,
        "kdist": kdist,
        "winnerdist": winnerdist,
        "a_index_ge2": a_index_ge2,
        "b_j_ge2": b_j_ge2,
        "ties": ties,
        "min_margin_rec": min_margin_rec,
        "max_ratio_rec": max_ratio_rec,
        "max_ratio29_rec": max_ratio29_rec,
        "brute_checked": brute_checked,
        "mismatch_count": mismatch_count,
        "prime_count": len(qs),
        "runtime": time.time() - started,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bound", type=int, default=10_000_000)
    ap.add_argument("--brute-bound", type=int, default=5000)
    ap.add_argument("--csv", default="data/brief26_transition.csv")
    args = ap.parse_args()
    result = survey(args.bound, args.brute_bound, args.csv)
    print(f"primes={result['prime_count']} runtime={result['runtime']:.3f}s")
    print(f"winner distribution={dict(sorted(result['winnerdist'].items()))}")
    print(f"k distribution={dict(sorted(result['kdist'].items()))}")
    print(f"A wins with k>=2: {len(result['a_index_ge2'])}")
    print(f"B winners with j>=2: {len(result['b_j_ge2'])}")
    print(f"exact ties: {len(result['ties'])}")
    print(f"brute force checked={result['brute_checked']} mismatches={result['mismatch_count']}")
    print(f"minimum margin record={result['min_margin_rec']}")
    print(f"maximum transition ratio record={result['max_ratio_rec']}")
    print(f"maximum transition ratio q>=29 record={result['max_ratio29_rec']}")


if __name__ == "__main__":
    main()
