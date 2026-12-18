#!/usr/bin/env python3
"""T4 survey for Math Atlas Brief 21.

For every odd-order, non-nilpotent group of order <= 2000 with smallest prime
divisor q and q^2 | n, check psi'(G) <= B(q) exactly, where
    B(q) = (1 - u) z + u,  u = p/(p^2 - p + 1),  z = psi(C_q)/psi(C_{q^2}),
and p is the smallest prime congruent to 1 mod q.

All arithmetic uses fractions.Fraction.  Structure descriptions for the
top groups come from GAP (separate step).
"""

import csv
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTDIR = ROOT / "data" / "verify_21"
OUTDIR.mkdir(parents=True, exist_ok=True)


def factorint(n):
    out = Counter()
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] += 1
    return out


def smallest_prime(n):
    return min(factorint(n)) if n > 1 else None


def is_prime(n):
    return n > 1 and len(factorint(n)) == 1 and factorint(n)[n] == 1


def psi_cyclic(n):
    """psi(C_n): multiplicative, psi(p^a) = (p^(2a+1) + 1)/(p + 1)."""
    out = 1
    for p, a in factorint(n).items():
        out *= (p ** (2 * a + 1) + 1) // (p + 1)
    return out


def smallest_prime_congruent_one(q):
    p = q + 1
    while True:
        if p % q == 1 and is_prime(p):
            return p
        p += 1


def bound_b(q):
    p = smallest_prime_congruent_one(q)
    u = Fraction(p, p * p - p + 1)
    z = Fraction(psi_cyclic(q), psi_cyclic(q * q))
    return (1 - u) * z + u, p, u, z


def parse_bool(x):
    return str(x).strip().lower() == "true"


def load_library():
    rows = {}
    for sub in ("train_raw", "test_raw", "ext_raw"):
        base = ROOT / "data" / "groups" / sub
        for path in sorted(base.glob("*.csv")):
            with path.open(newline="", encoding="utf-8") as f:
                for row in csv.DictReader(f):
                    rows[(int(row["order"]), int(row["idx"]))] = row
    return rows


def main():
    lib = load_library()
    in_scope = []
    for (n, idx), row in sorted(lib.items()):
        if n % 2 == 0 or n < 3:
            continue
        q = smallest_prime(n)
        if n % (q * q) != 0:
            continue
        if parse_bool(row["nilpotent"]):
            continue
        in_scope.append((n, idx, q, row))

    # bounds per q
    qs = sorted({q for _, _, q, _ in in_scope})
    bounds = {}
    for q in qs:
        B, p, u, z = bound_b(q)
        bounds[q] = {"B": B, "p": p, "u": u, "z": z}

    rows_out = []
    violations = []
    equality = []
    for n, idx, q, row in in_scope:
        psi = int(row["psi"])
        ratio = Fraction(psi, psi_cyclic(n))
        B = bounds[q]["B"]
        ok = ratio <= B
        iseq = ratio == B
        rec = {
            "order": n, "idx": idx, "q": q,
            "psi": psi, "psic": psi_cyclic(n),
            "psi_ratio": str(ratio),
            "psi_ratio_float": float(ratio),
            "bound": str(B),
            "bound_ok": ok,
            "is_equality": iseq,
        }
        rows_out.append(rec)
        if not ok:
            violations.append(rec)
        if iseq:
            equality.append(rec)

    # top five per q
    top = {}
    for q in qs:
        sub = [r for r in rows_out if r["q"] == q]
        sub.sort(key=lambda r: (-Fraction(r["psi_ratio"]), r["order"], r["idx"]))
        top[str(q)] = sub[:5]

    # write csv
    fields = ["order", "idx", "q", "psi", "psic", "psi_ratio", "bound",
              "bound_ok", "is_equality"]
    with open(OUTDIR / "t4_survey.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for r in rows_out:
            w.writerow({k: r[k] for k in fields})

    summary = {
        "groups_checked": len(rows_out),
        "q_values": qs,
        "bounds": {str(q): {"B": str(bounds[q]["B"]), "p": bounds[q]["p"],
                            "u": str(bounds[q]["u"]), "z": str(bounds[q]["z"]),
                            "B_float": float(bounds[q]["B"])} for q in qs},
        "violations_count": len(violations),
        "violations": [{k: r[k] for k in fields} for r in violations],
        "equality_count": len(equality),
        "equality_groups": [{k: r[k] for k in fields} for r in equality],
        "top5_per_q": {
            q: [{k: r[k] for k in ("order", "idx", "psi_ratio")} for r in sub]
            for q, sub in top.items()
        },
    }
    with open(OUTDIR / "t4_summary.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    # groups needing GAP structure descriptions: top5 per q plus equality groups
    need = set()
    for q, sub in top.items():
        for r in sub:
            need.add((r["order"], r["idx"]))
    for r in equality:
        need.add((r["order"], r["idx"]))
    with open(OUTDIR / "t4_describe_ids.csv", "w", newline="", encoding="utf-8") as f:
        for o, i in sorted(need):
            f.write(f"{o},{i}\n")

    print(f"groups checked: {len(rows_out)}")
    print(f"q values: {qs}")
    for q in qs:
        print(f"  q={q}: p={bounds[q]['p']}, B(q)={bounds[q]['B']} ~ {float(bounds[q]['B']):.6f}")
    print(f"violations: {len(violations)}")
    print(f"equality groups: {len(equality)}")
    for r in equality:
        print(f"  equality: order {r['order']} idx {r['idx']} q={r['q']} ratio {r['psi_ratio']}")
    print(f"ids to describe: {len(need)}")


if __name__ == "__main__":
    main()
