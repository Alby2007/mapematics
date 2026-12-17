"""The threshold atlas — exact-rational thresholds per FREEZE15_2.md.

Everything is Fraction arithmetic. No floats anywhere in threshold logic.
"""
import csv, json, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))

RATIOS = ["cp", "psi_ratio", "cyc_ratio", "subs_ratio", "orders_ratio",
          "z_ratio", "ab_ratio", "inv_ratio", "nsub_ratio"]
PROPERTIES = ["abelian", "cyclic", "nilpotent", "nil_class_le2", "supersolvable",
              "solvable", "metabelian", "elementary_abelian", "normal_sylow_min", "d_le2"]
HYPOTHESES = ["none", "odd_order", "even_order", "smallest_prime_2", "smallest_prime_3",
              "smallest_prime_5", "p_group", "nilpotent", "solvable", "supersolvable",
              "squarefree", "cubefree"]


def divisors(n):
    out = []
    for d in range(1, int(n**0.5) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def phi(d):
    result, x, p = d, d, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


def psi_cyclic(n):
    return sum(phi(d) * d for d in divisors(n))


def tau(n):
    return len(divisors(n))


def smallest_prime(n):
    if n < 2:
        return None
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if n % p == 0:
            return p
    return n  # n itself prime > 43 (orders here are small)


def is_prime(x):
    if x < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if x % p == 0:
            return x == p
    return True  # exponents in range are small


def squarefree(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if n % (p * p) == 0:
            return False
    return True


def cubefree(n):
    for p in (2, 3, 5, 7, 11, 13):
        if n % (p ** 3) == 0:
            return False
    return True


def boolval(v):
    if isinstance(v, bool):
        return v
    return str(v).strip().lower() == "true"


def enrich(row):
    """add exact-rational ratios + derived properties + hypothesis fields to a row dict.
    ints expected as ints already (assemble.py converts)."""
    n = row["order"]
    row["n"] = n
    sp = smallest_prime(n)
    row["_smallest_prime"] = sp
    row["_squarefree"] = squarefree(n)
    row["_cubefree"] = cubefree(n)
    t = tau(n)
    row["_tau"] = t
    psic = psi_cyclic(n)

    def rat(num, den):
        if num is None or den in (None, 0):
            return None
        return Fraction(num, den)

    row["cp"] = rat(row.get("k"), n)
    row["psi_ratio"] = rat(row.get("psi"), psic)
    row["cyc_ratio"] = rat(row.get("nr_cyclic_subgroups"), t)
    row["subs_ratio"] = rat(row.get("nr_subgroups"), t)
    row["orders_ratio"] = rat(row.get("nr_element_orders"), t)
    row["z_ratio"] = rat(row.get("z"), n)
    row["ab_ratio"] = rat(row.get("abelianization"), n)
    row["inv_ratio"] = rat(row.get("nr_involutions"), n - 1) if n > 1 else None
    row["nsub_ratio"] = rat(row.get("nr_normal_subgroups"), row.get("nr_subgroups"))
    # properties
    ab = boolval(row.get("abelian"))
    cyc = boolval(row.get("cyclic"))
    nilp = boolval(row.get("nilpotent"))
    solv = boolval(row.get("solvable"))
    ssol = boolval(row.get("supersolvable"))
    pg = boolval(row.get("p_group"))
    nc = row.get("nil_class")
    dl = row.get("derived_length")
    exp = row.get("exponent")
    dg = row.get("d_g")
    smin = row.get("sylow_min")
    props = {
        "abelian": ab,
        "cyclic": cyc,
        "nilpotent": nilp,
        "nil_class_le2": bool(nilp and nc is not None and nc <= 2),
        "supersolvable": ssol,
        "solvable": solv,
        "metabelian": bool(solv and dl is not None and dl <= 2),
        "elementary_abelian": bool(ab and pg and exp is not None and is_prime(exp)),
        "normal_sylow_min": bool(smin is not None and smin == 1),
        "d_le2": bool(dg is not None and dg <= 2),
    }
    row["_props"] = props
    # hypotheses
    hyps = {
        "none": True,
        "odd_order": n % 2 == 1,
        "even_order": n % 2 == 0,
        "smallest_prime_2": sp == 2,
        "smallest_prime_3": sp == 3,
        "smallest_prime_5": sp == 5,
        "p_group": pg,
        "nilpotent": nilp,
        "solvable": solv,
        "supersolvable": ssol,
        "squarefree": row["_squarefree"],
        "cubefree": row["_cubefree"],
    }
    row["_hyps"] = hyps
    return row


def build_triples(rows):
    """the frozen triple list with drop rules applied on training data"""
    triples = []
    for x in RATIOS:
        for p in PROPERTIES:
            for h in HYPOTHESES:
                in_h = [r for r in rows if r["_hyps"][h]]
                if not in_h:
                    continue
                if all(r["_props"][p] for r in in_h):
                    continue  # hypothesis-forced
                if not any(not r["_props"][p] for r in in_h):
                    continue
                triples.append({"x": x, "prop": p, "hyp": h})
    return triples


def compute_threshold(rows, triple):
    """exact c, extremal groups, coverage — over the given rows."""
    x, p, h = triple["x"], triple["prop"], triple["hyp"]
    neg = []  # satisfy H, fail P
    poscov = 0  # satisfy H and P — coverage counted after c known
    for r in rows:
        if not r["_hyps"][h]:
            continue
        v = r[x]
        if not r["_props"][p]:
            if v is not None:
                neg.append((v, r["order"], r["idx"]))
    if not neg:
        return None
    c = max(v for v, _, _ in neg)
    extremal = sorted({(o, i) for v, o, i in neg if v == c})
    for r in rows:
        if not r["_hyps"][h]:
            continue
        v = r[x]
        if r["_props"][p] and v is not None and v > c:
            poscov += 1
    return {"c": str(c), "c_num": c.numerator, "c_den": c.denominator,
            "extremal": extremal, "coverage": poscov, "n_neg": len(neg)}


def load_enriched(loader):
    rows = loader()
    return [enrich(dict(r)) for r in rows]


def main():
    from assemble import load_training
    rows = load_enriched(load_training)
    print(f"training rows enriched: {len(rows)}", flush=True)
    triples = build_triples(rows)
    print(f"triples after drop rules: {len(triples)} / 990", flush=True)
    with open("conjecture/atlas_triples.json", "w") as f:
        json.dump(triples, f)
    out = []
    for t in triples:
        res = compute_threshold(rows, t)
        if res is None:
            continue
        entry = dict(t)
        entry.update(res)
        out.append(entry)
    os.makedirs("data/threshold_atlas", exist_ok=True)
    with open("data/threshold_atlas/atlas_train.json", "w") as f:
        json.dump(out, f)
    print(f"thresholds computed: {len(out)}", flush=True)
    vac = sum(1 for e in out if e["coverage"] == 0)
    print(f"vacuous (coverage 0): {vac}", flush=True)


if __name__ == "__main__":
    main()
