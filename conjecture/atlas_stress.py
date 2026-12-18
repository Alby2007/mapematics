"""Brief 16 stress-test engine (post-freeze implementation of FREEZE16.md).

Phases:
  --validate   constructor validation vs SmallGroups library ids + train-table invariants
  --lemmas     numeric verification of product lemmas L1-L6 on library groups
  --generate   write the global spec list (deduped across candidates)
  --run        execute GAP batches through WSL
  --evaluate   decision rules -> data/threshold_atlas/stress_v1.json
"""
import json, os, subprocess, sys, csv
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))

WREPO = r"C:\Users\alber\CascadeProjects\maths"
REPO = "/mnt/c/Users/alber/CascadeProjects/maths"
GAPDIR = f"{REPO}/conjecture/gap"
SPEC_DIR = os.path.join(WREPO, "conjecture", "gap", "stress_specs")
OUT_DIR = os.path.join(WREPO, "data", "threshold_atlas", "stress_raw")

ORDER_CAP = 32768
LAT_CAP = 8192

# ---------- frozen constants (must match FREEZE16.md) ----------
P_PRIMES = [2, 3, 5]
P1_KMAX, P2_KMAX = 6, 5
M_VALUES = [5, 7, 11, 13, 15, 21, 33, 35]
SMALL_Y = [  # the 20 smallest nontrivial groups by order, frozen ids
    (2, 1), (3, 1), (4, 1), (4, 2), (5, 1), (6, 1), (6, 2), (7, 1), (8, 1), (8, 2),
    (8, 3), (8, 4), (8, 5), (9, 1), (9, 2), (10, 1), (10, 2), (11, 1), (12, 1), (12, 2),
]
EXTREMAL_CAP = 12
NEAR_CAP = 10
SERIES_MEMBER_CAP = 40

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a

def order_of_spec_estimate(spec):
    """upper-bound estimate of order for cap filtering â€” python-side arithmetic"""
    n = 1
    for fac in spec.split("|"):
        tok = [t.strip() for t in fac.split(",")]
        k = tok[0]
        if k == "lib":
            n *= int(tok[1])
        elif k == "cycl":
            n *= int(tok[1])
        elif k == "s3":
            n *= 6
        elif k == "a4":
            n *= 12
        elif k == "mod":
            n *= int(tok[1]) ** int(tok[2])
        elif k == "dih" or k == "quat":
            n *= int(tok[1])
        elif k == "sd":
            n *= 2 ** int(tok[1])
        elif k == "semi":
            n *= int(tok[1]) ** (int(tok[2]) + 1)
        elif k == "frob":
            n *= int(tok[1]) * int(tok[2])
        elif k == "heis":
            n *= int(tok[1]) ** 3
        elif k == "extra":
            n *= int(tok[1]) ** 3
        elif k == "extra5":
            n *= int(tok[1]) ** 5
        elif k == "dic":
            n *= 4 * int(tok[1])
        elif k == "frobpow":
            n *= (int(tok[1]) ** int(tok[2])) * int(tok[3])
    return n

# ---------- spec generation ----------

def product_specs(bases):
    """all P1-P4 product specs for a list of base (order, idx) groups, deduped"""
    specs = {}  # spec -> family tag
    for (o, i) in bases:
        base = f"lib,{o},{i}"
        for p in P_PRIMES:
            for k in range(1, P1_KMAX + 1):
                parts = [base] + ["cycl,%d" % p] * k
                spec = "|".join(parts)
                if order_of_spec_estimate(spec) <= ORDER_CAP:
                    specs.setdefault(spec, f"P1_x{p}^{k}")
            for k in range(1, P2_KMAX + 1):
                spec = f"{base}|cycl,{p**k}"
                if order_of_spec_estimate(spec) <= ORDER_CAP:
                    specs.setdefault(spec, f"P2_c{p**k}")
        for m in M_VALUES:
            if gcd(m, o) == 1:
                spec = f"{base}|cycl,{m}"
                if order_of_spec_estimate(spec) <= ORDER_CAP:
                    specs.setdefault(spec, f"P3_c{m}")
        for (yo, yi) in SMALL_Y:
            spec = f"{base}|lib,{yo},{yi}"
            if order_of_spec_estimate(spec) <= ORDER_CAP:
                specs.setdefault(spec, f"P4_y{yo}_{yi}")
    return specs

def series_specs():
    specs = {}
    def add(spec, tag):
        if order_of_spec_estimate(spec) <= ORDER_CAP:
            specs.setdefault(spec, tag)
    # S1 modular
    for p, kmax in [(2, 14), (3, 9), (5, 6)]:
        for k in range(3 if p != 2 else 4, kmax + 1):
            add(f"mod,{p},{k}", f"S1_mod{p}")
    for k in range(3, 15):
        add(f"dih,{2**k}", "S2_dih2")
    for k in range(3, 14):
        add(f"quat,{2**k}", "S3_quat2")
    for k in range(4, 15):
        add(f"sd,{k}", "S4_sd2")
    # S5 extraspecial p^3 and p^5 both types where order permits (k>=3 gap recorded)
    for p in [2, 3, 5]:
        for pm in ["+", "-"]:
            add(f"extra,{p},{pm}", "S5_extra")
            add(f"extra5,{p},{pm}", "S5_extra5")
    for p in [3, 5, 7, 11]:
        add(f"heis,{p}", "S6_heis")
    for p in [2, 3, 5]:
        for k in range(2, 7):
            add(f"semi,{p},{k}", "S7_semi")
    for (p, q) in [(3, 2), (5, 2), (7, 2), (7, 3), (11, 2), (11, 5), (13, 2), (13, 3)]:
        add(f"frob,{p},{q}", "S8_frob")
    for (p, k, q) in [(2, 2, 3), (2, 3, 7), (3, 2, 2), (2, 4, 3), (2, 4, 5), (3, 3, 13), (5, 2, 3)]:
        # require q | p^k - 1
        if (p ** k - 1) % q == 0:
            add(f"frobpow,{p},{k},{q}", "S9_frobpow")
    for k in range(0, 14):
        spec = "s3" if k == 0 else "s3|" + "|".join(["cycl,2"] * 0) + ("|cycl,%d" % (2 ** k))
        spec = "s3" if k == 0 else f"s3|cycl,{2**k}"
        add(spec, "S10_s3c2")
    for k in range(0, 7):
        spec = "a4" if k == 0 else f"a4|cycl,{3**k}"
        add(spec, "S11_a4c3")
    for n in range(3, 401):
        add(f"dih,{2*n}", "S12_dihn")
    # S14 grow-cyclic-factor families (added in Brief 16c after the nsub 13/16
    # refutation showed extremals must be stress-grown internally, not just
    # product-multiplied). Construction semiu,n,u,m = C_n : C_m with action
    # x -> x^u; u values verified in python (order exactly as required).
    # 14a: the validation family — C3 : C_(2^k) inversion, refutes nsub rows
    for k in range(3, 13):
        add(f"semiu,3,2,{2**k}", "S14a_c3s2k")
    # 14b: complement growth of C7:C3 — C7 : C_(3^j) non-faithful through C3
    for j in range(2, 8):
        add(f"semiu,7,2,{3**j}", "S14b_c7s3j")
    # 14c: kernel growth — C_(7^i) : C3 faithful order-3 action
    for i, u in [(1, 2), (2, 18), (3, 18)]:
        add(f"semiu,{7**i},{u},3", "S14c_c7is3")
    # 14d: both directions grown one step
    for (i, u, j) in [(2, 18, 2), (3, 18, 2), (2, 18, 3)]:
        add(f"semiu,{7**i},{u},{3**j}", "S14d_mixed")
    return specs


# Registry of extremal cyclic-factor decompositions and their growth
# obstructions, used by the 16c grow-stress report. Each entry records why
# growth does or does not exist — the obstruction analysis is the point.
GROW_REGISTRY = {
    "SL(2,3)": {
        "decomposition": "Q8 : C3",
        "kernel_growth": "obstructed: kernel Q8 is not cyclic",
        "complement_growth": "LIVE (corrected in 16d): C_(3^k) acts on Q8 through "
                             "its C3 quotient — Q8 : C_(3^k) exists for all k. "
                             "GAP-verified psi' decreasing: 837/2623, 7479/23521, "
                             "67257/211603 -> 41/129, all below 99/301",
        "verdict": "complement growth exists and decreases — extremal is a peak",
    },
    "C7:C9": {
        "decomposition": "C7 : C9",
        "kernel_growth": "C49 : C3, C343 : C3 — faithful order-3 action exists "
                         "(u=18 of order 3 mod 49, mod 343)",
        "complement_growth": "C7 : C27, C7 : C81, ... — non-faithful through the "
                             "C3 quotient (u=2 of order 3 mod 7)",
        "verdict": "both directions live — families S14b/c/d",
    },
    "(128,928)=(C4xC4):D8": {
        "decomposition": "(C4 x C4) : D8",
        "kernel_growth": "obstructed at this generator's generality: kernel not cyclic "
                         "(growing one C4 factor requires extending the D8 action — "
                         "no canonical choice)",
        "complement_growth": "obstructed: complement D8 not cyclic",
        "verdict": "rigid for this generator",
    },
    "A4": {
        "decomposition": "V4 : C3",
        "kernel_growth": "obstructed: kernel V4 is not cyclic",
        "complement_growth": "LIVE (corrected in 16d): C_(3^k) acts on V4 through "
                             "its C3 quotient. Members non-supersolvable but "
                             "involutions stay fixed at 3 — inv_ratio decreases "
                             "3/35, 3/107, 3/323",
        "verdict": "complement growth exists and decreases — extremal is a peak",
    },
}

def near_extremal_bases(f, rows):
    """top NEAR_CAP groups failing prop, satisfying strongest hyp, by invariant value.
    Only real library groups usable as construction bases: stress/iso rows carry
    synthetic ids and are excluded by source."""
    x, prop, hyp = f["x"], f["prop"], f["strongest_hyp"]
    hits = []
    for r in rows:
        if r.get("_source") in ("stress", "iso15"):
            continue
        if not r["_hyps"].get(hyp):
            continue
        if r["_props"].get(prop):
            continue
        v = r.get(x)
        if v is None:
            continue
        hits.append((v, r["order"], r["idx"]))
    hits.sort(key=lambda t: (-t[0], t[1], t[2]))
    out, seen = [], set()
    for v, o, i in hits:
        if (o, i) in seen:
            continue
        seen.add((o, i))
        out.append((o, i))
        if len(out) >= NEAR_CAP:
            break
    return out




# ---------- evaluation ----------

_PSI_CACHE = {}
def _phi(m):
    out = m
    for p in set(_factor(m)):
        out = out // p * (p - 1)
    return out

def psi_cyclic(n):
    """psi of the cyclic group C_n: sum over divisors d of phi(d)*d — exact."""
    if n in _PSI_CACHE:
        return _PSI_CACHE[n]
    tot = sum(_phi(d) * d for d in range(1, n + 1) if n % d == 0)
    _PSI_CACHE[n] = tot
    return tot

def _factor(m):
    out = []
    d = 2
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out

def tau(n):
    return sum(1 for d in range(1, n + 1) if n % d == 0)

def parse_member(line):
    spec, rest = line.rstrip("\n").split("\t", 1)
    f = rest.split(",")
    keys = ["order", "k", "z", "gprime", "nord", "inv2", "psi", "cycsubs", "nsub", "nnorm",
            "dg", "dl", "nc", "tau"]
    iv = {k2: int(v) for k2, v in zip(keys, f[:14])}
    bools = f[14:23]
    abelian, cyclic, nilpotent, supersolv, solv, ispg, normsyl, sqfree, cubefree = [
        b == "true" for b in bools[:9]]
    sp = int(f[23])
    n = iv["order"]
    inv = {}
    inv["cp"] = Fraction(iv["k"], n)
    inv["orders_ratio"] = Fraction(iv["nord"], iv["tau"])
    inv["inv_ratio"] = Fraction(iv["inv2"], n - 1) if n > 1 else Fraction(0)
    inv["psi_ratio"] = Fraction(iv["psi"], psi_cyclic(n))
    inv["z_ratio"] = Fraction(iv["z"], n)
    inv["ab_ratio"] = Fraction(1, iv["gprime"])
    if iv["nsub"] > 0:
        inv["nsub_ratio"] = Fraction(iv["nnorm"], iv["nsub"])
        inv["cyc_ratio"] = Fraction(iv["cycsubs"], iv["tau"])
    else:
        inv["nsub_ratio"] = None
        inv["cyc_ratio"] = Fraction(iv["cycsubs"], iv["tau"])
    props = {
        "abelian": abelian, "cyclic": cyclic, "nilpotent": nilpotent,
        "nil_class_le2": (nilpotent and iv["nc"] <= 2) if nilpotent else False,
        "supersolvable": supersolv, "solvable": solv,
        "metabelian": solv and iv["dl"] <= 2,
        "normal_sylow_min": normsyl,
        "d_le2": (True if iv["dg"] <= 2 else (False if iv["dg"] in (3, 4, 5, 6) else None)),
    }
    # dg values: real small ints; 99 = unknown
    if iv["dg"] == 99:
        props["d_le2"] = None
    elif iv["dg"] <= 2:
        props["d_le2"] = True
    else:
        props["d_le2"] = False
    hyps = {
        "none": True,
        "even_order": n % 2 == 0, "odd_order": n % 2 == 1,
        "smallest_prime_2": sp == 2, "smallest_prime_3": sp == 3, "smallest_prime_5": sp == 5,
        "p_group": ispg, "nilpotent": nilpotent, "solvable": solv, "supersolvable": supersolv,
        "squarefree": sqfree, "cubefree": cubefree,
    }
    return {"spec": spec, "order": n, "inv": inv, "props": props, "hyps": hyps, "iv": iv}

def load_members():
    """load all stress output rows; dedupe by spec, preferring rows that carry
    lattice data (nsub != -1) over fast-pass rows for the same member."""
    best = {}
    if not os.path.isdir(OUT_DIR):
        return []
    for fn in sorted(os.listdir(OUT_DIR)):
        if not fn.endswith(".csv"):
            continue
        with open(os.path.join(OUT_DIR, fn), encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("spec\t") or len(line) < 5:
                    continue
                try:
                    m = parse_member(line)
                except Exception as e:
                    print("parse failure:", line[:80], e)
                    continue
                cur = best.get(m["spec"])
                if cur is None:
                    best[m["spec"]] = m
                else:
                    cur_lat = cur["iv"].get("nsub", -1) not in (-1, "-1")
                    new_lat = m["iv"].get("nsub", -1) not in (-1, "-1")
                    if new_lat and not cur_lat:
                        best[m["spec"]] = m
    return list(best.values())

def evaluate(members, verbose=True):
    """apply frozen decision rules to every needs_review statement variant"""
    known = json.load(open("data/threshold_atlas/known_checked.json"))
    meta = json.load(open(os.path.join(SPEC_DIR, "specs_meta.json")))
    results = []
    for e in known:
        if e["known_check"]["outcome"] != "needs_review":
            continue
        x, prop, hyp, c = e["x"], e["prop"], e["hyp"], Fraction(e["c"])
        refutes = []
        suprema = {}
        tested = 0
        for m in members:
            if not m["hyps"].get(hyp):
                continue
            if m["props"].get(prop) is not False:
                continue
            v = m["inv"].get(x)
            if v is None:
                continue
            tested += 1
            fam = meta.get(m["spec"], "?")
            if v > c:
                refutes.append((m["order"], m["spec"], v, fam))
            if fam not in suprema or v > suprema[fam][0]:
                suprema[fam] = (v, m["order"], m["spec"])
        row = {"x": x, "prop": prop, "hyp": hyp, "c": e["c"],
               "tested_members": tested}
        if refutes:
            refutes.sort()
            row["outcome"] = "refuted"
            row["witness"] = {"order": refutes[0][0], "spec": refutes[0][1],
                              "value": str(refutes[0][2]), "family": refutes[0][3]}
            row["n_refuting_members"] = len(refutes)
        else:
            row["outcome"] = "survives-stress"
            row["suprema"] = {f2: {"value": str(v[0]), "order": v[1], "spec": v[2]}
                              for f2, v in sorted(suprema.items())}
        results.append(row)
    return results


def main_generate():
    os.makedirs(SPEC_DIR, exist_ok=True)
    fams = json.load(open("data/threshold_atlas/families.json"))
    cand = [f for f in fams["families"] if f["outcome"] == "needs_review"]
    print("loading rows for near-extremal extraction ...")
    from atlas_pipeline import load_all_rows
    rows, counts = load_all_rows()
    print("  rows:", counts["total"])
    allspecs = series_specs()
    basecount = 0
    bases_used = {}
    for f in cand:
        ex = sorted({tuple(g) for g in f["extremal"]}, key=lambda t: -t[0])[:EXTREMAL_CAP]
        ne = near_extremal_bases(f, rows)
        key = f"{f['x']}|{f['prop']}|{f['c']}|{f['strongest_hyp']}"
        bases_used[key] = {"extremal": ex, "near": ne}
        basecount += len(ex) + len(ne)
        for spec, tag in product_specs(ex + ne).items():
            allspecs.setdefault(spec, tag)
    json.dump({k: {"extremal": v["extremal"], "near": v["near"]} for k, v in bases_used.items()},
              open(os.path.join(SPEC_DIR, "bases_used.json"), "w"))
    specs = sorted(allspecs)
    with open(os.path.join(SPEC_DIR, "specs_all.txt"), "w", newline="\n") as fh:
        fh.write("\n".join(specs) + "\n")
    meta = {s: allspecs[s] for s in specs}
    json.dump(meta, open(os.path.join(SPEC_DIR, "specs_meta.json"), "w"))
    print(f"specs generated: {len(specs)} (bases used: {basecount})")


if __name__ == "__main__":
    if "--generate" in sys.argv:
        main_generate()
    elif "--run" in sys.argv:
        from atlas_stress_run import main_run
        main_run()
    elif "--run" in sys.argv:
        main_run()
