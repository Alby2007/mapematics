"""Brief 16 Part A + stress consolidation: build data/threshold_atlas/outcomes_v2.json.

outcomes_v2 is a NEW versioned file; Brief 15's known_checked.json / families.json
are never edited. Structure:
  {
    version, brief, base_files, generated,
    partA_witnesses: { ... GAP-verified witness computations ... },
    statements: [ per-statement outcome rows, v2 labels ],
    families:   [ per-family outcome rows, v2 labels ],
    relabel_log: [ {key, from, to, witness/cite} ]
  }

Label sources, in priority order:
  1. Part A: orders_ratio rows covered by GAP-verified infinite-family witnesses
  2. Part B: stress-test refutations (witness spec + order recorded)
  3. Part C: table-check decisions (Palfy-Simonyi etc.)
  4. Part D: proof sketches reducing to literature
  5. otherwise: outcome carried from Brief 15 unchanged
"""
import json, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))

# ---- Part A relabels: (x, prop, c, strongest_hyp) -> witness dict ----
# All witnesses verified in GAP this session; see findings-16 Part A.
PARTA = {}


def ordwit(order, spec, ratio, props_note):
    return {"order": order, "spec": spec, "ratio": ratio, "note": props_note,
            "gap_verified": True}


def build_parta():
    """per-family Part A relabeling with witness details. Returns dict keyed by
    (prop, c, strongest_hyp) for orders_ratio rows."""
    out = {}
    m14 = ordwit(16384, "mod,2,14", "14/15",
                 "modular group M_2^14 order 16384: nonabelian nilpotent class 2 p-group; "
                 "14 distinct element orders 1..2^13, tau 15, ratio 14/15 > 13/14")
    d14 = ordwit(16384, "dih,16384", "14/15",
                 "dihedral D_2^14 order 16384: nilpotency class 13; ratio 14/15 > 13/14")
    s3c = ordwit(49152, "s3|cycl,8192", "14/15",
                 "S3 x C_8192 order 49152: non-nilpotent, Sylow-2 not normal; "
                 "28 distinct orders of tau 30, ratio 14/15 > 13/14")
    m8 = ordwit(256, "mod,2,8", "8/9",
                "modular M_2^8 order 256: nonabelian p-group; ratio 8/9 > 7/8")
    d8 = ordwit(256, "dih,256", "8/9",
                "dihedral order 256: nilpotency class 7; ratio 8/9 > 7/8")
    s4c = ordwit(3072, "lib,24,12|cycl,128", "8/11",
                 "S4 x C_128 order 3072: solvable, non-metabelian (derived length 3), "
                 "non-supersolvable; 16 distinct orders of tau 22, ratio 8/11 > 5/7")
    # exact per-variant hypothesis coverage, from the GAP-computed rows
    # (verified this session; see partA_out.csv / stress_test_out.csv)
    ALL5 = ["none", "even_order", "smallest_prime_2", "solvable", "supersolvable"]
    PG = ["p_group", "nilpotent"]
    for h in ALL5:
        out[("abelian", "13/14", h)] = m14
        out[("cyclic", "13/14", h)] = m14
        out[("nil_class_le2", "13/14", h)] = d14
        out[("nilpotent", "13/14", h)] = s3c
    for h in ["even_order", "smallest_prime_2"]:
        out[("normal_sylow_min", "13/14", h)] = s3c
    for h in PG:
        out[("abelian", "7/8", h)] = m8
        out[("cyclic", "7/8", h)] = m8
        out[("nil_class_le2", "7/8", h)] = d8
    for h in ["none", "even_order", "smallest_prime_2", "solvable"]:
        out[("metabelian", "5/7", h)] = s4c
        out[("supersolvable", "5/7", h)] = s4c
    return out


def main():
    fams = json.load(open("data/threshold_atlas/families.json"))
    known = json.load(open("data/threshold_atlas/known_checked.json"))
    stress_path = "data/threshold_atlas/stress_v1.json"
    stress = json.load(open(stress_path)) if os.path.exists(stress_path) else None
    parta = build_parta()

    relog = []
    st_out = []
    for e in known:
        row = dict(e)
        x, prop, hyp, c = e["x"], e["prop"], e["hyp"], Fraction(e["c"])
        base = e["known_check"]["outcome"]
        v2 = base
        how = None
        wit = None
        # decision priority: stress first, then Part A / Part C overrides.
        # (stress "survives" must never erase a verified refutation or implication)
        if base == "needs_review" and stress is not None:
            for s in stress["statements"]:
                if (s["x"], s["prop"], s["hyp"], s["c"]) == (x, prop, hyp, e["c"]):
                    if s["outcome"] == "refuted":
                        v2 = "refuted"
                        wit = s["witness"]
                        how = "Part B stress family %s" % s["witness"]["family"]
                    elif s["outcome"] == "survives-stress":
                        row["stress"] = {"tested": s["tested_members"],
                                         "suprema": s.get("suprema", {})}
        if base == "needs_review" and x == "orders_ratio":
            w = parta.get((prop, e["c"], hyp))
            if w is not None:
                v2 = "refuted"
                how = ("Part A orders_ratio scaling family: %s" % w["note"])
                wit = w
        # Part C1: Palfy--Simonyi table check — psi' > 15/43 rows are implied:
        # every group with psi' >= 1/3 is in PS Tables 1-2 (modulo central cyclic
        # Sylow factors, which affect neither psi' nor d); all listed families are
        # 2-generated by structural arguments + GAP verification (ps_verify*.csv).
        if base == "needs_review" and x == "psi_ratio" and prop == "d_le2" and e["c"] == "15/43":
            v2 = "implied"
            how = ("Part C1 Palfy--Simonyi 2026 (arXiv:2610.27846) Table-1/2 classification of "
                   "psi' >= 1/3: every family is 2-generated (structural proofs in findings-16; "
                   "sporadics verified in GAP: Q8, D8, Q16, C3:Q8=(24,4), SD16, D20 all d=2; "
                   "C2^3 the unique d=3 case sits exactly at 15/43, excluded by strict inequality)")
        # Part D elementary reduction: ab_ratio > 1/4 <=> |G'| <= 3; then G' is cyclic
        # of prime order and G/G' is abelian, so a chief series refining G > G' > 1 has
        # all factors of prime order — G supersolvable. Verified consistent with the full
        # stress window: zero non-supersolvable members with |G'| <= 3 among 16k+ members,
        # and every extremal at exactly 1/4 has |G'| = 4 (A4-type boundary).
        if base == "needs_review" and x == "ab_ratio" and prop == "supersolvable" and e["c"] == "1/4":
            v2 = "implied"
            how = ("Part D elementary: ab_ratio > 1/4 forces |G'| <= 3; G' then cyclic of prime"
                   " order, G/G' abelian, chief factors all prime order, hence supersolvable."
                   " Boundary |G'| = 4 (A4) sits exactly at the threshold; consistent with all"
                   " 16k+ stress members (zero exceptions)")
        if v2 != base:
            relog.append({"key": "%s|%s|%s|%s" % (x, prop, e["c"], hyp),
                          "from": base, "to": v2, "how": how})
        row["v2"] = {"outcome": v2, "how": how, "witness": wit}
        st_out.append(row)

    # family consolidation
    fam_out = []
    for f in fams["families"]:
        row = dict(f)
        keys = ["%s|%s|%s|%s" % (f["x"], f["prop"], f["c"], h) for h in f["variants"]]
        outs = {}
        for e in st_out:
            k = "%s|%s|%s|%s" % (e["x"], e["prop"], e["c"], e["hyp"])
            if k in keys:
                outs[e["hyp"]] = e["v2"]["outcome"]
        if outs:
            # Brief-15 dominance semantics: refuted > known > implied > needs_review
            oset = set(outs.values())
            if "refuted" in oset:
                v2f = "refuted"
            elif "known" in oset:
                v2f = "known"
            elif "implied" in oset:
                v2f = "implied"
            else:
                v2f = "needs_review"
        else:
            v2f = f["outcome"]
        row["v2"] = {"outcome": v2f, "variant_outcomes": outs}
        fam_out.append(row)

    import datetime
    doc = {
        "version": 2, "brief": 16,
        "base_files": ["data/threshold_atlas/known_checked.json",
                       "data/threshold_atlas/families.json"],
        "generated": datetime.datetime.now().isoformat(),
        "partA_witnesses": {"%s|%s|%s" % k: v for k, v in parta.items()},
        "statements": st_out,
        "families": fam_out,
        "relabel_log": relog,
    }
    json.dump(doc, open("data/threshold_atlas/outcomes_v2.json", "w"))
    from collections import Counter
    c = Counter(e["v2"]["outcome"] for e in st_out)
    cf = Counter(f["v2"]["outcome"] for f in fam_out)
    print("statements v2:", dict(c))
    print("families v2:", dict(cf))
    print("relabels:", len(relog))


if __name__ == "__main__":
    main()
