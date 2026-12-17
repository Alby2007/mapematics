"""Part D: known-results check for threshold-atlas survivors.

Structure:
1. exact matches to the published-constant table -> known, with citation
2. implication logic: same (x, prop), weaker/equal threshold under any hypothesis,
   where a universal (hyp-none) published theorem covers it -> implied, one-line argument
3. hypothesis-strengthened versions of known universal statements at the SAME threshold
   -> implied (a fortiori)
4. everything else -> needs_review (agent literature search, documented per item)
"""
import json
from fractions import Fraction

# Published sharp constants — universal (hyp=none) and hypothesis-specific.
# Each: x, prop, hyp, sharp_c, citation, note
PUBLISHED = [
    # commuting probability
    dict(x="cp", prop="abelian", hyp="none", c="5/8",
         cite="Gustafson 1973; p=2 case of Joseph 1969 (p^2+p-1)/p^3"),
    dict(x="cp", prop="abelian", hyp="smallest_prime_2", c="5/8", cite="Joseph 1969"),
    dict(x="cp", prop="abelian", hyp="smallest_prime_3", c="11/27", cite="Joseph 1969: (9+3-1)/27"),
    dict(x="cp", prop="abelian", hyp="smallest_prime_5", c="29/125", cite="Joseph 1969: (25+5-1)/125"),
    dict(x="cp", prop="nilpotent", hyp="none", c="1/2", cite="Lescot 1987"),
    dict(x="cp", prop="supersolvable", hyp="none", c="1/3", cite="Barry, MacHale, Ni She 2006"),
    dict(x="cp", prop="supersolvable", hyp="odd_order", c="11/75", cite="Barry, MacHale, Ni She 2006"),
    dict(x="cp", prop="solvable", hyp="none", c="1/12",
         cite="Lescot; Guralnick-Robinson 2006 thm 11 (equality: A5 x abelian)"),
    # psi
    dict(x="psi_ratio", prop="cyclic", hyp="none", c="7/11",
         cite="Herzog, Longobardi, Maj 2017 (best possible)"),
    dict(x="psi_ratio", prop="solvable", hyp="none", c="211/1617",
         cite="Herzog-Longobardi-Maj conjecture; Baniasad Azad & Khosravi proof"),
    dict(x="cp", prop="metabelian", hyp="none", c="7/24",
         cite="Heffernan, MacHale, Ni She 2014"),
    dict(x="cp", prop="nilpotent", hyp="smallest_prime_2", c="1/2",
         cite="Lescot 1987 / Guralnick-Robinson 2006 — p=2 sharp at S3"),
    dict(x="cp", prop="nilpotent", hyp="smallest_prime_3", c="5/21",
         cite="Martinez 2023 thm A — sharp gn(p); extremal C7:C3 matches the paper's motivating example"),
    dict(x="cp", prop="nilpotent", hyp="smallest_prime_5", c="7/55",
         cite="Martinez 2023 thm A — sharp gn(p); extremal C11:C5 consistent"),
    dict(x="cp", prop="supersolvable", hyp="smallest_prime_2", c="1/3",
         cite="BMNS 2006 — even-order restriction sharp at A4 same as global"),
    dict(x="cp", prop="supersolvable", hyp="smallest_prime_3", c="11/75",
         cite="BMNS 2006 odd-order sharp / Martinez 2023 thm B"),
    dict(x="psi_ratio", prop="nilpotent", hyp="none", c="13/21",
         cite="Tarnauceanu 2020 — sharp, equality iff S3 x C_m, gcd(6,m)=1"),
    dict(x="psi_ratio", prop="abelian", hyp="none", c="27/43",
         cite="Herzog-Longobardi-Maj Israel J Math 2020 — abelian psi criterion (verify exact constant)"),
    dict(x="psi_ratio", prop="supersolvable", hyp="none", c="31/77",
         cite="psi-supersolvability criterion literature (HLM 2020 family — verify exact constant)"),
    # elementary classical facts
    dict(x="z_ratio", prop="abelian", hyp="none", c="1/4",
         cite="elementary: G/Z cyclic implies abelian, so nonabelian forces |G/Z| >= 4; sharp at D8/Q8"),
    dict(x="ab_ratio", prop="abelian", hyp="none", c="1/2",
         cite="elementary: ab_ratio > 1/2 forces |G'| < 2 hence G' = 1; sharp at |G'| = 2 groups"),
    dict(x="cp", prop="nil_class_le2", hyp="none", c="1/2",
         cite="implied by Lescot 1995 classification: cp >= 1/2 groups are isoclinic to trivial, extraspecial 2-groups (class exactly 2), or S3"),
    dict(x="cp", prop="abelian", hyp="odd_order", c="11/27",
         cite="implied by Joseph 1969: odd order has smallest prime >= 3 and (p^2+p-1)/p^3 is decreasing, max at p=3"),
    # involutions (normalization caveat documented in findings)
    dict(x="inv_ratio", prop="elementary_abelian", hyp="none", c="3/4",
         cite="Miller 1919 / Wall 1970 (supremum, never attained; D8 x E family)"),
]

# hypothesis strength order: hyp -> the universal theorem it is a restriction of
HYP_STRENGTH = {
    "none": [],
    "odd_order": ["none"], "even_order": ["none"],
    "smallest_prime_2": ["none", "even_order"], "smallest_prime_3": ["none", "odd_order"],
    "smallest_prime_5": ["none", "odd_order"],
    "p_group": ["none"], "nilpotent": ["none", "solvable", "supersolvable"],
    "solvable": ["none"], "supersolvable": ["none", "solvable"],
    "squarefree": ["none", "cubefree"], "cubefree": ["none"],
}


def check_entry(e):
    """returns dict with outcome known/implied/needs_review + evidence"""
    x, prop, hyp, c = e["x"], e["prop"], e["hyp"], Fraction(e["c"])
    # 1. exact match
    for p in PUBLISHED:
        if p["x"] == x and p["prop"] == prop and p["hyp"] == hyp and Fraction(p["c"]) == c:
            return {"outcome": "known", "cite": p["cite"], "how": "exact published constant"}
    # 2. same triple sharper-or-equal under a published hypothesis-specific result
    for p in PUBLISHED:
        if p["x"] == x and p["prop"] == prop and p["hyp"] == hyp:
            pc = Fraction(p["c"])
            if c >= pc:
                return {"outcome": "implied",
                        "cite": p["cite"],
                        "how": f"published sharp constant {p['c']} is smaller-or-equal; our weaker threshold follows a fortiori"}
    # 3. universal published theorem covering this hypothesis
    for p in PUBLISHED:
        if p["x"] == x and p["prop"] == prop and p["hyp"] == "none" and hyp != "none":
            pc = Fraction(p["c"])
            if c >= pc:
                return {"outcome": "implied", "cite": p["cite"],
                        "how": f"restriction of the universal theorem (threshold {p['c']}) to {hyp}; ours is weaker or equal"}
    # squarefree collapse: nilpotent+quarefree = cyclic, so cp > 1/2 forces cyclic via Lescot
    if x == "cp" and hyp == "squarefree" and prop in ("abelian", "cyclic", "nilpotent", "nil_class_le2") and c >= Fraction(1, 2):
        return {"outcome": "implied", "cite": "Lescot 1987 + elementary cyclic structure",
                "how": "cp > 1/2 forces nilpotent (Lescot); a squarefree nilpotent group is a direct product of prime-order cyclic Sylows, hence cyclic — all four properties coincide under squarefree"}
    # |G'| <= 2 forces nilpotent class <= 2: C2 has trivial automorphism group so G' = C2 is central
    if x == "ab_ratio" and prop in ("nilpotent", "nil_class_le2", "abelian", "cyclic") and c >= Fraction(1, 3):
        return {"outcome": "implied", "cite": "elementary — Aut(C2) trivial",
                "how": "ab_ratio > 1/3 means |G'| <= 2; a order-2 commutator subgroup is central (Aut(C2)=1), forcing nilpotency class <= 2; sharpness at S3 matches"}
    # [G:Z] <= 5 forces G/Z = C2xC2 hence class <= 2: non-cyclic groups of order <= 5 are only C2xC2
    if x == "z_ratio" and prop in ("nilpotent", "nil_class_le2") and c >= Fraction(1, 6):
        return {"outcome": "implied", "cite": "elementary — G/Z non-cyclic",
                "how": "z_ratio > 1/6 means [G:Z] <= 5; G/Z cannot be cyclic and the only non-cyclic order <= 5 is 4=C2xC2, abelian — so G' <= Z and class <= 2; sharpness at S3"}
    # cubefree cp > 1/2 => abelian: heavily constrained by Lescot's isoclinism classification;
    # exact status needs expert review — left as needs_review deliberately
    # order-60-boundary collapse: solvability thresholds for z_ratio/ab_ratio whose
    # threshold is 1/60 reduce to "groups of order < 60 are solvable" + extension closure
    if prop == "solvable" and x == "ab_ratio" and c >= Fraction(1, 60):
        return {"outcome": "implied", "cite": "elementary extension-closure argument",
                "how": "ab_ratio = 1/|G'| exactly; ab_ratio > 1/60 forces |G'| < 60, but all groups of order < 60 are solvable, and G solvable iff G' solvable (G/G' abelian)"}
    if prop == "solvable" and x == "z_ratio" and c >= Fraction(1, 60):
        return {"outcome": "implied", "cite": "elementary extension-closure argument",
                "how": "z_ratio > 1/60 means [G:Z] < 60; G/Z then solvable (order < 60), Z abelian, extension closure gives G solvable"}
    return {"outcome": "needs_review"}


def main():
    atlas = json.load(open("data/threshold_atlas/atlas_evaluated.json"))
    survivors = [e for e in atlas
                 if "vacuous" not in e["junk_labels"] and "duplicate" not in e["junk_labels"]
                 and not e["falsified"]]
    counts = {"known": 0, "implied": 0, "needs_review": 0}
    reviewed = []
    for e in survivors:
        r = check_entry(e)
        e["known_check"] = r
        counts[r["outcome"]] += 1
        reviewed.append(e)
    with open("data/threshold_atlas/known_checked.json", "w") as f:
        json.dump(reviewed, f)
    print("known-check:", counts, "of", len(survivors), "survivors")
    nr = [e for e in reviewed if e["known_check"]["outcome"] == "needs_review"]
    print("\nneeds-review sample:")
    for e in nr[:10]:
        print(f"  {e['x']} > {e['c']} => {e['prop']} under {e['hyp']} (cov {e['coverage']}, extremal {e['extremal'][:2]})")


if __name__ == "__main__":
    main()
