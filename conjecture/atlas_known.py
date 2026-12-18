"""Part D: known-results check for threshold-atlas survivors.

Structure:
1. exact matches to the published-constant table -> known, with citation
2. derived facts: mathematically justified implications (elementary arguments or
   direct consequences of published classifications), each scoped to its hypothesis
3. inference machinery:
   - hypothesis weakening: a fact proven under hypothesis H covers any entry whose
     hypothesis implies H (e.g. smallest_prime_3 -> odd_order -> none;
     p_group -> nilpotent -> supersolvable -> solvable)
   - property closure: a fact establishing property P also establishes every
     property P implies (cyclic -> abelian -> nilpotent -> ...), plus the
     conditional collapses squarefree+nilpotent=cyclic, cubefree+nilpotent=abelian
   - threshold direction: entry c >= fact c means the entry is the weaker statement
4. explicit counterexample constructions -> refuted (statement false in general,
   surviving only because the counterexample lies beyond the computed order range)
5. everything else -> needs_review (agent literature search, documented per item)
"""
import json
from fractions import Fraction

# Published sharp constants — exact matches only.
# Each: x, prop, hyp, sharp_c, citation
PUBLISHED = [
    # commuting probability
    dict(x="cp", prop="abelian", hyp="none", c="5/8",
         cite="Gustafson 1973; p=2 case of Joseph 1969 (p^2+p-1)/p^3"),
    dict(x="cp", prop="abelian", hyp="smallest_prime_2", c="5/8", cite="Joseph 1969"),
    dict(x="cp", prop="abelian", hyp="smallest_prime_3", c="11/27", cite="Joseph 1969: (9+3-1)/27"),
    dict(x="cp", prop="abelian", hyp="smallest_prime_5", c="29/125", cite="Joseph 1969: (25+5-1)/125"),
    dict(x="cp", prop="abelian", hyp="odd_order", c="11/27",
         cite="Joseph 1969: odd order has smallest prime >= 3 and (p^2+p-1)/p^3 is decreasing in p"),
    dict(x="cp", prop="nilpotent", hyp="none", c="1/2", cite="Lescot 1987/1995"),
    dict(x="cp", prop="nilpotent", hyp="smallest_prime_2", c="1/2",
         cite="Lescot — p=2 sharpness at S3"),
    dict(x="cp", prop="nilpotent", hyp="smallest_prime_3", c="5/21",
         cite="Martinez 2023 thm A — sharp gn(p); extremal C7:C3 matches the paper's motivating example"),
    dict(x="cp", prop="nilpotent", hyp="smallest_prime_5", c="7/55",
         cite="Martinez 2023 thm A — sharp gn(p); extremal C11:C5 consistent"),
    dict(x="cp", prop="supersolvable", hyp="none", c="1/3", cite="Barry, MacHale, Ni She 2006"),
    dict(x="cp", prop="supersolvable", hyp="odd_order", c="11/75", cite="Barry, MacHale, Ni She 2006"),
    dict(x="cp", prop="supersolvable", hyp="smallest_prime_2", c="1/3",
         cite="BMNS 2006 — even-order restriction sharp at A4 same as global"),
    dict(x="cp", prop="supersolvable", hyp="smallest_prime_3", c="11/75",
         cite="BMNS 2006 odd-order sharp / Martinez 2023 thm B"),
    dict(x="cp", prop="solvable", hyp="none", c="1/12",
         cite="Lescot; Guralnick-Robinson 2006 thm 11 (equality: A5 x abelian)"),
    dict(x="cp", prop="metabelian", hyp="none", c="7/24",
         cite="Heffernan, MacHale, Ni She 2014"),
    # psi (normalized sum of element orders)
    dict(x="psi_ratio", prop="cyclic", hyp="none", c="7/11",
         cite="Herzog, Longobardi, Maj 2018 JPAA (best possible)"),
    dict(x="psi_ratio", prop="cyclic", hyp="odd_order", c="25/61",
         cite="Herzog-Longobardi-Maj, IJAC 2021 thm 10: non-cyclic odd-order psi' <= 25/61, equality iff C3xC3xCk"),
    dict(x="psi_ratio", prop="cyclic", hyp="smallest_prime_3", c="25/61",
         cite="Herzog-Longobardi-Maj, JPAA 2021 thm 4: f(q) with q=3 gives 25/61, equality CqxCqxCk"),
    dict(x="psi_ratio", prop="cyclic", hyp="smallest_prime_5", c="121/521",
         cite="Herzog-Longobardi-Maj, JPAA 2021 thm 4: f(5) = 121/521"),
    dict(x="psi_ratio", prop="nilpotent", hyp="none", c="13/21",
         cite="Tarnauceanu 2021 Comm Algebra — sharp, equality iff S3 x C_m, gcd(6,m)=1"),
    dict(x="psi_ratio", prop="abelian", hyp="none", c="27/43",
         cite="Tarnauceanu 2021 — third largest value of psi'; above it only 7/11-family and cyclic"),
    dict(x="psi_ratio", prop="supersolvable", hyp="none", c="31/77",
         cite="Tarnauceanu conjecture proved by Baniasad Azad & Khosravi"),
    dict(x="psi_ratio", prop="supersolvable", hyp="odd_order", c="271/3647",
         cite="Baniasad Azad & Khosravi 2022 thm 1.1 — sharp for odd order, equality at order-75 group"),
    dict(x="psi_ratio", prop="solvable", hyp="none", c="211/1617",
         cite="Herzog-Longobardi-Maj conjecture; Baniasad Azad & Khosravi proof"),
    # elementary classical facts (documented as calibration rows)
    dict(x="z_ratio", prop="abelian", hyp="none", c="1/4",
         cite="elementary: G/Z cyclic implies abelian, so nonabelian forces |G/Z| >= 4; sharp at D8/Q8"),
    dict(x="ab_ratio", prop="abelian", hyp="none", c="1/2",
         cite="elementary: ab_ratio > 1/2 forces |G'| < 2 hence G' = 1; sharp at |G'| = 2 groups"),
    # involutions (normalization caveat documented in findings — Wall/Edmonds count
    # the identity as an involution; the atlas invariant does not)
    dict(x="inv_ratio", prop="elementary_abelian", hyp="none", c="3/4",
         cite="Miller 1919 / Wall 1970 / Edmonds-Norwood 2009 (supremum, never attained; D8 x E family)"),
]

# Derived facts: each is a theorem-level consequence of published work or an
# elementary argument, stated at the strongest hypothesis where the proof is known.
# The inference machinery below restricts them to stronger hypotheses and closes
# over implied properties.
DERIVED = [
    # --- commuting probability ---
    dict(x="cp", prop="nil_class_le2", hyp="none", c="1/2",
         cite="Lescot 1995 isoclinism classification",
         how="cp > 1/2 strictly excludes the S3-isoclinic family (cp(S3) = 1/2 exactly, cp an isoclinism invariant); "
             "the remaining families in Lescot's classification are abelian or extraspecial 2-groups, of class <= 2"),
    dict(x="cp", prop="nil_class_le2", hyp="nilpotent", c="7/16",
         cite="Rusin 1979 classification of groups with cp > 11/32",
         how="Rusin's case analysis: values strictly above 7/16 arise only from class<=2 groups (G' <= Z) or the "
             "non-nilpotent family with cp = 1/2 (G/Z ~ S3); the nilpotent or p-group hypothesis excludes the latter"),
    # --- z_ratio (central index) ---
    dict(x="z_ratio", prop="nil_class_le2", hyp="none", c="1/6",
         cite="elementary — G/Z cannot be cyclic",
         how="z_ratio > 1/6 means [G:Z] <= 5; G/Z non-cyclic and the only non-cyclic order <= 5 is 4 = C2xC2, "
             "abelian — so G' <= Z and class <= 2"),
    dict(x="z_ratio", prop="nil_class_le2", hyp="odd_order", c="1/21",
         cite="elementary — smallest nonabelian odd-order group has order 21",
         how="z_ratio > 1/21 means [G:Z] <= 20, odd; every odd-order group of order <= 20 is abelian, so class <= 2"),
    dict(x="z_ratio", prop="nil_class_le2", hyp="smallest_prime_5", c="1/55",
         cite="elementary — order-55 Frobenius group is the smallest nonabelian group with all prime factors >= 5",
         how="z_ratio > 1/55 means [G:Z] <= 54 with prime factors >= 5; all such orders (1,5,7,...,49 incl. 25,35,49) "
             "have only abelian groups, so class <= 2"),
    dict(x="z_ratio", prop="solvable", hyp="none", c="1/60",
         cite="elementary extension-closure argument",
         how="z_ratio > 1/60 means [G:Z] < 60; G/Z then solvable (order < 60), Z abelian, extension closure gives G solvable"),
    # --- ab_ratio (derived-subgroup index) ---
    dict(x="ab_ratio", prop="nil_class_le2", hyp="none", c="1/3",
         cite="elementary — Aut(C2) trivial",
         how="ab_ratio > 1/3 means |G'| <= 2; an order-2 commutator subgroup is central (Aut(C2)=1), forcing class <= 2"),
    dict(x="ab_ratio", prop="metabelian", hyp="none", c="1/8",
         cite="elementary — S3 is complete, hence not a derived subgroup",
         how="ab_ratio > 1/8 means |G'| <= 7; the only nonabelian order <= 7 is 6 (S3), and S3 is complete "
             "(Z=1, Aut=Inn) so G' = S3 would force G' = [G',G'] = A4, contradiction; hence G' abelian"),
    dict(x="ab_ratio", prop="metabelian", hyp="p_group", c="1/16",
         cite="Burnside — a nonabelian group of order p^3 cannot be the derived subgroup of a p-group",
         how="ab_ratio > 1/16 means |G'| <= 15, a p-power, hence <= 8 for p=2 and <= p^2 (abelian) for odd p; "
             "the nonabelian order-8 groups cannot be derived subgroups of p-groups (Burnside: in a non-metabelian "
             "p-group Z(G') is noncyclic), so G' is abelian"),
    dict(x="ab_ratio", prop="nil_class_le2", hyp="odd_order", c="1/7",
         cite="elementary — prime-order normal subgroup of an odd group is central",
         how="ab_ratio > 1/7 means |G'| <= 6, odd, hence 1, 3 or 5 (prime); G/C_G(G') embeds in Aut(Cp) = C_(p-1), "
             "a 2-power order group, trivial for odd G — so G' central, class <= 2"),
    dict(x="ab_ratio", prop="nil_class_le2", hyp="smallest_prime_5", c="1/11",
         cite="elementary — same centralness argument",
         how="ab_ratio > 1/11 means |G'| <= 10 with prime factors >= 5, hence 1, 5 or 7 (prime); the image of G in "
             "Aut(Cp) (order 4 or 6) must have order coprime to 2 and 3, hence trivial — G' central, class <= 2"),
    dict(x="ab_ratio", prop="solvable", hyp="none", c="1/60",
         cite="elementary extension-closure argument",
         how="ab_ratio = 1/|G'| exactly; ab_ratio > 1/60 forces |G'| < 60, all groups of order < 60 are solvable, "
             "and G solvable iff G' solvable (G/G' abelian)"),
    # --- psi: consequences of the Palfy-Simonyi 2026 classification of psi' >= 1/3 ---
    dict(x="psi_ratio", prop="abelian", hyp="odd_order", c="187/547",
         cite="Palfy & Simonyi 2026 (arXiv:2610.27846) classification of groups with psi' >= 1/3",
         how="in their Tables 1-2 the only odd-order groups with psi' >= 1/3 are the 3-group families "
             "C3^(b-1):C3 and M(3^b), whose maximum value is exactly 187/547 at b=3 (order 27); all sporadic "
             "examples are even-order. Hence a nonabelian odd group has psi' <= 187/547. Coprime cyclic direct "
             "factors leave both psi' and abelianness invariant, so the reduction hypothesis of their theorem "
             "does not affect the conclusion"),
    dict(x="psi_ratio", prop="nil_class_le2", hyp="nilpotent", c="25/57",
         cite="Palfy & Simonyi 2026 (arXiv:2610.27846) classification of groups with psi' >= 1/3",
         how="the p-groups in their Tables 1-2 with psi' strictly above 25/57 are the abelian C(2^(a-1))xC2 "
             "family, the modular M(2^a) and M(3^b) families, Q8 and D8 — all of class <= 2; Q16 (class 3) "
             "sits exactly AT 25/57 and all higher-class 2-groups (Q32, SD16, D16) lie strictly below. "
             "For nilpotent G the multiplicativity psi'(G) = product of psi'(P_p) over Sylows, each factor "
             "<= 1, reduces the statement to the p-group case"),
    # --- psi: chained consequence for class 2 at the Tarnauceanu threshold ---
    dict(x="psi_ratio", prop="nil_class_le2", hyp="none", c="13/21",
         cite="Tarnauceanu 2021 + Palfy-Simonyi 2026 tables",
         how="psi' > 13/21 forces nilpotent (Tarnauceanu). A nilpotent G of class >= 3 has some Sylow P of "
             "class >= 3; the Palfy-Simonyi tables show class>=3 p-groups have psi' <= 25/57 (Q16 exactly at "
             "the boundary, Q32/SD16/D16 below), so psi'(G) = product of psi'(P_p) <= psi'(P) <= 25/57 < 13/21 "
             "— contradiction. Hence class <= 2"),
    # --- small-index elementary facts visible in the survivor table ---
    dict(x="ab_ratio", prop="nil_class_le2", hyp="nilpotent", c="1/4",
         cite="elementary — normal order-p subgroups of p-groups are central",
         how="ab_ratio > 1/4 means |G'| <= 3. For nilpotent G = product of Sylows, G' is a single prime-order "
             "factor C2 or C3 inside one Sylow; a normal subgroup of prime order in a p-group is central, "
             "hence G' <= Z(G) and class <= 2"),
    dict(x="z_ratio", prop="nil_class_le2", hyp="nilpotent", c="1/8",
         cite="elementary — no nonabelian nilpotent group of order <= 7",
         how="z_ratio > 1/8 means [G:Z] <= 7; G/Z is nilpotent and all nilpotent groups of order <= 7 are "
             "abelian, so G' <= Z and class <= 2"),
    dict(x="z_ratio", prop="abelian", hyp="odd_order", c="1/9",
         cite="elementary — smallest noncyclic odd-order group has order 9",
         how="z_ratio > 1/9 means [G:Z] <= 8, odd, hence prime or 1 — G/Z would be cyclic, impossible for "
             "nonabelian G; so G is abelian"),
    dict(x="ab_ratio", prop="abelian", hyp="smallest_prime_5", c="1/5",
         cite="elementary — Lagrange divisibility",
         how="ab_ratio > 1/5 means |G'| <= 4, but |G'| divides |G| whose prime factors are all >= 5, so |G'| = 1"),
    dict(x="z_ratio", prop="abelian", hyp="smallest_prime_5", c="1/25",
         cite="elementary — Lagrange divisibility",
         how="z_ratio > 1/25 means [G:Z] <= 24 with all prime factors >= 5, hence 1 or prime — G/Z cyclic, "
             "impossible for nonabelian G; so G is abelian"),
    # --- cp: Martinez odd-order nilpotency at the p=3 constant ---
    dict(x="cp", prop="nilpotent", hyp="odd_order", c="5/21",
         cite="Martinez 2023 thm A + monotonicity of gn in the smallest prime",
         how="gn(p) = max over primes q >= p of fn(q) is non-increasing in p by construction; "
             "gn(3) = fn(3) = 5/21 since fn(5) = 7/55 < 5/21 and fn(q) <= 1/q <= 1/7 < 5/21 for q >= 7. "
             "An odd-order group has smallest prime q >= 3, so cp > 5/21 = gn(3) >= gn(q) forces nilpotency"),
    # --- involutions: Edmonds' bound j(G) <= 2^(n-1)(m+1) for |G| = 2^a m ---
    dict(x="inv_ratio", prop="cyclic", hyp="squarefree", c="3/5",
         cite="Edmonds 1990 thm 4.1 via Edmonds-Norwood 2009 thm 3.8",
         how="squarefree even order n = 2m: Edmonds gives inv+1 <= m+1, so inv_ratio > 3/5 forces "
             "m > 3(2m-1)/5 hence m < 3, i.e. n = 2 and G = C2 (S3 sits exactly at 3/5)"),
    dict(x="inv_ratio", prop="elementary_abelian", hyp="squarefree", c="3/5",
         cite="Edmonds 1990 thm 4.1 via Edmonds-Norwood 2009 thm 3.8",
         how="same argument: the only survivor is C2"),
    dict(x="inv_ratio", prop="elementary_abelian", hyp="cubefree", c="7/11",
         cite="Edmonds 1990 thm 4.1 via Edmonds-Norwood 2009 thm 3.8",
         how="cubefree n = 2^a m, a in {1,2}: Edmonds gives inv+1 <= 2^(a-1)(m+1); inv_ratio > 7/11 forces "
             "m < 7/3 (a=1) or m < 3 (a=2), so n in {2,4} and G is C2 or C2xC2 — elementary abelian "
             "(D12 sits exactly at 7/11)"),
]

# Hypothesis implication: hyp -> hypotheses it logically implies (direct edges;
# transitive closure computed below). p-groups are nilpotent; nilpotent groups are
# supersolvable; odd-order groups are solvable (Feit-Thompson); squarefree groups
# have all Sylows cyclic hence are supersolvable (Z-groups).
HYP_EDGES = {
    "even_order": ["none"],
    "odd_order": ["none", "solvable"],
    "smallest_prime_2": ["even_order"],
    "smallest_prime_3": ["odd_order"],
    "smallest_prime_5": ["odd_order"],
    "p_group": ["nilpotent"],
    "nilpotent": ["supersolvable"],
    "supersolvable": ["solvable"],
    "solvable": ["none"],
    "squarefree": ["cubefree", "supersolvable"],
    "cubefree": ["none"],
    "none": [],
}

# Property implication (unconditional). class <= 2 implies G' abelian (metabelian);
# nilpotent implies all Sylows normal hence normal_sylow_min.
PROP_IMPLIES = {
    "cyclic": ["abelian", "d_le2"],
    "abelian": ["nilpotent", "nil_class_le2", "metabelian"],
    "elementary_abelian": ["abelian"],
    "nil_class_le2": ["nilpotent", "metabelian"],
    "nilpotent": ["supersolvable", "normal_sylow_min"],
    "metabelian": ["solvable"],
    "supersolvable": ["solvable"],
    "solvable": [],
    "normal_sylow_min": [],
    "d_le2": [],
}


def _transitive(edges):
    closure = {}
    for k in edges:
        seen, stack = set(), list(edges.get(k, []))
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            stack.extend(edges.get(x, []))
        closure[k] = seen
    return closure


HYP_CLOSURE = _transitive(HYP_EDGES)


def hyp_implies(hyp_stronger, hyp_weaker):
    """does satisfying hyp_stronger logically imply satisfying hyp_weaker?"""
    if hyp_stronger == hyp_weaker:
        return True
    return hyp_weaker in HYP_CLOSURE.get(hyp_stronger, set())


def prop_closure(prop, hyp):
    """all properties established once prop is known, under hypothesis hyp
    (includes the squarefree/cubefree nilpotent collapses)"""
    seen = {prop}
    changed = True
    while changed:
        changed = False
        for p in list(seen):
            for q in PROP_IMPLIES.get(p, []):
                if q not in seen:
                    seen.add(q)
                    changed = True
        if "nilpotent" in seen:
            if hyp_implies(hyp, "squarefree") and "cyclic" not in seen:
                seen.add("cyclic")
                changed = True
            elif hyp_implies(hyp, "cubefree") and "abelian" not in seen:
                seen.add("abelian")
                changed = True
    return seen


# Hypotheses preserved under direct product with C2^k (for a 2-group-free reason:
# even-order/sp2 stay even-sp2; solvable/supersolvable/nilpotent are direct-product
# closed; p_group stays a 2-group because any p-group with involutions is a 2-group).
# cubefree/squarefree/odd/sp3/sp5 are NOT preserved (2-exponent grows) — rows under
# those hypotheses are genuinely protected and several are proven true via Edmonds.
SCALING_UNPROTECTED = {"none", "even_order", "smallest_prime_2", "solvable",
                       "supersolvable", "p_group", "nilpotent"}


def scaling_refutation(x, prop, hyp, c, extremal):
    """inv_ratio scaling artifact: if X attains c exactly while failing the conclusion,
    then X x C2^k has inv_ratio (j(X) 2^k - 1)/(|X| 2^k - 1) strictly increasing to
    j(X)/|X| > c, and still fails the conclusion — so the statement is false in general,
    regardless of how much finite data it survives. Returns the witness arithmetic or None."""
    if x != "inv_ratio" or hyp not in SCALING_UNPROTECTED or not extremal:
        return None
    for gid in extremal[:4]:
        n = gid[0]
        inv = c * (n - 1)
        if inv.denominator != 1:
            continue
        inv = int(inv)
        if inv >= n - 1:
            continue  # elementary abelian extremal cannot anchor the argument
        j = inv + 1
        # asymptote j/n > c exactly when n - 1 > inv, checked above
        a, b = c.numerator, c.denominator
        k = 0
        while k < 40:
            k += 1
            t = 2 ** k
            if Fraction(j * t - 1, n * t - 1) > c:
                ce_order = n * t
                ce_ratio = Fraction(j * t - 1, n * t - 1)
                return (gid, k, ce_order, ce_ratio, j)
    return None


def refutation(e):
    """explicit general counterexamples for survivors whose only witnesses are small"""
    x, prop, hyp, c = e["x"], e["prop"], e["hyp"], Fraction(e["c"])
    r = scaling_refutation(x, prop, hyp, c, e.get("extremal"))
    if r is not None:
        (o, i), k, ce_order, ce_ratio, j = r
        return {"outcome": "refuted",
                "cite": "explicit counterexample construction (elementary scaling family)",
                "how": f"extremal X = SmallGroup({o},{i}) attains {c} exactly while failing {prop}; "
                       f"X x C2^{k} of order {ce_order} has inv_ratio {ce_ratio} = "
                       f"{float(ce_ratio):.5f} > {c} = {float(c):.5f} and still fails {prop}, "
                       f"since the property failure and the hypothesis are both preserved under "
                       f"direct product with C2. The family ratios increase strictly toward "
                       f"j(X)/|X| = {j}/{o}: the inv/(n-1) normalization is not multiplicative, "
                       f"so every constant attained by a non-elementary extremal is eventually "
                       f"exceeded by its own product family — a window artifact, not a theorem. "
                       f"(The protected hypotheses cubefree/squarefree/odd/sp3/sp5 break this "
                       f"construction and are unaffected.)"}
    return None


def check_entry(e):
    """returns dict with outcome known/implied/refuted/needs_review + evidence"""
    x, prop, hyp, c = e["x"], e["prop"], e["hyp"], Fraction(e["c"])
    # 0. explicit refutation dominates everything
    r = refutation(e)
    if r:
        return r
    # 1. exact published match
    for p in PUBLISHED:
        if p["x"] == x and p["prop"] == prop and p["hyp"] == hyp and Fraction(p["c"]) == c:
            return {"outcome": "known", "cite": p["cite"], "how": "exact published constant"}
    # 2. implication through the fact table (published + derived), hypothesis
    #    weakening, property closure and threshold direction
    best = None
    for f in PUBLISHED + DERIVED:
        if f["x"] != x or not hyp_implies(hyp, f["hyp"]):
            continue
        if c < Fraction(f["c"]):
            continue
        if prop not in prop_closure(f["prop"], hyp):
            continue
        # prefer the fact with the largest constant, then the strongest hypothesis
        key = (Fraction(f["c"]), -len(HYP_CLOSURE.get(f["hyp"], ())))
        if best is None or key > best[0]:
            best = (key, f)
    if best is not None:
        f = best[1]
        chain = []
        if prop != f["prop"]:
            chain.append(f"{f['prop']} implies {prop}")
        if hyp != f["hyp"]:
            chain.append(f"restricted from {f['hyp']} to {hyp}")
        if c != Fraction(f["c"]):
            chain.append(f"our threshold {c} is weaker than the established {f['c']}")
        how = f.get("how", "exact published constant")
        if chain:
            how = how + " [" + "; ".join(chain) + "]"
        return {"outcome": "implied", "cite": f["cite"], "how": how}
    return {"outcome": "needs_review"}


def main():
    atlas = json.load(open("data/threshold_atlas/atlas_evaluated.json"))
    survivors = [e for e in atlas
                 if "vacuous" not in e["junk_labels"] and "duplicate" not in e["junk_labels"]
                 and not e["falsified"]]
    counts = {"known": 0, "implied": 0, "refuted": 0, "needs_review": 0}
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
