"""Generate the ring-theory base alignment (Brief 4 Part C).

Hand-authored mapping from ring-theory Judson concepts to mathlib realizations,
written with the v3.1 evidence rules in mind:
- definitions may realize to typeclasses/structures (the ambient ban is result-only)
- absence claims in justifications must be verifiable against the union graph
  (the assembler's A3 check requires evidence records for those)

Every mathlib id is verified against data/mathlib_rings2/nodes.jsonl (extended
union scope); unknown ids are reported, not silently dropped.

Usage: python -m extract.alignment.gen_ring_base [--nodes data/mathlib_rings2/nodes.jsonl]
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

# concept_id -> (label, confidence, [(node_id, role)], justification)
# role is 'defines' for definitions, 'characterizes' for results.
DEFS: dict[str, tuple] = {
    # ---------- core ring structure ----------
    "ring": ("exact", 0.95, [("Ring", "defines")],
             "mathlib Ring is exactly Judson's ring: additive abelian group plus associative multiplication with distributivity"),
    "ring-unity": ("reformulated", 0.85, [("Ring", "defines")],
                   "mathlib Ring bundles a multiplicative identity already; a ring without unity is the weaker NonUnitalRing, so Judson's 'ring with unity' is mathlib's default Ring rather than a separate definition"),
    "commutative-ring": ("exact", 0.95, [("CommRing", "defines")],
                         "CommRing is exactly a commutative ring with identity"),
    "integral-domain": ("exact", 0.9, [("IsDomain", "defines")],
                        "IsDomain is a commutative ring with no zero divisors, mathlib's integral domain"),
    "division-ring": ("exact", 0.9, [("DivisionRing", "defines")],
                      "DivisionRing is exactly Judson's division ring"),
    "field": ("exact", 0.95, [("Field", "defines")],
              "Field in mathlib is a commutative division ring, exactly Judson's field"),
    "ring-unit": ("exact", 0.9, [("IsUnit", "defines")],
                  "IsUnit is the predicate of having a multiplicative inverse; units as a type are the group of units"),
    "zero-divisor": ("none", 0.7, [],
                     "mathlib has no named zero-divisor-as-element predicate in scope; the typeclass NoZeroDivisors states their absence but no definition of the element concept was found"),
    "subring": ("exact", 0.95, [("Subring", "defines")],
                "Subring is exactly Judson's subring"),
    "ring-characteristic": ("exact", 0.9, [("ringChar", "defines"), ("CharP", "characterizes")],
                            "ringChar is the characteristic of a ring and CharP the characteristic-p typeclass"),
    "quaternions": ("none", 0.6, [],
                    "quaternion rings are outside the ring extraction scope (mathlib's Quaternion type is not among the scoped modules)"),
    "gaussian-integers": ("none", 0.6, [],
                          "Gaussian integers live in mathlib's number theory tree, outside the ring extraction scope"),
    "boolean-ring": ("exact", 0.85, [("BooleanRing", "defines")],
                     "BooleanRing is exactly Judson's boolean ring"),
    "nilpotent": ("exact", 0.9, [("IsNilpotent", "defines")],
                  "IsNilpotent is exactly the nilpotent-element predicate"),
    "idempotent": ("exact", 0.9, [("IsIdempotentElem", "defines")],
                   "IsIdempotentElem is exactly the idempotent-element predicate"),
    "ring-center": ("exact", 0.85, [("Subring.center", "defines")],
                    "Subring.center is the center of a ring as a subring"),
    "ring-of-integers-localized-at": ("none", 0.6, [],
                                      "rings of integers localized at a prime are localization constructions outside the extraction scope"),

    # ---------- homomorphisms and ideals ----------
    "ring-homomorphism": ("exact", 0.95, [("RingHom", "defines")],
                          "RingHom is exactly a ring homomorphism"),
    "ring-isomorphism": ("exact", 0.9, [("RingEquiv", "defines")],
                         "RingEquiv is the bijective ring homomorphism type, mathlib's ring isomorphism"),
    "ring-kernel": ("exact", 0.9, [("RingHom.ker", "defines")],
                    "RingHom.ker is the kernel of a ring homomorphism as an ideal"),
    "ideal": ("exact", 0.95, [("Ideal", "defines")],
              "Ideal in mathlib is the two-sided ideal for commutative rings, exactly Judson's ideal (Judson mostly works commutatively)"),
    "principal-ideal": ("exact", 0.85, [("Ideal.span", "defines")],
                        "a principal ideal is Ideal.span of a singleton; the span construction is the realization"),
    "quotient-ring": ("exact", 0.85, [("Ideal.Quotient.mk", "characterizes")],
                      "the quotient ring construction is Ideal.Quotient with canonical projection Ideal.Quotient.mk"),
    "maximal-ideal": ("exact", 0.95, [("Ideal.IsMaximal", "defines")],
                      "Ideal.IsMaximal is exactly Judson's maximal ideal"),
    "prime-ideal": ("exact", 0.95, [("Ideal.IsPrime", "defines")],
                    "Ideal.IsPrime is exactly Judson's prime ideal"),
    "trivial-ideals": ("none", 0.65, [],
                       "no named mathlib definition bundles the pair of trivial ideals as a concept"),
    "one-sided-ideals": ("none", 0.7, [],
                         "mathlib's Ideal is two-sided for commutative rings; one-sided ideals are not defined in the scoped modules"),
    "left-ideals": ("none", 0.7, [],
                    "left ideals as a separate concept are not defined in the scoped modules"),
    "right-ideals": ("none", 0.7, [],
                     "right ideals as a separate concept are not defined in the scoped modules"),
    "two-sided-ideals": ("exact", 0.7, [("Ideal", "defines")],
                         "mathlib Ideal for commutative rings is two-sided by construction"),
    "ring-canonical-homomorphism-def": ("exact", 0.85, [("Ideal.Quotient.mk", "defines")],
                                        "Ideal.Quotient.mk is the canonical homomorphism onto the quotient ring"),
    "ring-finitely-generated": ("exact", 0.8, [("Ideal.FG", "defines")],
                                "Ideal.FG is the finitely-generated predicate for ideals"),

    # ---------- polynomials ----------
    "polynomial-ring": ("exact", 0.95, [("Polynomial", "defines")],
                        "Polynomial R is exactly the ring R[x]"),
    "polynomial-degree": ("exact", 0.9, [("Polynomial.degree", "defines")],
                          "Polynomial.degree is exactly the degree"),
    "monic-polynomial": ("exact", 0.9, [("Polynomial.Monic", "defines")],
                         "Polynomial.Monic is exactly Judson's monic polynomial"),
    "polynomial-zero": ("exact", 0.9, [("Polynomial.IsRoot", "defines")],
                        "Polynomial.IsRoot is exactly a zero of a polynomial"),
    "polynomial-gcd": ("exact", 0.8, [("IsCoprime", "characterizes")],
                       "polynomial gcds in mathlib are treated through the coprimality and gcd monoid machinery rather than a standalone definition; IsCoprime is the closest in-scope realization"),
    "irreducible-polynomial": ("exact", 0.85, [("Irreducible", "defines")],
                               "irreducibility of polynomials is the general Irreducible predicate applied in R[x]"),
    "evaluation-homomorphism": ("exact", 0.9, [("Polynomial.evalRingHom", "defines")],
                                "Polynomial.evalRingHom is exactly the evaluation homomorphism at a ring element"),
    "evaluation-homomorphisms": ("exact", 0.85, [("Polynomial.evalRingHom", "defines")],
                                 "same construction, plural mention in the rings chapter"),
    "coefficients": ("exact", 0.8, [("Polynomial.C", "characterizes")],
                     "coefficients are accessed through the coefficient function; Polynomial.C embeds coefficients as constant polynomials"),
    "leading-coefficient": ("exact", 0.9, [("Polynomial.leadingCoeff", "defines")],
                            "Polynomial.leadingCoeff is exactly the leading coefficient"),
    "indeterminate": ("exact", 0.85, [("Polynomial.X", "defines")],
                      "Polynomial.X is exactly the indeterminate x"),
    "ring-of-polynomials-in": ("exact", 0.8, [("Polynomial", "defines")],
                               "the ring of polynomials in one indeterminate is Polynomial"),
    "relatively-prime": ("exact", 0.85, [("IsCoprime", "defines")],
                         "IsCoprime is mathlib's relatively-prime predicate"),
    "cyclotomic-polynomial": ("exact", 0.85, [("Polynomial.cyclotomic", "defines")],
                              "Polynomial.cyclotomic is exactly the cyclotomic polynomial"),
    "polynomial-discriminant": ("none", 0.65, [],
                                "the discriminant of a polynomial is not in the scoped modules (mathlib's discriminant theory is field-theoretic)"),
    "derivative": ("none", 0.65, [],
                   "the formal derivative of polynomials is in Algebra.Polynomial.Derivative, outside the scoped basic polynomial modules"),
    "resolvent-cubic-equation": ("none", 0.7, [],
                                 "the resolvent cubic is a Galois-theoretic construction not in the scoped modules"),

    # ---------- factorization in domains ----------
    "field-of-fractions": ("exact", 0.85, [("FractionRing", "defines"), ("IsFractionRing", "characterizes")],
                           "FractionRing is the field of fractions construction and IsFractionRing the characterizing predicate"),
    "divides": ("exact", 0.9, [("Dvd.dvd", "defines")],
                "Dvd.dvd is exactly the divisibility relation"),
    "associates": ("exact", 0.9, [("Associated", "defines")],
                   "Associated is exactly Judson's associates relation"),
    "irreducible-element": ("exact", 0.95, [("Irreducible", "defines")],
                            "Irreducible is exactly Judson's irreducible element"),
    "prime-element": ("exact", 0.9, [("Prime", "defines")],
                      "Prime is exactly Judson's prime element"),
    "ufd": ("exact", 0.85, [("UniqueFactorizationMonoid", "defines")],
            "UniqueFactorizationMonoid is the unique factorization predicate, mathlib's UFD (stated for monoids generally)"),
    "pid": ("exact", 0.85, [("IsPrincipalIdealRing", "defines")],
            "IsPrincipalIdealRing is exactly a principal ideal ring/domain"),
    "acc": ("reformulated", 0.8, [("IsNoetherian", "characterizes")],
            "the ascending chain condition is reformulated in mathlib as the noetherian property IsNoetherian (well-foundedness of the submodule order)"),
    "dcc": ("none", 0.6, [],
            "the descending chain condition as a standalone definition is not in the scoped modules"),
    "noetherian-rings": ("exact", 0.85, [("IsNoetherian", "defines")],
                         "IsNoetherian characterizes noetherian modules and rings"),
    "artinian-rings": ("exact", 0.8, [("IsArtinianRing", "defines")],
                       "IsArtinianRing is the artinian ring predicate"),
    "euclidean-domain": ("exact", 0.95, [("EuclideanDomain", "defines")],
                         "EuclideanDomain is exactly Judson's Euclidean domain"),
    "euclidean-valuation": ("reformulated", 0.85, [("EuclideanDomain", "characterizes")],
                            "the Euclidean valuation is bundled inside the EuclideanDomain structure as its remainder-estimate field rather than a standalone definition"),
    "multiplicative-subset": ("none", 0.65, [],
                              "multiplicative subsets are mathlib submonoids but the ring-of-quotients construction over them is localization theory outside the scoped modules"),
    "ring-of-quotients": ("none", 0.65, [],
                          "rings of quotients are localizations, outside the scoped modules"),
    "local-ring": ("none", 0.65, [],
                   "local rings are defined in RingTheory.LocalRing, outside the extraction scope"),
    "prime-field": ("none", 0.6, [],
                    "prime fields are field-theoretic and outside the scoped modules"),
    "prime-subfield": ("none", 0.6, [],
                       "prime subfields are field-theoretic and outside the scoped modules"),
    "greatest-common-divisor-of-a-and-b-in-d": ("none", 0.6, [],
                                               "gcds in general domains require gcd-monoid structure which is outside the scoped modules"),
    "inexact": ("none", 0.7, [], "not a mathematical definition, an artifact term"),
    "descending-chain-condition": ("exact", 0.8, [("IsArtinianRing", "characterizes")],
        "the descending chain condition on ideals is the artinian property IsArtinianRing"),
    "polynomial-content": ("exact", 0.9, [("Polynomial.content", "defines")],
        "Polynomial.content is exactly the gcd of the coefficients"),
    "primitive-polynomial": ("exact", 0.9, [("Polynomial.IsPrimitive", "defines")],
        "Polynomial.IsPrimitive is exactly content-is-a-unit primitivity"),
    "unit": ("exact", 0.85, [("IsUnit", "defines")],
        "same notion as ring-unit; IsUnit is the invertibility predicate"),
    "indeterminates-with-coefficients-in": ("exact", 0.7, [("Polynomial", "defines")],
                                            "multivariate polynomials are MvPolynomial in mathlib, outside scope; single-variable case is Polynomial"),
    "ring-of-polynomials-in-two-indeterminates-x-and-y-with-coefficients-in": (
        "none", 0.65, [],
        "multivariate polynomial rings are MvPolynomial in mathlib, outside the extraction scope"),
}


def load_jsonl(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--nodes", type=Path, default=ROOT / "data/mathlib_rings2/nodes.jsonl")
    parser.add_argument("--out", type=Path, default=ROOT / "data/alignment/rings_v1/base_defs.jsonl")
    args = parser.parse_args()

    from extract.alignment.ring_results_table import RESULTS

    nodes = {n["id"] for n in load_jsonl(args.nodes)}
    rows = []
    missing = []
    tables = dict(DEFS)
    tables.update(RESULTS)
    for cid, (label, conf, realizations, justification) in sorted(tables.items()):
        reals = []
        for nid, role in realizations:
            if nid not in nodes:
                missing.append((cid, nid))
                continue
            reals.append({"source": "mathlib", "node_id": nid, "role": role, "seed": False})
        rows.append({
            "judson_concept_id": cid,
            "label": label,
            "confidence": conf,
            "justification": justification,
            "mathlib_realizations": reals,
            "typeclass_general": False,
            "lean_verified": "not_applicable",
        })

    # examples: ring-theory examples instantiate definitions but mathlib has no
    # example-registry, mirroring the group-theory treatment (95/96 none).
    import json as _j
    ring_ids = {l.strip() for l in open(ROOT / "cache/ring_concept_ids.txt").read().splitlines() if l.strip()}
    covered = set(tables)
    for cid in sorted(ring_ids - covered):
        if "example" in cid:
            rows.append({
                "judson_concept_id": cid,
                "label": "none",
                "confidence": 0.6,
                "justification": "worked example instantiating definitions; mathlib has no worked-example registry to align it to",
                "mathlib_realizations": [],
                "typeclass_general": False,
                "lean_verified": "not_applicable",
            })
        else:
            print(f"WARNING: non-example concept {cid} has no authored alignment row")

    # drop rows for concepts merged away in the concept layer (dcc, unit)
    rows = [r for r in rows if r["judson_concept_id"] in ring_ids]

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"wrote {len(rows)} definition rows; missing ids: {len(missing)}")
    for cid, nid in missing:
        print(f"  MISSING {cid}: {nid}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
