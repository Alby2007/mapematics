"""Book-to-book matches v2, module C: build-up sequence problems.

Brief 6 A1 rule: inheritance is not a match. Each problem gets its own
judgement; the builds_toward links are recorded separately by the builder.
All rows here were judged individually against the judson concept inventory.
"""

def cov(shared, ernst_only=(), judson_only=()):
    return {"shared": list(shared), "ernst_only": list(ernst_only), "judson_only": list(judson_only)}

MATCHES_V2C = {
    # computational coset exercises in D3/Q8 — no individual judson counterparts
    "cosets_lagrange_normal-problem-left-cosets-d3": ("none", "none", 0.9, None,
        "computational exercise: enumerate cosets in D3"),
    "cosets_lagrange_normal-problem-normal-in-d3": ("none", "none", 0.9, None,
        "computational exercise: cosets of <r> in D3 and table rearrangement"),
    "cosets_lagrange_normal-problem-normal-in-q8": ("none", "none", 0.9, None,
        "computational exercise: cosets in Q8"),
    # cyclic-group table exercises
    "families-problem-12": ("none", "none", 0.9, None,
        "pattern-spotting exercise in cyclic group tables"),
    "families-problem-14": ("none", "none", 0.9, None,
        "computational exercise: table and generators of Z_4"),
    # transposition decomposition exercises
    "families-problem-48": ("none", "none", 0.9, None,
        "practice exercise: write permutations as words in transpositions"),
    "families-problem-49": ("none", "none", 0.9, None,
        "practice exercise: decompose specific permutations"),
    "families-problem-50": ("none", "none", 0.85, None,
        "guided construction: a k-cycle as a product of 2-cycles — a proof step of the "
        "generation theorem, not itself a stated result"),
    "families-problem-51": ("none", "none", 0.85, None,
        "guided construction: a 2-cycle as a product of adjacent 2-cycles — proof step"),
    # cayley diagram exercises
    "families-problem-cayley-cyclic": ("none", "none", 0.9, None,
        "cayley diagram exercise for cyclic groups; ernst-specific machinery"),
    "families-problem-cyclic-or-not": ("none", "none", 0.9, None,
        "classification exercise over a list of small groups"),
    # homomorphism computation exercises
    "homomorphisms-problem-5": ("none", "none", 0.9, None,
        "computational exercise: preimage of an element under a specific homomorphism"),
    "homomorphisms-problem-q8to-v4": ("none", "none", 0.9, None,
        "computational exercise: evaluate a specific homomorphism Q8 -> V4"),
    # ideal examples in Z
    "intro_rings-example-5": ("none", "none", 0.9, None,
        "worked example: ideals of Z and which are maximal"),
    "intro_rings-example-6": ("none", "none", 0.9, None,
        "worked example: maximality of nZ via the quotient criterion"),
    # the one substantive sequence problem
    "intro_rings-problem-15": ("ring-homomorphism-properties", "partial", 0.7,
        cov(["phi(1_R) is a multiplicative identity on the image"],
            judson_only=["judson requires phi onto and concludes phi(1_R) = 1_S",
                         "the other bundled homomorphism properties"]),
        "ernst's image-version needs no surjectivity; judson's unital-propagation claim "
        "is the surjective case — overlapping but differently conditioned"),
    # quotient-process diagram exercises
    "products_quotients-problem-13": ("none", "none", 0.9, None,
        "guided exercise: the quotient process on a specific subgroup of D3 — not the "
        "general theorem"),
    "products_quotients-problem-14": ("none", "none", 0.9, None,
        "guided exercise: quotient process in an A4 cayley diagram"),
    "products_quotients-problem-15": ("none", "none", 0.9, None,
        "guided exercise: quotient process in Z4 x Z2"),
    "products_quotients-problem-16": ("none", "none", 0.9, None,
        "counterexample exercise: coset multiplication failing for a non-normal subgroup"),
    "products_quotients-problem-bad-quotient": ("none", "none", 0.9, None,
        "guided exploration: the quotient process failing without normality"),
}
