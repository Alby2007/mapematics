"""Hand-authored Lean 4 statements for Judson result concepts.

SPECS: concept_id -> list of lean statement bodies. Each body is everything
after `theorem check_<id>__<part>` and before `:= by exact?`. Bundled Judson
results (several facts in one statement) get one part per fact, so exact? can
match each part separately; the concept is Lean-verified for a part when
exact? closes that part.

NOT_FORMALISED: concept_id -> one-line reason.

Faithfulness rules:
- every hypothesis of the Judson statement appears with its role (finiteness,
  primality, normality, ...)
- no strengthening of the conclusion, no dropped conjuncts
- mathlib idioms: orderOf, IsCyclic, Subgroup, MulAction, Sylow, ...
"""

# --- batch 1: core theorems ---
SPECS: dict[str, list[str]] = {
    # Lagrange: |H| divides |G| for finite G (the index equation is definition in mathlib)
    "lagrange-theorem": [
        "  (G : Type*) [Group G] [Fintype G] (H : Subgroup G) :\n"
        "    Nat.card H ∣ Nat.card G",
    ],

    # Cauchy, faithful subgroup-of-order-p form
    "cauchy-theorem": [
        "  (G : Type*) [Group G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)]\n"
        "    (h : p ∣ Fintype.card G) : ∃ H : Subgroup G, Nat.card H = p",
    ],

    # abelian cauchy: element of order p (Judson's own statement is the element version)
    "cauchy-theorem-abelian-case": [
        "  (G : Type*) [CommGroup G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)]\n"
        "    (h : p ∣ Fintype.card G) : ∃ x : G, orderOf x = p",
    ],

    # first isomorphism theorem: G/ker φ ≅ im φ
    "first-isomorphism-theorem": [
        "  {G H : Type*} [Group G] [Group H] (φ : G →* H) :\n"
        "    Nonempty (G ⧸ φ.ker ≃* φ.range)",
    ],

    # second isomorphism theorem (bundled: HN subgroup, H∩N normal in H, iso)
    "second-isomorphism-theorem": [
        "  {G : Type*} [Group G] (H N : Subgroup G) [hN : N.Normal] :\n"
        "    Nonempty ((H ⊔ N) ⧸ N.subgroupOf (H ⊔ N) ≃* H ⧸ N.subgroupOf H)",
    ],

    # third isomorphism theorem: G/H ≅ (G/N)/(H/N)
    "third-isomorphism-theorem": [
        "  {G : Type*} [Group G] (N H : Subgroup G) [hN : N.Normal] [hH : H.Normal] (hle : N ≤ H) :\n"
        "    Nonempty (G ⧸ H ≃* (G ⧸ N) ⧸ (H.map (QuotientGroup.mk' N)))",
    ],

    # orbit-stabilizer: |O_x| = [G : G_x]
    "orbit-stabilizer-theorem": [
        "  (G : Type*) [Group G] [Fintype G] (X : Type*) [MulAction G X] (x : X) :\n"
        "    Nat.card (MulAction.orbit G x) = (MulAction.stabilizer G x).index",
    ],

    # Cayley: every group isomorphic to a group of permutations
    "cayley-theorem": [
        "  (G : Type*) [Group G] :\n"
        "    ∃ H : Subgroup (Equiv.Perm G), Nonempty (G ≃* H)",
    ],

    # Burnside counting (division-free form of k = (1/|G|) Σ|X_g|)
    "burnside-counting-theorem": [
        "  (G : Type*) (X : Type*) [Group G] [MulAction G X] [Fintype G]\n"
        "    [∀ g : G, Fintype (MulAction.fixedBy X g)] [Fintype (Quotient (MulAction.orbitRel G X))] :\n"
        "    ∑ g : G, Fintype.card (MulAction.fixedBy X g)\n"
        "      = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G",
    ],

    # center of p-group nontrivial
    "center-of-p-group-nontrivial": [
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)] (n : ℕ)\n"
        "    (h : Fintype.card G = p ^ n) (hn : 0 < n) :\n"
        "    Nat.card (Subgroup.center G) > 1",
    ],

    # alternating group simple for n >= 5
    "alternating-group-simple": [
        "  (α : Type*) [Fintype α] [DecidableEq α] (h : 5 ≤ Fintype.card α) :\n"
        "    IsSimpleGroup (alternatingGroup α)",
    ],

    # order of element divides card of finite group
    "cosets-corollary-theorem-6": [
        "  (G : Type*) [Group G] [Fintype G] (g : G) :\n"
        "    orderOf g ∣ Nat.card G",
    ],

    # prime order => cyclic and any nonidentity element generates (two parts)
    "cosets-corollary-theorem-7": [
        "  (G : Type*) [Group G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)]\n"
        "    (h : Fintype.card G = p) : IsCyclic G",
        "  (G : Type*) [Group G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)]\n"
        "    (h : Fintype.card G = p) (g : G) (hg : g ≠ 1) : Subgroup.zpowers g = ⊤",
    ],

    # a^k = e iff n | k, a generator of cyclic group order n (Judson's version)
    "cyclic-proposition-subgrp-order": [
        "  (G : Type*) [Group G] [Fintype G] [IsCyclic G] (a : G) (ha : Subgroup.zpowers a = ⊤)\n"
        "    (n k : ℕ) (hn : Fintype.card G = n) : a ^ k = 1 ↔ n ∣ k",
    ],

    # cyclic of order n isomorphic to Z_n
    "isomorph-theorem-3": [
        "  (G : Type*) [Group G] [Fintype G] [IsCyclic G] (n : ℕ) (hn : 0 < n) (h : Fintype.card G = n) :\n"
        "    Nonempty (G ≃* Multiplicative (ZMod n))",
    ],

    # infinite cyclic isomorphic to Z
    "isomorph-theorem-2": [
        "  (G : Type*) [Group G] [IsCyclic G] [Infinite G] :\n"
        "    Nonempty (G ≃* Multiplicative ℤ)",
    ],

    # prime order p isomorphic to Z_p
    "isomorph-theorem-4": [
        "  (G : Type*) [Group G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)] (h : Fintype.card G = p) :\n"
        "    Nonempty (G ≃* Multiplicative (ZMod p))",
    ],

    # kernel is normal
    "homomorph-theorem-1": [
        "  {G H : Type*} [Group G] [Group H] (φ : G →* H) :\n"
        "    φ.ker.Normal",
    ],

    # third sylow: count ≡ 1 mod p, and count divides |G| (two parts)
    "third-sylow-theorem": [
        "  (p : ℕ) (G : Type*) [Group G] [Fact (Nat.Prime p)] [Finite (Sylow p G)] :\n"
        "    Nat.card (Sylow p G) ≡ 1 [MOD p]",
        "  (p : ℕ) (G : Type*) [Group G] [Fact (Nat.Prime p)] [Finite (Sylow p G)] :\n"
        "    Nat.card (Sylow p G) ∣ Nat.card G",
    ],

    # second sylow: any two sylow p-subgroups conjugate
    "second-sylow-theorem": [
        "  (p : ℕ) (G : Type*) [Group G] [Fact (Nat.Prime p)] [Finite (Sylow p G)]\n"
        "    (P Q : Sylow p G) : ∃ g : G, g • P = Q",
    ],
}

# concepts not formalised, with reasons (filled as authoring proceeds)
NOT_FORMALISED: dict[str, str] = {}
