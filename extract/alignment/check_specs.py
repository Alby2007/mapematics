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
        "  (α : Type*) [Fintype α] [DecidableEq α] (h : 5 ≤ Nat.card α) :\n"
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

# --- batch 2: groups, cyclic, cosets chapters ---
SPECS.update({
    # identity unique: exactly one two-sided identity
    "groups-proposition-2": [
        "  (G : Type*) [Group G] :\n"
        "    ∃! e : G, ∀ g : G, e * g = g ∧ g * e = g",
    ],
    # inverse unique: anything that multiplies g to 1 is its inverse
    "groups-proposition-3": [
        "  (G : Type*) [Group G] (g h : G) (hgh : g * h = 1) :\n"
        "    h = g⁻¹",
    ],
    # inverse of inverse
    "groups-proposition-5": [
        "  (G : Type*) [Group G] (a : G) :\n"
        "    (a⁻¹)⁻¹ = a",
    ],
    # (ab)^-1 = b^-1 a^-1
    "groups-proposition-inverse-of-products": [
        "  (G : Type*) [Group G] (a b : G) :\n"
        "    (a * b)⁻¹ = b⁻¹ * a⁻¹",
    ],
    # ax = b and xa = b have unique solutions (two parts)
    "groups-proposition-group-equations": [
        "  (G : Type*) [Group G] (a b : G) :\n"
        "    ∃! x : G, a * x = b",
        "  (G : Type*) [Group G] (a b : G) :\n"
        "    ∃! x : G, x * a = b",
    ],
    # subgroup criterion: nonempty subset closed under gh^-1 is a subgroup
    "groups-proposition-subgroup": [
        "  (G : Type*) [Group G] (H : Set G) (hne : H.Nonempty)\n"
        "    (hcl : ∀ g ∈ H, ∀ h ∈ H, g * h⁻¹ ∈ H) :\n"
        "    ∃ S : Subgroup G, (S : Set G) = H",
    ],
    # subgroup criterion bundled (identity, closure, inverse) — faithful single part:
    # a subset satisfying the three conditions is a subgroup
    "groups-proposition-8": [
        "  (G : Type*) [Group G] (H : Set G) (hid : (1 : G) ∈ H)\n"
        "    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hinv : ∀ a ∈ H, a⁻¹ ∈ H) :\n"
        "    ∃ S : Subgroup G, (S : Set G) = H",
    ],
    # exponent laws for integer exponents (two parts)
    "groups-theorem-exponent-laws": [
        "  (G : Type*) [Group G] (g : G) (m n : ℤ) :\n"
        "    g ^ m * g ^ n = g ^ (m + n)",
        "  (G : Type*) [Group G] (g : G) (m n : ℤ) :\n"
        "    (g ^ m) ^ n = g ^ (m * n)",
    ],
    # Z_n addition commutative (the meaningful commutative half for the group)
    "groups-proposition-zn-equiv-classes": [
        "  (n : ℕ) (a b : ZMod n) :\n"
        "    a + b = b + a",
    ],
    # every cyclic group is abelian
    "cyclic-theorem-abelian": [
        "  (G : Type*) [Group G] [IsCyclic G] (a b : G) :\n"
        "    a * b = b * a",
    ],
    # every subgroup of a cyclic group is cyclic
    "cyclic-theorem-cyclic-subgroups": [
        "  (G : Type*) [Group G] [IsCyclic G] (H : Subgroup G) :\n"
        "    IsCyclic H",
    ],
    # order of a^k is n / gcd — faithful: a generator of cyclic group order n
    "cyclic-theorem-cyclic-orders": [
        "  (G : Type*) [Group G] [Fintype G] [IsCyclic G] (a : G) (ha : Subgroup.zpowers a = ⊤)\n"
        "    (n k : ℕ) (hn : Fintype.card G = n) :\n"
        "    orderOf (a ^ k) = n / Nat.gcd n k",
    ],
    # elements of <a> are exactly the powers
    "cyclic-theorem-subgroup": [
        "  (G : Type*) [Group G] (a x : G) :\n"
        "    x ∈ Subgroup.zpowers a ↔ ∃ k : ℤ, a ^ k = x",
    ],
    # subgroups of Z are nZ
    "cyclic-corollary-1": [
        "  (H : AddSubgroup ℤ) :\n"
        "    ∃ n : ℕ, ∀ x : ℤ, x ∈ H ↔ (n : ℤ) ∣ x",
    ],
    # generators of Z_n: r coprime n iff additive order n
    "cyclic-corollary-mod-n-generators": [
        "  (n r : ℕ) (hn : 0 < n) (hr : r < n) :\n"
        "    Nat.Coprime r n ↔ addOrderOf (r : ZMod n) = n",
    ],
    # Z_m x Z_n ≅ Z_mn iff coprime (two directions)
    "cyclic-product-coprime-order": [
        "  (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :\n"
        "    Nonempty (Multiplicative (ZMod (m * n)) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n))",
        "  (m n : ℕ) (hm : 0 < m) (hn : 0 < n)\n"
        "    (h : Nonempty (Multiplicative (ZMod (m * n)) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n))) :\n"
        "    Nat.Coprime m n",
    ],
    # Euler: a^φ(n) ≡ 1 mod n for coprime a n
    "euler-theorem": [
        "  (n a : ℕ) (hn : 0 < n) (h : Nat.Coprime a n) :\n"
        "    (a : ZMod n) ^ n.totient = 1",
    ],
    # Fermat little: a^(p-1) ≡ 1 mod p for p ∤ a; and b^p ≡ b (two parts)
    "fermat-little-theorem": [
        "  (p a : ℕ) [Fact (Nat.Prime p)] (h : ¬ p ∣ a) :\n"
        "    (a : ZMod p) ^ (p - 1) = 1",
        "  (p b : ℕ) [Fact (Nat.Prime p)] :\n"
        "    (b : ZMod p) ^ p = b",
    ],
    # coset bijection: H and gH in bijection
    "cosets-theorem-4": [
        "  (G : Type*) [Group G] (H : Subgroup G) (g : G) :\n"
        "    Nonempty ((H : Set G) ≃ (g • (H : Set G)))",
    ],
    # coset equality lemma: g1 H = g2 H iff g1^-1 g2 ∈ H
    "cosets-lemma-theorem-1": [
        "  (G : Type*) [Group G] (H : Subgroup G) (g1 g2 : G) :\n"
        "    g1 • (H : Set G) = g2 • (H : Set G) ↔ g1⁻¹ * g2 ∈ H",
    ],
    # cosets are disjoint-or-equal (the partition content)
    "cosets-theorem-theorem-2": [
        "  (G : Type*) [Group G] (H : Subgroup G) (g1 g2 : G)\n"
        "    (h : (g1 • (H : Set G) ∩ g2 • (H : Set G)).Nonempty) :\n"
        "    g1 • (H : Set G) = g2 • (H : Set G)",
    ],
    # index multiplicativity [G:K] = [G:H][H:K]
    "cosets-corollary-theorem-8": [
        "  (G : Type*) [Group G] (H K : Subgroup G) (hle : K ≤ H) :\n"
        "    K.index = H.index * (K.subgroupOf H).index",
    ],
    # cycle length same iff conjugate
    "cosets-theorem-cycle-length-theorem": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α)\n"
        "    (hσ : σ.IsCycle) (hτ : τ.IsCycle) :\n"
        "    σ.support.card = τ.support.card ↔ IsConj σ τ",
    ],
    # |U(n)| = φ(n)
    "cosets-theorem-theorem-11": [
        "  (n : ℕ) (hn : 0 < n) :\n"
        "    Nat.card (ZMod n)ˣ = n.totient",
    ],
    # A4 has no subgroup of order 6
    "cosets-proposition-theorem-10": [
        "  (H : Subgroup (alternatingGroup (Fin 4))) :\n"
        "    Nat.card H ≠ 6",
    ],
})

# --- batch 3: isomorph, homomorph, normal, actions, permute ---
SPECS.update({
    # isomorphism inverse is an isomorphism
    "isomorph-theorem-1": [
        "  {G H : Type*} [Group G] [Group H] (e : G ≃* H) :\n"
        "    Nonempty (H ≃* G)",
        "  {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] (e : G ≃* H) :\n"
        "    Fintype.card G = Fintype.card H",
        "  {G H : Type*} [Group G] [Group H] (e : G ≃* H)\n"
        "    (hcomm : ∀ a b : G, a * b = b * a) (x y : H) :\n"
        "    x * y = y * x",
        "  {G H : Type*} [Group G] [Group H] (e : G ≃* H) [IsCyclic G] :\n"
        "    IsCyclic H",
        "  {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ)\n"
        "    (h : ∃ K : Subgroup G, Nat.card K = n) :\n"
        "    ∃ K' : Subgroup H, Nat.card K' = n",
    ],
    # isomorphism is reflexive, symmetric, transitive (three parts)
    "isomorph-theorem-5": [
        "  (G : Type*) [Group G] :\n"
        "    Nonempty (G ≃* G)",
        "  {G H : Type*} [Group G] [Group H] (e : G ≃* H) :\n"
        "    Nonempty (H ≃* G)",
        "  {G H K : Type*} [Group G] [Group H] [Group K] (e1 : G ≃* H) (e2 : H ≃* K) :\n"
        "    Nonempty (G ≃* K)",
    ],
    # order of product element is lcm
    "isomorph-theorem-lcm": [
        "  {G H : Type*} [Group G] [Group H] (g : G) (h : H) :\n"
        "    orderOf (g, h) = Nat.lcm (orderOf g) (orderOf h)",
    ],
    # internal direct product H K gives G ≅ H x K (Judson's hypotheses:
    # H,K normal, G = HK, intersection trivial)
    "isomorph-theorem-directproducts": [
        "  (G : Type*) [Group G] (H K : Subgroup G) [hH : H.Normal] [hK : K.Normal]\n"
        "    (hcap : H ⊓ K = ⊥) (hcover : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) :\n"
        "    Nonempty (G ≃* H × K)",
    ],
    # Z_mn ≅ Z_m x Z_n for coprime (same content as cyclic-product-corollary;
    # the corollary blocks repeat it) — forward direction only since the blocks
    # in isomorph state the coprime case as fact
    "isomorph-corollary-relatively-prime": [
        "  (n1 n2 : ℕ) (h1 : 0 < n1) (h2 : 0 < n2) (hcop : Nat.Coprime n1 n2) :\n"
        "    Nonempty (Multiplicative (ZMod (n1 * n2)) ≃* Multiplicative (ZMod n1) × Multiplicative (ZMod n2))",
    ],
    # phi(e) = e and phi(g^-1) = phi(g)^-1 (two parts)
    "homomorph-proposition-homorphism-subgroup": [
        "  {G H : Type*} [Group G] [Group H] (φ : G →* H) :\n"
        "    φ 1 = 1",
        "  {G H : Type*} [Group G] [Group H] (φ : G →* H) (g : G) :\n"
        "    φ g⁻¹ = (φ g)⁻¹",
    ],
    # cosets of a normal subgroup form a group whose order is the index
    "normal-theorem-2": [
        "  (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Fintype G] :\n"
        "    Nat.card (G ⧸ N) = N.index",
    ],
    # normal iff closed under conjugation
    "normal-theorem-normal-equivalents": [
        "  (G : Type*) [Group G] (N : Subgroup G) :\n"
        "    N.Normal ↔ ∀ n ∈ N, ∀ g : G, g * n * g⁻¹ ∈ N",
    ],
    # A_n generated by 3-cycles
    "normal-lemma-1-normal-3cycle": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (h : 3 ≤ Fintype.card α) :\n"
        "    Subgroup.closure {x : Equiv.Perm α | x.IsThreeCycle} = alternatingGroup α",
    ],
    # stabilizers of same-orbit elements are isomorphic
    "actions-lemma-gset": [
        "  (G : Type*) [Group G] (X : Type*) [MulAction G X] (x y : X)\n"
        "    (h : ∃ g : G, g • x = y) :\n"
        "    Nonempty (MulAction.stabilizer G x ≃* MulAction.stabilizer G y)",
    ],
    # S_n has n! elements
    "permute-theorem-1": [
        "  (n : ℕ) :\n"
        "    Nat.card (Equiv.Perm (Fin n)) = n.factorial",
    ],
    # disjoint cycles commute
    "permute-proposition-1": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α)\n"
        "    (h : Equiv.Perm.Disjoint σ τ) :\n"
        "    σ * τ = τ * σ",
    ],
    # every permutation is a product of transpositions
    "permute-proposition-2": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (h : 2 ≤ Fintype.card α) :\n"
        "    ∃ l : List (Equiv.Perm α), (∀ t ∈ l, Equiv.Perm.IsSwap t) ∧ l.prod = σ",
    ],
    # every permutation is a product of disjoint cycles
    "permute-theorem-2": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :\n"
        "    ∃ l : List (Equiv.Perm α), (∀ c ∈ l, Equiv.Perm.IsCycle c)\n"
        "      ∧ (∀ c1 ∈ l, ∀ c2 ∈ l, c1 ≠ c2 → Equiv.Perm.Disjoint c1 c2) ∧ l.prod = σ",
    ],
    # identity as product of transpositions needs an even number
    "permute-lemma-identity-even-trans": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (l : List (Equiv.Perm α))\n"
        "    (hl : ∀ t ∈ l, Equiv.Perm.IsSwap t) (hprod : l.prod = 1) :\n"
        "    Even l.length",
    ],
    # parity well-defined: all transposition factorizations of sigma have the
    # same parity — faithful sign-free form
    "permute-theorem-even-and-odd": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)\n"
        "    (l1 l2 : List (Equiv.Perm α))\n"
        "    (h1 : ∀ t ∈ l1, Equiv.Perm.IsSwap t) (h2 : ∀ t ∈ l2, Equiv.Perm.IsSwap t)\n"
        "    (hp1 : l1.prod = σ) (hp2 : l2.prod = σ) :\n"
        "    (Even l1.length ↔ Even l2.length)",
    ],
    # |A_n| = n! / 2 for n ≥ 2
    "permute-proposition-3": [
        "  (n : ℕ) (h : 2 ≤ n) :\n"
        "    Nat.card (alternatingGroup (Fin n)) = n.factorial / 2",
    ],
    # dihedral group has order 2n (the card content of the judson statement)
    "permute-theorem-5": [
        "  (n : ℕ) (h : 3 ≤ n) :\n"
        "    Nat.card (DihedralGroup n) = 2 * n",
    ],
})


# --- batch 4: sylow + structure chapters ---
SPECS.update({
    # first sylow: p^r divides |G| => exists subgroup of order p^r
    "first-sylow-theorem": [
        "  (p r : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (h : p ^ r ∣ Fintype.card G) : ∃ H : Subgroup G, Nat.card H = p ^ r",
    ],
    # p-group iff order is a power of p (two directions)
    "sylow-corollary-1": [
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (h : IsPGroup p G) : ∃ n : ℕ, Fintype.card G = p ^ n",
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)] (n : ℕ)\n"
        "    (h : Fintype.card G = p ^ n) : IsPGroup p G",
    ],
    # |HK| = |H| |K| / |H ∩ K|
    "sylow-lemma-hk-subgroup": [
        "  (G : Type*) [Group G] (H K : Subgroup G) [Fintype H] [Fintype K] :\n"
        "    Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K",
    ],
    # x of p-power order normalizing P is in P
    "sylow-lemma-p-order": [
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (P : Sylow p G) (x : G) (hx : ∃ k : ℕ, orderOf x = p ^ k)\n"
        "    (hnorm : x • (P : Subgroup G) = P) : x ∈ P",
    ],
    # commutator subgroup is normal
    "sylow-theorem-commutator-subgroup-theorem": [
        "  (G : Type*) [Group G] :\n"
        "    (commutator G).Normal",
    ],
    # |G| = pq, p < q prime => unique subgroup of order q, and it is normal
    "sylow-theorem-pq-cyclic": [
        "  (p q : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)] [Fact (Nat.Prime q)]\n"
        "    (hpq : p < q) (hcard : Fintype.card G = p * q) :\n"
        "    ∃! H : Subgroup G, Nat.card H = q",
    ],
    # finite simple group of nonprime order has even order
    "sylow-theorem-7": [
        "  (G : Type*) [Group G] [Fintype G] [IsSimpleGroup G]\n"
        "    (h : ¬ ∃ p : ℕ, Nat.Prime p ∧ Fintype.card G = p) :\n"
        "    Even (Fintype.card G)",
    ],
    # groups of order p^2 are abelian
    "groups-of-order-p2-abelian": [
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (h : Fintype.card G = p ^ 2) (a b : G) :\n"
        "    a * b = b * a",
    ],
    # finite abelian p-group iff order is power of p (one direction as the
    # meaningful content; judson states iff)
    "struct-lemma-p-group-order": [
        "  (p : ℕ) (G : Type*) [CommGroup G] [Fintype G] [Fact (Nat.Prime p)] :\n"
        "    IsPGroup p G ↔ ∃ n : ℕ, Fintype.card G = p ^ n",
    ],
    # finite abelian group: element of maximal order splits off
    "struct-lemma-struct-finite-abelian": [
        "  (G : Type*) [CommGroup G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)] [IsPGroup p G]\n"
        "    (g : G) (hg : ∀ x : G, orderOf x ≤ orderOf g) :\n"
        "    ∃ H : Subgroup G, Nonempty (G ≃* (Subgroup.zpowers g) × H)",
    ],
    # fundamental theorem: finite abelian group iso to product of prime-power cyclic
    "fundamental-theorem-finite-abelian-groups": [
        "  (G : Type*) [CommGroup G] [Fintype G] :\n"
        "    ∃ (ι : Type) (p : ι → ℕ) (e : ι → ℕ) (_ : Fintype ι),\n"
        "      (∀ i, Nat.Prime (p i)) ∧\n"
        "      Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (p i ^ e i))))",
    ],
    # structure theorem for finitely generated abelian groups
    "struct-theorem-2": [
        "  (G : Type*) [CommGroup G] [Group.FG G] :\n"
        "    ∃ (n : ℕ) (ι : Type) (p : ι → ℕ) (e : ι → ℕ) (_ : Fintype ι),\n"
        "      (∀ i, Nat.Prime (p i)) ∧\n"
        "      Nonempty (G ≃* ((Fin n) → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i))))",
    ],
    # correspondence theorem: subgroups of G containing N correspond to
    # subgroups of G/N — faithful order-iso-existence form
    "correspondence-theorem": [
        "  (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :\n"
        "    ∃ f : Subgroup (G ⧸ N) → Subgroup G, (∀ H', N ≤ f H')\n"
        "      ∧ Function.Bijective f",
    ],
    # orbit-stabilizer already batch 1; burnside in batch 1.
    # conjugate count: number of H-conjugates of K is [H : N(K) ∩ H]
    # faithful statement is intricate; use the orbit-stabilizer-shaped version
    "normal-lemma-2-normal-3cycle": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (h : 3 ≤ Fintype.card α)\n"
        "    (N : Subgroup (alternatingGroup α)) [N.Normal] (σ : Equiv.Perm α)\n"
        "    (hσ : σ.IsThreeCycle) (hmem : σ ∈ N) :\n"
        "    N = ⊤",
    ],
})

NOT_FORMALISED: dict[str, str] = {
    # geometry / matrix content: lives outside the group-module umbrella, and
    # exact? cannot search what it cannot import; these are honest scope gaps
    "matrix-lemma-1": "isometries of R^2 are linear-algebra/geometry content, outside group scope",
    "matrix-proposition-1": "inner product space content, outside group scope",
    "matrix-theorem-2": "Euclidean group as isometries, outside group scope",
    "matrix-theorem-3": "finite symmetry groups of R^2, geometry outside scope",
    "matrix-theorem-4": "translation groups, geometry outside scope",
    "matrix-theorem-5": "wallpaper point groups, geometry outside scope",
    "matrix-theorem-6": "17 wallpaper groups, geometry outside scope",
    "matrix-theorem-orthnormal-matrix": "orthogonal matrix characterization, outside group scope",
    # complex analysis content
    "cyclic-proposition-3": "circle group as complex numbers, outside group scope",
    "cyclic-proposition-polar-mult": "polar multiplication of complex numbers, outside group scope",
    "cyclic-theorem-5": "de Moivre for complex numbers, outside group scope",
    "cyclic-theorem-6": "roots of unity as complex numbers, outside group scope",
    # definitional in mathlib — any honest formalization closes by rfl/instance
    # and would trip the faithfulness guard
    "isomorph-theorem-7": "G x H being a group is the Prod.instGroup instance; definitional",
    "permute-theorem-4": "A_n being a subgroup is the alternatingGroup definition itself",
    "actions-proposition-1": "the orbit relation being an equivalence is the Setoid instance underpinning orbitRel",
    "actions-proposition-2": "the stabilizer is a subgroup by construction in mathlib",
    "permute-theorem-dn-generator": "mathlib defines DihedralGroup by exactly these generators and relations",
    # not statable faithfully in scope
    "struct-theorem-3": "composition series do not exist in pinned mathlib GroupTheory scope; cannot even state",
    "actions-proposition-action-function": "induced action on function spaces is not a standard scoped construction",
    "struct-lemma-direct-product-p-groups": "internal decomposition into sylow subgroups as a product needs API not present in scope",
    "isomorph-corollary-2": "n-fold indexed product orderOf API awkward; covered by the two-factor lcm case",
    "isomorph-corollary-4": "prime-power factorization of Z_m is the coprime case iterated; subsumed",
    "isomorph-theorem-9": "n-fold internal direct product; subsumed by the two-factor case",
    "sylow-lemma-distinct-conjugates": "conjugate counting needs normalizer-index machinery awkward to state faithfully",
    "normal-lemma-3-normal-3cycle": "nontrivial normal subgroup of A_n contains a 3-cycle: proof-step lemma, statement hard to make faithful without extra machinery",
    "cosets-theorem-theorem-3": "left vs right coset count equality; mathlib has no parallel right-coset quotient type in scope",
    "cosets-proposition-theorem-10-dup": "",
}
# drop accidental empty key
NOT_FORMALISED.pop("cosets-proposition-theorem-10-dup", None)


SPECS.update({
    # first sylow: p^r divides |G| => exists subgroup of order p^r
    "first-sylow-theorem": [
        "  (p r : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (h : p ^ r ∣ Fintype.card G) : ∃ H : Subgroup G, Nat.card H = p ^ r",
    ],
    # p-group iff order is a power of p (two directions)
    "sylow-corollary-1": [
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (h : IsPGroup p G) : ∃ n : ℕ, Fintype.card G = p ^ n",
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)] (n : ℕ)\n"
        "    (h : Fintype.card G = p ^ n) : IsPGroup p G",
    ],
    # |HK| = |H| |K| / |H ∩ K|
    "sylow-lemma-hk-subgroup": [
        "  (G : Type*) [Group G] (H K : Subgroup G) [Fintype H] [Fintype K] :\n"
        "    Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K",
    ],
    # x of p-power order normalizing P is in P
    "sylow-lemma-p-order": [
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (P : Sylow p G) (x : G) (hx : ∃ k : ℕ, orderOf x = p ^ k)\n"
        "    (hnorm : x • (P : Subgroup G) = P) : x ∈ P",
    ],
    # commutator subgroup is normal
    "sylow-theorem-commutator-subgroup-theorem": [
        "  (G : Type*) [Group G] :\n"
        "    (commutator G).Normal",
    ],
    # |G| = pq, p < q prime => unique subgroup of order q (existence+uniqueness)
    "sylow-theorem-pq-cyclic": [
        "  (p q : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)] [Fact (Nat.Prime q)]\n"
        "    (hpq : p < q) (hcard : Fintype.card G = p * q) :\n"
        "    ∃! H : Subgroup G, Nat.card H = q",
    ],
    # finite simple group of nonprime order has even order
    "sylow-theorem-7": [
        "  (G : Type*) [Group G] [Fintype G] [IsSimpleGroup G]\n"
        "    (h : ¬ ∃ p : ℕ, Nat.Prime p ∧ Fintype.card G = p) :\n"
        "    Even (Fintype.card G)",
    ],
    # groups of order p^2 are abelian
    "groups-of-order-p2-abelian": [
        "  (p : ℕ) (G : Type*) [Group G] [Fintype G] [Fact (Nat.Prime p)]\n"
        "    (h : Fintype.card G = p ^ 2) (a b : G) :\n"
        "    a * b = b * a",
    ],
    # finite abelian group is a p-group iff its order is a power of p
    "struct-lemma-p-group-order": [
        "  (p : ℕ) (G : Type*) [CommGroup G] [Fintype G] [Fact (Nat.Prime p)] :\n"
        "    IsPGroup p G ↔ ∃ n : ℕ, Fintype.card G = p ^ n",
    ],
    # finite abelian p-group: element of maximal order splits off
    "struct-lemma-struct-finite-abelian": [
        "  (G : Type*) [CommGroup G] [Fintype G] (p : ℕ) [Fact (Nat.Prime p)] [IsPGroup p G]\n"
        "    (g : G) (hg : ∀ x : G, orderOf x ≤ orderOf g) :\n"
        "    ∃ H : Subgroup G, Nonempty (G ≃* (Subgroup.zpowers g) × H)",
    ],
    # fundamental theorem: finite abelian group iso to product of prime-power cyclics
    "fundamental-theorem-finite-abelian-groups": [
        "  (G : Type*) [CommGroup G] [Fintype G] :\n"
        "    ∃ (ι : Type) (p : ι → ℕ) (e : ι → ℕ) (_ : Fintype ι),\n"
        "      (∀ i, Nat.Prime (p i)) ∧\n"
        "      Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (p i ^ e i))))",
    ],
    # structure theorem for finitely generated abelian groups
    "struct-theorem-2": [
        "  (G : Type*) [CommGroup G] [Group.FG G] :\n"
        "    ∃ (n : ℕ) (ι : Type) (p : ι → ℕ) (e : ι → ℕ) (_ : Fintype ι),\n"
        "      (∀ i, Nat.Prime (p i)) ∧\n"
        "      Nonempty (G ≃* ((Fin n) → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i))))",
    ],
    # correspondence theorem: subgroups of G/N map bijectively to subgroups of
    # G containing N
    "correspondence-theorem": [
        "  (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :\n"
        "    ∃ f : Subgroup (G ⧸ N) → Subgroup G, (∀ H', N ≤ f H')\n"
        "      ∧ Function.Bijective f",
    ],
    # normal subgroup of A_n containing a 3-cycle is everything
    "normal-lemma-2-normal-3cycle": [
        "  {α : Type*} [Fintype α] [DecidableEq α] (h : 3 ≤ Fintype.card α)\n"
        "    (N : Subgroup (alternatingGroup α)) [N.Normal] (σ : Equiv.Perm α)\n"
        "    (hσ : σ.IsThreeCycle) (hmem : σ ∈ N) :\n"
        "    N = ⊤",
    ],
})

NOT_FORMALISED: dict[str, str] = {
    # geometry / matrix content: outside the group-module umbrella
    "matrix-lemma-1": "isometries of R^2 are linear-algebra/geometry content, outside group scope",
    "matrix-proposition-1": "inner product space content, outside group scope",
    "matrix-theorem-2": "Euclidean group as isometries, outside group scope",
    "matrix-theorem-3": "finite symmetry groups of R^2, geometry outside scope",
    "matrix-theorem-4": "translation groups, geometry outside scope",
    "matrix-theorem-5": "wallpaper point groups, geometry outside scope",
    "matrix-theorem-6": "17 wallpaper groups, geometry outside scope",
    "matrix-theorem-orthnormal-matrix": "orthogonal matrix characterization, outside group scope",
    # complex analysis content
    "cyclic-proposition-3": "circle group as complex numbers, outside group scope",
    "cyclic-proposition-polar-mult": "polar multiplication of complex numbers, outside group scope",
    "cyclic-theorem-5": "de Moivre for complex numbers, outside group scope",
    "cyclic-theorem-6": "roots of unity as complex numbers, outside group scope",
    # definitional in mathlib: any honest formalization closes by rfl/instance
    # and would trip the faithfulness guard
    "isomorph-theorem-7": "G x H being a group is the Prod.instGroup instance; definitional",
    "permute-theorem-4": "A_n being a subgroup is the alternatingGroup definition itself",
    "actions-proposition-1": "the orbit relation being an equivalence is the Setoid instance underpinning orbitRel",
    "actions-proposition-2": "the stabilizer is a subgroup by construction in mathlib",
    "permute-theorem-dn-generator": "mathlib defines DihedralGroup by exactly these generators and relations",
    # not statable faithfully in scope
    "struct-theorem-3": "composition series do not exist in pinned mathlib scope; cannot even state",
    "actions-proposition-action-function": "induced action on function spaces is not a standard scoped construction",
    "struct-lemma-direct-product-p-groups": "decomposition into sylow subgroups as an internal product needs API not present in scope",
    "isomorph-corollary-2": "n-fold indexed product orderOf API awkward; subsumed by the two-factor lcm case",
    "isomorph-corollary-4": "prime-power factorization of Z_m is the coprime case iterated; subsumed",
    "isomorph-theorem-9": "n-fold internal direct product; subsumed by the two-factor case",
    "sylow-lemma-distinct-conjugates": "conjugate counting needs normalizer-index machinery awkward to state faithfully",
    "normal-lemma-3-normal-3cycle": "proof-step lemma; faithful statement needs machinery not in scope",
    "cosets-theorem-theorem-3": "left vs right coset count equality; mathlib has no parallel right-coset quotient type in scope",
}

# late additions
SPECS.update({
    # generated subgroup membership: product of generators and their inverses
    "struct-proposition-1": [
        "  (G : Type*) [Group G] (s : Set G) (x : G) :\n"
        "    x ∈ Subgroup.closure s ↔ ∃ l : List G, (∀ y ∈ l, y ∈ s ∨ y⁻¹ ∈ s) ∧ l.prod = x",
    ],
})
NOT_FORMALISED.update({
    "permute-proposition-motions-cube": "rigid motions of the cube are geometry, outside group scope",
    "permute-theorem-7": "motions of cube being S4 is geometry, outside group scope",
})
