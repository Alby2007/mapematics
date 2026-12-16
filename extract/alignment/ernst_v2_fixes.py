"""Brief 6 A2: Ernst mathlib-alignment v2 corrections.

Row-level overrides applied on top of the v1 alignment, driven by the
independent review (30/40 correct) and the coverage-note analysis in
coverage_ernst.yaml. Labels here must be consistent with coverage: any claim
with realization null forces partial (or none if no claim is realized);
exact/reformulated/more_general rows may not carry unrealized claims.
The assembler validates this and fails the build on violations.
"""

# Each entry: (realizations, label, confidence, justification)
FIXES = {
    # --- the reviewer's 10 wrong items -------------------------------------
    'cosets_lagrange_normal-theorem-14': (
        ['Subgroup.normal_in_normalizer', 'Subgroup.le_normalizer_of_normal'],
        'exact', 0.9,
        'H is normal in its normalizer is Subgroup.normal_in_normalizer; the '
        'largest-subgroup property is Subgroup.le_normalizer_of_normal. The v1 '
        'row cited the bare normalizer definition, which realizes neither claim.'),
    'ernst-isomorphism-equivalence': (
        ['MulEquiv.refl', 'MulEquiv.symm', 'MulEquiv.trans'],
        'exact', 0.85,
        'three bundled claims: reflexivity, symmetry, transitivity of group '
        'isomorphism, realized individually. v1 cited only MulEquiv.symm.'),
    'ernst-kernel-is-subring': (
        ['RingHom.rangeS'],
        'partial', 0.8,
        'the image claim is realized by RingHom.rangeS (the range as a '
        'subsemiring, the closest non-unital shape in scope). The kernel-as-'
        'subring claim is unrealizable in scope: RingHom.ker is an Ideal under '
        'mathlib\'s unital convention, not a subring, and no non-unital kernel '
        'declaration exists in the pinned scope.'),
    'ernst-ring-first-isomorphism-theorem': (
        ['RingHom.ker', 'RingHom.quotientKerEquivRange'],
        'exact', 0.9,
        'Ernst states R/ker(phi) ~= phi(R) with NO surjectivity hypothesis; the '
        'faithful mathlib theorem is RingHom.quotientKerEquivRange '
        '(R ⧸ ker f ≃+* ↥f.range). v1 wrongly used the surjective variant.'),
    'ernst-subgroup-criterion': (
        ['Subgroup.ofDiv'],
        'reformulated', 0.85,
        'the one-step subgroup criterion (nonempty subset closed under the '
        'operation and inverses) is the constructor-shaped Subgroup.ofDiv '
        '(closure under x * y^-1 implies closure under both). v1 cited '
        'Subgroup.inv_mem_iff, which is not the criterion.'),
    'families-corollary-generator-relatively-prime': (
        ['Nat.Coprime.orderOf_pow'],
        'reformulated', 0.85,
        'g^k generates iff gcd(k, n) = 1 is Nat.Coprime.orderOf_pow '
        '(orderOf (x^k) = orderOf x when coprime), the generator '
        'characterization in order form. v1 cited Subgroup.range_zpowersHom, '
        'which is unrelated.'),
    'families-definition-integers-modn': (
        ['ZMod'],
        'partial', 0.85,
        'the definition block introduces both Z_n and U_n. Z_n is ZMod; the '
        'units group U_n = (ZMod n)^x has no group-level declaration in scope '
        '(ZMod.unitOfCoprime is a boundary node). Bundled definition, one side '
        'unrealized.'),
    'products_quotients-theorem-20': (
        ['isCyclic_of_surjective'],
        'reformulated', 0.85,
        'quotients of cyclic groups are cyclic: the quotient map is a '
        'surjective homomorphism, so isCyclic_of_surjective applies. v1 cited '
        'isMulCommutative_of_isCyclic_quotient_center_self, a completely '
        'different statement.'),
    'products_quotients-theorem-product-abelian-groups': (
        ['Pi.commGroup'],
        'partial', 0.85,
        'Pi.commGroup gives the forward direction (product of commutative '
        'groups is commutative). The converse (product commutative implies '
        'each factor commutative) has no realization in scope. v1 cited '
        'Pi.group, which gives only the group structure, not commutativity.'),
    'products_quotients-theorem-3': (
        ['MulEquiv.prodUnique', 'MulEquiv.uniqueProd'],
        'reformulated', 0.85,
        '{e} x G ~= G is MulEquiv.uniqueProd and G x {e} ~= G is '
        'MulEquiv.prodUnique. v1 cited MulEquiv.prodComm, the commutativity '
        'isomorphism, which is a different statement.'),

    # --- corrections exposed by coverage authoring --------------------------
    'cosets_lagrange_normal-theorem-1': (
        [], 'none', 0.9,
        'in abelian groups all subgroups are normal / cosets coincide: the '
        'mathlib instance is out of the pinned scope. v1 cited the bare '
        'Subgroup.Normal class, the bare-definition failure pattern.'),
    'ernst-abelian-implies-normal': (
        [], 'none', 0.9,
        'same content as cosets-theorem-1; no realization in scope. v1 cited '
        'Subgroup.normal_top, which is about the top subgroup — wrong lemma.'),
    'ernst-an-is-group': (
        ['alternatingGroup', 'card_alternatingGroup'],
        'exact', 0.85,
        'group structure is definitional (alternatingGroup is a subgroup); '
        'the order claim is card_alternatingGroup (card = n!/2).'),
    'ernst-canonical-projection': (
        ["QuotientGroup.mk'", "QuotientGroup.ker_mk'"],
        'exact', 0.9,
        "the canonical projection is QuotientGroup.mk' and its kernel "
        "characterization is QuotientGroup.ker_mk'."),
    'ernst-normal-iff-conjugation': (
        ['Subgroup.normal_iff_map_conj_eq'],
        'reformulated', 0.85,
        'the iff characterization exists as Subgroup.normal_iff_map_conj_eq '
        '(normality iff conjugation by every g maps H to itself), in '
        'map-equality form rather than subset inclusion. v1 cited '
        'Subgroup.Normal.conj_mem, one direction only.'),
    'ernst-un-is-group': (
        ['Units.instCommGroupUnits'],
        'exact', 0.8,
        'U_n is the unit group of ZMod n; units of a commutative monoid form '
        'a commutative group (Units.instCommGroupUnits). v1 cited the bare '
        'ZMod type.'),
    'ernst-crt-groups': (
        ['Group.isCyclic_prod_iff', 'zmodCyclicMulEquiv'],
        'reformulated', 0.75,
        'Z_m x Z_n ~= Z_mn iff coprime: isCyclic_prod_iff gives product-cyclic '
        'iff coprime orders, zmodCyclicMulEquiv converts cyclic to Z_mn form; '
        'no single declaration states the elementary CRT isomorphism. v1 '
        'cited isCyclic_prod_iff alone as exact.'),
    'ernst-zn-is-group': (
        ['ZMod', 'ZMod.instIsAddCyclic'],
        'exact', 0.85,
        'Z_n is ZMod n; the cyclic-group structure is ZMod.instIsAddCyclic '
        '(additive cyclic instance). v1 cited bare ZMod.'),
    'ernst-unique-identity': (
        [], 'none', 0.9,
        'identity uniqueness in a group is not a mathlib lemma (the identity '
        'is part of the structure). v1 cited unique_one, which is about '
        'Unique-typed default values — wrong content. Consistent with the '
        'judson v3.1 row, which is none.'),
    'ernst-unique-inverse': (
        ['eq_inv_of_mul_eq_one_left'],
        'reformulated', 0.8,
        'inverse uniqueness in the form a * b = 1 implies a = b^-1. v1 cited '
        'inv_unique, a commutative-monoid lemma about right inverses — wrong '
        'shape.'),
    'ernst-sn-is-group': (
        ['Equiv.Perm.permGroup', 'Fintype.card_perm'],
        'exact', 0.9,
        'the permutation group instance is Equiv.Perm.permGroup and the order '
        'is Fintype.card_perm. v1 cited Pi.group, the product-group instance — '
        'wrong structure entirely.'),
    'ernst-hom-from-field-injective': (
        ['RingHom.injective'],
        'reformulated', 0.7,
        'boundary node RingHom.injective: homomorphisms out of a field are '
        'injective when nonzero. v1 cited the bare RingHom.ker definition.'),
    'ernst-field-iff-trivial-ideals': (
        ['Ideal.eq_bot_or_top', 'Ring.isField_iff_isSimpleOrder_ideal'],
        'reformulated', 0.8,
        'forward: ideals of a field are bottom or top (Ideal.eq_bot_or_top); '
        'the iff characterization is Ring.isField_iff_isSimpleOrder_ideal in '
        'simple-order form. v1 cited the maximal-ideal-quotient criterion, '
        'which is a different theorem.'),
    'ernst-infinite-cyclic-is-z': (
        ['zmodCyclicMulEquiv'],
        'reformulated', 0.8,
        'zmodCyclicMulEquiv: IsCyclic G gives Multiplicative (ZMod (Nat.card '
        'G)) ~= G; for infinite G, Nat.card is 0 and ZMod 0 is Z. Matches the '
        'judson v3.1 realization. v1 cited the bare zpowersHom construction.'),
    'ernst-coset': (
        [], 'none', 0.8,
        'v1 cited QuotientGroup.leftRel, the equivalence relation, not the '
        'coset itself. mathlib has no standalone coset object in scope '
        '(cosets are set-images); consistent with the judson row being none.'),
    'products_quotients-theorem-21': (
        ['Subgroup.instNormalCenter'],
        'exact', 0.9,
        'the center is normal in G is exactly the instance '
        'Subgroup.instNormalCenter. v1 cited the bare center definition.'),
    'products_quotients-theorem-19': (
        ['QuotientGroup.Quotient.commGroup'],
        'exact', 0.85,
        'quotients of abelian groups are abelian is the instance '
        'QuotientGroup.Quotient.commGroup. v1 cited QuotientGroup.Quotient.'
        'group, which carries no commutativity.'),
    'products_quotients-theorem-11': (
        [], 'none', 0.85,
        'Z_m as a product of prime-power cyclics: no factorization '
        'declaration of this form in scope.'),
    'products_quotients-theorem-17': (
        ['QuotientGroup.quotientBot'],
        'partial', 0.85,
        'G/{e} ~= G is QuotientGroup.quotientBot; the G/G trivial case is '
        'unrealized in scope.'),
    'families-corollary-7': (
        ['isSimpleGroup_of_prime_card'],
        'reformulated', 0.75,
        'prime-order groups have no proper nontrivial subgroups; mathlib '
        'states the simplicity form (no nontrivial NORMAL subgroups), '
        'equivalent here only through Lagrange. Honest reformulation.'),
    'families-theorem-25': (
        ['DihedralGroup.nat_card'],
        'partial', 0.85,
        'the order claim is DihedralGroup.nat_card (|D_n| = 2n); the '
        'non-abelianness claim is unrealized in scope. v1 cited the bare '
        'DihedralGroup definition.'),
    'families-theorem-27': (
        ['DihedralGroup.orderOf_r', 'DihedralGroup.orderOf_sr'],
        'partial', 0.8,
        'rotation orders are DihedralGroup.orderOf_r, reflection orders '
        'DihedralGroup.orderOf_sr; the srs = r^-1 relation claim is '
        'unrealized in scope.'),
    'families-theorem-23': (
        ['Commute.exists_orderOf_eq_lcm'],
        'reformulated', 0.7,
        'the maximal-order divisibility fact in finite abelian groups; '
        'mathlib gives the existence of an element of lcm order, from which '
        'the divisibility formulation follows but is not stated directly.'),
    'homomorphisms-theorem-10': (
        [], 'none', 0.85,
        'the order of the image divides the order of the source group: a '
        'composite of Lagrange facts with no direct mathlib lemma in scope. '
        'v1 cited card_subgroup_dvd_card, which is Lagrange proper — wrong '
        'content.'),
    'homomorphisms-theorem-3': (
        [], 'none', 0.85,
        'same divisibility-of-image family; no direct realization in scope.'),
    'homomorphisms-theorem-same-image': (
        [], 'none', 0.85,
        'fibers of a homomorphism are cosets of the kernel: no single '
        'declaration in scope states this. v1 cited MonoidHom.eq_iff.'),
    'intro_rings-theorem-2': (
        ['neg_eq_neg_one_mul'],
        'partial', 0.85,
        'the -a = (-1)a identity is neg_eq_neg_one_mul; the uniqueness-of-'
        'unity claim is not a mathlib lemma (unity is part of the Ring '
        'structure). v1 cited unique_one, which is about Unique types — '
        'wrong content.'),
    'subgroups_isomorphisms-theorem-5': (
        [], 'none', 0.8,
        'subgroups of abelian groups are abelian: the subtype commutativity '
        'instance is out of scope. v1 cited Subgroup.comap — wrong content.'),
    'subgroups_isomorphisms-theorem-18': (
        [], 'none', 0.8,
        'isomorphic images of abelian groups are abelian: no transfer lemma '
        'in scope. v1 cited the bare Subgroup.map construction.'),
    'families-theorem-4': (
        [], 'none', 0.85,
        'having no proper nontrivial subgroups implies cyclic: no mathlib '
        'lemma in scope. v1 cited isCyclic_of_prime_card — wrong content '
        '(primality is a stronger hypothesis).'),
    'families-theorem-10': (
        [], 'none', 0.9,
        'R_n cyclic: mathlib has no rotation-group object in scope (the '
        'dihedral rotation subgroup is not a declared structure here).'),
    'families-theorem-12': (
        [], 'none', 0.85,
        'infinite cyclic iff all powers distinct: no realization in scope. '
        'v1 cited the bare zpowersHom construction.'),
    'families-theorem-zn-iso-to-rn': (
        [], 'none', 0.85,
        'Z_n ~= R_n: no rotation-group object in scope (see theorem-10).'),
    'families-theorem-subgroups-gcd': (
        [], 'none', 0.85,
        'the gcd characterization of equal generated subgroups: no '
        'realization in scope. v1 cited orderOf_pow — adjacent but not the '
        'statement.'),
    'families-corollary-8': (
        [], 'none', 0.85,
        'R_n as a subgroup of D_n: the rotation subgroup is not a declared '
        'structure in scope. v1 cited the bare zpowers construction.'),
    'products_quotients-theorem-2': (
        ['MulEquiv.prodComm'],
        'exact', 0.9,
        'G1 x G2 ~= G2 x G1 is exactly MulEquiv.prodComm. (Kept from v1; '
        'listed here to pin against the theorem-3 confusion.)'),
    'ernst-homomorphism-properties': (
        ['MonoidHom.map_one', 'MonoidHom.map_inv', 'MonoidHom.range'],
        'partial', 0.9,
        'identity, inverse and image-subgroup claims realized; the inverse-'
        'image claim has no realization in scope.'),
    'ernst-exponent-laws': (
        ['zpow_add', 'zpow_neg', 'zpow_mul'],
        'exact', 0.9,
        'the three power laws individually. (v1 realization set kept; pinned '
        'here with full claim coverage.)'),
    'ernst-order-of-permutation': (
        ['Equiv.Perm.Disjoint.orderOf'],
        'reformulated', 0.8,
        'the lcm-of-disjoint-orders theorem in mathlib is binary (two '
        'commuting disjoint permutations); Ernst states it for an m-fold '
        'disjoint cycle decomposition, the iterated form.'),
}


# --- coverage-driven downgrades (v1 realization kept, label corrected) ------
DOWNGRADES = {
    'cosets_lagrange_normal-theorem-3': ('partial',
        'right-coset half of the equivalence-class claim unrealized in scope.'),
    'cosets_lagrange_normal-theorem-coset-representative': ('partial',
        'only the coset-equality characterization is realized '
        '(leftCoset_eq_iff / QuotientGroup.eq); membership facts unrealized.'),
    'ernst-coset-multiplication-well-defined': ('partial',
        'the forward direction is the quotient group instance; the converse '
        '(well-definedness forces normality) is unrealized in scope.'),
    'ernst-cosets-same-size': ('partial',
        'left cosets realized (leftCosetEquivSubgroup); right-coset '
        'cardinality unrealized in scope.'),
    'ernst-fundamental-theorem-abelian': ('partial',
        'decomposition existence realized; uniqueness up to rearrangement '
        'unrealized in scope.'),
    'ernst-quotient-ring': ('partial',
        'the quotient ring construction is realized; the converse '
        '(well-defined operations force I to be an ideal) is unrealized.'),
    'ernst-second-isomorphism-theorem': ('partial',
        'the isomorphism itself is realized; the bundled normality facts '
        '(N normal in HN, H n N normal in H) are unrealized in scope.'),
    'ernst-subgroup-intersection': ('partial',
        'the intersection subgroup is realized; the largest-subgroup '
        '(universal) property is unrealized in scope.'),
    'ernst-third-isomorphism-theorem': ('partial',
        'the isomorphism is realized; the H/K-normal-in-G/K premise fact '
        'is unrealized in scope.'),
    'ernst-transpositions-generate': ('partial',
        'generation by all transpositions is realized; the adjacent-'
        'transposition refinement is unrealized in scope.'),
    'families-corollary-9': ('partial',
        'same refinement gap as ernst-transpositions-generate.'),
    'families-theorem-generators-dn': ('partial',
        'rotation-plus-reflection generation realized through the '
        'DihedralGroup construction; the two-adjacent-reflections '
        'presentation unrealized in scope.'),
}


# --- placeholder-text rewrites (content unchanged, v1 justification was a
# --- placeholder stub) ------------------------------------------------------
JUSTIFICATION_REWRITES = {
    'ernst-finite-domain-is-field':
        'finite integral domains are fields. Realized by Finite.isField_of_domain '
        '(mathlib proves the finite case through the artinian/nonzero-divisor '
        'argument); consistent with the judson v1.2 alignment of the same theorem.',
    'ernst-fundamental-theorem-abelian':
        'fundamental theorem of finite abelian groups. Existence of the '
        'prime-power decomposition is AddCommGroup.equiv_directSum_zmod_of_finite; '
        'the uniqueness-up-to-rearrangement claim has no realization in scope.',
    'ernst-ideal-iff-contains-unit':
        'an ideal equals R iff it contains a unit. In mathlib the criterion is '
        'stated for 1: Ideal.eq_top_iff_one (I = top iff 1 in I); a unit in I '
        'implies 1 in I by absorption.',
    'ernst-index-two-normal':
        'subgroups of index 2 are normal: Subgroup.normal_of_index_eq_two '
        'states exactly this.',
    'ernst-injective-iff-trivial-kernel':
        'injectivity iff trivial kernel is MonoidHom.ker_eq_bot_iff, the '
        'group-homomorphism kernel criterion.',
    'ernst-prime-iff-domain':
        'P prime iff R/P is an integral domain: '
        'Ideal.Quotient.isDomain_iff_prime states exactly this.',
    'families-theorem-30':
        'the order of a k-cycle is k: Equiv.Perm.IsCycle.orderOf states exactly '
        'this.',
    'products_quotients-theorem-22':
        'G/Z(G) cyclic implies G abelian: commGroupOfCyclicCenterQuotient '
        'constructs the commutative group structure from a cyclic central '
        'quotient.',
}
