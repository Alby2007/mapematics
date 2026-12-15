# Alignment review sample (reviewed by Claude)

Reviewer: Claude Opus 5.5, a different model from the one that made the alignments (SWE-2.1 Max). Not a human review. Every claim that a better declaration exists was checked against data/mathlib/nodes.full.jsonl at the pinned commit.

40 alignments drawn by seeded random (seed 20240501), stratified across
labels and confidence buckets. For each: compare the two statements, then fill
in the `verdict:` line with `ok` (the label and realization are right),
`wrong`, or `unsure`.

## 1. `automorphism` — proposed: **exact** (confidence 0.9)

Judson (automorphism):
> An automorphism of a group $G$ is an isomorphism with itself. Prove that complex conjugation is an automorphism of the additive group of complex numbers; that is, show that the map $\phi( a + bi ) = a - bi$ is an isomorphism from ${\mathbb C}$ to ${\mathbb C}$.

mathlib `MulAut` (defines):
> (M : Type u_7) → [Mul M] → Type u_7

Justification: MulAut G is exactly the automorphism group

verdict: ok
note: Right declaration. Minor: MulAut only needs [Mul M], so by the brief's own rule (see #18 MonoidHom) this is arguably more_general. Same nit applies to #5.

## 2. `burnside-counting-theorem` — proposed: **exact** (confidence 0.95)

Judson (Burnside):
> Let $G$ be a finite group acting on a set $X$ and let $k$ denote the number of orbits of $X$. Then k = \frac{1}{|G|} \sum_{g \in G} |X_g|.

mathlib `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group` (defines):
> ∀ (G : Type u) (X : Type v) [inst : Group G] [inst_1 : MulAction G X] [inst_2 : Fintype G] [inst_3 : (g : G) → Fintype ↑(MulAction.fixedBy X g)] [inst_4 : Fintype (Quotient (MulAction.orbitRel G X))], ∑ g, Fintype.card ↑(MulAction.fixedBy X g) = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G

Justification: MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group is exactly the Burnside counting formula; yaml-seeded

verdict: ok
note: Same formula rearranged (sum = orbits * |G|).

## 3. `canonical-homomorphism` — proposed: **exact** (confidence 0.8)

Judson (canonical homomorphism):
> Let $H$ be a normal subgroup of $G$. Define the naturalHomomorphismnatural or canonical homomorphismHomomorphismcanonical \phi: G \rightarrow G/H by \phi(g) = gH. This is indeed a homomorphism, since \phi( g_1 g_2 ) = g_1 g_2 H = g_1 H g_2 H = \phi( g_1) \phi( g_2 ). The kernel of this homomorphism is $H$. The following theorems describe the relationships between group homomorphisms, normal subgro

mathlib `QuotientGroup.mk` (defines):
> {α : Type u_1} → [inst : Group α] → {s : Subgroup α} → α → α ⧸ s

Justification: same map as the natural homomorphism, QuotientGroup.mk; Judson treats natural and canonical as synonyms

verdict: wrong
note: Near miss. QuotientGroup.mk is the bare function to the quotient (works for any subgroup). The canonical homomorphism is QuotientGroup.mk' : G →* G ⧸ N, which is in the data.

## 4. `cauchy-theorem` — proposed: **exact** (confidence 0.9)

Judson (Cauchy):
> Let $G$ be a finite group and $p$ a prime such that $p$ divides the order of $G$. Then $G$ contains a subgroup of order $p$.

mathlib `exists_prime_orderOf_dvd_card` (defines):
> ∀ {G : Type u_3} [inst : Group G] [inst_1 : Fintype G] (p : ℕ) [hp : Fact (Nat.Prime p)], p ∣ Fintype.card G → ∃ x, orderOf x = p

Justification: exists_prime_orderOf_dvd_card is exactly Cauchy's theorem

verdict: ok
note: Element of order p vs subgroup of order p is equivalent; reformulated would be slightly more precise.

## 5. `conjugacy-class` — proposed: **exact** (confidence 0.9)

Judson (conjugacy class):
> Now consider the special case in which $G$ acts on itself by conjugation, $(g,x) \mapsto gxg^{-1}$. The centerGroupcenter of of $G$, Z(G) = \{x: xg = gx \text{ for all } g \in G \}, is the set of points that are fixed by conjugation. The nontrivial orbits of the action are called the conjugacy classesConjugacy classes of $G$. If $x_1, \ldots, x_k$ are representatives from each of the nontrivial co

mathlib `ConjClasses` (defines):
> (α : Type u_1) → [Monoid α] → Type u_1

Justification: ConjClasses is exactly the type of conjugacy classes

verdict: ok
note: Correct. Same generality nit as #1 (Monoid).

## 6. `cyclic-proposition-subgrp-order` — proposed: **exact** (confidence 0.8)

Judson (Cyclic Groups: proposition 1):
> Let $G$ be a cyclic group of order $n$ and suppose that $a$ is a generator for $G$. Then $a^k=e$ if and only if $n$ divides $k$.

mathlib `orderOf_dvd_iff_pow_eq_one` (defines):
> ∀ {G : Type u_1} [inst : Monoid G] {x : G} {n : ℕ}, orderOf x ∣ n ↔ x ^ n = 1

Justification: orderOf_dvd_iff_pow_eq_one is exactly a^k=e iff the order divides k

verdict: wrong
note: Right declaration, wrong label. Mathlib's lemma holds for any element of any monoid, not just a generator of a cyclic group: more_general.

## 7. `inner-automorphism` — proposed: **exact** (confidence 0.85)

Judson (inner automorphism):
> Let $G$ be a group and $g \in G$. Define a map $i_g: G \rightarrow G$ by $i_g(x) = g x g^{-1}$. Prove that $i_g$ defines an automorphism of $G$. Such an automorphism is called an inner automorphism. The set of all inner automorphisms is denoted by $\inn(G)$. $i_g$ $i_g(x) = gxg^{-1}$ $\inn(G)$ inner automorphism group of a group $G$

mathlib `MulAut.conj` (defines):
> {G : Type u_3} → [inst : Group G] → G →* MulAut G

Justification: MulAut.conj is conjugation by a fixed element, exactly Judson's inner automorphism

verdict: ok
note: MulAut.conj g is exactly i_g.

## 8. `integers-mod-n` — proposed: **exact** (confidence 0.7)

Judson (Groups: example 1):
> The following examples illustrate integer arithmetic modulo $n$: $7 + 4 & \equiv 1 \pmod{ 5} & 7 \cdot 3 & \equiv 1 \pmod{ 5}$ $3 + 5 & \equiv 0 \pmod{ 8} & 3 \cdot 5 & \equiv 7 \pmod{ 8}$ $3 + 4 & \equiv 7 \pmod{ 12} & 3 \cdot 4 & \equiv 0 \pmod{ 12}$. In particular, notice that it is possible that the product of two nonzero numbers modulo $n$ can be equivalent to $0$ modulo $n$.

mathlib `ZMod` (defines):
> (no statement)

Justification: ZMod n is exactly the integers mod n; boundary node since ZMod is outside the extraction scope

verdict: ok

## 9. `isomorph-theorem-7` — proposed: **exact** (confidence 0.85)

Judson (Isomorphisms: proposition 1):
> Let $G$ and $H$ be groups. The set $G \times H$ is a group under the operation $(g_1, h_1)(g_2, h_2) = (g_1 g_2, h_1 h_2)$ where $g_1, g_2 \in G$ and $h_1, h_2 \in H$.

mathlib `Prod.instGroup` (defines):
> {G : Type u_1} → {H : Type u_2} → [Group G] → [Group H] → Group (G × H)

Justification: Prod.instGroup is exactly the componentwise product group structure

verdict: ok

## 10. `normal-subgroup` — proposed: **exact** (confidence 0.95)

Judson (normal subgroup):
> A subgroup $H$ of a group $G$ is normalSubgroupnormalNormal subgroup in G if $gH = Hg$ for all $g \in G$. That is, a normal subgroup of a group $G$ is one in which the right and left cosets are precisely the same.

mathlib `Subgroup.Normal` (defines):
> {G : Type u_1} → [inst : Group G] → Subgroup G → Prop

Justification: Subgroup.Normal is exactly Judson's normal subgroup

verdict: ok
note: Mathlib defines it via conjugation; equivalent to gH = Hg.

## 11. `normalizer` — proposed: **exact** (confidence 0.95)

Judson (normalizer):
> The set $N(H)$ normalizer of s subgroup $H$ N(H) = \{ g \in G: g H g^{-1} = H\} is a subgroup of $G$ called the the normalizerSubgroupnormalizer ofNormalizer of $H$ in $G$. Notice that $H$ is a normal subgroup of $N(H)$. In fact, $N(H)$ is the largest subgroup of $G$ in which $H$ is normal.

mathlib `Subgroup.normalizer` (defines):
> {G : Type u_1} → [inst : Group G] → Set G → Subgroup G

Justification: Subgroup.normalizer is exactly the normalizer

verdict: ok

## 12. `permutation` — proposed: **exact** (confidence 0.85)

Judson (permutation):
> Let us find the symmetries of the equilateral triangle $\bigtriangleup ABC$. To find a symmetry of $\bigtriangleup ABC$, we must first examine the permutations of the vertices $A$, $B$, and $C$ and then ask if a permutation extends to a symmetry of the triangle. Recall that a permutation of a set $S$ is a one-to-one and onto map $\pi:S \rightarrow S$. The three vertices have $3! = 6$ permutations,

mathlib `Equiv.Perm` (defines):
> (no statement)

Justification: a permutation of a type is exactly an Equiv.Perm self-equivalence; boundary node since Equiv is out of scope

verdict: ok

## 13. `third-sylow-theorem` — proposed: **exact** (confidence 0.9)

Judson (Third Sylow Theorem):
> Let $G$ be a finite group and let $p$ be a prime dividing the order of $G$. Then the number of Sylow $p$-subgroups is congruent to $1 \pmod{p}$ and divides $|G|$.

mathlib `card_sylow_modEq_one` (defines):
> ∀ (p : ℕ) (G : Type u_1) [inst : Group G] [Fact (Nat.Prime p)] [Finite (Sylow p G)], Nat.card (Sylow p G) ≡ 1 [MOD p]

Justification: card_sylow_modEq_one is exactly the counting part of the third Sylow theorem; yaml-seeded

verdict: wrong
note: Only half the theorem. card_sylow_modEq_one covers the 1 mod p part; the divisibility part is Sylow.card_dvd_index, which is in the data. Should list both, or label more_specific.

## 14. `transitive-action` — proposed: **exact** (confidence 0.9)

Judson (transitive action):
> A subgroup $H$ of $S_X$ is transitive if for every $x, y \in X$, there exists a $\sigma \in H$ such that $\sigma(x) = y$. Prove that $\langle \sigma \rangle$ is transitive if and only if ${\mathcal O}_{x, \sigma} = X$ for some $x \in X$.

mathlib `MulAction.IsPretransitive` (defines):
> (M : Type u_5) → (α : Type u_6) → [SMul M α] → Prop

Justification: MulAction.IsPretransitive is exactly transitivity of an action

verdict: ok
note: Pretransitive vs transitive differs only on the empty set.

## 15. `conjugate-elements` — proposed: **more_general** (confidence 0.7)

Judson (conjugate elements):
> Show that any two permutations $\alpha, \beta \in S_n$ have the same cycle structure if and only if there exists a permutation $\gamma$ such that $\beta = \gamma \alpha \gamma^{-1}$. If $\beta = \gamma \alpha \gamma^{-1}$ for some $\gamma \in S_n$, then $\alpha$ and $\beta$ are conjugate.

mathlib `IsConj` (defines):
> {α : Type u} → [Monoid α] → α → α → Prop

Justification: mathlib's IsConj predicate works in monoids, not only groups

verdict: ok

## 16. `fermat-little-theorem` — proposed: **more_general** (confidence 0.7)

Judson (Fermat's Little Theorem):
> Let $p$ be any prime number and suppose that $p \notdivide a$ ($p$ does not divide $a$). $a \notdivide b$ $a$ does not divide $b$ Then a^{p-1} \equiv 1 \pmod{ p }. Furthermore, for any integer $b$, $b^p \equiv b \pmod{ p}$.

mathlib `pow_card_eq_one` (characterizes):
> ∀ {G : Type u_1} [inst : Group G] [inst_1 : Fintype G] {x : G}, x ^ Fintype.card G = 1

Justification: the little Fermat theorem is the prime case of pow_card_eq_one applied to units of ZMod p

verdict: ok
note: Defensible given scope: the direct ZMod version lives outside the extracted modules. Covers a^(p-1)=1 but not the b^p = b part.

## 17. `fundamental-theorem-finite-abelian-groups` — proposed: **more_general** (confidence 0.8)

Judson (Fundamental Theorem of Finite Abelian Groups):
> Every finite abelian group $G$ is isomorphic to a direct product of cyclic groups of the form {\mathbb Z}_{p_1^{ \alpha_1 }} \times {\mathbb Z}_{p_2^{ \alpha_2 }} \times \cdots \times {\mathbb Z}_{p_n^{ \alpha_n }} here the $p_i$'s are primes (not necessarily distinct).

mathlib `AddCommGroup.equiv_free_prod_directSum_zmod` (defines):
> ∀ (G : Type u) [inst : AddCommGroup G] [hG : AddGroup.FG G], ∃ n ι x p, ∃ (_ : ∀ (i : ι), Nat.Prime (p i)), ∃ e, Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i))

Justification: mathlib proves it for finitely generated abelian groups, a strict generalization of the finite case

verdict: wrong
note: Missed an exact match in scope: AddCommGroup.equiv_directSum_zmod_of_finite (Mathlib/GroupTheory/FiniteAbelian/Basic.lean) is the finite case. Should be exact.

## 18. `homomorphism` — proposed: **more_general** (confidence 0.85)

Judson (homomorphism):
> A homomorphismGrouphomomorphism ofHomomorphismof groups between groups $(G, \cdot)$ and $(H, \circ)$ is a map $\phi:G \rightarrow H$ such that \phi( g_1 \cdot g_2 ) = \phi( g_1 ) \circ \phi( g_2 ) for $g_1, g_2 \in G$. The range of $\phi$ in $H$ is called the homomorphic imageHomomorphic image of $\phi$.

mathlib `MonoidHom` (defines):
> (M : Type u_10) → (N : Type u_11) → [MulOne M] → [MulOne N] → Type (max u_10 u_11)

Justification: MonoidHom is defined for monoids, not only groups

verdict: ok

## 19. `permute-example-d4-group` — proposed: **more_general** (confidence 0.55)

Judson (Permutation Groups: example 9):
> The group of rigid motions of a square, $D_4$, consists of eight elements. With the vertices numbered $1$, $2$, $3$, $4$ (the referenced result), the rotations are $r & = (1 \, 2 \, 3 \, 4)$ $r^2 & = (1 \, 3)(2 \, 4)$ $r^3 & = (1 \, 4 \, 3 \, 2)$ $r^4 & = (1)$ and the reflections are $s_1 & = (2 \, 4)$ $s_2 & = (1 \, 3)$. The order of $D_4$ is $8$. The remaining two elements are $r s_1 & = (1 \, 2

mathlib `DihedralGroup` (defines):
> ℕ → Type

Justification: mathlib DihedralGroup n is the abstract family by generators and relations; the example is the concrete D4 of the square

verdict: ok
note: DihedralGroup 4 has order 8, matches.

## 20. `quaternion-group` — proposed: **more_general** (confidence 0.85)

Judson (quaternion group):
> Let $1 & = \begin{pmatrix} 1 & 0\\ 0 & 1 \end{pmatrix} \qquad I = \begin{pmatrix} 0 & 1\\ -1 & 0 \end{pmatrix}$ $J & = \begin{pmatrix} 0 & i\\ i & 0 \end{pmatrix} \qquad K = \begin{pmatrix} i & 0\\ 0 & -i \end{pmatrix}$, where $i^2 = -1$. Then the relations $I^2 = J^2 = K^2 = -1$, $IJ=K$, $JK = I$, $KI = J$, $JI = -K$, $KJ = -I$, and $IK = -J$ hold. The set $Q_8$ the group of quaternions $Q_8 = \{

mathlib `QuaternionGroup` (defines):
> ℕ → Type

Justification: mathlib's QuaternionGroup n is the generalized quaternion group of order 4n; Judson's Q8 is the n=2 case

verdict: ok
note: QuaternionGroup 2 is Q8.

## 21. `cauchy-theorem-abelian-case` — proposed: **more_specific** (confidence 0.6)

Judson (The Structure of Groups: lemma 1):
> Let $G$ be a finite abelian group of order $n$. If $p$ is a prime that divides $n$, then $G$ contains an element of order $p$.

mathlib `exists_prime_orderOf_dvd_card` (characterizes):
> ∀ {G : Type u_3} [inst : Group G] [inst_1 : Fintype G] (p : ℕ) [hp : Fact (Nat.Prime p)], p ∣ Fintype.card G → ∃ x, orderOf x = p

Justification: mathlib's exists_prime_orderOf_dvd_card is the full Cauchy theorem, of which the abelian case is a special case; inverted generality

verdict: wrong
note: Generality direction inverted. Mathlib has the full Cauchy theorem, so mathlib is MORE general: label should be more_general, not more_specific. The justification even notes the inversion.

## 22. `klein-four-group` — proposed: **more_specific** (confidence 0.6)

Judson (Groups: example 14):
> One way of telling whether or not two groups are the same is by examining their subgroups. Other than the trivial subgroup and the group itself, the group ${\mathbb Z}_4$ has a single subgroup consisting of the elements $0$ and $2$. From the group ${\mathbb Z}_2$, we can form another group of four elements as follows. As a set this group is ${\mathbb Z}_2 \times {\mathbb Z}_2$. We perform the grou

mathlib `alternatingGroup.kleinFour` (defines):
> (α : Type u_1) → [inst : DecidableEq α] → [inst_1 : Fintype α] → Subgroup ↥(alternatingGroup α)

Justification: mathlib only has the Klein four group as alternatingGroup.kleinFour inside A4, not standalone

verdict: wrong
note: Justification is false. Mathlib has IsKleinFour (Mathlib/GroupTheory/SpecificGroups/KleinFour.lean), in the data, which is the standalone notion.

## 23. `actions-example-permute` — proposed: **none** (confidence 0.9)

Judson (Group Actions: example 6):
> Let $G$ be the permutation group defined by G =\{(1), (1 \, 2 \, 3), (1 \, 3 \, 2), (4 \, 5), (1 \, 2 \, 3)(4 \, 5), (1 \, 3 \, 2)(4 \, 5) \} and $X = \{ 1, 2, 3, 4, 5\}$. Then $X$ is a $G$-set. The orbits are ${\mathcal O}_1 = {\mathcal O}_2 = {\mathcal O}_3 =\{1, 2, 3\}$ and ${\mathcal O}_4 = {\mathcal O}_5 = \{4, 5\}$.

mathlib: *(no realization — labelled none)*

Justification: worked computation or illustration specific to the textbook; no declarable counterpart in the extraction scope

verdict: ok
note: Worked example.

## 24. `commutative-diagram` — proposed: **none** (confidence 0.9)

Judson (commutative diagram):
> Mathematicians often use diagrams called commutative diagramsCommutative diagrams to describe such theorems. The following diagram commutes since $\psi = \eta \phi$.

mathlib: *(no realization — labelled none)*

Justification: commutative diagrams are informal meta-notation; mathlib states commutation as equation lemmas

verdict: ok

## 25. `cyclic-example-polar-mult` — proposed: **none** (confidence 0.9)

Judson (Cyclic Groups: example 9):
> If $z = 3 \cis( \pi / 3 )$ and $w = 2 \cis(\pi / 6 )$, then $zw = 6 \cis( \pi / 2 ) = 6i$.

mathlib: *(no realization — labelled none)*

Justification: worked computation or illustration specific to the textbook; no declarable counterpart in the extraction scope

verdict: ok
note: Worked example.

## 26. `isomorph-example-z4` — proposed: **none** (confidence 0.9)

Judson (Isomorphisms: example 1):
> To show that ${\mathbb Z}_4 \cong \langle i \rangle$, define a map $\phi: {\mathbb Z}_4 \rightarrow \langle i \rangle$ by $\phi(n) = i^n$. We must show that $\phi$ is bijective and preserves the group operation. The map $\phi$ is one-to-one and onto because $\phi(0) & = 1$ $\phi(1) & = i$ $\phi(2) & = -1$ $\phi(3) & = -i$. Since \phi(m + n) = i^{m+n} = i^m i^n = \phi(m) \phi( n), the group operati

mathlib: *(no realization — labelled none)*

Justification: worked computation or illustration specific to the textbook; no declarable counterpart in the extraction scope

verdict: ok
note: Worked example.

## 27. `cayley-theorem` — proposed: **reformulated** (confidence 0.8)

Judson (Cayley):
> Every group is isomorphic to a group of permutations.

mathlib `Equiv.Perm.subgroupOfMulAction` (defines):
> (G : Type u_1) → (H : Type u_2) → [inst : Group G] → [inst_1 : MulAction G H] → [FaithfulSMul G H] → G ≃* ↥(MulAction.toPermHom G H).range

mathlib `MulAction.toPerm_injective` (characterizes):
> ∀ {α : Type u_5} {β : Type u_6} [inst : Group α] [inst_1 : MulAction α β] [FaithfulSMul α β], Function.Injective MulAction.toPerm

Justification: mathlib's version is the embedding of any group into its permutation type via the regular action (Equiv.Perm.subgroupOfMulAction)

verdict: ok

## 28. `cosets-theorem-4` — proposed: **reformulated** (confidence 0.6)

Judson (Cosets and Lagrange's Theorem: proposition 1):
> Let $H$ be a subgroup of $G$ with $g \in G$ and define a map $\phi:H \rightarrow gH$ by $\phi(h) = gh$. The map $\phi$ is bijective; hence, the number of elements in $H$ is the same as the number of elements in $gH$.

mathlib `Group` (characterizes):
> Type u_2 → Type u_2

Justification: bijectivity of coset translation is left multiplication being a permutation in mathlib, not a coset-specific theorem

verdict: wrong
note: Sample is stale: this now reads none in alignment.jsonl. Both versions are wrong. Subgroup.leftCosetEquivSubgroup : g • s ≃ s is in the data and is exactly this proposition.

## 29. `cosets-theorem-cycle-length-theorem` — proposed: **reformulated** (confidence 0.7)

Judson (Cosets and Lagrange's Theorem: theorem 4):
> Two cycles $\tau$ and $\mu$ in $S_n$ have the same length if and only if there exists a $\sigma \in S_n$ such that $\mu = \sigma \tau \sigma^{-1}$.

mathlib `Equiv.Perm.IsCycle.conj` (characterizes):
> ∀ {α : Type u_2} {f g : Equiv.Perm α}, f.IsCycle → (g * f * g⁻¹).IsCycle

Justification: conjugacy of permutations is governed by cycle type in mathlib (cycleType determines the conjugacy class), not length alone for individual cycles

verdict: wrong
note: Wrong lemma. IsCycle.conj only says a conjugate of a cycle is a cycle. Equiv.Perm.IsCycle.isConj_iff (cycles are conjugate iff same support size) is the exact match and is in the data.

## 30. `dihedral-group` — proposed: **reformulated** (confidence 0.8)

Judson (dihedral group):
> Another special type of permutation group is the dihedral group. Recall the symmetry group of an equilateral triangle in the referenced result. Such groups consist of the rigid motions of a regular $n$-sided polygon or $n$-gon. For $n = 3, 4, \ldots$, we define the nth dihedral groupGroupdihedral to be the group of rigid motions of a regular $n$-gon. We will denote this group by $D_n$. $D_n$ the d

mathlib `DihedralGroup` (defines):
> ℕ → Type

Justification: mathlib's DihedralGroup n is defined abstractly by generators and relations, not as symmetries of the n-gon

verdict: ok

## 31. `groups-proposition-3` — proposed: **reformulated** (confidence 0.65)

Judson (Groups: proposition 3):
> If $g$ is any element in a group $G$, then the inverse of $g$, denoted by $g^{-1}$, is unique.

mathlib `Group` (characterizes):
> Type u_2 → Type u_2

Justification: uniqueness of inverses follows from the group axioms in mathlib, no standalone theorem

verdict: wrong
note: Sample is stale: now none. Both wrong. eq_inv_of_mul_eq_one_left (and inv_unique for the commutative case) are in the data.

## 32. `isomorph-theorem-1` — proposed: **reformulated** (confidence 0.7)

Judson (Isomorphisms: theorem 1):
> Let $\phi: G \rightarrow H$ be an isomorphism of two groups. Then the following statements are true. $\phi^{-1}: H \rightarrow G$ is an isomorphism. $|G| = |H|$. If $G$ is abelian, then $H$ is abelian. If $G$ is cyclic, then $H$ is cyclic. If $G$ has a subgroup of order $n$, then $H$ has a subgroup of order $n$.

mathlib `MulEquiv` (characterizes):
> (M : Type u_9) → (N : Type u_10) → [Mul M] → [Mul N] → Type (max u_10 u_9)

Justification: inverse, cardinality, and abelianness transfer are separate MulEquiv lemmas in mathlib, not a collected list

verdict: wrong
note: Attaches the ambient MulEquiv structure to a result concept, which the agent's own realization rule forbids. The individual facts exist as separate lemmas (e.g. MulEquiv.isCyclic is in the data).

## 33. `isomorph-theorem-2` — proposed: **reformulated** (confidence 0.55)

Judson (Isomorphisms: theorem 2):
> All cyclic groups of infinite order are isomorphic to ${\mathbb Z}$.

mathlib `Int.instAddCommGroup` (characterizes):
> AddCommGroup ℤ

Justification: infinite cyclic groups being isomorphic to Z was not found as a stated theorem in scope; closest is the additive integers instance

verdict: wrong
note: Int.instAddCommGroup is not this theorem. zmodCyclicMulEquiv (ZMod (Nat.card G) ≃* G for cyclic G) covers it, since Nat.card of an infinite group is 0 and ZMod 0 = Z.

## 34. `left-coset` — proposed: **reformulated** (confidence 0.7)

Judson (left coset):
> Let $G$ be a group and $H$ a subgroup of $G$. Define a left cosetCosetleft of $H$ with representativeCosetrepresentative $g \in G$ to be the set gH = \{ gh: h \in H \}. Right cosetsCosetright can be defined similarly by Hg = \{ hg: h \in H \}. If left and right cosets coincide or if it is clear from the context to which type of coset that we are referring, we will use the word coset without specif

mathlib `Subgroup` (characterizes):
> (G : Type u_3) → [Group G] → Type u_3

Justification: mathlib treats cosets as pointwise translates a * H of the subgroup as a set, not a named type

verdict: wrong
note: Sample is stale: now none. Both wrong. Mathlib represents cosets as g • (H : Set G) with QuotientGroup.leftRel; the concept exists, it's just not a named type.

## 35. `p-subgroup` — proposed: **reformulated** (confidence 0.65)

Judson (p-subgroup):
> We begin our investigation of the Sylow Theorems by examining subgroups of order $p$, where $p$ is prime. A group $G$ is a $p$-groupGroup$p$-group if every element in $G$ has as its order a power of $p$, where $p$ is a prime number. A subgroup of a group $G$ is a $p$-subgroupSubgroup$p$-subgroup if it is a $p$-group.

mathlib `IsPGroup` (characterizes):
> ℕ → (G : Type u_1) → [Group G] → Prop

Justification: a p-subgroup is just a subgroup satisfying IsPGroup; no bundled notion in mathlib

verdict: ok

## 36. `permute-theorem-dn-generator` — proposed: **reformulated** (confidence 0.7)

Judson (Permutation Groups: theorem 6):
> The group $D_n$, $n \geq 3$, consists of all products of the two elements $r$ and $s$, where $r$ has order $n$ and $s$ has order $2$, and these two elements satisfy the relation $srs = r^{-1}$.

mathlib `DihedralGroup` (characterizes):
> ℕ → Type

Justification: mathlib defines DihedralGroup by exactly these generators and relations, so the content is definitional there

verdict: ok

## 37. `permute-theorem-even-and-odd` — proposed: **reformulated** (confidence 0.75)

Judson (Permutation Groups: theorem 3):
> If a permutation $\sigma$ can be expressed as the product of an even number of transpositions, then any other product of transpositions equaling $\sigma$ must also contain an even number of transpositions. Similarly, if $\sigma$ can be expressed as the product of an odd number of transpositions, then any other product of transpositions equaling $\sigma$ must also contain an odd number of transposi

mathlib `Equiv.Perm.sign` (characterizes):
> {α : Type u} → [DecidableEq α] → [Fintype α] → Equiv.Perm α →* ℤˣ

Justification: parity being well-defined is exactly the content of the sign homomorphism in mathlib

verdict: ok

## 38. `second-isomorphism-theorem` — proposed: **reformulated** (confidence 0.85)

Judson (Second Isomorphism Theorem):
> Let $H$ be a subgroup of a group $G$ (not necessarily normal in $G$) and $N$ a normal subgroup of $G$. Then $HN$ is a subgroup of $G$, $H \cap N$ is a normal subgroup of $H$, and H / H \cap N \cong HN /N.

mathlib `QuotientGroup.quotientInfEquivProdNormalQuotient` (defines):
> {G : Type u} → [inst : Group G] → (H N : Subgroup G) → [hN : N.Normal] → ↥H ⧸ N.subgroupOf H ≃* ↥(H ⊔ N) ⧸ N.subgroupOf (H ⊔ N)

Justification: mathlib states it as the MulEquiv quotientInfEquivProdNormalQuotient; yaml-seeded

verdict: ok

## 39. `second-sylow-theorem` — proposed: **reformulated** (confidence 0.85)

Judson (Second Sylow Theorem):
> Let $G$ be a finite group and $p$ a prime dividing $|G|$. Then all Sylow $p$-subgroups of $G$ are conjugate. That is, if $P_1$ and $P_2$ are two Sylow $p$-subgroups, there exists a $g \in G$ such that $g P_1 g^{-1} = P_2$.

mathlib `Sylow.isPretransitive_of_finite` (defines):
> ∀ {p : ℕ} {G : Type u_1} [inst : Group G] [hp : Fact (Nat.Prime p)] [Finite (Sylow p G)], MulAction.IsPretransitive G (Sylow p G)

Justification: mathlib states conjugacy of Sylow subgroups as a pretransitive action instance rather than an exists-conjugating-element theorem; yaml-seeded

verdict: ok

## 40. `torsion-group` — proposed: **reformulated** (confidence 0.55)

Judson (torsion group):
> A group $G$ is a torsion group if every element of $G$ has finite order. Prove that a finitely generated abelian torsion group must be finite.

mathlib `AddCommGroup.torsion` (characterizes):
> (G : Type u_1) → [inst : AddCommGroup G] → AddSubgroup G

Justification: mathlib does not define torsion groups for nonabelian groups in scope; additive torsion machinery is closest

verdict: wrong
note: Justification is false. Monoid.IsTorsion (Mathlib/GroupTheory/Torsion.lean) is the exact notion for any group and is in the data. AddCommGroup.torsion is the torsion subgroup, a different concept.
