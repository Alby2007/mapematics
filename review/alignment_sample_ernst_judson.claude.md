# Alignment review sample — Ernst to Judson, book-to-book (Brief 5), reviewed by Claude

Reviewer: Claude Opus 5.5, a different model from the one that made the matches (SWE-2.1 Max). Not a human review.

alignment-sha256: 24630f52f67568113404128e8b931698f3c0bb06aab2c6eeae4c0de6845f14c1
seed: 20250615

30 book-to-book matches drawn by seeded random from the FINAL Ernst-Judson alignment,
stratified across labels. Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`.

## 1. `ernst-an-is-group` ↔ `alternating-group` — proposed: **exact** (confidence 0.85)

Ernst (families theorem 36):

> The set $A_n$ forms a group under composition of permutations and has order $n!/2$ when $n>1$.

Judson (alternating group):

> One of the most important subgroups of $S_n$ is the set of all even permutations, $A_n$. $A_n$ the alternating group on $n$ letters The group $A_n$ is called the Groupalternatingalternating group on $n$ letters.

Note: An is a group — the concept content plus order n!/2

verdict: wrong
note: Theorem matched to a definition and labelled exact: 'A_n is a group of order n!/2' vs the definition of A_n. Related, not the same.


## 2. `ernst-conjugation-isomorphism` ↔ `inner-automorphism` — proposed: **exact** (confidence 0.85)

Ernst (subgroups_isomorphisms theorem 20):

> If $G$ is a group and $g\in G$, then conjugation by $g$ is an isomorphism from $G$ to $G$.

Judson (inner automorphism):

> Let $G$ be a group and $g \in G$. Define a map $i_g: G \rightarrow G$ by $i_g(x) = g x g^{-1}$. Prove that $i_g$ defines an automorphism of $G$. Such an automorphism is called an inner automorphism. The set of all inner automorphisms is denoted by $\inn(G)$. $i_g$ $i_g(x) = gxg^{-1}$ $\inn(G)$ inner automorphism group of a group $G$

Note: conjugation is an inner automorphism

verdict: ok


## 3. `ernst-cosets-same-size` ↔ `cosets-theorem-theorem-2` — proposed: **exact** (confidence 0.85)

Ernst (cosets_lagrange_normal corollary 2):

> Let $G$ be a group and let $H\leq G$. Then all of the left and right cosets of $H$ are the same size as $H$. In other words $\#(aH)=|H|=\#(Ha)$ for all $a\in G$.

Judson (Cosets and Lagrange's Theorem: theorem 1):

> Let $H$ be a subgroup of a group $G$. Then the left cosets of $H$ in $G$ partition $G$. That is, the group $G$ is the disjoint union of the left cosets of $H$ in $G$.

Note: all cosets the same size — same content

verdict: wrong
note: Different statements: 'all cosets are the same size' vs 'left cosets partition G'.


## 4. `ernst-dihedral-group` ↔ `dihedral-group` — proposed: **exact** (confidence 0.95)

Ernst (dihedral group):

> For $n\geq 3$, the dihedral group $D_n$ is defined to be the group consisting of the symmetry actions of a regular $n$-gon, where the operation is composition of actions.

Judson (dihedral group):

> Another special type of permutation group is the dihedral group. Recall the symmetry group of an equilateral triangle in the referenced result. Such groups consist of the rigid motions of a regular $n$-sided polygon or $n$-gon. For $n = 3, 4, \ldots$, we define the nth dihedral groupGroupdihedral to be the group of rigid motions of a regular $n$-gon. We will denote this group by $D_n$. $D_n$ the d

Note: same family of groups

verdict: ok


## 5. `ernst-disjoint-cycles-commute` ↔ `disjoint-cycles` — proposed: **exact** (confidence 0.9)

Ernst (families theorem 29):

> Suppose $\alpha$ and $\beta$ are two disjoint cycles. Then $\alpha\beta=\beta\alpha$. That is, products of disjoint cycles commute.

Judson (disjoint cycles):

> Two cycles in $S_X$, $\sigma = (a_1, a_2, \ldots, a_k )$ and $\tau = (b_1, b_2, \ldots, b_l )$, are disjointCycledisjoint if $a_i \neq b_j$ for all $i$ and $j$.

Note: disjoint cycles commute — the concept content

verdict: wrong
note: Theorem ('disjoint cycles commute') matched to the definition of disjoint cycles and labelled exact.


## 6. `ernst-even-permutation` ↔ `even-permutation` — proposed: **exact** (confidence 0.9)

Ernst (even permutation):

> A permutation is even (respectively, odd) if one of its transposition representations consists of an even (respectively, odd) number of transpositions.

Judson (even permutation):

> In light of the referenced result, we define a permutation to be evenPermutationeven if it can be expressed as an even number of transpositions and oddPermutationodd if it can be expressed as an odd number of transpositions.

Note: same

verdict: ok


## 7. `ernst-kernel-is-normal` ↔ `kernel` — proposed: **exact** (confidence 0.9)

Ernst (homomorphisms theorem 5):

> Let $G_1$ and $G_2$ be groups and suppose $\phi:G_1\to G_2$ is a homomorphism. Then $\ker(\phi)\trianglelefteq G_1$.

Judson (kernel):

> Let $\phi: G \rightarrow H$ be a group homomorphism and suppose that $e$ is the identity of $H$. By the referenced result, $\phi^{-1} ( \{ e \} )$ is a subgroup of $G$. This subgroup is called the kernelKernelof a group homomorphismHomomorphismkernel of a group of $\phi$ and will be denoted by $\ker \phi$. $\ker \phi$ kernel of $\phi$ In fact, this subgroup is a normal subgroup of $G$ since the tr

Note: kernels are normal — the kernel concept's key property, also a theorem in Judson's homomorphism chapter

verdict: wrong
note: Theorem ('kernels are normal') matched to the definition of kernel. Judson states the theorem separately as homomorph-theorem-1, which is the right match.


## 8. `ernst-order-divides` ↔ `cosets-corollary-theorem-6` — proposed: **exact** (confidence 0.9)

Ernst (cosets_lagrange_normal theorem 7):

> Let $G$ be a finite group and let $a\in G$. Then $|a|$ divides $|G|$.

Judson (Cosets and Lagrange's Theorem: corollary 1):

> Suppose that $G$ is a finite group and $g \in G$. Then the order of $g$ must divide the number of elements in $G$.

Note: element order divides group order — Judson's corollary

verdict: ok


## 9. `ernst-permutation-group` ↔ `permutation-group` — proposed: **exact** (confidence 0.9)

Ernst (permutation group):

> Every subgroup of a symmetric group is called a permutation group.

Judson (permutation group):

> A subgroup of $S_n$ is called a GrouppermutationPermutation grouppermutation group.

Note: same

verdict: ok


## 10. `ernst-ring-kernel` ↔ `ring-kernel` — proposed: **exact** (confidence 0.95)

Ernst (kernel (ring homomorphism)):

> Let $R$ and $S$ be rings. A ring homomorphism is a map $\phi:R\to S$ satisfying $\phi(a+b)=\phi(a)+\phi(b)$ $\phi(ab)=\phi(a)\phi(b)$ for all $a,b\in R$. The kernel of $\phi$ is defined via $\ker(\phi)=\{a\in R\mid \phi(a)=0\}$. If $\phi$ is a bijection, then $\phi$ is called an isomorphism, in which case, we say that $R$ and $S$ are isomorphic rings and write $R\cong S$.

Judson (kernel of a ring homomorphism):

> The set of elements that a ring homomorphism maps to $0$ plays a fundamental role in the theory of rings. For any ring homomorphism $\phi: R \rightarrow S$, we define the kernelHomomorphismkernel of a ringKernelof a ring homomorphism of a ring homomorphism to be the set \ker \phi = \{ r \in R: \phi( r ) = 0 \}.

Note: same

verdict: ok


## 11. `ernst-subgroup` ↔ `subgroup` — proposed: **exact** (confidence 0.99)

Ernst (subgroup):

> Let $G$ be a group and let $H$ be a subset of $G$. Then $H$ is a subgroup of $G$, written $H\leq G$, provided that $H$ is a group in its own right under the binary operation inherited from $G$.

Judson (subgroup):

> Sometimes we wish to investigate smaller groups sitting inside a larger group. The set of even integers $2{\mathbb Z} = \{\ldots, -2, 0, 2, 4, \ldots \}$ is a group under the operation of addition. This smaller group sits naturally inside of the group of integers under addition. We define a subgroupSubgroupdefinition of $H$ of a group $G$ to be a subset $H$ of $G$ such that when the group operatio

Note: same

verdict: ok


## 12. `ernst-trivial-subgroup` ↔ `trivial-subgroup` — proposed: **exact** (confidence 0.95)

Ernst (subgroups_isomorphisms theorem 2):

> If $G$ is a group, then $\{e\}\leq G$.

Judson (trivial subgroup):

> Sometimes we wish to investigate smaller groups sitting inside a larger group. The set of even integers $2{\mathbb Z} = \{\ldots, -2, 0, 2, 4, \ldots \}$ is a group under the operation of addition. This smaller group sits naturally inside of the group of integers under addition. We define a subgroupSubgroupdefinition of $H$ of a group $G$ to be a subset $H$ of $G$ such that when the group operatio

Note: same

verdict: ok
note: Acceptable: Ernst's 'theorem' is just that the trivial subgroup is a subgroup.


## 13. `ernst-unique-solution` ↔ `groups-proposition-group-equations` — proposed: **exact** (confidence 0.9)

Ernst (intro_groups theorem 5):

> If $G$ is a group, then for all $g,h\in G$, the equation $gx=h$ has a unique solution for $x$ in $G$. Similarly, the equation $xg=h$ has a unique solution. Note: You only need to prove one of these statements as the proof for the other is similar.

Judson (Groups: proposition 6):

> Let $G$ be a group and $a$ and $b$ be any two elements in $G$. Then the equations $ax = b$ and $xa = b$ have unique solutions in $G$.

Note: the equation-solution proposition

verdict: ok


## 14. `ernst-zn-is-group` ↔ `integers-mod-n` — proposed: **exact** (confidence 0.9)

Ernst (families theorem 15):

> The set $\mathbb{Z}_n$ is a cyclic group under addition mod $n$.

Judson (Groups: example 1):

> The following examples illustrate integer arithmetic modulo $n$: $7 + 4 & \equiv 1 \pmod{ 5} & 7 \cdot 3 & \equiv 1 \pmod{ 5}$ $3 + 5 & \equiv 0 \pmod{ 8} & 3 \cdot 5 & \equiv 7 \pmod{ 8}$ $3 + 4 & \equiv 7 \pmod{ 12} & 3 \cdot 4 & \equiv 0 \pmod{ 12}$. In particular, notice that it is possible that the product of two nonzero numbers modulo $n$ can be equivalent to $0$ modulo $n$.

Note: Zn as a group — Judson's integers-mod-n concept

verdict: wrong
note: 'Z_n is a cyclic group' matched to a Judson worked example of modular arithmetic, labelled exact.


## 15. `families-corollary-generator-relatively-prime` ↔ `cyclic-corollary-mod-n-generators` — proposed: **exact** (confidence 0.85)

Ernst (families corollary 6):

> Suppose $G$ is a finite cyclic group with generator $g$ such that $|G|=n$. Then $\langle g\rangle=\langle g^k\rangle$ if and only if $n$ and $k$ are relatively prime. That is, $g^k$ generates $G$ if and only if $n$ and $k$ are relatively prime.

Judson (Cyclic Groups: corollary 2):

> The generators of ${\mathbb Z}_n$ are the integers $r$ such that $1 \leq r \lt n$ and $\gcd(r,n) = 1$.

Note: generators are coprime powers — same corollary content

verdict: wrong
note: Wrong label: Ernst's result is for any finite cyclic group, Judson's only for Z_n. Ernst is more_general.


## 16. `families-problem-48` ↔ `permute-theorem-1` — proposed: **exact** (confidence 0.7)

Ernst (families problem 48):

> Recall that there are $4!=24$ permutations in $S_4$. Pick any 12 permutations from $S_4$ and verify that you can write them as words in the 2-cycles $(1,2), (1,3), (1,4), (2,3), (2,4),(3,4)$. In most circumstances, your words will not consist of products of disjoint 2-cycles. For example, the permutation $(1,2,3)$ can be decomposed into $(1,2)(2,3)$, which is a word consisting of two 2-cycles that

Judson (Permutation Groups: theorem 1):

> The symmetric group on $n$ letters, $S_n$, is a group with $n!$ elements, where the binary operation is the composition of maps.

Note: inherited via build-up sequence to ernst-transpositions-generate: transpositions generate Sn

verdict: wrong
note: Nonsense match created by build-up inheritance: a practice problem about writing S_4 elements as words in transpositions, matched to 'S_n has n! elements'. Even the build-up target (transpositions generate S_n) isn't that theorem.


## 17. `families-problem-cayley-cyclic` ↔ `isomorph-theorem-4` — proposed: **exact** (confidence 0.75)

Ernst (families problem 11):

> Suppose $G$ is a finite cyclic group such that $G=\langle g\rangle$. Using the generating set $\{g\}$, what does the Cayley diagram for $G$ look like?

Judson (Isomorphisms: corollary 1):

> If $G$ is a group of order $p$, where $p$ is a prime number, then $G$ is isomorphic to ${\mathbb Z}_p$.

Note: inherited via build-up sequence to ernst-cyclic-classification: the cyclic classification theorem

verdict: wrong
note: Build-up inheritance again: 'what does the Cayley diagram of a cyclic group look like' matched to 'groups of prime order are cyclic'.


## 18. `families-theorem-22` ↔ `cyclic-product-coprime-order` — proposed: **exact** (confidence 0.9)

Ernst (families theorem 22):

> Suppose $G$ is a finite abelian group and let $x,y\in G$ such that $|x|=m$ and $|y|=n$. If $\gcd(m,n)=1$, then $|xy|=mn$.

Judson (Isomorphisms: theorem 7):

> The group ${\mathbb Z}_m \times {\mathbb Z}_n$ is isomorphic to ${\mathbb Z}_{mn}$ if and only if $\gcd(m,n)=1$.

Note: order of product for coprime orders

verdict: wrong
note: Different statements: order of a product of commuting elements with coprime orders vs Z_m x Z_n isomorphic to Z_mn iff coprime.


## 19. `intro_groups-theorem-6` ↔ `groups-proposition-5` — proposed: **exact** (confidence 0.8)

Ernst (intro_groups theorem 6):

> If $G$ is a group, then $(g^{-1})^{-1}=g$ for all $g\in G$.

Judson (Groups: proposition 5):

> Let $G$ be a group. For any $a \in G$, $(a^{-1})^{-1} = a$.

Note: inverse of inverse — among Judson's early propositions

verdict: ok


## 20. `products_quotients-problem-13` ↔ `quotient-group` — proposed: **exact** (confidence 0.84)

Ernst (products_quotients problem 13):

> In Problem~\ref{prob:normal_in_D3}, we learned that the subgroup $K=\langle r\rangle$ is normal in $D_3$ since the left cosets are equal to the right cosets. Note that this follows immediately from Theorem~\ref{thm:index2} since $[D_3:K]=2$. Draw the diagram that results from performing the quotient process to $D_3$ using the subgroup $K$. Does the resulting diagram represent a group? If so, what 

Judson (quotient group):

> If $N$ is a normal subgroup of a group $G$, then the cosets of $N$ in $G$ form a group $G/N$ under the operation $(aN) (bN) = abN$. This group is called the factorGroupfactor or quotient groupGroupquotient of $G$ and $N$. $G/N$ factor group of $G$ mod $N$ Our first task is to prove that $G/N$ is indeed a group.

Note: inherited via build-up sequence to ernst-quotient-group: the quotient group construction in both

verdict: wrong
note: Build-up inheritance: a specific D_3 quotient exercise labelled exact against the general quotient group definition.


## 21. `subgroups_isomorphisms-theorem-image-of-cyclic-group` ↔ `homo_cyclic` — proposed: **exact** (confidence 0.85)

Ernst (subgroups_isomorphisms theorem 17):

> Suppose $\phi:G_1\to G_2$ is an isomorphism from the group $(G_1,*)$ to the group $(G_2,\odot)$. If $G_1$ is cyclic, then $G_2$ is cyclic.

Judson (Homomorphisms: example 8):

> Let $G$ be a cyclic group with generator $g$. Define a map $\phi: {\mathbb Z} \rightarrow G$ by $n \mapsto g^n$. This map is a surjective homomorphism since \phi( m + n) = g^{m+n} = g^m g^n = \phi(m) \phi(n). Clearly $\phi$ is onto. If $|g| = m$, then $g^m = e$. Hence, $\ker \phi = m {\mathbb Z}$ and ${\mathbb Z} / \ker \phi = {\mathbb Z} / m {\mathbb Z} \cong G$. On the other hand, if the order o

Note: homomorphic images of cyclic groups are cyclic

verdict: wrong
note: Different statements: 'an isomorphic image of a cyclic group is cyclic' vs Judson's example of the map Z -> G and Z/ker = G.


## 22. `ernst-generated-is-subgroup` ↔ `cyclic-theorem-subgroup` — proposed: **more_general** (confidence 0.85)

Ernst (intro_groups theorem 9):

> If $G$ is a group under $*$ and $S$ is a subset of $G$, then $\langle S\rangle$ is also a group under $*$.

Judson (Cyclic Groups: theorem 1):

> Let $G$ be a group and $a$ be any element in $G$. Then the set $\langle a \rangle$ cyclic group generated by $a$ \langle a \rangle = \{ a^k: k \in {\mathbb Z} \} is a subgroup of $G$. Furthermore, $\langle a \rangle$ is the smallest subgroup of $G$ that contains $a$.

Note: Ernst's <S> version generalizes Judson's cyclic subgroup theorem

verdict: ok


## 23. `ernst-generated-subgroup` ↔ `cyclic-subgroup` — proposed: **more_general** (confidence 0.85)

Ernst (subgroup generated by S):

> Let $G$ be a group and let $S$ be a subset of $G$. A finite product (under the operation of $G$) consisting of elements from $S$ or their inverses is called a word in $S$. That is, a word in $S$ is of the form \[ s_{1}^{\varepsilon_1}s_{2}^{\varepsilon_2}\cdots s_{n}^{\varepsilon_n}, \] where each $s_{i}\in S$ and $\varepsilon_i\in\{\pm 1\}$. Each $s_{i}$ is called a letter and the set $S$ is call

Judson (cyclic subgroup):

> For $a \in G$, we call $\langle a \rangle$ the cyclic subgroupSubgroupcyclic generated by $a$. If $G$ contains some element $a$ such that $G = \langle a \rangle$, then $G$ is a Groupcycliccyclic group. In this case $a$ is a generatorGenerator of a cyclic subgroup of $G$. If $a$ is an element of a group $G$, we define the orderElementorder of of $a$ to be the smallest positive integer $n$ such that

Note: Ernst's <S> for arbitrary S generalizes Judson's cyclic <a> treatment

verdict: ok


## 24. `cosets_lagrange_normal-theorem-13` ↔ `normalizer` — proposed: **partial** (confidence 0.8)

Ernst (cosets_lagrange_normal theorem 13):

> If $G$ is a group and $H\leq G$, then $N_G(H)$ is a subgroup of $G$.

Judson (normalizer):

> The set $N(H)$ normalizer of s subgroup $H$ N(H) = \{ g \in G: g H g^{-1} = H\} is a subgroup of $G$ called the the normalizerSubgroupnormalizer ofNormalizer of $H$ in $G$. Notice that $H$ is a normal subgroup of $N(H)$. In fact, $N(H)$ is the largest subgroup of $G$ in which $H$ is normal.

Note: normalizer is a subgroup — part of the concept content

verdict: ok


## 25. `ernst-order` ↔ `order-of-element` — proposed: **partial** (confidence 0.8)

Ernst (order of a group or element):

> A group $(G,*)$ is a set $G$ together with a binary operation $*$ such that the following axioms hold. The set $G$ is closed under $*$. The operation $*$ is associative. There is an element $e\in G$ such that for all $g\in G$, $e*g=g*e=g$. We call $e$ the identity. Corresponding to each $g\in G$, there is an element $g'\in G$ such that $g*g'=g'*g=e$. In this case, $g'$ is said to be an inverse of

Judson (order of an element):

> For $a \in G$, we call $\langle a \rangle$ the cyclic subgroupSubgroupcyclic generated by $a$. If $G$ contains some element $a$ such that $G = \langle a \rangle$, then $G$ is a Groupcycliccyclic group. In this case $a$ is a generatorGenerator of a cyclic subgroup of $G$. If $a$ is an element of a group $G$, we define the orderElementorder of of $a$ to be the smallest positive integer $n$ such that

Note: Ernst's 'order' covers element order and group order in one usage; Judson separates them

verdict: ok


## 26. `families-corollary-finite-group-finite-exponent` ↔ `cosets-corollary-theorem-8` — proposed: **partial** (confidence 0.7)

Ernst (families corollary 1):

> If $G$ is a finite group, then for all $g\in G$, there exists $n\in\mathbb{N}$ such that $g^n=e$.

Judson (Cosets and Lagrange's Theorem: corollary 3):

> Let $H$ and $K$ be subgroups of a finite group $G$ such that $G \supset H \supset K$. Then [G:K] = [G:H][H:K].

Note: finite groups have finite exponents — adjacent to Judson's lagrange corollaries

verdict: wrong
note: Unrelated: 'every element of a finite group has finite order' vs index multiplicativity [G:K] = [G:H][H:K]. The note says 'adjacent', which isn't a match; should be none.


## 27. `families-theorem-zn-iso-to-rn` ↔ `isomorph-theorem-4` — proposed: **partial** (confidence 0.8)

Ernst (families theorem 17):

> For $n\geq 3$, $\mathbb{Z}_n\cong R_n$. Moreover, $\mathbb{Z}_2\cong S_2$ and $\mathbb{Z}_1$ is isomorphic to the trivial group.

Judson (Isomorphisms: corollary 1):

> If $G$ is a group of order $p$, where $p$ is a prime number, then $G$ is isomorphic to ${\mathbb Z}_p$.

Note: Zn iso to Rn — a case of the cyclic classification

verdict: wrong
note: Not a partial match: 'Z_n is isomorphic to R_n' vs 'groups of prime order are isomorphic to Z_p'. Both involve Z_n, but neither covers part of the other.


## 28. `intro_groups-theorem-10` ↔ `cayley-table` — proposed: **partial** (confidence 0.7)

Ernst (intro_groups theorem 10):

> If $(G,*)$ is a finite group, then each element of $G$ appears exactly once in each row and each column, respectively, in any group table for $G$.

Judson (Cayley table):

> It is often convenient to describe a group in terms of an addition or multiplication table. Such a table is called a Cayley tableCayley table.

Note: the latin-square property is a fact about Cayley tables — Judson treats tables as a concept, not a theorem

verdict: ok
note: Acceptable as partial (a fact about Cayley tables vs the table concept).


## 29. `intro_rings-theorem-2` ↔ `ring-unity` — proposed: **partial** (confidence 0.8)

Ernst (intro_rings theorem 2):

> If $R$ is a ring with 1, then the multiplicative identity is unique and $-a=(-1)a$.

Judson (ring with unity):

> If there is an element $1 \in R$ such that $1 \neq 0$ and $1a = a1 = a$ for each element $a \in R$, we say that $R$ is a ring with unityRingwith unity or Ringwith identityidentity. A ring $R$ for which $ab = ba$ for all $a, b$ in $R$ is called a RingcommutativeCommutative ringscommutative ring. A commutative ring $R$ with identity is called an integral domainIntegral domain if, for every $a, b \in

Note: uniqueness of 1 and -a = (-1)a — part of the unity concept content

verdict: ok


## 30. `products_quotients-theorem-21` ↔ `center` — proposed: **partial** (confidence 0.8)

Ernst (products_quotients theorem 21):

> If $G$ is a group, then $Z(G)\trianglelefteq G$.

Judson (center of a group):

> Let $G$ be a group and $g \in G$. Show that Z(G) = \{ x \in G: gx = xg \text{ for all } g \in G \} is a subgroup of $G$. This subgroup is called the center of $G$. $Z(G)$ the center of a group

Note: center is normal — concept content in Judson

verdict: ok

