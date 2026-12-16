# Alignment review sample — Ernst to Judson, book-to-book v2 (Brief 6)

Reviewed by Claude Opus 5.5 (a different model from the one that made the alignments; not a human review). Same verdicts as the .claude.md copy.

alignment-sha256: 9cfc28c51547b5701c2624eafa866eac028bb2800602582f7eb31bc72972a2b1
seed: 20260702

30 book-to-book matches drawn by seeded random from the v2 alignment, stratified
across labels, EXCLUDING all 30 pairs reviewed in the first sample.
Fill in the `verdict:` line with `ok`, `wrong`, or `unsure`.

## 1. `cosets_lagrange_normal-corollary-3` ↔ `isomorph-theorem-4` — proposed: **reformulated** (confidence 0.8)

Ernst (cosets_lagrange_normal corollary 3):

> For every prime $p$, there is a unique group of order $p$ up to isomorphism.

Judson (Isomorphisms: corollary 1):

> If $G$ is a group of order $p$, where $p$ is a prime number, then $G$ is isomorphic to ${\mathbb Z}_p$.

Note: uniqueness up to isomorphism is the classification theorem restated

verdict: ok


## 2. `ernst-third-isomorphism-theorem` ↔ `third-isomorphism-theorem` — proposed: **exact** (confidence 0.99)

Ernst (homomorphisms theorem 12):

> Let $G$ be a group with $H,K\trianglelefteq G$ and $K\leq H$. Then $H/K\trianglelefteq G/K$ and \[ G/H\cong (G/K)/(H/K). \]

Judson (Third Isomorphism Theorem):

> Let $G$ be a group and $N$ and $H$ be normal subgroups of $G$ with $N \subset H$. Then G/H \cong \frac{G/N}{H/N}.

Note: the same theorem

verdict: ok


## 3. `ernst-ring-cancellation` ↔ `cancellation-iff-domain` — proposed: **partial** (confidence 0.8)

Ernst (intro_rings theorem 3):

> Assume $a,b,c\in R$ such that $a$ is not a zero divisor. If $ab=ac$, then either $a=0$ or $b=c$.

Judson (cancellation iff integral domain):

> Let $D$ be a commutative ring with identity. Then $D$ is an integral domain if and only if for all nonzero elements $a \in D$ with $ab = ac$, we have $b=c$.

Note: ernst's cancellation fact is one direction of judson's characterisation

verdict: ok
note: Fair partial.


## 4. `ernst-subgroup-criterion` ↔ `groups-proposition-subgroup` — proposed: **reformulated** (confidence 0.85)

Ernst (subgroups_isomorphisms theorem 1):

> Suppose $G$ is a group and $H$ is a nonempty subset of $G$. Then $H\leq G$ if and only if (i) for all $h\in H$, $h^{-1} \in H$, as well, and (ii) $H$ is closed under the binary operation of $G$.

Judson (Groups: proposition 9):

> Let $H$ be a subset of a group $G$. Then $H$ is a subgroup of $G$ if and only if $H \neq \emptyset$, and whenever $g, h \in H$ then $gh^{-1}$ is in $H$.

Note: the two-step and one-step subgroup criteria — same content, different form

verdict: ok


## 5. `ernst-subring` ↔ `subring` — proposed: **exact** (confidence 0.95)

Ernst (subring):

> A subring of a ring $R$ is a subgroup of $R$ under addition that is also closed under multiplication.

Judson (subring):

> Just as we have subgroups of groups, we have an analogous class of substructures for rings. A subringSubring $S$ of a ring $R$ is a subset $S$ of $R$ such that $S$ is also a ring under the inherited operations from $R$.

Note: same definition

verdict: ok


## 6. `ernst-ring-homomorphism` ↔ `ring-homomorphism` — proposed: **exact** (confidence 0.95)

Ernst (ring homomorphism):

> Let $R$ and $S$ be rings. A ring homomorphism is a map $\phi:R\to S$ satisfying $\phi(a+b)=\phi(a)+\phi(b)$ $\phi(ab)=\phi(a)\phi(b)$ for all $a,b\in R$. The kernel of $\phi$ is defined via $\ker(\phi)=\{a\in R\mid \phi(a)=0\}$. If $\phi$ is a bijection, then $\phi$ is called an isomorphism, in which case, we say that $R$ and $S$ are isomorphic rings and write $R\cong S$.

Judson (ring homomorphism):

> In the study of groups, a homomorphism is a map that preserves the operation of the group. Similarly, a homomorphism between rings preserves the operations of addition and multiplication in the ring. More specifically, if $R$ and $S$ are rings, then a ring homomorphismHomomorphismringRinghomomorphism is a map $\phi: R \rightarrow S$ satisfying $\phi( a + b ) & = \phi( a ) + \phi(b)$ $\phi( a b ) & = \phi( a ) \phi(b)$ for all $a, b \in R$. If $\phi: R \rightarrow S$ is a one-to-one and onto homomorphism, then $\phi$ is called an isomorphismIsomorphismringRingisomorphism of rings.

Note: same definition; neither book requires preserving 1

verdict: ok


## 7. `ernst-kernel-absorption` ↔ `ring-kernel-is-ideal` — proposed: **partial** (confidence 0.85)

Ernst (intro_rings theorem 7):

> Let $\phi:R\to S$ be a ring homomorphism. If $\alpha\in\ker(\phi)$ and $r\in R$, then $\alpha r, r\alpha\in \ker(\phi)$. That is, $\ker(\phi)$ is closed under multiplication by elements of $R$.

Judson (kernel of a ring homomorphism is an ideal):

> The kernel of any ring homomorphism $\phi: R \rightarrow S$ is an ideal in $R$.

Note: the absorption half of kernel-is-ideal

verdict: ok


## 8. `ernst-unique-inverse` ↔ `groups-proposition-3` — proposed: **exact** (confidence 0.9)

Ernst (intro_groups theorem 4):

> If $G$ is a group, then each $g\in G$ has a unique inverse.

Judson (Groups: proposition 3):

> If $g$ is any element in a group $G$, then the inverse of $g$, denoted by $g^{-1}$, is unique.

Note: same proposition

verdict: ok


## 9. `ernst-cyclic-implies-abelian` ↔ `cyclic-theorem-abelian` — proposed: **exact** (confidence 0.95)

Ernst (families theorem 1):

> If $G$ is a cyclic group, then $G$ is abelian.

Judson (Cyclic Groups: theorem 2):

> Every cyclic group is abelian.

Note: verbatim

verdict: ok


## 10. `ernst-commutative-ring` ↔ `commutative-ring` — proposed: **exact** (confidence 0.95)

Ernst (commutative ring):

> A ring $R$ is called commutative if multiplication is commutative.

Judson (commutative ring):

> If there is an element $1 \in R$ such that $1 \neq 0$ and $1a = a1 = a$ for each element $a \in R$, we say that $R$ is a ring with unityRingwith unity or Ringwith identityidentity. A ring $R$ for which $ab = ba$ for all $a, b$ in $R$ is called a RingcommutativeCommutative ringscommutative ring. A commutative ring $R$ with identity is called an integral domainIntegral domain if, for every $a, b \in R$ such that $ab = 0$, either $a = 0$ or $b = 0$. A division ringDivision ringRingdivision is a ring $R$, with an identity, in which every nonzero element in $R$ is a unit;Unit that is, for each $a \in R$ with $a \neq 0$, there exists a unique element $a^{-1}$ such that $a^{-1} a = a a^{-1} = 1$. A commutative division ring is called a Fieldfield. The relationship among rings, integral domains, division rings, and fields is shown in the referenced result.

Note: same definition

verdict: ok


## 11. `products_quotients-theorem-4` ↔ `isomorph-theorem-7` — proposed: **more_general** (confidence 0.85)

Ernst (products_quotients theorem 4):

> Let $G_1, G_2,\ldots, G_n$ be groups. For $(a_1,a_2, \ldots, a_n), (b_1,b_2,\ldots, b_n)\in \prod_{i=1}^nG_i$, define \[ (a_1,a_2, \ldots, a_n)(b_1,b_2,\ldots, b_n)=(a_1b_1,a_2b_2,\ldots, a_nb_n). \] Then $\prod_{i=1}^nG_i$, the direct product of $G_1,\ldots, G_n$, is a group under this binary operation.

Judson (Isomorphisms: proposition 1):

> Let $G$ and $H$ be groups. The set $G \times H$ is a group under the operation $(g_1, h_1)(g_2, h_2) = (g_1 g_2, h_1 h_2)$ where $g_1, g_2 \in G$ and $h_1, h_2 \in H$.

Note: ernst's n-ary version generalizes judson's binary theorem

verdict: ok


## 12. `intro_rings-problem-10` ↔ `none` — proposed: **none** (confidence 0.8)

Ernst (intro_rings problem 10):

> Find an example of a ring $R$ and an element $a\in R\setminus\{0\}$ such that $a$ is neither a zero divisor nor a unit.

Note: computational exercise — no individual Judson counterpart

verdict: ok


## 13. `ernst-ring-arithmetic-identities` ↔ `ring-arithmetic-identities` — proposed: **exact** (confidence 0.95)

Ernst (intro_rings theorem 1):

> If $R$ is a ring, then for all $a,b\in R$: $0a=a0=0$ $(-a)b=a(-b)=-(ab)$ $(-a)(-b)=ab$

Judson (ring arithmetic identities):

> Let $R$ be a ring with $a, b \in R$. Then $a0 = 0a = 0$; $a(-b) = (-a)b = -ab$; $(-a)(-b) =ab$.

Note: the same three identities

verdict: ok


## 14. `products_quotients-problem-20` ↔ `none` — proposed: **none** (confidence 0.8)

Ernst (products_quotients problem 20):

> Compute the order of every element in the quotient group $(\mathbb{Z}_2\times \mathbb{Z}_4)/\langle (0,2)\rangle$. What well-known group is $(\mathbb{Z}_2\times \mathbb{Z}_4)/\langle (0,2)\rangle$ isomorphic to?

Note: computational exercise — no individual Judson counterpart

verdict: ok


## 15. `subgroups_isomorphisms-theorem-smallest-subgroup-containing-s` ↔ `cyclic-theorem-subgroup` — proposed: **more_general** (confidence 0.85)

Ernst (subgroups_isomorphisms theorem 4):

> If $G$ is a group and $S\subseteq G$, then $\langle S\rangle \leq G$. In particular, $\langle S\rangle$ is the smallest subgroup of $G$ containing $S$.

Judson (Cyclic Groups: theorem 1):

> Let $G$ be a group and $a$ be any element in $G$. Then the set $\langle a \rangle$ cyclic group generated by $a$ \langle a \rangle = \{ a^k: k \in {\mathbb Z} \} is a subgroup of $G$. Furthermore, $\langle a \rangle$ is the smallest subgroup of $G$ that contains $a$.

Note: ernst's arbitrary-S version

verdict: ok


## 16. `ernst-correspondence-theorem` ↔ `correspondence-theorem` — proposed: **exact** (confidence 0.95)

Ernst (homomorphisms theorem 13):

> Let $G$ be a group with $N\trianglelefteq G$. Then there is a bijection from the set of subgroups of $G$ that contain $N$ onto the set of subgroups of $G/N$. In particular, every subgroup $G$ is of the form $H/N$ for some subgroup $H$ of $G$ containing $N$ (namely, its preimage in $G$ under the canonical projection homomorphism from $G$ to $G/N$.) This bijection has the following properties: for all $H,K \leq G$ with $N\leq H$ and $N\subseteq K$, we have $H\leq K$ if and only if $H/N \leq K/N$ If $H\leq K$, then $[K:H]=[K/N:H/N]$ $\langle H,K\rangle/N=\langle H/N,K/N\rangle$ $(H\cap K)/N=H/N \

Judson (Correspondence Theorem):

> Let $N$ be a normal subgroup of a group $G$. Then $H \mapsto H/N$ is a one-to-one correspondence between the set of subgroups $H$ of $G$ containing $N$ and the set of subgroups of $G/N$. Furthermore, the normal subgroups of $G$ containing $N$ correspond to normal subgroups of $G/N$.

Note: the full lattice isomorphism theorem in both; ernst's statement bundles more of the lattice properties explicitly

verdict: ok


## 17. `ernst-inverse-of-product` ↔ `groups-proposition-inverse-of-products` — proposed: **exact** (confidence 0.95)

Ernst (intro_groups theorem 7):

> If $G$ is a group, then $(gh)^{-1}=h^{-1}g^{-1}$ for all $g,h\in G$.

Judson (Groups: proposition 4):

> Let $G$ be a group. If $a, b \in G$, then $(ab)^{-1} = b^{-1}a^{-1}$.

Note: same proposition

verdict: ok


## 18. `ernst-prime-order-cyclic` ↔ `isomorph-theorem-4` — proposed: **exact** (confidence 0.9)

Ernst (cosets_lagrange_normal theorem 8):

> For every prime $p$, if $G$ has order $p$, then $G\cong \mathbb{Z}_p$.

Judson (Isomorphisms: corollary 1):

> If $G$ is a group of order $p$, where $p$ is a prime number, then $G$ is isomorphic to ${\mathbb Z}_p$.

Note: verbatim

verdict: ok


## 19. `ernst-maximal-ideal` ↔ `maximal-ideal` — proposed: **exact** (confidence 0.95)

Ernst (maximal ideal):

> Assume $R$ is a commutative ring with 1. An ideal $M$ in a ring $R$ is called a maximal ideal if $M\neq R$ and the only ideals containing $M$ are $M$ and $R$.

Judson (maximal ideal):

> A proper ideal $M$ of a ring $R$ is a maximal idealIdealmaximalMaximal ideal of $R$ if the ideal $M$ is not a proper subset of any ideal of $R$ except $R$ itself. That is, $M$ is a maximal ideal if for any ideal $I$ properly containing $M$, $I = R$. The following theorem completely characterizes maximal ideals for commutative rings with identity in terms of their corresponding factor rings.

Note: same definition

verdict: ok


## 20. `ernst-exponent-laws` ↔ `groups-theorem-exponent-laws` — proposed: **partial** (confidence 0.9)

Ernst (intro_groups theorem 8):

> If $G$ is a group and $g\in G$, then for all $n,m\in\mathbb{Z}$, we have the following: $g^ng^m=g^{n+m}$, $(g^n)^{-1}=g^{-n}$, $(g^n)^{m}=g^{nm}$.

Judson (Groups: theorem 1):

> In a group, the usual laws of exponents hold; that is, for all $g, h \in G$, $g^mg^n = g^{m+n}$ for all $m, n \in {\mathbb Z}$; $(g^m)^n = g^{mn}$ for all $m, n \in {\mathbb Z}$; $(gh)^n = (h^{-1}g^{-1})^{-n}$ for all $n \in {\mathbb Z}$. Furthermore, if $G$ is abelian, then $(gh)^n = g^nh^n$.

Note: ernst states the single-element laws; judson bundles the mixed-product laws as well

verdict: ok


## 21. `products_quotients-theorem-8` ↔ `isomorph-theorem-lcm` — proposed: **more_general** (confidence 0.85)

Ernst (products_quotients theorem 8):

> Suppose $G_1, G_2,\ldots, G_n$ are groups and let $(g_1,g_2,\ldots, g_n)\in \prod_{i=1}^nG_i$. If $|g_i|=r_i<\infty$, then $|(g_1,g_2,\ldots, g_n)|=\lcm(r_1,r_2,\ldots,r_n)$.

Judson (Isomorphisms: theorem 6):

> Let $(g, h) \in G \times H$. If $g$ and $h$ have finite orders $r$ and $s$ respectively, then the order of $(g, h)$ in $G \times H$ is the least common multiple of $r$ and $s$.

Note: ernst's n-factor version

verdict: ok


## 22. `intro_groups-problem-3-different-spins` ↔ `none` — proposed: **none** (confidence 0.8)

Ernst (intro_groups problem 3):

> Find a sequence of 3 spins that is different from the one we described earlier that unscrambles the following board. Write your answer as a word consisting of spins. \begin{tikzpicture}[every node/.style={minimum size=.65cm}] \node [draw] (1) {\rotatebox{180}{$2$}}; \node [draw, right=0cm of 1] (2) {\rotatebox{180}{$9$}}; \node [draw, right=0cm of 2] (3) {\rotatebox{180}{$1$}}; \node [draw, below=0cm of 1] (4) {$4$}; \node [draw, right=0cm of 4] (5) {\rotatebox{180}{$6$}}; \node [draw, right=0cm of 5] (6) {$5$}; \node [draw, below=0cm of 4] (7) {$7$}; \node [draw, right=0cm of 7] (8) {\rotateb

Note: computational exercise — no individual Judson counterpart

verdict: ok


## 23. `cosets_lagrange_normal-corollary-1` ↔ `cosets-theorem-theorem-2` — proposed: **exact** (confidence 0.85)

Ernst (cosets_lagrange_normal corollary 1):

> If $G$ is a group and $H\leq G$, then the left (respectively, right) cosets of $H$ form a partition of $G$.

Judson (Cosets and Lagrange's Theorem: theorem 1):

> Let $H$ be a subgroup of a group $G$. Then the left cosets of $H$ in $G$ partition $G$. That is, the group $G$ is the disjoint union of the left cosets of $H$ in $G$.

Note: review fix: matched to judson's partition theorem, not the left-right count theorem

verdict: ok


## 24. `intro_rings-problem-15` ↔ `ring-homomorphism-properties` — proposed: **partial** (confidence 0.7)

Ernst (intro_rings problem 15):

> Suppose $\phi:R\to S$ is a ring homomorphism such that $R$ is a ring with 1, call it $1_R$. Prove that $\phi(1_R)$ is the multiplicative identity in $\phi(R)$ (which is a subring of $S$). Can you think of an example of a ring homomorphism where $S$ has a multiplicative identity that is not equal to $\phi(1_R)$?

Judson (ring homomorphism properties):

> Let $\phi: R \rightarrow S$ be a ring homomorphism. If $R$ is a commutative ring, then $\phi(R)$ is a commutative ring. $\phi( 0 ) = 0$. Let $1_R$ and $1_S$ be the identities for $R$ and $S$, respectively. If $\phi$ is onto, then $\phi(1_R) = 1_S$. If $R$ is a field and $\phi(R) \neq \{ 0 \}$, then $\phi(R)$ is a field.

Note: ernst's image-version needs no surjectivity; judson's unital-propagation claim is the surjective case — overlapping but differently conditioned

verdict: ok
note: Fair partial: Judson's onto case follows from Ernst's image version.


## 25. `products_quotients-theorem-23` ↔ `groups-of-order-p2-abelian` — proposed: **partial** (confidence 0.7)

Ernst (products_quotients theorem 23):

> If $G$ is a group such that $|G|=pq$, where $p$ and $q$ are primes (not necessarily distinct), then either $Z(G)=\{e\}$ or $G$ is abelian.

Judson (Group Actions: corollary 1):

> Let $G$ be a group of order $p^2$ where $p$ is prime. Then $G$ is abelian.

Note: overlapping content in the p^2 special case

verdict: wrong
note: No shared claim: Ernst's |G| = pq implies Z(G) trivial or G abelian doesn't state Judson's 'order p^2 implies abelian' without an extra theorem (p-groups have nontrivial centre). By the rule, that's none.


## 26. `ernst-ring-first-isomorphism-theorem` ↔ `ring-first-isomorphism-theorem` — proposed: **exact** (confidence 0.99)

Ernst (intro_rings theorem 11):

> If $\phi:R\to S$ is a ring homomorphism, then $\ker(\phi)$ is an ideal of $R$ and $R/\ker(\phi)\cong \phi(R)$.

Judson (first isomorphism theorem for rings):

> Let $\psi: R \rightarrow S$ be a ring homomorphism. Then $\ker \psi$ is an ideal of $R$. If $\phi: R \rightarrow R/\ker \psi$ is the canonical homomorphism, then there exists a unique isomorphism $\eta: R/\ker \psi \rightarrow \psi(R)$ such that $\psi = \eta \phi$.

Note: the same theorem; crucially WITHOUT surjectivity in both books

verdict: ok


## 27. `ernst-cayleys-theorem` ↔ `cayley-theorem` — proposed: **more_specific** (confidence 0.9)

Ernst (families theorem 33):

> Every finite group is isomorphic to some permutation group. In particular, if $G$ is a group of order $n$, then $G$ is isomorphic to a subgroup of $S_n$.

Judson (Cayley):

> Every group is isomorphic to a group of permutations.

Note: ernst states the finite case with the concrete S_n target

verdict: ok


## 28. `families-theorem-generators-dn` ↔ `permute-theorem-dn-generator` — proposed: **partial** (confidence 0.8)

Ernst (families theorem 26):

> Fix $n\geq 3$ and consider $D_n$. Let $r$ be rotation clockwise by $360^{\circ}/n$ and let $s$ and $s'$ be any two adjacent reflections of a regular $n$-gon. Then $D_n=\langle r,s\rangle =\{\underbrace{e,r,r^2,\ldots, r^{n-1}}_{\text{rotations}},\underbrace{s,sr,sr^2,\ldots,sr^{n-1}}_{\text{reflections}}\}$ and $D_n=\langle s,s'\rangle = \text{all possible products of }s\text{ and }s'$.

Judson (Permutation Groups: theorem 6):

> The group $D_n$, $n \geq 3$, consists of all products of the two elements $r$ and $s$, where $r$ has order $n$ and $s$ has order $2$, and these two elements satisfy the relation $srs = r^{-1}$.

Note: the rotation-reflection generation is shared

verdict: ok


## 29. `ernst-normal-subgroup` ↔ `normal-subgroup` — proposed: **exact** (confidence 0.95)

Ernst (normal subgroup):

> Let $G$ be a group and let $H\leq G$. If $aH=Ha$ for all $a\in G$, then we say that $H$ is a normal subgroup. If $H$ is a normal subgroup of $G$, then we write $H\trianglelefteq G$.

Judson (normal subgroup):

> A subgroup $H$ of a group $G$ is normalSubgroupnormalNormal subgroup in G if $gH = Hg$ for all $g \in G$. That is, a normal subgroup of a group $G$ is one in which the right and left cosets are precisely the same.

Note: same definition

verdict: ok


## 30. `ernst-crt-groups` ↔ `isomorph-corollary-relatively-prime` — proposed: **more_specific** (confidence 0.9)

Ernst (products_quotients corollary 1):

> The group $\mathbb{Z}_m\times \mathbb{Z}_n$ is isomorphic to $\mathbb{Z}_{mn}$ if and only if $m$ and $n$ are relatively prime.

Judson (Isomorphisms: corollary 3):

> Let $n_1, \ldots, n_k$ be positive integers. Then \prod_{i=1}^k {\mathbb Z}_{n_i} \cong {\mathbb Z}_{n_1 \cdots n_k} if and only if $\gcd( n_i, n_j) =1$ for $i \neq j$.

Note: ernst states the two-factor case

verdict: ok

