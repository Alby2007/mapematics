# Sums of element orders, supersolvability and nilpotency in groups of odd order

Albert Jemmett

*Draft, December 2026. Not yet reviewed by specialists.*

## Abstract

> For a finite group G of order n, let ψ(G) be the sum of the orders of its elements and let ψ′(G) = ψ(G)/ψ(C<sub>n</sub>). Let q be an odd prime. We determine the largest value of ψ′(G) over the groups G of odd order with smallest prime divisor q that are not supersolvable, and all groups that attain it. They are the groups (C<sub>p</sub><sup>e</sup> ⋊ C<sub>ℓ</sub>) × C<sub>m</sub> with (m, pℓ) = 1, where C<sub>ℓ</sub> acts irreducibly, e ≥ 2 is the order of p modulo ℓ, and the pair of primes p, ℓ ≥ q is chosen to make the value largest. For q = 3 the largest value is 271/3647. That bound was known; we add the equality case. We also determine the largest value of ψ′(G) over the non-nilpotent groups of odd order with smallest prime divisor q and order divisible by q<sup>d</sup>, for every d ≥ 1, again with all groups that attain it. It follows that every group of odd order with ψ′(G) \> 85/301 is nilpotent. Finally we describe the structure of the groups of odd order with ψ′(G) ≥ 1/q<sup>2</sup>. These results are formalised in Lean 4 with mathlib and depend only on Lean’s standard axioms. For the first theorem the formal statement assumes that G is solvable; for groups of odd order this always holds, by the Feit–Thompson theorem, which we cite.

## 1. Introduction

Amiri, Jafarian Amiri and Isaacs \[1\] introduced ψ(G) = Σ<sub>x∈G</sub> o(x) and proved that ψ(G) ≤ ψ(C<sub>n</sub>) for every group G of order n, with equality only for the cyclic group. The normalised quantity ψ′(G) = ψ(G)/ψ(C<sub>n</sub>) has since been used to detect structure. Herzog, Longobardi and Maj showed that ψ′(G) ≤ 7/11 for non-cyclic G \[2\], and found the sharp bound for non-cyclic groups in terms of the smallest prime divisor of the order \[4\]. Tărnăuceanu \[7\] showed that ψ′(G) \> 13/21 forces G to be nilpotent. Iorio and Trombetti \[11\] recently determined all groups with ψ′(G) ≥ 19/43; the non-cyclic ones all have even order. Pálfy and Simonyi \[14\] have since determined all groups with ψ′(G) ≥ 1/3.

This paper is about groups of odd order. It gives sharp bounds for ψ′(G) when G is not supersolvable and when G is not nilpotent.

**Groups that are not supersolvable.** Baniasad Azad and Khosravi \[9\] proved that a group with ψ′(G) \> 31/77 is supersolvable, and that for odd order ψ′(G) \> 271/3647 is enough \[9, Theorem 1.1\]. The second constant is the value of ψ′ at (C<sub>5</sub> × C<sub>5</sub>) ⋊ C<sub>3</sub>, a group whose order has smallest prime divisor 3. If the smallest prime divisor q of the order is larger, one can expect a much smaller constant. We find the exact one for every q.

Let p and ℓ be different primes, and let e = ord<sub>ℓ</sub>(p) be the order of p modulo ℓ. If e ≥ 2, let E(p, ℓ) = C<sub>p</sub><sup>e</sup> ⋊ C<sub>ℓ</sub> be the group in which C<sub>ℓ</sub> acts on the additive group of the field with p<sup>e</sup> elements as multiplication by the elements of order dividing ℓ. This action is irreducible (Section 4), so E(p, ℓ) is not supersolvable. Write Λ(p, ℓ) for ψ′(E(p, ℓ)). By Lemma 9 below,

Λ(p, ℓ) = (p<sup>e</sup> + (p<sup>e</sup> − 1)(p − 1)/(ℓ<sup>2</sup> − ℓ + 1)) · (p + 1)/(p<sup>2e+1</sup> + 1). (1.1)

For an odd prime q, let κ(q) be the largest value of Λ(p, ℓ) over all pairs of different primes p, ℓ ≥ q with ord<sub>ℓ</sub>(p) ≥ 2. Lemma 9 shows that it exists.

**Theorem 1.** *Let G be a group of odd order whose smallest prime divisor is q, and suppose that G is not supersolvable. Then ψ′(G) ≤ κ(q). Equality holds if and only if G ≅ E(p, ℓ) × C<sub>m</sub>, where p, ℓ ≥ q are different primes with ord<sub>ℓ</sub>(p) ≥ 2 and Λ(p, ℓ) = κ(q), and (m, pℓ) = 1.*

So a group of odd order with smallest prime divisor q and ψ′(G) \> κ(q) is supersolvable. The constant is best possible for every q: if q is neither p nor ℓ, then E(p, ℓ) × C<sub>q</sub> attains it. Both primes of a maximising pair, and hence κ(q), can be found for a given q by a short finite computation. Section 5 gives a table. For example, κ(5) = 116871/12122551 ≈ 0.0096, attained by C<sub>5</sub><sup>3</sup> ⋊ C<sub>31</sub>, and κ(7) = 9283/1140403 ≈ 0.0081, attained by C<sub>13</sub><sup>2</sup> ⋊ C<sub>7</sub>.

**Corollary 2.** *Let G be a group of odd order that is not supersolvable. Then ψ′(G) ≤ 271/3647 ≈ 0.0743, with equality if and only if G ≅ ((C<sub>5</sub> × C<sub>5</sub>) ⋊ C<sub>3</sub>) × C<sub>m</sub> with (m, 30) = 1, where C<sub>3</sub> acts faithfully.*

The inequality in Corollary 2 is the theorem of \[9\] just quoted. Its proof for odd order is only outlined there, and equality is not discussed. We did not find Theorem 1, or the equality case of Corollary 2, in the literature. We searched the web, the arXiv and the lists of papers that cite \[9\] and \[12\]. We did not search MathSciNet, and we could read some of those papers only in abstract or by title.

The proof of Theorem 1 differs from the proofs in the papers above. It compares G with the cyclic group of the same order element by element, using a theorem of M. Amiri \[12\]: there is a bijection from G to C<sub>n</sub> under which the order of every element divides the order of its image. It also uses the theorem of Feit and Thompson \[13\] that groups of odd order are solvable.

**Groups that are not nilpotent.** Herzog, Longobardi and Maj \[5\] proved the following. If G is non-cyclic of odd order n = 3m with 3 ∤ m, then ψ′(G) ≤ 85/301, with equality exactly for (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m₁</sub>. They also treat orders divisible by higher powers of the smallest prime, but there the bounds concern all non-cyclic groups and are attained by nilpotent ones: when 9 divides n exactly, the bound is ψ′(C<sub>3</sub> × C<sub>3</sub>) = 25/61. Buturlakin and Tereshchenko \[10\] found the sharp bound for nonabelian groups. If G is nonabelian of odd order with smallest prime divisor q, then ψ′(G) ≤ (q<sup>6</sup> + q<sup>3</sup> − q<sup>2</sup> + 1)/(q<sup>7</sup> + 1), with equality exactly when G is the direct product of the nonabelian group of order q<sup>3</sup> and exponent q<sup>2</sup> with a cyclic group of order prime to q. These extremal groups are again nilpotent.

We could not find in the literature a sharp bound for non-nilpotent groups whose order is divisible by a higher power of the smallest prime. This paper gives one for every odd smallest prime q and every power of q that divides the order.

**The two families.** Let q be an odd prime and let d ≥ 1. The extremal groups in this case come from two families.

- *First family:* C<sub>p</sub> ⋊ C<sub>qᵈ</sub>, where p is a prime with p ≡ 1 (mod q) and the action has kernel of order q<sup>d−1</sup>. Its value of ψ′ is written A<sub>d</sub>(q, p).
- *Second family:* (C<sub>p</sub> ⋊ C<sub>ℓ</sub>) × C<sub>qᵈ</sub>, where ℓ \> q and p are primes with p ≡ 1 (mod ℓ) and the action is faithful. Its value of ψ′ is written B(ℓ, p); it does not depend on q or d.

Put u(p) = p/(p<sup>2</sup> − p + 1), and let R(q, d) be the value of ψ on a cyclic group of order q<sup>d−1</sup> divided by its value on a cyclic group of order q<sup>d</sup>. Explicitly,

R(q, d) = (q<sup>2d−1</sup> + 1)/(q<sup>2d+1</sup> + 1).

By (T2) below,

A<sub>d</sub>(q, p) = (1 − u(p)) R(q, d) + u(p), and B(ℓ, p) = (1 − u(p))/(ℓ<sup>2</sup> − ℓ + 1) + u(p).

Let c<sub>d</sub>(q) be the largest value of ψ′ over the two families. It exists: A<sub>d</sub>(q, p) decreases as p grows, and only finitely many pairs (ℓ, p) give a value of B above any fixed positive number.

**Theorem 3.** *Let q be an odd prime and let d ≥ 1. Let G be a non-nilpotent group of odd order n whose smallest prime divisor is q, with q<sup>d</sup> ∣ n. Then ψ′(G) ≤ c<sub>d</sub>(q). Equality holds if and only if one of the following holds:*

- *G ≅ (C<sub>p</sub> ⋊ C<sub>qᵈ</sub>) × C<sub>m</sub> with p prime, p ≡ 1 (mod q), action kernel of order q<sup>d−1</sup>, (m, pq) = 1 and A<sub>d</sub>(q, p) = c<sub>d</sub>(q);*
- *G ≅ (C<sub>p</sub> ⋊ C<sub>ℓ</sub>) × C<sub>m</sub> with ℓ \> q and p prime, p ≡ 1 (mod ℓ), faithful action, (m, ℓp) = 1 and B(ℓ, p) = c<sub>d</sub>(q).*

In the first case q<sup>d</sup> is the exact power of q dividing n. In the second case q<sup>d</sup> divides m, and the power of q in m is not restricted further. Since R(q, d) decreases in d, the bound c<sub>d</sub>(q) does not increase with d, so it is strongest when q<sup>d</sup> is the full power of q dividing n. There is no hypothesis on q beyond being an odd prime. In particular nothing is assumed about the size of the least prime congruent to 1 modulo q.

**Corollary 4.** *Let G be a non-nilpotent group of odd order whose smallest prime divisor is 3, with 9 ∣ \|G\|. Then ψ′(G) ≤ 679/2623 ≈ 0.2589, with equality if and only if G ≅ (C<sub>7</sub> ⋊ C<sub>9</sub>) × C<sub>m</sub> with (m, 63) = 1, where C<sub>9</sub> acts on C<sub>7</sub> with kernel of order 3.*

**Corollary 5.** *Let G be a group of odd order. If ψ′(G) \> 85/301, then G is nilpotent. If G is not nilpotent and ψ′(G) = 85/301, then G ≅ (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m</sub> with (m, 42) = 1.*

*Proof.* Suppose G is not nilpotent, let q be the smallest prime divisor of \|G\|, and apply Theorem 3 with d = 1. As R(ℓ, 1) = 1/(ℓ<sup>2</sup> − ℓ + 1), every value of either family has the form (1 − u(p))/(ℓ<sup>2</sup> − ℓ + 1) + u(p) with ℓ ≥ q and p ≡ 1 (mod ℓ), where ℓ = q for the first family. This expression decreases in ℓ and in p. If ℓ ≥ 5, then p ≥ 2ℓ + 1 ≥ 11, so it is at most 1/21 + 11/111 = 38/259 \< 85/301. If ℓ = 3, then p ≥ 7, and p = 7 gives (36/43)(1/7) + 7/43 = 85/301. So c<sub>1</sub>(q) ≤ 38/259 for q ≥ 5, while c<sub>1</sub>(3) = 85/301 is attained only by C<sub>7</sub> ⋊ C<sub>3</sub>. In the equality case of Theorem 3, m is odd and prime to 21. ∎

Corollary 5 is the odd-order counterpart of the 13/21 criterion. When 3 divides \|G\| exactly once and G is not nilpotent, it is part of Theorem A of \[5\], quoted above; the proof here does not use that theorem.

**Plan.** Section 2 collects the tools. Sections 3 to 5 concern supersolvability: Section 3 studies non-cyclic chief factors, Section 4 proves Theorem 1, and Section 5 proves Corollary 2 and discusses the values κ(q). Sections 6 to 9 concern groups that are not nilpotent. Section 6 treats the case of a cyclic Sylow r-subgroup that is not normal, where r is the largest prime divisor of n. Section 7 supplies the numerical input, and Section 8 proves Theorem 3. Section 9 studies the case d = 2: it proves Corollary 4, and describes which family attains the maximum. Section 10 describes the structure of the groups with ψ′(G) ≥ 1/q<sup>2</sup>. Section 11 describes the formal verification. The case analysis for Theorem 3 is summarised in Figure 1, in Section 8.

## 2. Tools

Throughout, n = \|G\|. Following \[5\] we write ψ(m) = ψ(C<sub>m</sub>). For a prime p and a ≥ 0, ψ(p<sup>a</sup>) = (p<sup>2a+1</sup> + 1)/(p + 1). The function m ↦ ψ(m) is multiplicative, and ψ is multiplicative over direct products of groups of coprime order. We use the following results.

- **(T1)** \[1\] ψ(H) ≤ ψ(\|H\|) for every finite group H, with equality only if H is cyclic.
- **(T2)** \[5, Lemma 2.3(6)\] Let G = P ⋊ F, where P is a cyclic p-group, (p, \|F\|) = 1 and Z = C<sub>F</sub>(P). Then ψ(G) = ψ(P)ψ(Z) + \|P\| · ψ(F ∖ Z), where ψ(F ∖ Z) = ψ(F) − ψ(Z).
- **(T3)** \[3, Theorem 3.1\] Let r be the largest prime divisor of \|G\|, and suppose G has a cyclic subgroup X of index r. Then G = P ⋊ K with P the Sylow r-subgroup and K ≤ X. Moreover G is nilpotent, or P is cyclic, or G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩ with K = ⟨y⟩, o(a) = r<sup>α−1</sup> for some α ≥ 2, o(b) = r, (o(y), r) = 1, a<sup>y</sup> = a and b<sup>y</sup> = b<sup>k</sup> with k ≢ 1 (mod r).
- **(T4)** \[5, Lemma 2.4\] In the last case of (T3), with r odd, ψ(G) \< ψ(⟨a⟩ × ⟨b⟩) ψ(⟨y⟩).
- **(T5)** \[12\] For every finite group X of order x there is a bijection f : X → C<sub>x</sub> such that o(g) divides o(f(g)) for all g ∈ X.

Theorem 1 needs (T5) only for solvable groups. Section 3 includes a short proof of that case, which is the one that was formalised. Theorem 3 does not use (T5).

**Two ratios.** For a prime ℓ and b ≥ 1 put

R(ℓ, b) = ψ(ℓ<sup>b−1</sup>)/ψ(ℓ<sup>b</sup>) = (ℓ<sup>2b−1</sup> + 1)/(ℓ<sup>2b+1</sup> + 1),

and for a prime r and a ≥ 1 put u(r, a) = r<sup>a</sup>/ψ(r<sup>a</sup>) = r<sup>a</sup>(r + 1)/(r<sup>2a+1</sup> + 1), so that u(r, 1) = u(r). We use three facts.

- R(ℓ, b) decreases in b, because R(ℓ, b) \> R(ℓ, b + 1) reduces to (ℓ<sup>2</sup> − 1)<sup>2</sup> \> 0. Also R(ℓ, 1) = 1/(ℓ<sup>2</sup> − ℓ + 1).
- u(r, a) decreases in a, because u(r, a)/u(r, a + 1) = (r<sup>2a+3</sup> + 1)/(r<sup>2a+2</sup> + r), and the numerator exceeds the denominator by (r − 1)(r<sup>2a+2</sup> − 1) \> 0.
- u(x) decreases in x ≥ 1, because u(x) − u(x + 1) = (x<sup>2</sup> + x − 1)/(x<sup>4</sup> + x<sup>2</sup> + 1) \> 0 for real x ≥ 1, and 1/u(x) = x − 1 + 1/x is increasing there.

**The exceptional case of (T3).** Let H = ⟨a⟩ × ⟨b⟩ as in (T3), of order r<sup>α</sup>. Counting element orders gives ψ(H) = (r − 1)<sup>2</sup> + r ψ(r<sup>α−1</sup>), so

ψ(H)/ψ(r<sup>α</sup>) = ((r − 1)<sup>2</sup>(r + 1) + r<sup>2α</sup> + r)/(r<sup>2α+1</sup> + 1). (2.1)

As a function of x = r<sup>2α</sup> the right side is (x + C + r)/(rx + 1) with C = (r − 1)<sup>2</sup>(r + 1). It decreases in x, since 1 − r(C + r) \< 0. So it is at most its value at α = 2, which is

f(r) = (r<sup>4</sup> + r<sup>3</sup> − r<sup>2</sup> + 1)/(r<sup>5</sup> + 1). (2.2)

Moreover

u(r) − f(r) = (r − 1)<sup>3</sup>/((r<sup>2</sup> − r + 1)(r<sup>4</sup> − r<sup>3</sup> + r<sup>2</sup> − r + 1)) \> 0. (2.3)

So in the exceptional case of (T3), by (T4) and coprimality,

ψ′(G) \< ψ(H)/ψ(r<sup>α</sup>) ≤ f(r) \< u(r). (2.4)

## 3. Order sums and chief factors

For a positive integer o and a prime p, write o<sub>p</sub> for the largest power of p dividing o, and o<sub>p′</sub> = o/o<sub>p</sub>.

**Lemma 6.** *Let X be a finite solvable group of order x. Then (T5) holds for X. Moreover, let f be a bijection as in (T5), and let F be a real-valued function on the divisors of x with F(o) ≤ F(o′) whenever o divides o′. Then*

Σ<sub>g∈X</sub> F(o(g)) ≤ Σ<sub>y∈Cₓ</sub> F(o(y)),

*and if equality holds, then F(o(g)) = F(o(f(g))) for every g ∈ X.*

*Proof.* The second part is clear, since F(o(g)) ≤ F(o(f(g))) for each g. We prove the first part by induction on x. Let N ≠ 1 be a minimal normal subgroup of X. It is an elementary abelian p-group, of order p<sup>j</sup> say. Let D be the subgroup of order p<sup>j</sup> in C<sub>x</sub>. By induction there is a suitable bijection from X/N to C<sub>x</sub>/D. It is enough to match the elements of each coset gN with those of the corresponding coset zD. Let s be the order of gN in X/N, and t the order of zD in C<sub>x</sub>/D, so s divides t. If h ∈ gN, then h<sup>s</sup> ∈ N, so o(h) is s or sp.

Suppose that p divides t. The subgroups of the Sylow p-subgroup of C<sub>x</sub> form a chain. For z′ ∈ zD the Sylow p-subgroup of ⟨z′⟩ is not contained in D, so it contains D, and o(z′) = tp<sup>j</sup>. This is divisible by sp, and any matching works.

Suppose that p does not divide t. Then zD contains exactly one element of order t, and the orders of its other elements are divisible by tp. As p does not divide s, some power of g lies in gN and has order s. Match it with the element of order t, and match the other elements arbitrarily: their orders divide sp, which divides tp. ∎

**Lemma 7.** *Let G be a finite solvable group that is not supersolvable. Then G has normal subgroups W \< U such that V = U/W is a chief factor of G and is elementary abelian of order p<sup>k</sup> with p prime and k ≥ 2. Let p<sup>a</sup> be the exact power of p dividing \|G\|, put b = a − k, and let g ∈ G. Then o(g)<sub>p</sub> ≤ p<sup>b+1</sup>. If g fixes only the identity of V, acting by conjugation, then o(g)<sub>p</sub> ≤ p<sup>b</sup>.*

*Proof.* If all factors of a chief series of G were cyclic, G would be supersolvable. Chief factors of a solvable group are elementary abelian. This gives V. Let h be the p-part of g, a power of g. Then

o(h) = \|⟨h⟩ : ⟨h⟩ ∩ U\| · \|⟨h⟩ ∩ U : ⟨h⟩ ∩ W\| · \|⟨h⟩ ∩ W\|.

The first factor is at most the p-part of \|G/U\|, and the last is at most the p-part of \|W\|. Their product is therefore at most p<sup>a−k</sup>. The middle factor is the order of a cyclic subgroup of V, so it is 1 or p. That subgroup is centralised by g, so it is trivial if g fixes only the identity of V. ∎

**Lemma 8.** *Let q be a prime, and let H be a finite solvable group all of whose prime divisors are at least q. Let V be a faithful irreducible F<sub>p</sub>H-module of dimension k with 2 ≤ k \< q. Then H is abelian, p does not divide \|H\|, and no element of H other than 1 fixes a non-zero vector of V. Moreover some prime ℓ dividing \|H\| satisfies ord<sub>ℓ</sub>(p) ≥ 2, and ord<sub>ℓ</sub>(p) divides k.*

*Proof.* *Step 1: every abelian normal subgroup A of H is central.* By Clifford’s theorem the restriction of V to A is the direct sum of its homogeneous components, which H permutes transitively. There are at most k \< q of them, and their number divides \|H\|, so there is only one. Hence the image K of F<sub>p</sub>\[A\] in End(V) is a field, and V is a vector space over K. So the degree of K over F<sub>p</sub> is at most k. The group H acts on K by conjugation, as a group of field automorphisms, whose order is at most k \< q and divides \|H\|. So this action is trivial. Hence A commutes with H in End(V), and A is central because V is faithful.

*Step 2: H is abelian.* Suppose not, and let Z be the centre of H. The group H/Z is solvable and non-trivial, so it has a non-trivial abelian normal subgroup N/Z. By Step 1, N is not abelian, so there are x, y ∈ N with c = \[x, y\] ≠ 1, and c ∈ Z. As in Step 1 with A = Z, the image K of F<sub>p</sub>\[Z\] in End(V) is a field. The elements x and y act on V as K-linear maps, and c acts as a scalar λ ∈ K. Taking determinants over K gives λ<sup>u</sup> = 1, where u is the dimension of V over K. So the order of c divides u, and u ≤ k \< q. All prime divisors of the order of c are at least q, so c = 1, a contradiction.

*Step 3.* Now take A = H in Step 1. The image K of F<sub>p</sub>\[H\] is a field. For v ≠ 0 the subspace Kv is H-invariant, so Kv = V and \|K\| = p<sup>k</sup>. So H is isomorphic to a subgroup of the multiplicative group of K. It is cyclic of order dividing p<sup>k</sup> − 1. If h ≠ 1, then h − 1 is invertible in K, so h fixes no non-zero vector.

Suppose that every prime ℓ dividing \|H\| divides p − 1. Then 1 + p + … + p<sup>k−1</sup> ≡ k (mod ℓ), and this is not 0, because 0 \< k \< q ≤ ℓ. So \|H\| is prime to (p<sup>k</sup> − 1)/(p − 1), and hence divides p − 1. Then H lies in the multiplicative group of F<sub>p</sub>, every line of V is H-invariant, and k = 1, a contradiction. So some prime ℓ dividing \|H\| does not divide p − 1, which means that ord<sub>ℓ</sub>(p) ≥ 2. Since ℓ divides p<sup>k</sup> − 1, ord<sub>ℓ</sub>(p) divides k. ∎

## 4. Proof of Theorem 1

In this section q is an odd prime. A *competing pair* is a pair (p, ℓ) of different primes p, ℓ ≥ q with ord<sub>ℓ</sub>(p) ≥ 2. For such a pair put e = ord<sub>ℓ</sub>(p) and z<sub>ℓ</sub> = 1/(ℓ<sup>2</sup> − ℓ + 1) = R(ℓ, 1). As ℓ ≥ 3, z<sub>ℓ</sub> ≤ 1/7. For k ≥ 1 put

Λ<sub>k</sub>(p, ℓ) = (p<sup>k</sup> + (p<sup>k</sup> − 1)(p − 1)z<sub>ℓ</sub>) (p + 1)/(p<sup>2k+1</sup> + 1). (4.1)

**Lemma 9.** *(1) Let (p, ℓ) be a competing pair and let (m, pℓ) = 1. Then E(p, ℓ) × C<sub>m</sub> is not supersolvable, and its value of ψ′ is Λ<sub>e</sub>(p, ℓ).*

*(2) If q ≥ 5, there is a competing pair with Λ(p, ℓ) \> q<sup>2−q</sup>. For q = 3, (5, 3) is a competing pair with Λ(5, 3) = 271/3647.*

*(3) The maximum κ(q) exists.*

*Proof.* (1) Let P be the normal subgroup of order p<sup>e</sup>. A subgroup of P of order p<sup>i</sup> with i ≥ 1 that is normalised by C<sub>ℓ</sub> consists of 0 and orbits of length ℓ. So ℓ divides p<sup>i</sup> − 1, and e divides i. Hence P is a minimal normal subgroup of E(p, ℓ) × C<sub>m</sub>, and it is not cyclic. So the group is not supersolvable. In E(p, ℓ) the elements of P contribute 1 + (p<sup>e</sup> − 1)p = p<sup>e</sup> + (p<sup>e</sup> − 1)(p − 1) to ψ. Each of the p<sup>e</sup>(ℓ − 1) other elements has order ℓ, because a non-trivial element of C<sub>ℓ</sub> fixes only 0 in P. So

ψ(E(p, ℓ)) = p<sup>e</sup>(ℓ<sup>2</sup> − ℓ + 1) + (p<sup>e</sup> − 1)(p − 1).

Dividing by ψ(p<sup>e</sup>)ψ(ℓ) gives Λ<sub>e</sub>(p, ℓ). The factor C<sub>m</sub> has coprime order and does not change ψ′.

(2) Let q ≥ 5. By Bertrand’s postulate there is a prime e with (q − 1)/2 \< e \< q − 1. It is odd. Put S = 1 + q + … + q<sup>e−1</sup>, which is odd and larger than e. If e divides S, then e divides q<sup>e</sup> − 1, so q ≡ 1 (mod e), and it follows that S ≡ e (mod e<sup>2</sup>). So S is not a power of e, and it has a prime divisor ℓ ≠ e. Then q<sup>e</sup> ≡ 1 (mod ℓ). If q ≡ 1 (mod ℓ), then S ≡ e (mod ℓ), which is impossible. So ord<sub>ℓ</sub>(q) = e. Hence e divides ℓ − 1, and as ℓ is odd, ℓ ≥ 2e + 1 \> q. So (q, ℓ) is a competing pair. Its value is larger than q<sup>e</sup>(q + 1)/(q<sup>2e+1</sup> + 1), which is larger than q<sup>−e</sup> because q<sup>2e+1</sup> + q<sup>2e</sup> \> q<sup>2e+1</sup> + 1. Finally e ≤ q − 2.

For q = 3, the order of 5 modulo 3 is 2, and (4.1) gives (25 + 24 · 4/7) · 6/3126 = 271/3647.

(3) Omitting the terms −1 and +1 in (4.1) gives

Λ<sub>k</sub>(p, ℓ) ≤ (1 + (p − 1)z<sub>ℓ</sub>)(p + 1)/p<sup>k+1</sup>. (4.2)

With z<sub>ℓ</sub> ≤ 1/7 the right side is at most 2/p<sup>k−1</sup>. So only finitely many pairs (p, e) with e ≥ 2 allow a value above a given positive number, and for each of them ℓ divides p<sup>e</sup> − 1. By (2) there is at least one competing pair, so the maximum exists. ∎

From now on let G be a group of odd order n with smallest prime divisor q that is not supersolvable. By the Feit–Thompson theorem \[13\], G is solvable. This is the only place where that theorem is used. Take W \< U, V = U/W, p, k, a and b = a − k as in Lemma 7. Let C be the centraliser of V in G, that is, the set of elements that act trivially on V by conjugation, and put H = G/C. Then V is a faithful irreducible F<sub>p</sub>H-module of dimension k. Write n = p<sup>a</sup>s with p ∤ s.

**Lemma 10.** *If k ≥ q, then ψ′(G) \< κ(q).*

*Proof.* By Lemma 7, o(g) = F(o(g)) for all g ∈ G, where F(o) = o<sub>p′</sub> · min(o<sub>p</sub>, p<sup>b+1</sup>). By Lemma 6, and since ψ and F split over the Sylow subgroups of C<sub>n</sub>, ψ(G) ≤ ψ(s) · p<sup>a</sup> · p<sup>b+1</sup>. As ψ(p<sup>a</sup>) \> p<sup>2a+1</sup>/(p + 1),

ψ′(G) \< p<sup>−k</sup>(p + 1). (4.3)

*Let q ≥ 5.* As p ≥ q and k ≥ q, the right side of (4.3) is at most q<sup>−q</sup>(q + 1) \< q<sup>2−q</sup>, which is less than κ(q) by Lemma 9(2).

*Let q = 3 and (p, k) ≠ (3, 3).* If p ≥ 5, then k ≥ 3 and (4.3) gives at most 6/125 = 0.048. If p = 3, then k ≥ 4 and it gives at most 4/81 \< 0.0494. Both are less than 271/3647 \> 0.0743.

*Let q = p = k = 3.* The group H embeds in GL<sub>3</sub>(3), whose order is 2<sup>5</sup> · 3<sup>3</sup> · 13. A 3-group acting on V fixes a non-zero vector, so by irreducibility H is not a 3-group. As \|H\| is odd, 13 divides \|H\|. Let 13<sup>j</sup> be the exact power of 13 dividing n. Then 13<sup>j</sup> does not divide \|C\|. We split G into two sets and bound the sum of orders over each by Lemma 6.

- Suppose that the order of the image of g in H is divisible by 13. A power of g acts on V with order 13. The number of its fixed points is a power of 3 that is less than 27 and congruent to 27 modulo 13, so it is 1. By Lemma 7, o(g)<sub>3</sub> ≤ 3<sup>a−3</sup>. As in (4.3), these elements contribute less than 3<sup>−3</sup> · 4/3 = 4/81 to ψ′(G).
- Otherwise the 13-part of g lies in C, so o(g)<sub>13</sub> ≤ 13<sup>j−1</sup>, and o(g)<sub>3</sub> ≤ 3<sup>a−2</sup>. Applying Lemma 6 to o ↦ o″ · min(o<sub>3</sub>, 3<sup>a−2</sup>) · min(o<sub>13</sub>, 13<sup>j−1</sup>), where o″ is the part of o prime to 39, shows that these elements contribute less than 3<sup>−2</sup>(4/3) · 13<sup>−1</sup>(14/13) \< 0.0123.

So ψ′(G) \< 0.062 \< 271/3647. ∎

*Proof of Theorem 1.* By Lemma 10 we may assume that k \< q. All prime divisors of \|H\| are at least q, so Lemma 8 applies to H and V. Put h = \|H\|. Then p ∤ h, every g ∉ C fixes only the identity of V, and there is a prime ℓ dividing h such that e = ord<sub>ℓ</sub>(p) ≥ 2 and e divides k. As p and ℓ divide n, (p, ℓ) is a competing pair.

*The inequality.* Put

F<sub>1</sub>(o) = o<sub>p′</sub> · min(o<sub>p</sub>, p<sup>b</sup>) and F<sub>2</sub>(o) = o<sub>p′</sub> · (min(o<sub>p</sub>, p<sup>b+1</sup>) − min(o<sub>p</sub>, p<sup>b</sup>)).

Both satisfy the hypothesis of Lemma 6; the second factor of F<sub>2</sub> is 0 if o<sub>p</sub> ≤ p<sup>b</sup>, and p<sup>b+1</sup> − p<sup>b</sup> otherwise. By Lemma 7, o(g) = F<sub>1</sub>(o(g)) for g ∉ C, and o(g) = F<sub>1</sub>(o(g)) + F<sub>2</sub>(o(g)) for g ∈ C. We apply Lemma 6 to F<sub>1</sub> on G, and to F<sub>2</sub> on C, whose order is p<sup>a</sup>s/h. This gives

ψ(G) ≤ ψ(s)S<sub>1</sub> + ψ(s/h)S<sub>2</sub>, (4.4)

where S<sub>1</sub> = (p<sup>a</sup> − p<sup>b</sup>)p<sup>b</sup> + ψ(p<sup>b</sup>) and S<sub>2</sub> = (p<sup>a</sup> − p<sup>b</sup>)(p<sup>b+1</sup> − p<sup>b</sup>). The ratio ψ(s/h)/ψ(s) is a product, over the primes dividing s, of factors that are at most 1. If ℓ<sup>j</sup> is the exact power of ℓ in s, the factor at ℓ is at most R(ℓ, j) ≤ R(ℓ, 1) = z<sub>ℓ</sub>. So

ψ(s/h) ≤ z<sub>ℓ</sub> ψ(s), (4.5)

and ψ′(G) ≤ T(a), where T(a) = (S<sub>1</sub> + z<sub>ℓ</sub>S<sub>2</sub>)/ψ(p<sup>a</sup>) and b = a − k. With x = p<sup>2a</sup>,

T(a) = (αx + 1)/(px + 1), α = (p + 1)p<sup>−k</sup>(1 − p<sup>−k</sup>)(1 + (p − 1)z<sub>ℓ</sub>) + p<sup>1−2k</sup>.

Here α \< (p + 1)p<sup>−2</sup>(1 + (p − 1)/7) \< p, so T(a) strictly decreases in a. As a ≥ k, T(a) ≤ T(k). For a = k we have b = 0, S<sub>1</sub> = p<sup>k</sup> and S<sub>2</sub> = (p<sup>k</sup> − 1)(p − 1), so T(k) = Λ<sub>k</sub>(p, ℓ).

Next, Λ<sub>k+1</sub>(p, ℓ) \< Λ<sub>k</sub>(p, ℓ) for all k ≥ 1. Indeed, replacing k by k + 1 in (4.1) multiplies the first bracket by at most p + 1, and multiplies p<sup>2k+1</sup> + 1 by more than p<sup>2</sup> − 1, which is more than p + 1. Since e ≤ k,

ψ′(G) ≤ T(a) ≤ Λ<sub>k</sub>(p, ℓ) ≤ Λ<sub>e</sub>(p, ℓ) = Λ(p, ℓ) ≤ κ(q). (4.6)

*Equality.* The groups named in the theorem attain κ(q), by Lemma 9(1). Conversely, suppose that ψ′(G) = κ(q). Then k \< q by Lemma 10, and equality holds in (4.4), (4.5) and (4.6). So a = k = e and b = 0. Equality in (4.5) shows that no prime other than ℓ divides h, that ℓ divides s exactly once, and hence that h = ℓ.

Since b = 0, F<sub>1</sub>(o) = o<sub>p′</sub>. Equality in (4.4) and Lemma 6 give o(g)<sub>p′</sub> = o(f(g))<sub>p′</sub> for all g ∈ G, where f : G → C<sub>n</sub> is the bijection. So exactly p<sup>a</sup> elements of G have p-power order. They form the unique Sylow p-subgroup P of G, which is normal. Also some g has o(g)<sub>p′</sub> = s, and a power of g generates a cyclic subgroup L of order s. So G = P ⋊ L.

As \|P\| = p<sup>k</sup> = \|V\|, p does not divide \|W\|, and P is a Sylow p-subgroup of U. So P ∩ W = 1 and PW = U, and P is isomorphic to V, compatibly with the action of G. So P is elementary abelian of order p<sup>e</sup>, and its centraliser C has index h = ℓ in G. Write L = C<sub>ℓ</sub> × C<sub>m</sub>, where (m, ℓ) = 1. As P ≤ C, the subgroup L ∩ C has index ℓ in L, so it is C<sub>m</sub>. So C<sub>m</sub> centralises P and L, and G = (P ⋊ C<sub>ℓ</sub>) × C<sub>m</sub> with (m, pℓ) = 1. Finally C<sub>ℓ</sub> acts faithfully and irreducibly on P. By Step 3 of Lemma 8, P is a one-dimensional space over a field of order p<sup>e</sup>, and C<sub>ℓ</sub> acts on it as the subgroup of order ℓ of the multiplicative group. So P ⋊ C<sub>ℓ</sub> ≅ E(p, ℓ). By (4.6), Λ(p, ℓ) = κ(q). ∎

## 5. The values κ(q)

*Proof of Corollary 2.* Let q be the smallest prime divisor of \|G\|. By Theorem 1 it is enough to show that Λ(p, ℓ) \< 271/3647 for every pair of different odd primes with e = ord<sub>ℓ</sub>(p) ≥ 2, other than (5, 3). In the equality case m is then odd and prime to 15. We use (4.2), whose right side decreases in p, in ℓ and in k for k ≥ 2.

- *p = 3.* If e = 2, then ℓ divides 8, which is impossible. If e = 3, then ℓ divides 26, so ℓ = 13, and the value is at most (1 + 2/157) · 4/81 \< 0.051. If e ≥ 4, it is at most (9/7) · 4/243 \< 0.022.
- *p = 5.* If e = 2, then ℓ divides 24, so ℓ = 3. If e ≥ 3, the value is at most (11/7) · 6/625 \< 0.016.
- *p ≥ 7.* The value is at most (13/7) · 8/343 \< 0.044.

All these numbers are less than 271/3647 \> 0.0743. ∎

**Finding κ(q).** The bound (4.2), with z<sub>ℓ</sub> ≤ 1/(q<sup>2</sup> − q + 1), leaves finitely many pairs (p, e) that could exceed a value already found, and for each of them ℓ is a prime divisor of p<sup>e</sup> − 1. The table gives the result for q ≤ 37. The last column omits the factor C<sub>m</sub>, which must be divisible by q if q is not one of the two primes.

| q | κ(q) | q<sup>2</sup>κ(q) | attained by |
| --- | --- | --- | --- |
| 3 | 271/3647 | 0.669 | C<sub>5</sub><sup>2</sup> ⋊ C<sub>3</sub> |
| 5 | 116871/12122551 | 0.241 | C<sub>5</sub><sup>3</sup> ⋊ C<sub>31</sub> |
| 7 | 9283/1140403 | 0.399 | C<sub>13</sub><sup>2</sup> ⋊ C<sub>7</sub> |
| 11 | 67119/79572619 | 0.102 | C<sub>11</sub><sup>3</sup> ⋊ C<sub>19</sub> |
| 13 | 518815/625920463 | 0.140 | C<sub>37</sub><sup>2</sup> ⋊ C<sub>19</sub> |
| 17 | 518815/625920463 | 0.240 | C<sub>37</sub><sup>2</sup> ⋊ C<sub>19</sub> |
| 19 | 518815/625920463 | 0.299 | C<sub>37</sub><sup>2</sup> ⋊ C<sub>19</sub> |
| 23 | 3687451/12682567051 | 0.154 | C<sub>61</sub><sup>2</sup> ⋊ C<sub>31</sub> |
| 29 | 3687451/12682567051 | 0.245 | C<sub>61</sub><sup>2</sup> ⋊ C<sub>31</sub> |
| 31 | 3687451/12682567051 | 0.279 | C<sub>61</sub><sup>2</sup> ⋊ C<sub>31</sub> |
| 37 | 7487173/37343303173 | 0.274 | C<sub>73</sub><sup>2</sup> ⋊ C<sub>37</sub> |

For every odd prime q up to 20000 other than 5 and 11, the maximum is attained by a pair with p = 2ℓ − 1, where e = 2. For all q in this range the maximising pair is unique. We do not know whether either statement holds for all larger q.

**The size of κ(q).** If p = 2q − 1 is prime, then p ≡ −1 (mod q), so (p, q) is a competing pair with e = 2, and

κ(q) ≥ Λ(2q − 1, q) \> 1/(4q<sup>2</sup>).

The last inequality follows by clearing denominators and substituting q = v + 3, which leaves a polynomial in v with positive coefficients. In the other direction, Theorem 20 below gives κ(q) \< 1/q<sup>2</sup> for every q. So for the primes q with 2q − 1 prime, κ(q) has order of magnitude 1/q<sup>2</sup>.

**Corollary 11.** *Let q be an odd prime such that 2q − 1 is prime. Then κ(q) = Λ(2q − 1, q), and (2q − 1, q) is the only competing pair that attains this value. So if G is a group of odd order with smallest prime divisor q that is not supersolvable, then ψ′(G) ≤ Λ(2q − 1, q), with equality if and only if G ≅ E(2q − 1, q) × C<sub>m</sub> with (m, q(2q − 1)) = 1.*

*Proof.* Put p<sub>0</sub> = 2q − 1. By Theorem 1 it is enough to show that Λ(p, ℓ) \< Λ(p<sub>0</sub>, q) for every competing pair (p, ℓ) other than (p<sub>0</sub>, q). For q = 3 this was shown in the proof of Corollary 2, and for q = 5 there is nothing to prove, as 9 is not prime. So let q ≥ 7, and put e = ord<sub>ℓ</sub>(p).

*The case e ≥ 3.* Here (p<sup>2</sup> − 1)/p<sup>e+1</sup> \< p<sup>1−e</sup> ≤ q<sup>−2</sup> and z<sub>ℓ</sub> ≤ z<sub>q</sub>. So by (4.2)

Λ(p, ℓ) ≤ p<sup>−e</sup>(1 + 1/p) + (p<sup>2</sup> − 1)z<sub>ℓ</sub>/p<sup>e+1</sup> \< q<sup>−3</sup>(1 + 1/q) + q<sup>−2</sup>z<sub>q</sub>.

The right side multiplied by 4q<sup>2</sup> is 4(1 + 1/q)/q + 4/(q<sup>2</sup> − q + 1). This decreases in q, and at q = 7 it is less than 1. So Λ(p, ℓ) \< 1/(4q<sup>2</sup>) \< Λ(p<sub>0</sub>, q).

*The case e = 2.* Now ℓ divides p<sup>2</sup> − 1 and not p − 1, so it divides p + 1. As p is odd, 2ℓ divides p + 1, and hence p ≥ 2ℓ − 1 ≥ p<sub>0</sub>. For real x ≥ 3 and z \> 0 put

g(x, z) = (x + 1)x<sup>2</sup>/(x<sup>5</sup> + 1) + z(x<sup>2</sup> − 1)<sup>2</sup>/(x<sup>5</sup> + 1),

so that Λ(p, ℓ) = g(p, z<sub>ℓ</sub>). Both fractions strictly decrease in x: the numerators of their derivatives are −2x<sup>7</sup> − 3x<sup>6</sup> + 3x<sup>2</sup> + 2x and −x(x<sup>2</sup> − 1)(x<sup>5</sup> − 5x<sup>3</sup> − 4). Therefore

g(p, z<sub>ℓ</sub>) ≤ g(p<sub>0</sub>, z<sub>ℓ</sub>) ≤ g(p<sub>0</sub>, z<sub>q</sub>) = Λ(p<sub>0</sub>, q).

If ℓ \> q, then the second inequality is strict. If ℓ = q, then p ≠ p<sub>0</sub>, so p \> p<sub>0</sub> and the first inequality is strict. ∎

**Computation.** There are 52 groups of odd order below 2000 that are not supersolvable, and 50 of them have order divisible by 3. None has ψ′(G) \> κ(q). Equality holds for eight: the groups in Corollary 2 of orders 75, 525, 825, 975, 1275, 1425 and 1725, and C<sub>13</sub><sup>2</sup> ⋊ C<sub>7</sub> of order 1183. The proofs do not use this computation.

## 6. A cyclic Sylow subgroup that is not normal

**Lemma 12.** *Let r and ℓ be primes, let Y be a finite r-group acting by automorphisms on a finite group M of order prime to r. Then M has a Y-invariant Sylow ℓ-subgroup S such that C<sub>S</sub>(Y) is a Sylow ℓ-subgroup of C<sub>M</sub>(Y).*

*Proof.* Let T be a Sylow ℓ-subgroup of C<sub>M</sub>(Y), and let S be maximal among the Y-invariant ℓ-subgroups of M that contain T. Suppose S is not a Sylow subgroup of M, and put N = N<sub>M</sub>(S), which is Y-invariant. The number of Sylow ℓ-subgroups of N divides \|M\|, so it is prime to r. Hence the r-group Y, permuting these subgroups, fixes one of them, Q. As S is normal in N, we have S ≤ Q. As S is not Sylow in M, it is properly contained in its normaliser in a larger ℓ-subgroup, so it is not Sylow in N, and S \< Q. This contradicts the choice of S. So S is Sylow in M. Finally C<sub>S</sub>(Y) is an ℓ-subgroup of C<sub>M</sub>(Y) containing T, so it equals T. ∎

This is a standard type of statement about coprime action. The proof is included because it needs no solvability assumption, and because it is the form that was formalised.

**The setting.** For the rest of this section G is a group of odd order n, not assumed solvable, q is the smallest and r the largest prime divisor of n, and r \> q. We assume that a Sylow r-subgroup P of G is cyclic of order r<sup>a</sup>, that P is not normal, and that N<sub>G</sub>(P) = C<sub>G</sub>(P). By Burnside’s transfer theorem G = M ⋊ P, where M is a normal subgroup of order s prime to r. Let n<sub>r</sub> be the number of Sylow r-subgroups of G. For an r-element y of G put

t(y) = \[M : C<sub>M</sub>(y)\].

**Lemma 13.** *Let y be an r-element of G that is not central, and let ℓ be a prime dividing t(y). If ℓ<sup>j</sup> is the exact power of ℓ dividing t(y), then ℓ<sup>j</sup> ≡ 1 (mod r), and j ≥ 3. Moreover t(y) ≥ 2r + 1.*

*Proof.* Apply Lemma 12 with Y = ⟨y⟩. Since C<sub>S</sub>(y) is a Sylow ℓ-subgroup of C<sub>M</sub>(y), we have ℓ<sup>j</sup> = \|S : C<sub>S</sub>(y)\|. The r-group ⟨y⟩ acts on S with fixed-point set C<sub>S</sub>(y), so \|S\| ≡ \|C<sub>S</sub>(y)\| (mod r). Cancelling \|C<sub>S</sub>(y)\|, which is prime to r, gives ℓ<sup>j</sup> ≡ 1 (mod r).

Now ℓ divides n and ℓ ≠ r, so ℓ \< r. If j = 1, then r divides ℓ − 1, which is impossible because 0 \< ℓ − 1 \< r. If j = 2, then r divides ℓ − 1 or ℓ + 1. The first is impossible. For the second, ℓ + 1 is even and r is odd, so 2r ≤ ℓ + 1, which contradicts ℓ \< r. Hence j ≥ 3.

Multiplying over all ℓ gives t(y) ≡ 1 (mod r). The element y lies in some Sylow r-subgroup P<sub>1</sub>, which is abelian, and G = MP<sub>1</sub>. If t(y) were 1, then y would centralise M and P<sub>1</sub>, and so be central. So t(y) \> 1. As t(y) is odd it is not r + 1, and therefore t(y) ≥ 2r + 1. ∎

**Lemma 14.** *Let t \> 1 divide s, and suppose that every prime dividing t divides it at least three times. Then*

t ψ(s/t)/ψ(s) ≤ (q + 1)/q<sup>4</sup>.

*Proof.* By multiplicativity the left side is the product, over the primes ℓ dividing t, of ℓ<sup>j</sup> ψ(ℓ<sup>b−j</sup>)/ψ(ℓ<sup>b</sup>), where ℓ<sup>j</sup> and ℓ<sup>b</sup> are the exact powers of ℓ in t and s. Each factor satisfies

ℓ<sup>j</sup> ψ(ℓ<sup>b−j</sup>)/ψ(ℓ<sup>b</sup>) ≤ (ℓ + 1)/ℓ<sup>j+1</sup>,

since cross-multiplying reduces this to ℓ<sup>2b+1</sup> − ℓ<sup>2j+1</sup> + ℓ + 1 ≥ 0, which holds because j ≤ b. As j ≥ 3 and ℓ ≥ q, each factor is at most (ℓ + 1)/ℓ<sup>4</sup> ≤ (q + 1)/q<sup>4</sup> \< 1, and there is at least one factor. ∎

**Lemma 15.** *In the setting above suppose also that n<sub>r</sub> \< qr. Then ψ′(G) ≤ θ(q), where*

θ(q) = (1 + (q + 1)/(2q<sup>3</sup>))/(q<sup>2</sup> + 3q + 3) + (q + 1)/q<sup>4</sup>.

*Proof.* Every g ∈ G is uniquely a product g = yz of commuting elements with y an r-element and z of order prime to r. Then z ∈ C<sub>M</sub>(y) and o(g) = o(y)o(z), and every such pair occurs. Hence

ψ(G) = Σ<sub>y</sub> o(y) ψ(C<sub>M</sub>(y)), (6.1)

where y runs over the r-elements of G. We bound three parts of this sum and divide by ψ(n) = ψ(r<sup>a</sup>)ψ(s).

*Central y.* These form a subgroup of order r<sup>e</sup>. Here e \< a, for otherwise P would be central, hence normal. By (T1) they contribute at most ψ(r<sup>e</sup>)ψ(s), which gives at most R(r, a) after division.

*Elements y of order r<sup>a</sup>.* Such a y generates a Sylow r-subgroup P<sub>1</sub>, and it is not central. Since M acts transitively on the Sylow r-subgroups and N<sub>M</sub>(P<sub>1</sub>) = C<sub>M</sub>(P<sub>1</sub>) = C<sub>M</sub>(y), we get t(y) = n<sub>r</sub>. In each of the n<sub>r</sub> Sylow subgroups the orders of these elements sum to at most ψ(r<sup>a</sup>). By (T1) they contribute at most n<sub>r</sub> ψ(r<sup>a</sup>) ψ(s/n<sub>r</sub>). By Lemma 13 the hypothesis of Lemma 14 holds for t = n<sub>r</sub>, so after division this part is at most (q + 1)/q<sup>4</sup>.

*Non-central y of order at most r<sup>a−1</sup>.* In each Sylow subgroup these lie in the unique subgroup of order r<sup>a−1</sup>, so their orders sum to at most n<sub>r</sub> ψ(r<sup>a−1</sup>). By (T1) and Lemmas 13 and 14,

ψ(C<sub>M</sub>(y)) ≤ ψ(s/t(y)) ≤ ((q + 1)/q<sup>4</sup>) · ψ(s)/t(y) ≤ ((q + 1)/q<sup>4</sup>) · ψ(s)/(2r + 1).

After division this part is at most R(r, a) · (n<sub>r</sub>/(2r + 1)) · (q + 1)/q<sup>4</sup>.

Adding the three parts,

ψ′(G) ≤ R(r, a)(1 + (n<sub>r</sub>/(2r + 1)) · (q + 1)/q<sup>4</sup>) + (q + 1)/q<sup>4</sup>.

Since n<sub>r</sub> \< qr, we have n<sub>r</sub>/(2r + 1) \< q/2. Since q and r are odd primes with r \> q, we have r ≥ q + 2, so R(r, a) ≤ R(r, 1) = 1/(r<sup>2</sup> − r + 1) ≤ 1/(q<sup>2</sup> + 3q + 3). ∎

**Remark.** Lemma 13 gives n<sub>r</sub> ≥ q<sup>3</sup>, so n<sub>r</sub> \< qr forces r \> q<sup>2</sup>. Using this in the last step replaces q<sup>2</sup> + 3q + 3 by q<sup>4</sup> + 3q<sup>2</sup> + 3 and shows that ψ′(G) is of order at most q<sup>−3</sup> in this case. Theorem 3 does not need the improvement. The exponent 3 in Lemma 13 cannot be raised: for C<sub>3</sub><sup>3</sup> ⋊ C<sub>13</sub> with faithful action, n<sub>r</sub> = 27 \< 39 = qr.

## 7. The numerical input

**Lemma 16.** *For every odd prime q and every d ≥ 1, c<sub>d</sub>(q) \> R(q, d) \> 1/q<sup>2</sup> \> θ(q).*

*Proof.* There is a prime p ≡ 1 (mod q), and A<sub>d</sub>(q, p) = R(q, d) + u(p)(1 − R(q, d)) \> R(q, d). So c<sub>d</sub>(q) \> R(q, d). Next, R(q, d) \> 1/q<sup>2</sup> because

q<sup>2</sup>(q<sup>2d−1</sup> + 1) − (q<sup>2d+1</sup> + 1) = q<sup>2</sup> − 1 \> 0.

Finally,

1/q<sup>2</sup> − θ(q) = (q + 1)(4q<sup>2</sup> − 7q − 6)/(2q<sup>4</sup>(q<sup>2</sup> + 3q + 3)),

and 4q<sup>2</sup> − 7q − 6 = 4v<sup>2</sup> + 17v + 9 with q = v + 3, which is positive for v ≥ 0. ∎

The bound 1/q<sup>2</sup> does not depend on d, and it is the only lower bound for c<sub>d</sub>(q) that Lemma 17 and the non-normal case need.

**Lemma 17.** *Let G be a group of odd order n with smallest prime divisor q and largest prime divisor r \> q. If ψ′(G) \> 1/q<sup>2</sup>, then G has an element x with \[G : ⟨x⟩\] \< qr.*

*Proof.* Some x ∈ G has order at least the average ψ(G)/n. For every prime power ψ(ℓ<sup>b</sup>) ≥ ℓ<sup>2b</sup> · ℓ/(ℓ + 1), so ψ(n) ≥ n<sup>2</sup>/Π, where Π is the product of (ℓ + 1)/ℓ over the primes ℓ dividing n. Therefore

\[G : ⟨x⟩\] ≤ n<sup>2</sup>/ψ(G) \< q<sup>2</sup>n<sup>2</sup>/ψ(n) ≤ q<sup>2</sup>Π.

It remains to show that Π ≤ r/q, for then the index is less than q<sup>2</sup> · r/q = qr. All primes dividing n are odd and lie between q and r.

If r = q + 2, then Π = (q + 1)(q + 3)/(q(q + 2)) \< (q + 2)/q, because (q + 1)(q + 3) \< (q + 2)<sup>2</sup>.

If r ≥ q + 4, then Π is at most the product of (k + 1)/k over all odd k from q to r. Since ((k + 1)/k)<sup>2</sup> \< (k + 1)/(k − 1), the squares telescope and Π<sup>2</sup> \< (r + 1)/(q − 1). This is at most (r/q)<sup>2</sup>, because with r = q + 4 + w and w ≥ 0,

r<sup>2</sup>(q − 1) − q<sup>2</sup>(r + 1) = (q − 1)w<sup>2</sup> + (q<sup>2</sup> + 6q − 8)w + (2q<sup>2</sup> + 8q − 16) \> 0. ∎

## 8. Proof of Theorem 3

Fix d ≥ 1 and write c = c<sub>d</sub>(q). Multiplying by a cyclic group of coprime order does not change ψ′, so the groups listed in Theorem 3 satisfy ψ′(G) = c. It remains to prove the following claim: *if G is as in Theorem 3 and ψ′(G) ≥ c, then G is one of the listed groups.* We use induction on n. Let r be the largest prime divisor of n. A group of prime-power order is nilpotent, so r \> q. Let P be a Sylow r-subgroup of G. By Lemma 16, ψ′(G) ≥ c \> 1/q<sup>2</sup>, so Lemma 17 gives x ∈ G with index i = \[G : ⟨x⟩\] \< qr.

![Figure 1. The proof of Theorem 3. An element of index below qr either has index exactly r, or generates a subgroup containing a cyclic Sylow r-subgroup P. In every surviving case P is cyclic and normal, and the two centraliser cases finish the argument.](paper/fig_proof_architecture.png)

**Step 1: r divides i.** Then i/r \< q. Every prime dividing i/r divides n and so is at least q, hence i = r and (T3) applies. As G is not nilpotent, either P is cyclic and normal, or G is in the exceptional case of (T3).

In the exceptional case y induces a nontrivial automorphism of ⟨b⟩ ≅ C<sub>r</sub>. So some prime ℓ dividing o(y) divides r − 1, and ℓ ≥ q. If ℓ = q, then A<sub>d</sub>(q, r) is a value of the first family. If ℓ \> q, then B(ℓ, r) is a value of the second. Each exceeds u(r) and is at most c. By (2.4), ψ′(G) \< u(r) \< c, a contradiction. So P is cyclic and normal.

**Step 2: r does not divide i.** Then ⟨x⟩ contains a Sylow r-subgroup, which we may take to be P. So P is cyclic and ⟨x⟩ ≤ C<sub>G</sub>(P). Suppose that P is not normal. Then n<sub>r</sub> is odd, greater than 1 and congruent to 1 modulo r, so n<sub>r</sub> ≥ 2r + 1. Since ⟨x⟩ ≤ N<sub>G</sub>(P), the number n<sub>r</sub> divides i, so n<sub>r</sub> \< qr, and

\[N<sub>G</sub>(P) : C<sub>G</sub>(P)\] ≤ \[N<sub>G</sub>(P) : ⟨x⟩\] = i/n<sub>r</sub> \< qr/(2r + 1) \< q.

Every prime dividing the left side is at least q, so N<sub>G</sub>(P) = C<sub>G</sub>(P). Lemmas 15 and 16 give ψ′(G) ≤ θ(q) \< c, a contradiction. So P is normal in this case too.

**Step 3: P is cyclic and normal.** By the Schur–Zassenhaus theorem G = P ⋊ F. Put \|P\| = r<sup>a</sup>, s = \|F\| and Z = C<sub>F</sub>(P). As r ≠ q, q<sup>d</sup> divides s.

*Case Z = F.* Then G = P × F and ψ′(F) = ψ′(G) ≥ c. The group F has odd order, is not nilpotent, has smallest prime divisor q, has order divisible by q<sup>d</sup>, and is smaller than G. By induction, with the same d, F is one of the listed groups. Since P is cyclic of order prime to \|F\|, so is G.

*Case Z \< F.* Let ℓ be a prime dividing \[F : Z\]. The group F/Z embeds in Aut P, whose order is r<sup>a−1</sup>(r − 1), and ℓ ≠ r. So ℓ divides r − 1. By (T2) and ψ(n) = ψ(r<sup>a</sup>)ψ(s),

ψ′(G) = (1 − u)z + u ψ′(F), where u = u(r, a) and z = ψ(Z)/ψ(s). (8.1)

By (T1), ψ′(F) ≤ 1 and ψ(Z) ≤ ψ(\|Z\|). The ratio ψ(\|Z\|)/ψ(s) is a product over the primes dividing s of factors that are at most 1. If ℓ<sup>b</sup> is the exact power of ℓ in s, then ℓ<sup>b</sup> does not divide \|Z\|, so the factor at ℓ is at most R(ℓ, b). Hence z ≤ R(ℓ, b). If ℓ = q, then b ≥ d and z ≤ R(q, b) ≤ R(q, d). If ℓ \> q, then z ≤ R(ℓ, 1) = 1/(ℓ<sup>2</sup> − ℓ + 1). Write z<sub>1</sub> for this bound in either case. The right side of (8.1) increases in ψ′(F) and in z, and (1 − u)z<sub>1</sub> + u increases in u because z<sub>1</sub> \< 1. As u ≤ u(r),

c ≤ ψ′(G) ≤ (1 − u(r))z<sub>1</sub> + u(r) ≤ c. (8.2)

The last inequality holds because the middle expression is A<sub>d</sub>(q, r) if ℓ = q and B(ℓ, r) if ℓ \> q, and ℓ divides r − 1.

So equality holds throughout (8.2), and all the monotonicity used is strict. Hence u(r, a) = u(r), so a = 1 and \|P\| = r. Next, ψ′(F) = 1, so F is cyclic by (T1). Finally z = z<sub>1</sub>, so \[F : Z\] = ℓ, with b = d if ℓ = q and b = 1 if ℓ \> q. Write F = C<sub>L</sub> × C<sub>m</sub> with L = ℓ<sup>b</sup> and (m, ℓ) = 1. Then C<sub>m</sub> ≤ Z, so C<sub>m</sub> is a direct factor of G and (m, r) = 1. The factor C<sub>L</sub> acts on P ≅ C<sub>r</sub> with image of order ℓ: with kernel of order q<sup>d−1</sup> if ℓ = q, and faithfully if ℓ \> q. Since Aut C<sub>r</sub> is cyclic, it has a unique subgroup of order ℓ. Any two epimorphisms from C<sub>L</sub> to that subgroup differ by an automorphism of C<sub>L</sub>, because a unit modulo ℓ lifts to a unit modulo ℓ<sup>b</sup>. So the semidirect product is determined up to isomorphism, and G is one of the listed groups. ∎

## 9. The case d = 2

In this section d = 2. We write c(q) = c<sub>2</sub>(q), A(q, p) = A<sub>2</sub>(q, p) and

z<sub>0</sub> = R(q, 2) = (q<sup>2</sup> − q + 1)/(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1).

We do not treat the corresponding questions for other d. The proof of Theorem 18(2) does not carry over as it stands: it uses that the denominator of z<sub>0</sub> is prime to 3, whereas for d = 1 and q ≡ 2 (mod 3) the denominator q<sup>2</sup> − q + 1 of R(q, 1) is divisible by 3.

### 9.1 A finite computation

Let p<sub>0</sub> = 2kq + 1 be the least prime congruent to 1 modulo q. The first family contributes only A(q, p<sub>0</sub>), since A(q, p) decreases in p. A group of the second family can have a larger value only if its prime p satisfies p \< p<sub>0</sub>: otherwise u(p) ≤ u(p<sub>0</sub>), and 1/(ℓ<sup>2</sup> − ℓ + 1) \< z<sub>0</sub> because ℓ ≥ q + 2 and

z<sub>0</sub> − 1/(q<sup>2</sup> + 3q + 3) = (3q<sup>3</sup> + q + 2)/((q<sup>2</sup> + 3q + 3)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1)) \> 0. (9.1)

So p = 2jℓ + 1 with j \< k, and for each j only the least admissible ℓ matters. Thus c(q) is the largest of at most k explicit numbers. If k = 1, that is, if q is a Sophie Germain prime, then

c(q) = A(q, 2q + 1) = (2q<sup>5</sup> + 3q<sup>4</sup> − 3q<sup>3</sup> + 3q<sup>2</sup> + q + 1)/((4q<sup>2</sup> + 2q + 1)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1)),

and it is attained only by the first family.

*Proof of Corollary 4.* The prime 3 is a Sophie Germain prime, and p<sub>0</sub> = 7. Here z<sub>0</sub> = 7/61 and u(7) = 7/43, so c(3) = (36/43)(7/61) + 7/43 = 679/2623, attained only by C<sub>7</sub> ⋊ C<sub>9</sub>. The corollary is Theorem 3 for q = 3 and d = 2. ∎

The table gives c(q) for the first few primes. The last column is the group from the two families that attains it, without the factor C<sub>q²</sub> for the second family.

| q | c(q) | attained by |
| --- | --- | --- |
| 3 | 679/2623 ≈ 0.2589 | C<sub>7</sub> ⋊ C<sub>9</sub> (first) |
| 5 | 7831/57831 ≈ 0.1354 | C<sub>11</sub> ⋊ C<sub>25</sub> (first) |
| 7 | 31547/569371 ≈ 0.0554 | C<sub>29</sub> ⋊ C<sub>49</sub> (first) |
| 11 | 362407/6804447 ≈ 0.0533 | C<sub>23</sub> ⋊ C<sub>121</sub> (first) |
| 13 | 610047/24372799 ≈ 0.0250 | C<sub>53</sub> ⋊ C<sub>169</sub> (first) |
| 17 | 25945/1096641 ≈ 0.0237 | C<sub>47</sub> ⋊ C<sub>23</sub> (second) |
| 19 | 25945/1096641 ≈ 0.0237 | C<sub>47</sub> ⋊ C<sub>23</sub> (second) |
| 23 | 13677319/580075503 ≈ 0.0236 | C<sub>47</sub> ⋊ C<sub>529</sub> (first) |
| 29 | 6153361/334331745 ≈ 0.0184 | C<sub>59</sub> ⋊ C<sub>841</sub> (first) |
| 31 | 142927/11170287 ≈ 0.0128 | C<sub>83</sub> ⋊ C<sub>41</sub> (second) |

### 9.2 Which family attains the maximum

Call k, defined by p<sub>0</sub> = 2kq + 1, the index of q, and let ℓ<sub>1</sub> be the least Sophie Germain prime above q, if there is one. (It is not known that there are infinitely many Sophie Germain primes.)

**Theorem 18.** *Let q ≥ 5 be a prime such that 2q + 1 or 4q + 1 is prime, or some Sophie Germain prime lies in the interval (q, 2q − 3\].*

*(1) c(q) is the larger of A(q, 2kq + 1) and B(ℓ<sub>1</sub>, 2ℓ<sub>1</sub> + 1), where the second is omitted if ℓ<sub>1</sub> does not exist.*

*(2) Exactly one group of the two families attains c(q). So the equality case of Theorem 3 for d = 2 is a single family (H × C<sub>m</sub>, with H fixed).*

*(3) If k ≥ 2 and q ≥ 4k<sup>3</sup>, the second family attains c(q) if and only if ℓ<sub>1</sub> exists and ℓ<sub>1</sub> ≤ kq − 2(k<sup>2</sup> − 1). The implication from right to left holds for all q ≥ 3k.*

*Proof.* For real x \> 1 put V(x) = (2x<sup>3</sup> + 3x<sup>2</sup> + x + 1)/((x<sup>2</sup> − x + 1)(4x<sup>2</sup> + 2x + 1)). Then B(ℓ, 2ℓ + 1) = V(ℓ), and V is decreasing, because it is (1 − u)w + u with u = u(2x + 1) and w = 1/(x<sup>2</sup> − x + 1) both decreasing and less than 1.

(1) Consider a group of the second family with p = 2jℓ + 1 and j ≥ 2. Its value decreases in j and in ℓ, so it is at most J(q + 2), where

J(x) = (4x<sup>3</sup> + 13x<sup>2</sup> + 3x + 1)/((x<sup>2</sup> − x + 1)(16x<sup>2</sup> + 4x + 1))

is the value at p = 4x + 1. We compare J(q + 2) with a value that is available under each hypothesis. Each difference below is written as a single fraction with positive denominator.

- If a Sophie Germain prime ℓ lies in (q, 2q − 3\], then B(ℓ, 2ℓ + 1) ≥ V(2q − 3). The numerator of V(2q − 3) − J(q + 2), with q = v + 5, is 128v<sup>6</sup> + 7680v<sup>5</sup> + 143712v<sup>4</sup> + 1247416v<sup>3</sup> + 5565616v<sup>2</sup> + 12409936v + 10973256.
- If 2q + 1 is prime, the numerator of A(q, 2q + 1) − J(q + 2) is 16q<sup>9</sup> + 140q<sup>8</sup> + 600q<sup>7</sup> + 1264q<sup>6</sup> + 1068q<sup>5</sup> + 416q<sup>4</sup> + 976q<sup>3</sup> + 992q<sup>2</sup> + 448q + 128.
- If 4q + 1 is prime, the numerator of A(q, 4q + 1) − J(q + 2) is 128q<sup>8</sup> + 1344q<sup>7</sup> + 3968q<sup>6</sup> + 3888q<sup>5</sup> + 1600q<sup>4</sup> + 3472q<sup>3</sup> + 2912q<sup>2</sup> + 704q + 128.

All three are positive. So a group of the second family with j ≥ 2 never attains c(q), and among those with j = 1 the best is ℓ = ℓ<sub>1</sub>. This proves (1), and shows that the only candidates are the groups named there.

(2) If ℓ<sub>1</sub> exists, we must show that the two candidates have different values. We compare powers of 3 in the denominators. A Sophie Germain prime ℓ ≥ 5 satisfies ℓ ≡ 2 (mod 3), since ℓ ≡ 1 would make 3 divide 2ℓ + 1. If x ≡ 2 (mod 3), say x = 3h + 2, then x<sup>2</sup> − x + 1 = 3(3h<sup>2</sup> + 3h + 1) is divisible by 3 exactly once. Both ℓ and 2ℓ + 1 are ≡ 2 (mod 3), so the denominator (ℓ<sup>2</sup> − ℓ + 1)(4ℓ<sup>2</sup> + 2ℓ + 1) of V(ℓ) is divisible by 9 and not by 27. Its numerator is ≡ 1 (mod 3). So in lowest terms the denominator of B(ℓ, 2ℓ + 1) is divisible by 9. The value A(q, p) can be written with denominator (p<sup>2</sup> − p + 1)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1). The second factor is not divisible by 3, and the first is divisible by 3 at most once. So the two values differ.

(3) If ℓ<sub>1</sub> does not exist, the first family attains c(q). Otherwise, by (1), the question is the sign of V(ℓ<sub>1</sub>) − A(q, 2kq + 1). Since V is decreasing, it is enough to prove two inequalities:

V(kq + 2 − 2k<sup>2</sup>) \> A(q, 2kq + 1) for k ≥ 2 and q ≥ 3k, (9.2)

V(kq + 3 − 2k<sup>2</sup>) \< A(q, 2kq + 1) for k ≥ 2 and q ≥ 4k<sup>3</sup>. (9.3)

In (9.2) write the difference as a single fraction with positive denominator. After substituting k = t + 2 and q = 3k + v, its numerator is a polynomial in t and v with 92 coefficients, all positive. In (9.3) the substitution k = t + 2 and q = 4k<sup>3</sup> + v gives a polynomial with 151 coefficients, all positive. Both computations are exact and are checked in the formalisation. ∎

The endpoint 2q − 3 cannot be replaced by 2q − 1 in this argument: V(2q − 1) \< J(q + 2) already at q = 23.

### 9.3 Computations

Two independent computations support the results. Neither is used in the proofs. The first concerns every d, not only d = 2.

*Small groups.* All 1011 non-nilpotent groups of odd order below 2000 were checked, with q the smallest prime divisor of the order and q<sup>d</sup> the exact power of q dividing it. No group exceeds c<sub>d</sub>(q), and the groups that attain it have the form in Theorem 3. For q = 3 the value c<sub>d</sub>(3) is attained as follows: for d = 1 by 27 groups of order 21m, for d = 2 by ten groups of order 63m (m = 1, 5, 11, 13, 17, 19, 23, 25, 29, 31), for d = 3 at orders 189 and 945, for d = 4 at order 567, and for d = 5 at order 1701. For q = 5 it is attained for d = 2 at orders 275 and 1925 and for d = 3 at order 1375, and for q = 7 and d = 2 at order 1421. The other cases of equality have d = 1.

*The maximiser.* For every prime 5 ≤ q ≤ 10<sup>7</sup> the first family attains c(q) exactly when q is a Sophie Germain prime or q ∈ {7, 13}. In all other cases the maximiser is the group built on ℓ<sub>1</sub>, and there are no ties. For q \> 13 in this range, ℓ<sub>1</sub> is always less than 0.67 times the threshold in Theorem 18(3). We do not know whether this pattern continues for all q. Figure 2 shows the range q ≤ 10<sup>4</sup>.

![Figure 2. The two families in exact rational arithmetic for the 1227 primes 5 ≤ q ≤ 10<sup>4</sup>. (a) The largest value in each family multiplied by q<sup>2</sup> (faint), the maximum c(q)q<sup>2</sup> (solid colour), and the lower bound z<sub>0</sub>q<sup>2</sup> of Lemma 16 (dashed). (b) The ratio of the second-family maximum to the first-family maximum.](paper/fig_families.png)

**Question 19.** *Does the first family attain c(q) only when q is a Sophie Germain prime or q ∈ {7, 13}? Is the group attaining c(q) always unique?*

## 10. Groups with ψ′(G) ≥ 1/q<sup>2</sup>

The only lower bound for ψ′(G) used in Steps 1 and 2 of Section 8 is 1/q<sup>2</sup>, and without the assumption that G is not nilpotent these steps still describe G. This gives the following result.

**Theorem 20.** *Let G be a group of odd order n \> 1 with smallest prime divisor q, and suppose that ψ′(G) ≥ 1/q<sup>2</sup>. Then G is supersolvable. Moreover G = N ⋊ H, where \|N\| and \|H\| are coprime, every Sylow subgroup of N is cyclic, every prime dividing \|N\| is larger than every prime dividing \|H\|, q divides \|H\|, and H is one of the following:*

- *(a) a q-group with a cyclic subgroup of index at most q<sup>2</sup>;*
- *(b) P × K, where K is cyclic, r \> q is the largest prime divisor of \|H\|, and P is a non-cyclic Sylow r-subgroup of H with a cyclic subgroup of index r;*
- *(c) a group as in the exceptional case of (T3), where r \> q is the largest prime divisor of \|H\|.*

*Proof.* We first note that Lemma 17 holds under the weaker assumption ψ′(G) ≥ 1/q<sup>2</sup>. For a prime ℓ and b ≥ 1 we have ψ(ℓ<sup>b</sup>) = (ℓ<sup>2b+1</sup> + 1)/(ℓ + 1) \> ℓ<sup>2b</sup> · ℓ/(ℓ + 1), so ψ(n) \> n<sup>2</sup>/Π. If x is an element of largest order, then

\[G : ⟨x⟩\] ≤ n<sup>2</sup>/ψ(G) ≤ q<sup>2</sup>n<sup>2</sup>/ψ(n) \< q<sup>2</sup>Π. (10.1)

When the largest prime divisor r of n is larger than q, the proof of Lemma 17 gives Π ≤ r/q, and the index is less than qr.

We use induction on n. Suppose first that G is a q-group. Then G is nilpotent, so it is supersolvable. Here Π = (q + 1)/q, so the index in (10.1) is a power of q less than q<sup>2</sup> + q, and hence at most q<sup>2</sup>. So G is as in (a), with N = 1.

Now let r \> q, let P be a Sylow r-subgroup of G, and take x with i = \[G : ⟨x⟩\] \< qr.

*Suppose that r divides i.* As in Step 1 of Section 8, i = r and (T3) applies, so P is normal with a cyclic complement K. If P is not cyclic, there are two possibilities. If G is nilpotent, then G = P × K. As ⟨x⟩ has index r in G, its Sylow r-subgroup has index r in P, so G is as in (b). Otherwise G is as in (c). Then ⟨b⟩ is normal in G, and G/⟨b⟩ ≅ ⟨a⟩ × ⟨y⟩ is cyclic because the two orders are coprime, so G is supersolvable. In both cases N = 1.

*Suppose that r does not divide i.* As in Step 2 of Section 8, P is cyclic, and if P were not normal, then Lemmas 15 and 16 would give ψ′(G) ≤ θ(q) \< 1/q<sup>2</sup>. So P is normal.

It remains to treat the case where P is cyclic and normal. Write G = P ⋊ F, and let Z = C<sub>F</sub>(P) and s = \|F\|. In (8.1) we have z = ψ(Z)/ψ(s) ≤ ψ(F)/ψ(s) = ψ′(F), so ψ′(G) ≤ ψ′(F). Thus ψ′(F) ≥ 1/q<sup>2</sup>. As r ≠ q, the smallest prime divisor of \|F\| is q. By induction the theorem holds for F, say with F = N<sub>1</sub> ⋊ H. Since P is cyclic and normal and G/P ≅ F is supersolvable, G is supersolvable. Put N = PN<sub>1</sub>. This is normal in G, because N/P is normal in G/P. Its Sylow r-subgroup is P, and its other Sylow subgroups are isomorphic to those of N<sub>1</sub>, so all of them are cyclic. Finally r is larger than every prime dividing \|F\|. So G = N ⋊ H has the required form. ∎

**Comparison with Theorem 1 and with known results.** As a criterion for supersolvability alone, Theorem 1 is stronger: κ(q) \< 1/q<sup>2</sup>, because by Theorem 20 a group that attains κ(q) cannot have ψ′(G) ≥ 1/q<sup>2</sup>. What Theorem 20 adds is the structure of G. Its proof also does not use the Feit–Thompson theorem. We have not studied the structure of the groups with κ(q) \< ψ′(G) \< 1/q<sup>2</sup>. Theorem 6 of \[2\] (in the arXiv version) also has a hypothesis that depends on q. It assumes ψ′(G) ≥ 1/(2(q − 1)) and concludes that G is solvable, together with information on its structure, but it does not state that G is supersolvable. We did not find Theorem 20 in the literature, with the same limits on our search as before.

**Computation.** There are 2209 groups of odd order below 2000 whose order is not a prime power. Of these, 1445 satisfy ψ′(G) ≥ 1/q<sup>2</sup>, never with equality, and all of them have the form in Theorem 20. The proof does not use this computation.

## 11. Formal verification

The results are formalised in Lean 4 with mathlib \[8\]. Theorem 1 is the following statement.

```
theorem PsiQ2.supersolvable_threshold {q : ℕ} (hq : q.Prime)
    {c : ℚ} (hc : IsThresholdMax q c)
    (G : Type u) [Group G] [Fintype G]
    (hsol : Group.IsSolvable G) (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : (Fintype.card G).minFac = q)
    (hns : ¬ IsSupersolvable G) :
    psiRatio G ≤ c ∧ (psiRatio G = c ↔
      ∃ p ℓ, IsThresholdPair q p ℓ ∧
        thresholdVal p (orderOf (p : ZMod ℓ)) ℓ = c ∧
        IsThresholdGroup p ℓ G)
```

Here psiRatio G is ψ(G)/ψ(\|G\|), with ψ(G) defined as the sum of orderOf g over g ∈ G. IsThresholdPair q p ℓ says that (p, ℓ) is a competing pair, thresholdVal is the expression (4.1), and IsThresholdMax q c says that c is its largest value, that is, c = κ(q). IsThresholdGroup p ℓ G says that G = P ⋊ L, where P is elementary abelian of order p<sup>e</sup> with e = ord<sub>ℓ</sub>(p), L is cyclic of order prime to p, ℓ divides \|L\| exactly once, and the centraliser of P in L has index ℓ. By the last paragraph of the proof of Theorem 1 this means that G ≅ E(p, ℓ) × C<sub>m</sub> with (m, pℓ) = 1.

**Solvability is a hypothesis of the formal theorem.** The version of mathlib used here does not contain the Feit–Thompson theorem. So Lean verifies Theorem 1 for solvable groups of odd order, and the statement for all groups of odd order combines this with the cited theorem \[13\]. The same applies to Corollaries 2 and 11. Corollary 2 is formalised for solvable groups of odd order divisible by 3; the remark that no group of odd order prime to 3 reaches 271/3647 is not formalised. The formal versions of Theorems 3, 18 and 20 and Corollaries 4 and 5 have no solvability hypothesis.

Theorem 3 is formalised as follows.

```
theorem PsiQ2.generalQ_sharp_pow (q k : ℕ) (hq : q.Prime)
    (h3 : 3 ≤ q) (hk : 1 ≤ k)
    (c : ℚ) (hc : IsPowConfigMax q k c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ k ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsPowExtremal q k c G)
```

The exponent d is called k in the code. IsPowConfigMax q k c says that c is the value of a group in one of the two families and that no group in either family has a larger value. IsPowExtremal q k c G says that G is one of the groups listed in Theorem 3. That such a c exists is a separate theorem, exists_powConfigMax. The case d = 2 was formalised first, as generalQ_sharp, and isPowConfigMax_two_iff shows that the two definitions of the maximum agree there.

Theorem 20 is formalised as two theorems, one for each conclusion. The first is

```
theorem PsiQ2.isSupersolvable_of_inv_sq_le_psiRatio {q : ℕ}
    (hq : q.Prime) (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : (Fintype.card G).minFac = q)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) : IsSupersolvable G
```

The version of mathlib used here has no definition of supersolvable groups, so the development gives one: a finite chain of normal subgroups of G from 1 to G with cyclic factors. As a check on the definition, it is proved that such a group is solvable and that the alternating group A<sub>4</sub>, which is solvable, is not supersolvable.

The development contains no sorry, no native_decide and no added axiom. For each result below, #print axioms reports at most Lean’s three standard axioms (propext, Classical.choice, Quot.sound). The cited results (T1)–(T4), and (T5) for solvable groups, are proved in the development, not assumed. The formal proof of Corollary 5 follows the text and uses only the case d = 1 of Theorem 3. The development also contains an earlier and separate proof of it, from the inequality of \[4\] for groups of odd order and Theorem A of \[5\] for q = 3 with its equality case, both of which are formalised there. The formal proof of (T1) follows the account in \[6\].

| Result | Lean declaration |
| --- | --- |
| Theorem 1, for solvable G | supersolvable_threshold; isSupersolvable_of_threshold_lt (as a criterion) |
| Theorem 1, the bound is attained | exists_threshold_attained |
| Corollary 2, for solvable G with 3 dividing the order | supersolvable_threshold_three, isThresholdMax_three |
| Corollary 11, for solvable G | supersolvable_threshold_two_mul_sub_one, isThresholdMax_two_mul_sub_one, thresholdVal_lt_of_ne_two_mul_sub_one |
| Lemma 6 | exists_equiv_orderOf_dvd, exists_equiv_sum_orderOf_le |
| Lemma 7 | exists_isNoncyclicChief, IsNoncyclicChief.orderOf_dvd, IsNoncyclicChief.orderOf_dvd_of_fixedPointFree |
| Lemma 8 | mul_comm_of_faithful_irreducible, exists_prime_dvd_card_not_dvd_card_sub_one, IsNoncyclicChief.small_rank |
| Lemma 9 | IsThresholdGroup.psiRatio_eq, IsThresholdGroup.not_isSupersolvable, exists_isThresholdPair_of_five_le, exists_isThresholdMax |
| Lemma 10 | psiRatio_lt_of_large_rank |
| Theorem 3 | generalQ_sharp_pow |
| Corollary 4 | main_sharp (proved separately), generalQ_sharp_three |
| Corollary 5 | oddNilpotencyCriterion_of_pow; hlmCorollary2Statement_proved (separate proof) |
| Lemma 12 | exists_invariant_sylow_compatible |
| Lemma 13 | ordProj_index_fixedPoints_modEq_one, three_le_factorization_centralizerIn_zpowers_index |
| Lemma 14 | weighted_psiC_ratio_le_cube |
| Lemma 15 | psiRatio_le_tauCube |
| Lemma 16 | powConfigMax_chain |
| Lemma 17 | exists_zpowers_index_lt_q_mul_of_inv_sq |
| Existence of c<sub>d</sub>(q) | exists_powConfigMax |
| Theorem 18(1) | configMax_eq_two_candidates |
| Theorem 18(2) | unique_maximiser_of_sgConditionStrict |
| Theorem 18(3) | familyB_wins_iff_all_index, sg_pair_gt_familyA_of_le, sg_pair_lt_familyA_of_ge |
| Theorem 20, supersolvability | isSupersolvable_of_inv_sq_le_psiRatio |
| Theorem 20, structure | structure_of_inv_sq_le_psiRatio |
| Lemma 17 for ψ′(G) ≥ 1/q<sup>2</sup> | exists_zpowers_index_lt_q_mul_of_inv_sq_le |

The remark after Lemma 15, the computations of Section 9.3, everything in Section 5 except Corollaries 2 and 11, and the comparison and computation after Theorem 20 are not formalised.

The code is at github.com/Alby2007/mapematics-gt, folder lean/PsiQ2, tag gt-brief-18, with Lean v4.36.0 and mathlib commit fc4f59e. The repository also contains formal proofs of further results from \[2\], \[4\] and \[5\] that are not used here. Its documentation lists what is and is not covered.

## 12. How the results were found

Corollary 4 came first, from a computational survey. For invariants such as ψ′ and the commuting probability, we computed over the GAP small groups library the largest value attained by a group lacking a given property, under side conditions such as odd order. Each threshold was then tested against infinite families that might approach it from below, since several thresholds that hold for all small groups fail for larger ones. The bound 679/2623 survived, and was then proved.

Theorem 3 was first proved for d = 2. An earlier version of it needed a lower bound for c(q) of size about 2/q<sup>2</sup>. That amounts to a condition on primes in arithmetic progressions, and it was checked by computer for 5 ≤ q ≤ 10<sup>8</sup>. Lemma 13 and Lemma 17 remove the condition. The extension to all d came from the observation that the only lower bound for c<sub>d</sub>(q) that the averaging step and the non-normal case need is 1/q<sup>2</sup>, which holds for every d. The case d = 1 then gave the proof of Corollary 5 used here. Theorem 20 came from asking what the same steps give without the assumption that G is not nilpotent. It left open the exact threshold for supersolvability. A search over the groups E(p, ℓ), and over other groups built in GAP, suggested the statement of Theorem 1, and the attempt to explain the results of the search led to the proof with (T5).

## 13. Use of AI and acknowledgements

This work was carried out with AI systems. Devin agents (Cognition) ran the computations and wrote most of the Lean formalisation, including that of the q = 3 case, Theorem 18 and the earlier proof of Corollary 5. Claude (Anthropic) set tasks, reviewed the stages and drafted proofs. For q = 3, a first sketch of the case where P is normal came from a separate AI model given only the question. The Devin agents first found that every prime dividing n<sub>r</sub> has multiplicative order at least 3 modulo r when n<sub>r</sub> \< qr, with the resulting lower bound for n<sub>r</sub>. The exact form in Lemma 13, Lemma 17 and the proof of Theorem 3 for all q were proposed by Claude in a review of an earlier draft, and the extension to all d, the resulting proof of Corollary 5 and Theorem 20 in later stages. The proof of Theorem 1 was drafted by Claude and then checked in a separate session, which replaced an appeal to the Fong–Swan theorem by the elementary Lemma 8. They were then formalised by Claude Code agents, and the formal statements were checked against the text. The mathematics has not yet been reviewed by specialists in the area, and any errors are the author’s. We thank M. Herzog, P. Longobardi and M. Maj, whose papers supply the method and the main tools for Theorem 3, and M. Amiri, whose bijection is the basis of the proof of Theorem 1.

## References

1.  H. Amiri, S. M. Jafarian Amiri and I. M. Isaacs, Sums of element orders in finite groups, Comm. Algebra 37 (2009), 2978-2980.

2.  M. Herzog, P. Longobardi and M. Maj, An exact upper bound for sums of element orders in non-cyclic finite groups, J. Pure Appl. Algebra 222 (2018), 1628-1642. arXiv:1610.03669.

3.  M. Herzog, P. Longobardi and M. Maj, Sums of element orders in groups of order 2m with m odd, Comm. Algebra 47 (2019), 2035-2048.

4.  M. Herzog, P. Longobardi and M. Maj, The second maximal groups with respect to the sum of element orders, J. Pure Appl. Algebra 225 (2021), 106531. arXiv:1901.09662.

5.  M. Herzog, P. Longobardi and M. Maj, Sums of element orders in groups of odd order, Internat. J. Algebra Comput. (2021), doi:10.1142/S021819672140004X. arXiv:1905.12291.

6.  A. V. Marques, Sobre a soma das ordens de elementos de um grupo finito, MSc dissertation, Universidade de Brasília, 2020.

7.  M. Tărnăuceanu, A criterion for nilpotency of a finite group by the sum of element orders, arXiv:1903.09744.

8.  The mathlib Community, The Lean mathematical library, Proc. CPP 2020, 367-381.

9.  M. Baniasad Azad and B. Khosravi, On two conjectures about the sum of element orders, Canad. Math. Bull. 65 (2022), 30-38. arXiv:1905.00815.

10.  A. A. Buturlakin and A. F. Tereshchenko, The sum of orders of elements in nonabelian groups of odd order, Sib. Èlektron. Mat. Izv. 18 (2021), 1698-1704, doi:10.33048/semi.2021.18.129.

11.  L. Iorio and M. Trombetti, Finite groups with a large normalized sum of element orders, J. Algebraic Combin. 64 (2026), doi:10.1007/s10801-026-01557-0. arXiv:2601.11253.

12.  M. Amiri, On a bijection between a finite group and cyclic group, J. Pure Appl. Algebra 228 (2024), no. 7, 107632. arXiv:2002.11455.

13.  W. Feit and J. G. Thompson, Solvability of groups of odd order, Pacific J. Math. 13 (1963), 775-1029.

14.  P. P. Pálfy and A. D. Simonyi, Finite groups with large sum of element orders compared to cyclic groups, arXiv:2610.27846.
