# A sharp bound for sums of element orders in non-nilpotent groups of odd order

Albert Jemmett

*Draft, December 2026. Not yet reviewed by specialists.*

## Abstract

> For a finite group G of order n, let ψ(G) be the sum of the orders of its elements and let ψ′(G) = ψ(G)/ψ(C<sub>n</sub>). Let q be an odd prime. We determine the largest value of ψ′(G) over the non-nilpotent groups G of odd order whose smallest prime divisor is q and whose order is divisible by q<sup>d</sup>, for every d ≥ 1. The maximum is attained in one of two explicit families of metacyclic groups, and we classify the groups that attain it. For d = 1 it follows that every group of odd order with ψ′(G) \> 85/301 is nilpotent. For q = 3 and d = 2 we get ψ′(G) ≤ 679/2623, with equality exactly for the groups (C<sub>7</sub> ⋊ C<sub>9</sub>) × C<sub>m</sub> with (m, 63) = 1. The main step concerns a cyclic Sylow r-subgroup that is not normal, where r is the largest prime divisor of the order: every prime dividing the index of the relevant centraliser divides it at least three times. The same method shows that every group G of odd order with smallest prime divisor q and ψ′(G) ≥ 1/q<sup>2</sup> is supersolvable, and describes its structure. The bound, the classification, the nilpotency criterion and this last result are formalised in Lean 4 with mathlib and depend only on Lean’s standard axioms.

## 1. Introduction

Amiri, Jafarian Amiri and Isaacs \[1\] introduced ψ(G) = Σ<sub>x∈G</sub> o(x) and proved that ψ(G) ≤ ψ(C<sub>n</sub>) for every group G of order n, with equality only for the cyclic group. The normalised quantity ψ′(G) = ψ(G)/ψ(C<sub>n</sub>) has since been used to detect structure. Herzog, Longobardi and Maj showed that ψ′(G) ≤ 7/11 for non-cyclic G \[2\], and found the sharp bound for non-cyclic groups in terms of the smallest prime divisor of the order \[4\]. Tărnăuceanu \[7\] showed that ψ′(G) \> 13/21 forces G to be nilpotent. Iorio and Trombetti \[11\] recently determined all groups with ψ′(G) ≥ 19/43; the non-cyclic ones all have even order.

For groups of odd order, Herzog, Longobardi and Maj \[5\] proved the following. If G is non-cyclic of odd order n = 3m with 3 ∤ m, then ψ′(G) ≤ 85/301, with equality exactly for (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m₁</sub>. They also treat orders divisible by higher powers of the smallest prime, but there the bounds concern all non-cyclic groups and are attained by nilpotent ones: when 9 divides n exactly, the bound is ψ′(C<sub>3</sub> × C<sub>3</sub>) = 25/61. Buturlakin and Tereshchenko \[10\] found the sharp bound for nonabelian groups. If G is nonabelian of odd order with smallest prime divisor q, then ψ′(G) ≤ (q<sup>6</sup> + q<sup>3</sup> − q<sup>2</sup> + 1)/(q<sup>7</sup> + 1), with equality exactly when G is the direct product of the nonabelian group of order q<sup>3</sup> and exponent q<sup>2</sup> with a cyclic group of order prime to q. These extremal groups are again nilpotent. In another direction, Baniasad Azad and Khosravi \[9, Theorem 1.1\] showed that a group of odd order with ψ′(G) \> 271/3647 is supersolvable.

We could not find in the literature a sharp bound for non-nilpotent groups whose order is divisible by a higher power of the smallest prime. This paper gives one for every odd smallest prime q and every power of q that divides the order.

**The two families.** Let q be an odd prime and let d ≥ 1. The extremal groups come from two families.

- *First family:* C<sub>p</sub> ⋊ C<sub>qᵈ</sub>, where p is a prime with p ≡ 1 (mod q) and the action has kernel of order q<sup>d−1</sup>. Its value of ψ′ is written A<sub>d</sub>(q, p).
- *Second family:* (C<sub>p</sub> ⋊ C<sub>ℓ</sub>) × C<sub>qᵈ</sub>, where ℓ \> q and p are primes with p ≡ 1 (mod ℓ) and the action is faithful. Its value of ψ′ is written B(ℓ, p); it does not depend on q or d.

Put u(p) = p/(p<sup>2</sup> − p + 1), and let R(q, d) be the value of ψ on a cyclic group of order q<sup>d−1</sup> divided by its value on a cyclic group of order q<sup>d</sup>. Explicitly,

R(q, d) = (q<sup>2d−1</sup> + 1)/(q<sup>2d+1</sup> + 1).

By (T2) below,

A<sub>d</sub>(q, p) = (1 − u(p)) R(q, d) + u(p), and B(ℓ, p) = (1 − u(p))/(ℓ<sup>2</sup> − ℓ + 1) + u(p).

Let c<sub>d</sub>(q) be the largest value of ψ′ over the two families. It exists: A<sub>d</sub>(q, p) decreases as p grows, and only finitely many pairs (ℓ, p) give a value of B above any fixed positive number.

**Theorem 1.** *Let q be an odd prime and let d ≥ 1. Let G be a non-nilpotent group of odd order n whose smallest prime divisor is q, with q<sup>d</sup> ∣ n. Then ψ′(G) ≤ c<sub>d</sub>(q). Equality holds if and only if one of the following holds:*

- *G ≅ (C<sub>p</sub> ⋊ C<sub>qᵈ</sub>) × C<sub>m</sub> with p prime, p ≡ 1 (mod q), action kernel of order q<sup>d−1</sup>, (m, pq) = 1 and A<sub>d</sub>(q, p) = c<sub>d</sub>(q);*
- *G ≅ (C<sub>p</sub> ⋊ C<sub>ℓ</sub>) × C<sub>m</sub> with ℓ \> q and p prime, p ≡ 1 (mod ℓ), faithful action, (m, ℓp) = 1 and B(ℓ, p) = c<sub>d</sub>(q).*

In the first case q<sup>d</sup> is the exact power of q dividing n. In the second case q<sup>d</sup> divides m, and the power of q in m is not restricted further. Since R(q, d) decreases in d, the bound c<sub>d</sub>(q) does not increase with d, so it is strongest when q<sup>d</sup> is the full power of q dividing n. There is no hypothesis on q beyond being an odd prime. In particular nothing is assumed about the size of the least prime congruent to 1 modulo q.

**Corollary 2.** *Let G be a non-nilpotent group of odd order whose smallest prime divisor is 3, with 9 ∣ \|G\|. Then ψ′(G) ≤ 679/2623 ≈ 0.2589, with equality if and only if G ≅ (C<sub>7</sub> ⋊ C<sub>9</sub>) × C<sub>m</sub> with (m, 63) = 1, where C<sub>9</sub> acts on C<sub>7</sub> with kernel of order 3.*

**Corollary 3.** *Let G be a group of odd order. If ψ′(G) \> 85/301, then G is nilpotent. If G is not nilpotent and ψ′(G) = 85/301, then G ≅ (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m</sub> with (m, 42) = 1.*

*Proof.* Suppose G is not nilpotent, let q be the smallest prime divisor of \|G\|, and apply Theorem 1 with d = 1. As R(ℓ, 1) = 1/(ℓ<sup>2</sup> − ℓ + 1), every value of either family has the form (1 − u(p))/(ℓ<sup>2</sup> − ℓ + 1) + u(p) with ℓ ≥ q and p ≡ 1 (mod ℓ), where ℓ = q for the first family. This expression decreases in ℓ and in p. If ℓ ≥ 5, then p ≥ 2ℓ + 1 ≥ 11, so it is at most 1/21 + 11/111 = 38/259 \< 85/301. If ℓ = 3, then p ≥ 7, and p = 7 gives (36/43)(1/7) + 7/43 = 85/301. So c<sub>1</sub>(q) ≤ 38/259 for q ≥ 5, while c<sub>1</sub>(3) = 85/301 is attained only by C<sub>7</sub> ⋊ C<sub>3</sub>. In the equality case of Theorem 1, m is odd and prime to 21. ∎

Corollary 3 is the odd-order counterpart of the 13/21 criterion. When 3 divides \|G\| exactly once and G is not nilpotent, it is part of Theorem A of \[5\], quoted above; the proof here does not use that theorem.

**Plan.** Section 2 collects the tools. Section 3 treats the case of a cyclic Sylow r-subgroup that is not normal, where r is the largest prime divisor of n. Section 4 supplies the numerical input, and Section 5 proves Theorem 1. Section 6 studies the case d = 2: it proves Corollary 2, and describes which family attains the maximum. Section 7 drops the assumption that G is not nilpotent, and shows that ψ′(G) ≥ 1/q<sup>2</sup> forces G to be supersolvable. Section 8 describes the formal verification. The case analysis is summarised in Figure 1.

![Figure 1. The proof of Theorem 1. An element of index below qr either has index exactly r, or generates a subgroup containing a cyclic Sylow r-subgroup P. In every surviving case P is cyclic and normal, and the two centraliser cases finish the argument.](paper/fig_proof_architecture.png)

## 2. Tools

Throughout, n = \|G\|. Following \[5\] we write ψ(m) = ψ(C<sub>m</sub>). For a prime p and a ≥ 0, ψ(p<sup>a</sup>) = (p<sup>2a+1</sup> + 1)/(p + 1). The function m ↦ ψ(m) is multiplicative, and ψ is multiplicative over direct products of groups of coprime order. We use the following results.

- **(T1)** \[1\] ψ(H) ≤ ψ(\|H\|) for every finite group H, with equality only if H is cyclic.
- **(T2)** \[5, Lemma 2.3(6)\] Let G = P ⋊ F, where P is a cyclic p-group, (p, \|F\|) = 1 and Z = C<sub>F</sub>(P). Then ψ(G) = ψ(P)ψ(Z) + \|P\| · ψ(F ∖ Z), where ψ(F ∖ Z) = ψ(F) − ψ(Z).
- **(T3)** \[3, Theorem 3.1\] Let r be the largest prime divisor of \|G\|, and suppose G has a cyclic subgroup X of index r. Then G = P ⋊ K with P the Sylow r-subgroup and K ≤ X. Moreover G is nilpotent, or P is cyclic, or G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩ with K = ⟨y⟩, o(a) = r<sup>α−1</sup> for some α ≥ 2, o(b) = r, (o(y), r) = 1, a<sup>y</sup> = a and b<sup>y</sup> = b<sup>k</sup> with k ≢ 1 (mod r).
- **(T4)** \[5, Lemma 2.4\] In the last case of (T3), with r odd, ψ(G) \< ψ(⟨a⟩ × ⟨b⟩) ψ(⟨y⟩).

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

## 3. A cyclic Sylow subgroup that is not normal

**Lemma 4.** *Let r and ℓ be primes, let Y be a finite r-group acting by automorphisms on a finite group M of order prime to r. Then M has a Y-invariant Sylow ℓ-subgroup S such that C<sub>S</sub>(Y) is a Sylow ℓ-subgroup of C<sub>M</sub>(Y).*

*Proof.* Let T be a Sylow ℓ-subgroup of C<sub>M</sub>(Y), and let S be maximal among the Y-invariant ℓ-subgroups of M that contain T. Suppose S is not a Sylow subgroup of M, and put N = N<sub>M</sub>(S), which is Y-invariant. The number of Sylow ℓ-subgroups of N divides \|M\|, so it is prime to r. Hence the r-group Y, permuting these subgroups, fixes one of them, Q. As S is normal in N, we have S ≤ Q. As S is not Sylow in M, it is properly contained in its normaliser in a larger ℓ-subgroup, so it is not Sylow in N, and S \< Q. This contradicts the choice of S. So S is Sylow in M. Finally C<sub>S</sub>(Y) is an ℓ-subgroup of C<sub>M</sub>(Y) containing T, so it equals T. ∎

This is a standard type of statement about coprime action. The proof is included because it needs no solvability assumption, and because it is the form that was formalised.

**The setting.** For the rest of this section G has odd order n, q is the smallest and r the largest prime divisor of n, and r \> q. We assume that a Sylow r-subgroup P of G is cyclic of order r<sup>a</sup>, that P is not normal, and that N<sub>G</sub>(P) = C<sub>G</sub>(P). By Burnside’s transfer theorem G = M ⋊ P, where M is a normal subgroup of order s prime to r. Let n<sub>r</sub> be the number of Sylow r-subgroups of G. For an r-element y of G put

t(y) = \[M : C<sub>M</sub>(y)\].

**Lemma 5.** *Let y be an r-element of G that is not central, and let ℓ be a prime dividing t(y). If ℓ<sup>j</sup> is the exact power of ℓ dividing t(y), then ℓ<sup>j</sup> ≡ 1 (mod r), and j ≥ 3. Moreover t(y) ≥ 2r + 1.*

*Proof.* Apply Lemma 4 with Y = ⟨y⟩. Since C<sub>S</sub>(y) is a Sylow ℓ-subgroup of C<sub>M</sub>(y), we have ℓ<sup>j</sup> = \|S : C<sub>S</sub>(y)\|. The r-group ⟨y⟩ acts on S with fixed-point set C<sub>S</sub>(y), so \|S\| ≡ \|C<sub>S</sub>(y)\| (mod r). Cancelling \|C<sub>S</sub>(y)\|, which is prime to r, gives ℓ<sup>j</sup> ≡ 1 (mod r).

Now ℓ divides n and ℓ ≠ r, so ℓ \< r. If j = 1, then r divides ℓ − 1, which is impossible because 0 \< ℓ − 1 \< r. If j = 2, then r divides ℓ − 1 or ℓ + 1. The first is impossible. For the second, ℓ + 1 is even and r is odd, so 2r ≤ ℓ + 1, which contradicts ℓ \< r. Hence j ≥ 3.

Multiplying over all ℓ gives t(y) ≡ 1 (mod r). The element y lies in some Sylow r-subgroup P<sub>1</sub>, which is abelian, and G = MP<sub>1</sub>. If t(y) were 1, then y would centralise M and P<sub>1</sub>, and so be central. So t(y) \> 1. As t(y) is odd it is not r + 1, and therefore t(y) ≥ 2r + 1. ∎

**Lemma 6.** *Let t \> 1 divide s, and suppose that every prime dividing t divides it at least three times. Then*

t ψ(s/t)/ψ(s) ≤ (q + 1)/q<sup>4</sup>.

*Proof.* By multiplicativity the left side is the product, over the primes ℓ dividing t, of ℓ<sup>j</sup> ψ(ℓ<sup>b−j</sup>)/ψ(ℓ<sup>b</sup>), where ℓ<sup>j</sup> and ℓ<sup>b</sup> are the exact powers of ℓ in t and s. Each factor satisfies

ℓ<sup>j</sup> ψ(ℓ<sup>b−j</sup>)/ψ(ℓ<sup>b</sup>) ≤ (ℓ + 1)/ℓ<sup>j+1</sup>,

since cross-multiplying reduces this to ℓ<sup>2b+1</sup> − ℓ<sup>2j+1</sup> + ℓ + 1 ≥ 0, which holds because j ≤ b. As j ≥ 3 and ℓ ≥ q, each factor is at most (ℓ + 1)/ℓ<sup>4</sup> ≤ (q + 1)/q<sup>4</sup> \< 1, and there is at least one factor. ∎

**Lemma 7.** *In the setting above suppose also that n<sub>r</sub> \< qr. Then ψ′(G) ≤ θ(q), where*

θ(q) = (1 + (q + 1)/(2q<sup>3</sup>))/(q<sup>2</sup> + 3q + 3) + (q + 1)/q<sup>4</sup>.

*Proof.* Every g ∈ G is uniquely a product g = yz of commuting elements with y an r-element and z of order prime to r. Then z ∈ C<sub>M</sub>(y) and o(g) = o(y)o(z), and every such pair occurs. Hence

ψ(G) = Σ<sub>y</sub> o(y) ψ(C<sub>M</sub>(y)), (3.1)

where y runs over the r-elements of G. We bound three parts of this sum and divide by ψ(n) = ψ(r<sup>a</sup>)ψ(s).

*Central y.* These form a subgroup of order r<sup>e</sup>. Here e \< a, for otherwise P would be central, hence normal. By (T1) they contribute at most ψ(r<sup>e</sup>)ψ(s), which gives at most R(r, a) after division.

*Elements y of order r<sup>a</sup>.* Such a y generates a Sylow r-subgroup P<sub>1</sub>, and it is not central. Since M acts transitively on the Sylow r-subgroups and N<sub>M</sub>(P<sub>1</sub>) = C<sub>M</sub>(P<sub>1</sub>) = C<sub>M</sub>(y), we get t(y) = n<sub>r</sub>. In each of the n<sub>r</sub> Sylow subgroups the orders of these elements sum to at most ψ(r<sup>a</sup>). By (T1) they contribute at most n<sub>r</sub> ψ(r<sup>a</sup>) ψ(s/n<sub>r</sub>). By Lemma 5 the hypothesis of Lemma 6 holds for t = n<sub>r</sub>, so after division this part is at most (q + 1)/q<sup>4</sup>.

*Non-central y of order at most r<sup>a−1</sup>.* In each Sylow subgroup these lie in the unique subgroup of order r<sup>a−1</sup>, so their orders sum to at most n<sub>r</sub> ψ(r<sup>a−1</sup>). By (T1) and Lemmas 5 and 6,

ψ(C<sub>M</sub>(y)) ≤ ψ(s/t(y)) ≤ ((q + 1)/q<sup>4</sup>) · ψ(s)/t(y) ≤ ((q + 1)/q<sup>4</sup>) · ψ(s)/(2r + 1).

After division this part is at most R(r, a) · (n<sub>r</sub>/(2r + 1)) · (q + 1)/q<sup>4</sup>.

Adding the three parts,

ψ′(G) ≤ R(r, a)(1 + (n<sub>r</sub>/(2r + 1)) · (q + 1)/q<sup>4</sup>) + (q + 1)/q<sup>4</sup>.

Since n<sub>r</sub> \< qr, we have n<sub>r</sub>/(2r + 1) \< q/2. Since q and r are odd primes with r \> q, we have r ≥ q + 2, so R(r, a) ≤ R(r, 1) = 1/(r<sup>2</sup> − r + 1) ≤ 1/(q<sup>2</sup> + 3q + 3). ∎

**Remark.** Lemma 5 gives n<sub>r</sub> ≥ q<sup>3</sup>, so n<sub>r</sub> \< qr forces r \> q<sup>2</sup>. Using this in the last step replaces q<sup>2</sup> + 3q + 3 by q<sup>4</sup> + 3q<sup>2</sup> + 3 and shows that ψ′(G) is of order at most q<sup>−3</sup> in this case. Theorem 1 does not need the improvement. The exponent 3 in Lemma 5 cannot be raised: for C<sub>3</sub><sup>3</sup> ⋊ C<sub>13</sub> with faithful action, n<sub>r</sub> = 27 \< 39 = qr.

## 4. The numerical input

**Lemma 8.** *For every odd prime q and every d ≥ 1, c<sub>d</sub>(q) \> R(q, d) \> 1/q<sup>2</sup> \> θ(q).*

*Proof.* There is a prime p ≡ 1 (mod q), and A<sub>d</sub>(q, p) = R(q, d) + u(p)(1 − R(q, d)) \> R(q, d). So c<sub>d</sub>(q) \> R(q, d). Next, R(q, d) \> 1/q<sup>2</sup> because

q<sup>2</sup>(q<sup>2d−1</sup> + 1) − (q<sup>2d+1</sup> + 1) = q<sup>2</sup> − 1 \> 0.

Finally,

1/q<sup>2</sup> − θ(q) = (q + 1)(4q<sup>2</sup> − 7q − 6)/(2q<sup>4</sup>(q<sup>2</sup> + 3q + 3)),

and 4q<sup>2</sup> − 7q − 6 = 4v<sup>2</sup> + 17v + 9 with q = v + 3, which is positive for v ≥ 0. ∎

The bound 1/q<sup>2</sup> does not depend on d, and it is the only lower bound for c<sub>d</sub>(q) that Lemma 9 and the non-normal case need.

**Lemma 9.** *Let G be a group of odd order n with smallest prime divisor q and largest prime divisor r \> q. If ψ′(G) \> 1/q<sup>2</sup>, then G has an element x with \[G : ⟨x⟩\] \< qr.*

*Proof.* Some x ∈ G has order at least the average ψ(G)/n. For every prime power ψ(ℓ<sup>b</sup>) ≥ ℓ<sup>2b</sup> · ℓ/(ℓ + 1), so ψ(n) ≥ n<sup>2</sup>/Π, where Π is the product of (ℓ + 1)/ℓ over the primes ℓ dividing n. Therefore

\[G : ⟨x⟩\] ≤ n<sup>2</sup>/ψ(G) \< q<sup>2</sup>n<sup>2</sup>/ψ(n) ≤ q<sup>2</sup>Π.

It remains to show that Π ≤ r/q, for then the index is less than q<sup>2</sup> · r/q = qr. All primes dividing n are odd and lie between q and r.

If r = q + 2, then Π = (q + 1)(q + 3)/(q(q + 2)) \< (q + 2)/q, because (q + 1)(q + 3) \< (q + 2)<sup>2</sup>.

If r ≥ q + 4, then Π is at most the product of (k + 1)/k over all odd k from q to r. Since ((k + 1)/k)<sup>2</sup> \< (k + 1)/(k − 1), the squares telescope and Π<sup>2</sup> \< (r + 1)/(q − 1). This is at most (r/q)<sup>2</sup>, because with r = q + 4 + w and w ≥ 0,

r<sup>2</sup>(q − 1) − q<sup>2</sup>(r + 1) = (q − 1)w<sup>2</sup> + (q<sup>2</sup> + 6q − 8)w + (2q<sup>2</sup> + 8q − 16) \> 0. ∎

## 5. Proof of Theorem 1

Fix d ≥ 1 and write c = c<sub>d</sub>(q). Multiplying by a cyclic group of coprime order does not change ψ′, so the groups listed in Theorem 1 satisfy ψ′(G) = c. It remains to prove the following claim: *if G is as in Theorem 1 and ψ′(G) ≥ c, then G is one of the listed groups.* We use induction on n. Let r be the largest prime divisor of n. A group of prime-power order is nilpotent, so r \> q. Let P be a Sylow r-subgroup of G. By Lemma 8, ψ′(G) ≥ c \> 1/q<sup>2</sup>, so Lemma 9 gives x ∈ G with index i = \[G : ⟨x⟩\] \< qr.

**Step 1: r divides i.** Then i/r \< q. Every prime dividing i/r divides n and so is at least q, hence i = r and (T3) applies. As G is not nilpotent, either P is cyclic and normal, or G is in the exceptional case of (T3).

In the exceptional case y induces a nontrivial automorphism of ⟨b⟩ ≅ C<sub>r</sub>. So some prime ℓ dividing o(y) divides r − 1, and ℓ ≥ q. If ℓ = q, then A<sub>d</sub>(q, r) is a value of the first family. If ℓ \> q, then B(ℓ, r) is a value of the second. Each exceeds u(r) and is at most c. By (2.4), ψ′(G) \< u(r) \< c, a contradiction. So P is cyclic and normal.

**Step 2: r does not divide i.** Then ⟨x⟩ contains a Sylow r-subgroup, which we may take to be P. So P is cyclic and ⟨x⟩ ≤ C<sub>G</sub>(P). Suppose that P is not normal. Then n<sub>r</sub> is odd, greater than 1 and congruent to 1 modulo r, so n<sub>r</sub> ≥ 2r + 1. Since ⟨x⟩ ≤ N<sub>G</sub>(P), the number n<sub>r</sub> divides i, so n<sub>r</sub> \< qr, and

\[N<sub>G</sub>(P) : C<sub>G</sub>(P)\] ≤ \[N<sub>G</sub>(P) : ⟨x⟩\] = i/n<sub>r</sub> \< qr/(2r + 1) \< q.

Every prime dividing the left side is at least q, so N<sub>G</sub>(P) = C<sub>G</sub>(P). Lemmas 7 and 8 give ψ′(G) ≤ θ(q) \< c, a contradiction. So P is normal in this case too.

**Step 3: P is cyclic and normal.** By the Schur–Zassenhaus theorem G = P ⋊ F. Put \|P\| = r<sup>a</sup>, s = \|F\| and Z = C<sub>F</sub>(P). As r ≠ q, q<sup>d</sup> divides s.

*Case Z = F.* Then G = P × F and ψ′(F) = ψ′(G) ≥ c. The group F has odd order, is not nilpotent, has smallest prime divisor q, has order divisible by q<sup>d</sup>, and is smaller than G. By induction, with the same d, F is one of the listed groups. Since P is cyclic of order prime to \|F\|, so is G.

*Case Z \< F.* Let ℓ be a prime dividing \[F : Z\]. The group F/Z embeds in Aut P, whose order is r<sup>a−1</sup>(r − 1), and ℓ ≠ r. So ℓ divides r − 1. By (T2) and ψ(n) = ψ(r<sup>a</sup>)ψ(s),

ψ′(G) = (1 − u)z + u ψ′(F), where u = u(r, a) and z = ψ(Z)/ψ(s). (5.1)

By (T1), ψ′(F) ≤ 1 and ψ(Z) ≤ ψ(\|Z\|). The ratio ψ(\|Z\|)/ψ(s) is a product over the primes dividing s of factors that are at most 1. If ℓ<sup>b</sup> is the exact power of ℓ in s, then ℓ<sup>b</sup> does not divide \|Z\|, so the factor at ℓ is at most R(ℓ, b). Hence z ≤ R(ℓ, b). If ℓ = q, then b ≥ d and z ≤ R(q, b) ≤ R(q, d). If ℓ \> q, then z ≤ R(ℓ, 1) = 1/(ℓ<sup>2</sup> − ℓ + 1). Write z<sub>1</sub> for this bound in either case. The right side of (5.1) increases in ψ′(F) and in z, and (1 − u)z<sub>1</sub> + u increases in u because z<sub>1</sub> \< 1. As u ≤ u(r),

c ≤ ψ′(G) ≤ (1 − u(r))z<sub>1</sub> + u(r) ≤ c. (5.2)

The last inequality holds because the middle expression is A<sub>d</sub>(q, r) if ℓ = q and B(ℓ, r) if ℓ \> q, and ℓ divides r − 1.

So equality holds throughout (5.2), and all the monotonicity used is strict. Hence u(r, a) = u(r), so a = 1 and \|P\| = r. Next, ψ′(F) = 1, so F is cyclic by (T1). Finally z = z<sub>1</sub>, so \[F : Z\] = ℓ, with b = d if ℓ = q and b = 1 if ℓ \> q. Write F = C<sub>L</sub> × C<sub>m</sub> with L = ℓ<sup>b</sup> and (m, ℓ) = 1. Then C<sub>m</sub> ≤ Z, so C<sub>m</sub> is a direct factor of G and (m, r) = 1. The factor C<sub>L</sub> acts on P ≅ C<sub>r</sub> with image of order ℓ: with kernel of order q<sup>d−1</sup> if ℓ = q, and faithfully if ℓ \> q. Since Aut C<sub>r</sub> is cyclic, it has a unique subgroup of order ℓ. Any two epimorphisms from C<sub>L</sub> to that subgroup differ by an automorphism of C<sub>L</sub>, because a unit modulo ℓ lifts to a unit modulo ℓ<sup>b</sup>. So the semidirect product is determined up to isomorphism, and G is one of the listed groups. ∎

## 6. The case d = 2

In this section d = 2. We write c(q) = c<sub>2</sub>(q), A(q, p) = A<sub>2</sub>(q, p) and

z<sub>0</sub> = R(q, 2) = (q<sup>2</sup> − q + 1)/(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1).

We do not treat the corresponding questions for other d. The proof of Theorem 10(2) does not carry over as it stands: it uses that the denominator of z<sub>0</sub> is prime to 3, whereas for d = 1 and q ≡ 2 (mod 3) the denominator q<sup>2</sup> − q + 1 of R(q, 1) is divisible by 3.

### 6.1 A finite computation

Let p<sub>0</sub> = 2kq + 1 be the least prime congruent to 1 modulo q. The first family contributes only A(q, p<sub>0</sub>), since A(q, p) decreases in p. A group of the second family can have a larger value only if its prime p satisfies p \< p<sub>0</sub>: otherwise u(p) ≤ u(p<sub>0</sub>), and 1/(ℓ<sup>2</sup> − ℓ + 1) \< z<sub>0</sub> because ℓ ≥ q + 2 and

z<sub>0</sub> − 1/(q<sup>2</sup> + 3q + 3) = (3q<sup>3</sup> + q + 2)/((q<sup>2</sup> + 3q + 3)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1)) \> 0. (6.1)

So p = 2jℓ + 1 with j \< k, and for each j only the least admissible ℓ matters. Thus c(q) is the largest of at most k explicit numbers. If k = 1, that is, if q is a Sophie Germain prime, then

c(q) = A(q, 2q + 1) = (2q<sup>5</sup> + 3q<sup>4</sup> − 3q<sup>3</sup> + 3q<sup>2</sup> + q + 1)/((4q<sup>2</sup> + 2q + 1)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1)),

and it is attained only by the first family.

*Proof of Corollary 2.* The prime 3 is a Sophie Germain prime, and p<sub>0</sub> = 7. Here z<sub>0</sub> = 7/61 and u(7) = 7/43, so c(3) = (36/43)(7/61) + 7/43 = 679/2623, attained only by C<sub>7</sub> ⋊ C<sub>9</sub>. The corollary is Theorem 1 for q = 3 and d = 2. ∎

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

### 6.2 Which family attains the maximum

Call k, defined by p<sub>0</sub> = 2kq + 1, the index of q, and let ℓ<sub>1</sub> be the least Sophie Germain prime above q, if there is one. (It is not known that there are infinitely many Sophie Germain primes.)

**Theorem 10.** *Let q ≥ 5 be a prime such that 2q + 1 or 4q + 1 is prime, or some Sophie Germain prime lies in the interval (q, 2q − 3\].*

*(1) c(q) is the larger of A(q, 2kq + 1) and B(ℓ<sub>1</sub>, 2ℓ<sub>1</sub> + 1), where the second is omitted if ℓ<sub>1</sub> does not exist.*

*(2) Exactly one group of the two families attains c(q). So the equality case of Theorem 1 for d = 2 is a single family (H × C<sub>m</sub>, with H fixed).*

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

V(kq + 2 − 2k<sup>2</sup>) \> A(q, 2kq + 1) for k ≥ 2 and q ≥ 3k, (6.2)

V(kq + 3 − 2k<sup>2</sup>) \< A(q, 2kq + 1) for k ≥ 2 and q ≥ 4k<sup>3</sup>. (6.3)

In (6.2) write the difference as a single fraction with positive denominator. After substituting k = t + 2 and q = 3k + v, its numerator is a polynomial in t and v with 92 coefficients, all positive. In (6.3) the substitution k = t + 2 and q = 4k<sup>3</sup> + v gives a polynomial with 151 coefficients, all positive. Both computations are exact and are checked in the formalisation. ∎

The endpoint 2q − 3 cannot be replaced by 2q − 1 in this argument: V(2q − 1) \< J(q + 2) already at q = 23.

### 6.3 Computations

Two independent computations support the results. Neither is used in the proofs. The first concerns every d, not only d = 2.

*Small groups.* All 1011 non-nilpotent groups of odd order below 2000 were checked, with q the smallest prime divisor of the order and q<sup>d</sup> the exact power of q dividing it. No group exceeds c<sub>d</sub>(q), and the groups that attain it have the form in Theorem 1. For q = 3 the value c<sub>d</sub>(3) is attained as follows: for d = 1 by 27 groups of order 21m, for d = 2 by ten groups of order 63m (m = 1, 5, 11, 13, 17, 19, 23, 25, 29, 31), for d = 3 at orders 189 and 945, for d = 4 at order 567, and for d = 5 at order 1701. For q = 5 it is attained for d = 2 at orders 275 and 1925 and for d = 3 at order 1375, and for q = 7 and d = 2 at order 1421. The other cases of equality have d = 1.

*The maximiser.* For every prime 5 ≤ q ≤ 10<sup>7</sup> the first family attains c(q) exactly when q is a Sophie Germain prime or q ∈ {7, 13}. In all other cases the maximiser is the group built on ℓ<sub>1</sub>, and there are no ties. For q \> 13 in this range, ℓ<sub>1</sub> is always less than 0.67 times the threshold in Theorem 10(3). We do not know whether this pattern continues for all q. Figure 2 shows the range q ≤ 10<sup>4</sup>.

![Figure 2. The two families in exact rational arithmetic for the 1227 primes 5 ≤ q ≤ 10<sup>4</sup>. (a) The largest value in each family multiplied by q<sup>2</sup> (faint), the maximum c(q)q<sup>2</sup> (solid colour), and the lower bound z<sub>0</sub>q<sup>2</sup> of Lemma 8 (dashed). (b) The ratio of the second-family maximum to the first-family maximum.](paper/fig_families.png)

**Question 11.** *Does the first family attain c(q) only when q is a Sophie Germain prime or q ∈ {7, 13}? Is the group attaining c(q) always unique?*

## 7. Groups with ψ′(G) ≥ 1/q<sup>2</sup>

The only lower bound for ψ′(G) used in Steps 1 and 2 of Section 5 is 1/q<sup>2</sup>, and without the assumption that G is not nilpotent these steps still describe G. This gives the following result.

**Theorem 12.** *Let G be a group of odd order n \> 1 with smallest prime divisor q, and suppose that ψ′(G) ≥ 1/q<sup>2</sup>. Then G is supersolvable. Moreover G = N ⋊ H, where \|N\| and \|H\| are coprime, every Sylow subgroup of N is cyclic, every prime dividing \|N\| is larger than every prime dividing \|H\|, q divides \|H\|, and H is one of the following:*

- *(a) a q-group with a cyclic subgroup of index at most q<sup>2</sup>;*
- *(b) P × K, where K is cyclic, r \> q is the largest prime divisor of \|H\|, and P is a non-cyclic Sylow r-subgroup of H with a cyclic subgroup of index r;*
- *(c) a group as in the exceptional case of (T3), where r \> q is the largest prime divisor of \|H\|.*

*Proof.* We first note that Lemma 9 holds under the weaker assumption ψ′(G) ≥ 1/q<sup>2</sup>. For a prime ℓ and b ≥ 1 we have ψ(ℓ<sup>b</sup>) = (ℓ<sup>2b+1</sup> + 1)/(ℓ + 1) \> ℓ<sup>2b</sup> · ℓ/(ℓ + 1), so ψ(n) \> n<sup>2</sup>/Π. If x is an element of largest order, then

\[G : ⟨x⟩\] ≤ n<sup>2</sup>/ψ(G) ≤ q<sup>2</sup>n<sup>2</sup>/ψ(n) \< q<sup>2</sup>Π. (7.1)

When the largest prime divisor r of n is larger than q, the proof of Lemma 9 gives Π ≤ r/q, and the index is less than qr.

We use induction on n. Suppose first that G is a q-group. Then G is nilpotent, so it is supersolvable. Here Π = (q + 1)/q, so the index in (7.1) is a power of q less than q<sup>2</sup> + q, and hence at most q<sup>2</sup>. So G is as in (a), with N = 1.

Now let r \> q, let P be a Sylow r-subgroup of G, and take x with i = \[G : ⟨x⟩\] \< qr.

*Suppose that r divides i.* As in Step 1 of Section 5, i = r and (T3) applies, so P is normal with a cyclic complement K. If P is not cyclic, there are two possibilities. If G is nilpotent, then G = P × K. As ⟨x⟩ has index r in G, its Sylow r-subgroup has index r in P, so G is as in (b). Otherwise G is as in (c). Then ⟨b⟩ is normal in G, and G/⟨b⟩ ≅ ⟨a⟩ × ⟨y⟩ is cyclic because the two orders are coprime, so G is supersolvable. In both cases N = 1.

*Suppose that r does not divide i.* As in Step 2 of Section 5, P is cyclic, and if P were not normal, then Lemmas 7 and 8 would give ψ′(G) ≤ θ(q) \< 1/q<sup>2</sup>. So P is normal.

It remains to treat the case where P is cyclic and normal. Write G = P ⋊ F, and let Z = C<sub>F</sub>(P) and s = \|F\|. In (5.1) we have z = ψ(Z)/ψ(s) ≤ ψ(F)/ψ(s) = ψ′(F), so ψ′(G) ≤ ψ′(F). Thus ψ′(F) ≥ 1/q<sup>2</sup>. As r ≠ q, the smallest prime divisor of \|F\| is q. By induction the theorem holds for F, say with F = N<sub>1</sub> ⋊ H. Since P is cyclic and normal and G/P ≅ F is supersolvable, G is supersolvable. Put N = PN<sub>1</sub>. This is normal in G, because N/P is normal in G/P. Its Sylow r-subgroup is P, and its other Sylow subgroups are isomorphic to those of N<sub>1</sub>, so all of them are cyclic. Finally r is larger than every prime dividing \|F\|. So G = N ⋊ H has the required form. ∎

**Comparison with known results.** For q = 3 the criterion of \[9\] quoted in the introduction is stronger, since 271/3647 \< 1/9. For q ≥ 5 Theorem 12 has the weaker hypothesis, since 1/q<sup>2</sup> ≤ 1/25 \< 271/3647. Theorem 6 of \[2\] (in the arXiv version) also has a hypothesis that depends on q. It assumes ψ′(G) ≥ 1/(2(q − 1)) and concludes that G is solvable, together with information on its structure, but it does not state that G is supersolvable. We did not find Theorem 12 in the literature, but our search was limited.

**The constant 1/q<sup>2</sup> is not the exact threshold.** For q = 3 the exact threshold is 271/3647, by \[9\] and the group (C<sub>5</sub> × C<sub>5</sub>) ⋊ C<sub>3</sub>. For q ≥ 5 we do not know it. For some q, however, 1/q<sup>2</sup> has the right order of magnitude. Suppose that p = 2q − 1 is prime, and let C<sub>q</sub> act faithfully on C<sub>p</sub> × C<sub>p</sub>. Since q divides p + 1 and not p − 1, the action is irreducible, so E = (C<sub>p</sub> × C<sub>p</sub>) ⋊ C<sub>q</sub> is not supersolvable. Every element of E outside C<sub>p</sub> × C<sub>p</sub> has order q, so

ψ′(E) = (p<sup>3</sup> − p + 1 + p<sup>2</sup>q(q − 1))(p + 1)(q + 1)/((p<sup>5</sup> + 1)(q<sup>3</sup> + 1)) \> 1/(4q<sup>2</sup>).

The inequality follows by clearing denominators and substituting q = v + 3, which leaves a polynomial in v with positive coefficients. For q = 7 and q = 19, for example, q<sup>2</sup>ψ′(E) is about 0.399 and 0.299.

**Computation.** There are 2209 groups of odd order below 2000 whose order is not a prime power. Of these, 1445 satisfy ψ′(G) ≥ 1/q<sup>2</sup>, never with equality, and all of them have the form in Theorem 12. Among the groups that are not supersolvable, the largest value of q<sup>2</sup>ψ′(G) is 2439/3647 ≈ 0.669, attained by (C<sub>5</sub> × C<sub>5</sub>) ⋊ C<sub>3</sub>. The proof does not use this computation.

## 8. Formal verification

Theorem 1 is formalised in Lean 4 with mathlib \[8\] as follows.

```
theorem PsiQ2.generalQ_sharp_pow (q k : ℕ) (hq : q.Prime)
    (h3 : 3 ≤ q) (hk : 1 ≤ k)
    (c : ℚ) (hc : IsPowConfigMax q k c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ k ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsPowExtremal q k c G)
```

The exponent d is called k in the code. Here psiRatio G is ψ(G)/ψ(\|G\|), with ψ(G) defined as the sum of orderOf g over g ∈ G. IsPowConfigMax q k c says that c is the value of a group in one of the two families and that no group in either family has a larger value. IsPowExtremal q k c G says that G is one of the groups listed in Theorem 1. That such a c exists is a separate theorem, exists_powConfigMax. The case d = 2 was formalised first, as generalQ_sharp, and isPowConfigMax_two_iff shows that the two definitions of the maximum agree there.

Theorem 12 is formalised as two theorems, one for each conclusion. The first is

```
theorem PsiQ2.isSupersolvable_of_inv_sq_le_psiRatio {q : ℕ}
    (hq : q.Prime) (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : (Fintype.card G).minFac = q)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) : IsSupersolvable G
```

The version of mathlib used here has no definition of supersolvable groups, so the development gives one: a finite chain of normal subgroups of G from 1 to G with cyclic factors. As a check on the definition, it is proved that such a group is solvable and that the alternating group A<sub>4</sub>, which is solvable, is not supersolvable.

The development contains no sorry, no native_decide and no added axiom. For each result below, #print axioms reports at most Lean’s three standard axioms (propext, Classical.choice, Quot.sound). The cited results (T1)–(T4) are proved in the development, not assumed. The formal proof of Corollary 3 follows the text and uses only the case d = 1 of Theorem 1. The development also contains an earlier and separate proof of it, from the inequality of \[4\] for groups of odd order and Theorem A of \[5\] for q = 3 with its equality case, both of which are formalised there. The formal proof of (T1) follows the account in \[6\].

| Result | Lean declaration |
| --- | --- |
| Theorem 1 | generalQ_sharp_pow |
| Corollary 2 | main_sharp (proved separately), generalQ_sharp_three |
| Corollary 3 | oddNilpotencyCriterion_of_pow; hlmCorollary2Statement_proved (separate proof) |
| Lemma 4 | exists_invariant_sylow_compatible |
| Lemma 5 | ordProj_index_fixedPoints_modEq_one, three_le_factorization_centralizerIn_zpowers_index |
| Lemma 6 | weighted_psiC_ratio_le_cube |
| Lemma 7 | psiRatio_le_tauCube |
| Lemma 8 | powConfigMax_chain |
| Lemma 9 | exists_zpowers_index_lt_q_mul_of_inv_sq |
| Existence of c<sub>d</sub>(q) | exists_powConfigMax |
| Theorem 10(1) | configMax_eq_two_candidates |
| Theorem 10(2) | unique_maximiser_of_sgConditionStrict |
| Theorem 10(3) | familyB_wins_iff_all_index, sg_pair_gt_familyA_of_le, sg_pair_lt_familyA_of_ge |
| Theorem 12, supersolvability | isSupersolvable_of_inv_sq_le_psiRatio |
| Theorem 12, structure | structure_of_inv_sq_le_psiRatio |
| Lemma 9 for ψ′(G) ≥ 1/q<sup>2</sup> | exists_zpowers_index_lt_q_mul_of_inv_sq_le |

The remark after Lemma 7, the computations of Section 6.3, and the comparison, example and computation after Theorem 12 are not formalised.

The code is at github.com/Alby2007/mapematics-gt, folder lean/PsiQ2, tag gt-brief-16, with Lean v4.36.0 and mathlib commit fc4f59e. The repository also contains formal proofs of further results from \[2\], \[4\] and \[5\] that are not used here. Its documentation lists what is and is not covered.

## 9. How the results were found

The statement for q = 3 came from a computational survey. For invariants such as ψ′ and the commuting probability, we computed over the GAP small groups library the largest value attained by a group lacking a given property, under side conditions such as odd order. Each threshold was then tested against infinite families that might approach it from below, since several thresholds that hold for all small groups fail for larger ones. The bound 679/2623 survived, and was then proved.

The general theorem was first proved for d = 2. An earlier version of it needed a lower bound for c(q) of size about 2/q<sup>2</sup>. That amounts to a condition on primes in arithmetic progressions, and it was checked by computer for 5 ≤ q ≤ 10<sup>8</sup>. Lemma 5 and Lemma 9 remove the condition. The extension to all d came from the observation that the only lower bound for c<sub>d</sub>(q) that the averaging step and the non-normal case need is 1/q<sup>2</sup>, which holds for every d. The case d = 1 then gave the proof of Corollary 3 used here. Theorem 12 came from asking what the same steps give without the assumption that G is not nilpotent.

## 10. Use of AI and acknowledgements

This work was carried out with AI systems. Devin agents (Cognition) ran the computations and wrote most of the Lean formalisation, including that of the q = 3 case, Theorem 10 and the earlier proof of Corollary 3. Claude (Anthropic) set tasks, reviewed the stages and drafted proofs. For q = 3, a first sketch of the case where P is normal came from a separate AI model given only the question. The Devin agents first found that every prime dividing n<sub>r</sub> has multiplicative order at least 3 modulo r when n<sub>r</sub> \< qr, with the resulting lower bound for n<sub>r</sub>. The exact form in Lemma 5, Lemma 9 and the proof of Theorem 1 for all q were proposed by Claude in a review of an earlier draft, and the extension to all d, the resulting proof of Corollary 3 and Theorem 12 in later stages. They were then formalised by Claude Code agents, and the formal statements were checked against the text. The mathematics has not yet been reviewed by specialists in the area, and any errors are the author’s. We thank M. Herzog, P. Longobardi and M. Maj, whose papers supply the method and the main tools.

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
