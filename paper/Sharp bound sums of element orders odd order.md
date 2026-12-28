# A sharp bound for sums of element orders in non-nilpotent groups of odd order

Albert Jemmett

*Draft, December 2026. Not yet reviewed by specialists.*

## Abstract

> For a finite group G of order n, let ψ(G) be the sum of the orders of its elements and ψ′(G) = ψ(G)/ψ(C<sub>n</sub>). Herzog, Longobardi and Maj proved that a non-cyclic group of odd order n = 3m with 3 ∤ m satisfies ψ′(G) ≤ 85/301. We treat the case they leave open for non-nilpotent groups: if G has odd order, smallest prime divisor 3 and 9 ∣ \|G\|, and G is not nilpotent, then ψ′(G) ≤ 679/2623, with equality exactly for the groups (C<sub>7</sub> ⋊ C<sub>9</sub>) × C<sub>m</sub> with (m, 63) = 1. Combined with their results, this shows that every group of odd order with ψ′(G) \> 85/301 is nilpotent. The bound and the equality characterisation are formalised in Lean 4 with mathlib and checked with no unproved assumptions; so is the combined corollary at the 85/301 threshold, both cited inputs being formalised in exactly the forms the proof consumes and the assembly machine-checked. Along the way the formalisation proves the theorem of Amiri, Jafarian Amiri and Isaacs and a structure theorem of Herzog, Longobardi and Maj for groups with a cyclic subgroup of prime index. The method extends to other smallest primes q. For every odd prime q let c(q) be the largest value of ψ′ on two explicit families of groups. We show that c(q) is the sharp bound, with the extremal groups classified, whenever c(q) exceeds an explicit threshold of size about 2/q<sup>2</sup>. It is enough that the least prime congruent to 1 modulo q is at most (q − 1)<sup>2</sup>. This holds for every q ≤ 10<sup>8</sup>, so the sharp bound and classification hold unconditionally for all odd primes q ≤ 10<sup>8</sup>; for q ≤ 10<sup>4</sup> every step is checked in Lean. A weaker condition also suffices: some prime p ≤ q<sup>2</sup>/2 has a prime divisor ℓ > q of p − 1. It holds for every prime 13 ≤ q ≤ 10<sup>8</sup> by direct computation, and published theorems on large prime factors of shifted primes, which are not formalised here, imply it for every sufficiently large q, with an explicit but astronomically large threshold. The sharp bound and classification are therefore established for q ≤ 10<sup>8</sup> and, on those cited theorems, for all sufficiently large q; the finite intermediate range remains open. This is a question in arithmetic, not a gap in the group theory.

## 1. Introduction

Amiri, Jafarian Amiri and Isaacs \[1\] introduced ψ(G) = Σ<sub>x∈G</sub> o(x) and proved that ψ(G) ≤ ψ(C<sub>n</sub>) for every group of order n, with equality only for the cyclic group. Since then the normalised quantity ψ′(G) has been used to detect structure. Herzog, Longobardi and Maj showed that ψ′(G) ≤ 7/11 for non-cyclic G \[2\] and found the sharp non-cyclic bound in terms of the smallest prime divisor \[4\]. Tărnăuceanu \[7\] showed that ψ′(G) \> 13/21 forces G to be nilpotent.

For groups of odd order, Herzog, Longobardi and Maj \[5\] proved: if G is non-cyclic of odd order n = qm, where q is the smallest prime divisor of n and (m, q) = 1, then ψ′(G) ≤ 85/301 when q = 3, with equality exactly for (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m₁</sub>. Their Corollary C also covers n = mq<sup>α</sup> for every α, but those bounds concern all non-cyclic groups and are attained by nilpotent ones (for q = 3 and α = 2 the bound is ψ′(C<sub>3</sub> × C<sub>3</sub>) = 25/61). We could not find a sharp bound for non-nilpotent groups with q<sup>2</sup> ∣ n. This note gives one for q = 3 (Theorem 1), for every Sophie Germain prime q (Theorem 5), for q = 7 and 13 (Theorem 7), for every odd prime q ≤ 10<sup>8</sup> (Corollary 10), and, relying on published theorems on large prime factors of shifted primes, for every sufficiently large q (Proposition 10′).

**Theorem 1.** *Let G be a group of odd order n whose smallest prime divisor is 3, and suppose 9 ∣ n. If G is not nilpotent, then ψ′(G) ≤ 679/2623 ≈ 0.2589. The bound is attained by C<sub>7</sub> ⋊ C<sub>9</sub>, where C<sub>9</sub> acts on C<sub>7</sub> with kernel of order 3.*

**Corollary 2.** *Let G be a group of odd order. If ψ′(G) \> 85/301, then G is nilpotent. If G is not nilpotent and ψ′(G) = 85/301, then G ≅ (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m</sub> with (m, 42) = 1.*

*Proof.* Let q be the smallest prime divisor of \|G\| and suppose G is not nilpotent, so not cyclic. If q ≥ 5, the bound of \[4\] gives ψ′(G) ≤ f(q) ≤ f(5) = 121/521, where f(x) = (x<sup>4</sup> + x<sup>3</sup> − x<sup>2</sup> + 1)/(x<sup>5</sup> + 1). If q = 3 and 9 ∣ \|G\|, Theorem 1 gives ψ′(G) ≤ 679/2623. Both values are below 85/301. The remaining case, q = 3 exactly dividing \|G\|, is Theorem A of \[5\], including its equality statement. ∎

Corollary 2 is the odd-order counterpart of the 13/21 criterion. Theorem 1 is the ingredient not covered by \[4\] and \[5\]; the corollary also uses those two results. The inequality of \[4\] is formalised for odd-order groups (and, through the 7/11 theorem of \[2\], also formalised for all finite groups, which Corollary 2 does not consume), and Theorem A of \[5\] at q = 3 is formalised with its equality characterisation — in each case exactly the form used here — and the corollary itself is machine-checked, assembled from these inputs.

## 2. Tools

Throughout, n = \|G\|. Following \[5\] we write ψ(m) = ψ(C<sub>m</sub>); for a prime p and a ≥ 1, ψ(p<sup>a</sup>) = (p<sup>2a+1</sup> + 1)/(p + 1). The function m ↦ ψ(m) is multiplicative, and ψ is multiplicative over direct products of groups of coprime order. We use the following results.

- **(T1)** \[5, Lemma 2.3(4)\] If q and p are the smallest and largest prime divisors of n, then ψ(C<sub>n</sub>) ≥ q n<sup>2</sup>/(p + 1).

- **(T2)** \[5, Lemma 2.3(6)\] Let G = P ⋊ F, where P is a cyclic p-group, (p, \|F\|) = 1 and Z = C<sub>F</sub>(P). Then ψ(G) = ψ(P)ψ(Z) + \|P\| · ψ(F ∖ Z).

- **(T3)** \[1\] ψ(H) ≤ ψ(\|H\|) for every finite group H, with equality only if H is cyclic.

- **(T4)** \[3, Theorem 3.1\] Let r be the largest prime divisor of \|G\| and suppose G has a cyclic subgroup X of index r. Then G = P ⋊ K with P the Sylow r-subgroup and K ≤ X. Moreover G is nilpotent, or P is cyclic, or G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩ with K = ⟨y⟩, o(a) = r<sup>α−1</sup> for some α ≥ 2, o(b) = r, (o(y), r) = 1, a<sup>y</sup> = a and b<sup>y</sup> = b<sup>k</sup> with k ≢ 1 (mod r).

- **(T5)** \[5, Lemma 2.4\] In the last case of (T4), with r odd, ψ(G) \< ψ(⟨a⟩ × ⟨b⟩) ψ(⟨y⟩).

We also need one computation. For H = ⟨a⟩ × ⟨b⟩ as in (T4), counting element orders gives ψ(H) = (r − 1)<sup>2</sup> + r ψ(⟨a⟩), so

ψ(H)/ψ(r<sup>α</sup>) = ((r − 1)<sup>2</sup>(r + 1) + r<sup>2α</sup> + r)/(r<sup>2α+1</sup> + 1).

For α = 2 this equals f(r), and it does not increase with α. Since f is decreasing, for r ≥ 5 we get ψ(H)/ψ(r<sup>α</sup>) ≤ f(5) = 121/521. (2.1)

## 3. Proof of Theorem 1

Suppose the theorem fails and let G be a counterexample of least order: G is odd, non-nilpotent, has smallest prime divisor 3, satisfies 9 ∣ n, and ψ′(G) \> 679/2623. Let r be the largest prime divisor of n. A group of prime-power order is nilpotent, so r ≥ 5.

**Step 1: an element of small index.** The counterexample assumption is ψ(G) \> (679/2623)ψ(C<sub>n</sub>), and (T1) with q = 3, p = r gives ψ(C<sub>n</sub>) ≥ 3n<sup>2</sup>/(r + 1); chaining, ψ(G) \> (679/2623)(3/(r + 1)) n<sup>2</sup>. As ψ(G) is a sum of n element orders, some x ∈ G has o(x) \> (2037/2623) n/(r + 1) — note 3 · 679 = 2037 — so \[G : ⟨x⟩\] \< (2623/2037)(r + 1) \< 2r, the last comparison rearranging to 2623 \< 1451r, which holds since r ≥ 5.

**Step 2: r ∤ \[G : ⟨x⟩\].** Then ⟨x⟩ contains a Sylow r-subgroup P, which is cyclic, and ⟨x⟩ ≤ N<sub>G</sub>(P). So \[G : N<sub>G</sub>(P)\] is less than 2r and congruent to 1 mod r, hence equal to 1 or r + 1. The latter is even while n is odd, so P ⊴ G. Go to Step 4.

**Step 3: r ∣ \[G : ⟨x⟩\].** Then \[G : ⟨x⟩\] = r and (T4) applies. G is not nilpotent. In the exceptional case, (T5), (2.1) and coprimality give ψ(G) \< ψ(H)ψ(o(y)) ≤ (121/521) ψ(n), so ψ′(G) \< 121/521 \< 679/2623 — the last comparison by cross-multiplication, 121 · 2623 = 317383 \< 353759 = 679 · 521 — a contradiction. Otherwise P is a cyclic normal Sylow r-subgroup. Go to Step 4.

**Step 4: P cyclic and normal.** By the Schur-Zassenhaus theorem G = P ⋊ F with s = \|F\| = n/\|P\|. Since r ≠ 3, 9 ∣ s. Let Z = C<sub>F</sub>(P).

> (4a) If Z = F, then G = P × F and ψ′(G) = ψ′(F). Now F is odd, non-nilpotent, has smallest prime divisor 3, satisfies 9 ∣ \|F\| and has smaller order than G. This contradicts minimality.
>
> (4b) If Z \< F, set u = \|P\|/ψ(P), z = ψ(Z)/ψ(C<sub>s</sub>) and c = ψ(F)/ψ(C<sub>s</sub>). By (T2) and ψ(C<sub>n</sub>) = ψ(P)ψ(C<sub>s</sub>),

ψ′(G) = (1 − u) z + u c.

> First, c ≤ 1 by (T3). Second, some element of F acts nontrivially on P, so F induces an automorphism of P of some odd prime order ℓ, and ℓ ≠ r because (r, \|F\|) = 1. As ℓ divides \|Aut P\| = r<sup>a−1</sup>(r − 1), where \|P\| = r<sup>a</sup>, we get ℓ ∣ r − 1, and since r − 1 is even, r − 1 ≥ 2ℓ ≥ 6. Hence r ≥ 7 and u = r<sup>a</sup>(r + 1)/(r<sup>2a+1</sup> + 1) ≤ 7/43: the ratio u(r, a)/u(r, a + 1) = (r<sup>2a+3</sup> + 1)/(r<sup>2a+2</sup> + r) exceeds 1 because (r − 1)(r<sup>2a+2</sup> − 1) \> 0, so u decreases in a; and u(r, 1) = r(r + 1)/(r<sup>3</sup> + 1) = r/(r<sup>2</sup> − r + 1) = 1/(r − 1 + 1/r) decreases in r, so the maximum at r = 7, a = 1 is 7/(49 − 7 + 1) = 7/43. Third, by (T3), ψ(Z) ≤ ψ(C<sub>d</sub>) with d = \|Z\| a proper divisor of the odd number s. The ratio ψ(C<sub>d</sub>)/ψ(C<sub>s</sub>) factors over primes ℓ ∣ s, and at least one factor is at most R(ℓ, b) = (ℓ<sup>2b−1</sup> + 1)/(ℓ<sup>2b+1</sup> + 1), where ℓ<sup>b</sup> ∥ s. R decreases in b, because R(ℓ, b) \> R(ℓ, b + 1) reduces to (ℓ<sup>2</sup> − 1)<sup>2</sup> \> 0. For ℓ = 3 we have b ≥ 2, so the factor is at most R(3, 2) = (3<sup>3</sup> + 1)/(3<sup>5</sup> + 1) = 28/244 = 7/61, which is ψ(C<sub>3</sub>)/ψ(C<sub>9</sub>) since ψ(C<sub>3</sub>) = 7 and ψ(C<sub>9</sub>) = 61; for ℓ ≥ 5 the exponent is at least 1, so the factor is at most R(ℓ, 1) = (ℓ + 1)/(ℓ<sup>3</sup> + 1) = 1/(ℓ<sup>2</sup> − ℓ + 1) ≤ 1/(25 − 5 + 1) = 1/21. Since 7/61 \> 1/21 (cross-multiplying, 147 \> 61), every factor is at most 7/61, and the remaining factors are at most 1, so z ≤ 7/61.
>
> Since (1 − u)z + uc increases in z and c (the coefficients 1 − u and u are positive), and (1 − u)(7/61) + u = (54/61)u + 7/61 increases in u (the coefficient 1 − 7/61 = 54/61 is positive),

ψ′(G) ≤ (1 − 7/43)(7/61) + 7/43 = (36 · 7 + 7 · 61)/(43 · 61) = 679/2623,

> a contradiction. ∎

The argument follows the proof of Theorem A in \[5\], which uses the hypothesis that 3 divides n exactly once to pass to G/P by induction and conclude that F is cyclic. That induction fails when 9 ∣ n, since G/P may be a non-cyclic nilpotent group with large ψ′. Step (4b) avoids it: the estimate needs nothing about F beyond (T3). The case analysis is summarised in Figure 1.

![Figure 1. The case analysis of the proof of Theorem 1: the small-index element forces a cyclic normal Sylow r-subgroup once the exceptional case of (T4) is excluded, and the two centraliser cases then yield contradictions. The same architecture, with q in place of 3 and the numerical hypotheses adjusted, is reused in Theorems 5, 7 and 8.](paper/fig_proof_architecture.png)

## 4. Sharpness and the equality case

For G = C<sub>7</sub> ⋊ C<sub>9</sub> with action kernel of order 3, we have u = 7/43, z = ψ(C<sub>3</sub>)/ψ(C<sub>9</sub>) = 7/61 and c = 1. Directly, ψ(G) = 43 · 7 + 7 · 54 = 679 and ψ(C<sub>63</sub>) = 43 · 61 = 2623.

**Theorem 3.** *Equality holds in Theorem 1 if and only if G ≅ (C<sub>7</sub> ⋊ C<sub>9</sub>) × C<sub>m</sub> with (m, 63) = 1, where C<sub>9</sub> acts on C<sub>7</sub> with kernel of order 3.*

*Proof.* Write G<sub>63</sub> for C<sub>7</sub> ⋊ C<sub>9</sub> with this action. If G ≅ G<sub>63</sub> × C<sub>m</sub> with (m, 63) = 1, then ψ(G) = ψ(G<sub>63</sub>)ψ(C<sub>m</sub>) and ψ(C<sub>n</sub>) = ψ(C<sub>63</sub>)ψ(C<sub>m</sub>) by coprimality, so ψ′(G) = ψ′(G<sub>63</sub>) = 679/2623.

For the converse we induct on n, running the argument of Section 3 with the weak inequality ψ′(G) ≥ 679/2623 in place of the strict one. Step 1 is unchanged: the index bound \[G : ⟨x⟩\] \< 2r is already strict, because (2623/2037)(r + 1) \< 2r. Steps 2 and 3 go through as before, and the exceptional case of (T4) is impossible because it forces ψ′(G) \< 121/521 \< 679/2623. We reach Step 4 with P a cyclic normal Sylow r-subgroup, r ≥ 5, and G = P ⋊ F with 9 ∣ s = \|F\|.

> (4a) If Z = F, then ψ′(F) = ψ′(G) = 679/2623, and F is odd, non-nilpotent, has smallest prime divisor 3, satisfies 9 ∣ \|F\| and has smaller order than G. By induction F ≅ G<sub>63</sub> × C<sub>m′</sub> with (m′, 63) = 1. Since 7 ∣ \|F\| and (\|F\|, r) = 1, we have r ≠ 7, and r ≠ 3 as before. Now P is cyclic of order r<sup>a</sup> and central, so G = P × F ≅ G<sub>63</sub> × (C<sub>m′</sub> × P) ≅ G<sub>63</sub> × C<sub>m</sub> with m = m′r<sup>a</sup> and (m, 63) = 1.
>
> (4b) If Z \< F, then ψ′(G) = (1 − u)z + uc = 679/2623 with u ≤ 7/43, z ≤ 7/61 and c ≤ 1. The expression is strictly increasing in z, since 1 − u \> 0, and in c, since u \> 0; and at the boundary values it is strictly increasing in u, since there c − z \> 0. So equality forces u = 7/43, z = 7/61 and c = 1. Since u decreases strictly in r and in a, u = 7/43 forces r = 7 and \|P\| = 7. By (T3), c = 1 forces F cyclic. In the factorisation of the bound for z over the primes ℓ ∣ s, every factor is at most 1, the factor 7/61 requires ℓ = 3 with 9 ∥ s and \[s : d\] = 3, and every other strict factor is smaller than 7/61; so z = 7/61 forces \[F : Z\] = 3 and 9 ∥ \|F\|. Write \|F\| = 9m with (m, 3) = 1. Then F ≅ C<sub>9</sub> × C<sub>m</sub>, and 7 ∤ m because P is the Sylow 7-subgroup. The 3′-part C<sub>m</sub> of F lies in Z, so it centralises P, while the C<sub>9</sub> factor acts on P ≅ C<sub>7</sub> with kernel of order 3. Of the two automorphisms of C<sub>7</sub> of order 3, one is the inverse of the other, and replacing the generator of C<sub>9</sub> by its inverse shows the two semidirect products are isomorphic. Hence P ⋊ C<sub>9</sub> ≅ G<sub>63</sub> and G ≅ G<sub>63</sub> × C<sub>m</sub> with (m, 63) = 1. ∎

Every group of odd order at most 2000 in the scope of Theorem 1 satisfies the bound, and exactly ten attain it, all of this form (orders 63m for m = 1, 5, 11, 13, 17, 19, 23, 25, 29, 31), in agreement with Theorem 3.

## 5. Other smallest primes

The construction behind Theorem 1 makes sense for every odd prime q. Let p be the smallest prime with p ≡ 1 (mod q), and let G<sub>q</sub> = C<sub>p</sub> ⋊ C<sub>q²</sub>, where the action has kernel of order q. The calculation of Section 4 gives

ψ′(G<sub>q</sub>) = B(q) := (1 − u)z + u,  u = p/(p<sup>2</sup> − p + 1),  z = ψ(q)/ψ(q<sup>2</sup>).

This gives B(3) = 679/2623, B(5) = 7831/57831 and B(7) = 31547/569371. We checked every non-nilpotent group of odd order at most 2000 with smallest prime q and q<sup>2</sup> ∣ |G|; only q = 3, 5 and 7 occur. In each case the maximum of ψ′ is exactly B(q). For q = 5 it is attained only by C<sub>11</sub> ⋊ C<sub>25</sub> and C<sub>7</sub> × (C<sub>11</sub> ⋊ C<sub>25</sub>), and for q = 7 only by C<sub>29</sub> ⋊ C<sub>49</sub>.

### 5.1 Sophie Germain primes

If q is a Sophie Germain prime, meaning 2q + 1 is also prime, then p = 2q + 1, since p − 1 is an even multiple of q. In that case

B(q) = (2q<sup>5</sup> + 3q<sup>4</sup> − 3q<sup>3</sup> + 3q<sup>2</sup> + q + 1)/((4q<sup>2</sup> + 2q + 1)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1)),

and the proof of Theorems 1 and 3 goes through.

**Theorem 5.** *Let q be a prime such that 2q + 1 is prime. Let G be a non-nilpotent group of odd order n whose smallest prime divisor is q, with q<sup>2</sup> ∣ n. Then ψ′(G) ≤ B(q), with equality if and only if G ≅ (C<sub>2q+1</sub> ⋊ C<sub>q²</sub>) × C<sub>m</sub> with (m, q(2q + 1)) = 1, where C<sub>q²</sub> acts on C<sub>2q+1</sub> with kernel of order q.*

*Proof.* Write u(r, a) = r<sup>a</sup>(r + 1)/(r<sup>2a+1</sup> + 1), and write B(q) in the form the (T2) computation of Step 4 gives directly for the configuration C<sub>2q+1</sub> ⋊ C<sub>q²</sub>: with

u₀ = u(2q + 1, 1) = (2q + 1)(2q + 2)/((2q + 1)<sup>3</sup> + 1)   and   z₀ = ψ(q)/ψ(q<sup>2</sup>) = (q<sup>3</sup> + 1)/(q<sup>5</sup> + 1),

B(q) = (1 − u₀)z₀ + u₀; expanding the cyclic sums, this is the closed form

B(q) = (2q<sup>5</sup> + 3q<sup>4</sup> − 3q<sup>3</sup> + 3q<sup>2</sup> + q + 1)/((4q<sup>2</sup> + 2q + 1)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1)).

The argument of Sections 3 and 4 is uniform in the smallest prime divisor and the target constant: reading the proof of Theorem 1 with 3 replaced by q and 679/2623 by a constant c, the constants enter only through three numerical comparisons —

(H1) r + 1 \< 2qrc for every prime r \> q — the Step-1 index bound, since (T1) then gives some x of index below (r + 1)/(qc) \< 2r;

(H2) ψ(H)/ψ(r<sup>α</sup>) \< c in the exceptional case of (T4) — the Step-3 contradiction;

(H3) (1 − u)z + uc ≤ c in the noncentralising case (4b) of Step 4.

Everything else — the averaging of Step 1, the congruence-and-parity argument of Step 2, the application of (T4) and (T5) in Step 3, the Schur–Zassenhaus decomposition of Step 4 and the (T2) ratio computation — is group theory independent of the constants, once the strict inequality of Step 1 is in place. We verify (H1)–(H3) for c = B(q), using only that q and 2q + 1 are prime, and then carry out the equality analysis.

**(H1).** Since (r + 1)/(2qr) = (1 + 1/r)/(2q) decreases in r, and a prime r \> q with both odd satisfies r ≥ q + 2, the worst case is the endpoint r = q + 2: it suffices to prove (q + 3)/(q + 2) \< 2q B(q). Substituting the closed form of B(q) and cross-multiplying, all denominators being positive, this is

4q<sup>6</sup> + 9q<sup>5</sup> − 12q<sup>4</sup> + 20q<sup>3</sup> − 4q<sup>2</sup> − 3 \> 0.

Substituting q = t + 3, the left side becomes

4t<sup>6</sup> + 81t<sup>5</sup> + 663t<sup>4</sup> + 2846t<sup>3</sup> + 6818t<sup>2</sup> + 8697t + 4632,

every coefficient of which is positive, so the inequality holds for every q ≥ 3, hence for every prime q. (This substitution, and every polynomial computation in this proof and its successors, was checked by exact rational computer algebra.)

**(H2).** In the exceptional case of (T4), b<sup>y</sup> = b<sup>k</sup> with k ≢ 1 (mod r): y acts on ⟨b⟩ ≅ C<sub>r</sub> by a nontrivial automorphism, and Aut C<sub>r</sub> is cyclic of order r − 1, so the order of this automorphism is greater than 1 and divides both o(y) and r − 1. Every prime divisor of o(y) is at least q, since o(y) divides n and q is the smallest prime divisor of n; hence some prime ℓ ≥ q divides r − 1. As r − 1 is even, r − 1 ≥ 2ℓ ≥ 2q, that is r ≥ 2q + 1. Now chain the estimates. First, ψ(H)/ψ(r<sup>α</sup>) ≤ f(r) by (2.1). Second, f(r) \< u(r, 1), because the difference is, in fully cancelled form,

u(r, 1) − f(r) = (r − 1)<sup>3</sup>/((r<sup>2</sup> − r + 1)(r<sup>4</sup> − r<sup>3</sup> + r<sup>2</sup> − r + 1)) \> 0;

indeed, writing the difference as a single fraction, its numerator is (r − 1)<sup>3</sup>(r + 1)<sup>2</sup> and the factor (r + 1)<sup>2</sup> cancels against the factorisations r<sup>3</sup> + 1 = (r + 1)(r<sup>2</sup> − r + 1) and r<sup>5</sup> + 1 = (r + 1)(r<sup>4</sup> − r<sup>3</sup> + r<sup>2</sup> − r + 1) of the denominator. Third, u(r, 1) decreases in r because

u(r, 1) − u(r + 1, 1) = (r<sup>2</sup> + r − 1)/(r<sup>4</sup> + r<sup>2</sup> + 1) \> 0,

so r ≥ 2q + 1 gives u(r, 1) ≤ u(2q + 1, 1) = u₀. Finally u₀ \< B(q), because B(q) − u₀ = (1 − u₀)z₀ \> 0. The chain reads

ψ(H)/ψ(r<sup>α</sup>) ≤ f(r) \< u(r, 1) ≤ u₀ \< B(q).

(The blunt bound 121/521 used at q = 3 would not suffice here: already at q = 5 it exceeds B(5) ≈ 0.135. The sharper chain is essential.)

**(H3).** In case (4b) some element of F acts nontrivially on P, inducing an automorphism of some prime order ℓ; ℓ divides |F|, so ℓ ≥ q, and ℓ divides |Aut P| = r<sup>a−1</sup>(r − 1) with ℓ ≠ r, so ℓ ∣ r − 1 and again r ≥ 2q + 1. Then u = u(r, a) ≤ u(r, 1), because the ratio u(r, a)/u(r, a + 1) = (r<sup>2a+3</sup> + 1)/(r<sup>2a+2</sup> + r) exceeds 1 — the difference of numerator and denominator is (r − 1)(r<sup>2a+2</sup> − 1) \> 0 — and u(r, 1) ≤ u₀ by the monotonicity displayed above. For z, factor the ratio over the primes ℓ ∣ s as in Section 3: at least one prime drops in the proper divisor d of s, and the factor at a prime ℓ with exponent b in s is at most R(ℓ, b), which decreases in b. At ℓ = q the exponent is at least 2, since q<sup>2</sup> ∣ s, so the factor is at most R(q, 2) = z₀. At a prime ℓ \> q the exponent is at least 1, so the factor is at most R(ℓ, 1) = 1/(ℓ<sup>2</sup> − ℓ + 1) ≤ 1/((q + 2)<sup>2</sup> − (q + 2) + 1), and this is smaller than z₀ because

z₀ − 1/((q + 2)<sup>2</sup> − (q + 2) + 1) = (3q<sup>3</sup> + q + 2)/(q<sup>6</sup> + 2q<sup>5</sup> + q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> + 3) \> 0.

Hence z ≤ z₀, with equality only if the q-factor alone drops, attaining R(q, 2). Finally c ≤ 1 by (T3). The combination (1 − u)z + uc increases in z and in c (the coefficients 1 − u and u are positive), so it is at most (1 − u)z₀ + u; and this increases in u because z₀ \< 1, so it is at most (1 − u₀)z₀ + u₀ = B(q). This is (H3).

With (H1)–(H3) in place, the argument of Section 3 gives ψ′(G) ≤ B(q): no counterexample exists.

For the equality case, induct on n as in Section 4, running the same argument with the weak inequality ψ′(G) ≥ B(q) in place of the strict one. The exceptional case of (T4) is impossible because the chain of (H2) is strict at its second step. In case (4a), Z = F gives G = P × F with ψ′(G) = ψ′(F), and F is odd, non-nilpotent (since G = P × F is not and P is a prime-power group), has smallest prime divisor q, satisfies q<sup>2</sup> ∣ |F| and has smaller order than G; by induction F ≅ (C<sub>2q+1</sub> ⋊ C<sub>q²</sub>) × C<sub>m′</sub> with (m′, q(2q + 1)) = 1. Since 2q + 1 divides |F| and (|F|, r) = 1, we have r ≠ 2q + 1, and r ≠ q as before; so P ≅ C<sub>r<sup>a</sup></sub> is cyclic of order prime to q(2q + 1), central, and G = P × F ≅ (C<sub>2q+1</sub> ⋊ C<sub>q²</sub>) × C<sub>m</sub> with m = m′r<sup>a</sup> and (m, q(2q + 1)) = 1. In case (4b), ψ′(G) = (1 − u)z + uc = B(q) with u ≤ u₀, z ≤ z₀ and c ≤ 1. The expression increases strictly in z and in c, and at the boundary values it increases strictly in u because z₀ \< 1; so equality forces u = u₀, z = z₀ and c = 1. Since u decreases strictly in r and in a, u = u₀ forces r = 2q + 1 and a = 1, that is |P| = 2q + 1. By (T3), c = 1 forces F cyclic. In the factorisation of z, every factor is at most 1 and strictly below 1 when its prime drops, R is strictly decreasing in b, and every ℓ \> q factor is strictly below z₀; so z = z₀ forces the q-factor alone to drop, with exponent exactly 2 and exactly one step down: q<sup>2</sup> ∥ s and [s : d] = q, hence [F : Z] = q and q<sup>2</sup> ∥ |F|. Write |F| = q<sup>2</sup>m′ with (m′, q) = 1; then F ≅ C<sub>q²</sub> × C<sub>m′</sub>, and m′ is prime to 2q + 1 because P is the Sylow (2q + 1)-subgroup of G. The factor C<sub>m′</sub> lies in Z, so it centralises P, while the C<sub>q²</sub> factor acts on P ≅ C<sub>2q+1</sub> with kernel of order q. Now Aut C<sub>2q+1</sub> ≅ (ℤ/(2q + 1)ℤ)<sup>×</sup> is cyclic of order 2q, so it has a unique subgroup of order q: the image of the action is the same subgroup for every such configuration. Two epimorphisms C<sub>q²</sub> → C<sub>q</sub> send the generator to generators of C<sub>q</sub> differing by a unit modulo q, every unit modulo q lifts to a unit modulo q<sup>2</sup>, and exponentiating the generator of C<sub>q²</sub> by the lift is an automorphism of C<sub>q²</sub> carrying one epimorphism to the other. Hence all the resulting semidirect products are isomorphic, and G ≅ (C<sub>2q+1</sub> ⋊ C<sub>q²</sub>) × C<sub>m</sub> with (m, q(2q + 1)) = 1.

Conversely every such group attains B(q), since the coprime factor multiplies both ψ(G) and ψ(n) by ψ(C<sub>m</sub>). ∎

Theorem 1 and Theorem 3 are the case q = 3. The Sophie Germain primes below 100 are 3, 5, 11, 23, 29, 41, 53, 83 and 89.

For other q, B(q) need not be the maximum. Take a prime ℓ > q, a prime p′ ≡ 1 (mod ℓ), and the group (C<sub>p′</sub> ⋊ C<sub>ℓ</sub>) × C<sub>q²</sub> with faithful action. It satisfies the hypotheses for q, and its value of ψ′ is (1 − u′)/(ℓ<sup>2</sup> − ℓ + 1) + u′ with u′ = p′/(p′<sup>2</sup> − p′ + 1). For q = 17, the choice ℓ = 23, p′ = 47 gives 25945/1096641 ≈ 0.0237, while B(17) ≈ 0.0132. Among groups of these two shapes, B(q) is the largest value for q = 3, 5, 7, 11, 13, 23, 29, 41 and 53, and is beaten for q = 17, 19, 31, 37, 43, 47 and every prime from 59 to 79. None of the primes where it is beaten is a Sophie Germain prime, in line with Theorem 5. The winning ℓ is typically itself a Sophie Germain prime, because that makes p′ = 2ℓ + 1 as small as possible.

### 5.2 Small primes

For q = 7 and 13 the proof of Theorem 5 fails at Step 1: with c = B(q), the averaging argument only gives a cyclic subgroup of index less than 4r, not 2r. The extra case this allows is handled by the following lemma.

**Lemma 6.** *Let G have odd order, let r be the largest prime divisor of \|G\|, let q ≥ 5 be the smallest, and let P be a Sylow r-subgroup with N<sub>G</sub>(P) ≤ C<sub>G</sub>(P) and exactly 2r + 1 conjugates. Then ψ′(G) ≤ 1/(r<sup>2</sup> − r + 1) + (q + 1)<sup>2</sup>/q<sup>4</sup>.*

*Proof.* Since P ≤ N<sub>G</sub>(P) ≤ C<sub>G</sub>(P), every element of P centralises P, so P is abelian, and Burnside's normal complement theorem applies: G = M ⋊ P with M normal of order s prime to r, and M, being the normal Hall r′-subgroup, contains every r′-element of G.

Every element g ∈ G decomposes uniquely as g = yz with y an r-element, z an r′-element and yz = zy — the coprime decomposition inside ⟨g⟩ — and then z ∈ M centralises y, while o(g) = o(y)o(z). Conversely every pair (y, z) with y an r-element and z ∈ C<sub>M</sub>(y) arises in this way. Hence, summing over r-elements y of G,

ψ(G) = Σ<sub>y</sub> o(y) ψ(C<sub>M</sub>(y)). (†)

Write Z<sub>r</sub> for the group of central r-elements, the Sylow r-subgroup Z(G) ∩ P of the centre, with |Z<sub>r</sub>| = r<sup>e</sup>. A central r-element y lies in every Sylow r-subgroup and has C<sub>M</sub>(y) = M, so the central terms of (†) contribute exactly ψ(Z<sub>r</sub>)ψ(M).

For a noncentral r-element y we pin down the index [M : C<sub>M</sub>(y)] exactly. First, [M : C<sub>M</sub>(P)] equals the number of conjugates of P, namely 2r + 1: the conjugates of P are already conjugate under M — since G = MP, any g with P<sup>g</sup> = Q factors as g = mx with x ∈ P normalising P — so M acts transitively on the 2r + 1 Sylow r-subgroups, and the stabiliser of P is the subgroup of elements of M normalising, hence centralising, P. Second, since the Sylow subgroups are conjugate under M and the centraliser index is constant on conjugacy classes, we may assume y ∈ P; then ⟨y⟩ ≤ P gives C<sub>M</sub>(y) ⊇ C<sub>M</sub>(P), so the index is at most 2r + 1. Third, the index is congruent to 1 modulo r: the r-group ⟨y⟩ acts on the r′-group M by conjugation, its non-fixed orbits have size divisible by r, and its fixed points form C<sub>M</sub>(y), so |M| ≡ |C<sub>M</sub>(y)| (mod r); writing |M| = |C<sub>M</sub>(y)|·[M : C<sub>M</sub>(y)] and cancelling the coprime factor |C<sub>M</sub>(y)| gives the congruence. Fourth, the index is odd (it divides the odd number |M|), and it is not 1, for otherwise C<sub>M</sub>(y) = M, so y would centralise both M and the abelian P, hence G = MP. The integers below 2r + 1 congruent to 1 modulo r are 1, r + 1 and 2r + 1; the first two are excluded and r + 1 is even, so the index is exactly 2r + 1. Consequently |C<sub>M</sub>(y)| = s/(2r + 1), and (T3) gives ψ(C<sub>M</sub>(y)) ≤ ψ(s/(2r + 1)). Counting the orders of all r-elements over the 2r + 1 Sylow subgroups — overcounting those lying in several, which is legitimate in an upper bound — the sum of o(y) over the r-elements of one Sylow P<sub>i</sub> is ψ(P<sub>i</sub>) ≤ ψ(r<sup>a</sup>) by (T3), so the noncentral terms of (†) contribute at most

(2r + 1) · ψ(r<sup>a</sup>) · ψ(s/(2r + 1)).

Now divide by ψ(n) = ψ(r<sup>a</sup>)ψ(s) — coprimality — and estimate the two terms. For the central term, (T3) gives ψ(M) ≤ ψ(s) and ψ(Z<sub>r</sub>) ≤ ψ(r<sup>e</sup>), so the term is at most ψ(r<sup>e</sup>)/ψ(r<sup>a</sup>). Here e \< a, for e = a would mean P ⊆ Z(G), whence P ⊴ G, against the 2r + 1 conjugates. Therefore the ratio is at most ψ(r<sup>a−1</sup>)/ψ(r<sup>a</sup>) = R(r, a), which decreases in a, and at a = 1 it is exactly 1/(r<sup>2</sup> − r + 1): the central term is at most 1/(r<sup>2</sup> − r + 1). For the noncentral term the factor ψ(r<sup>a</sup>) cancels, leaving, with t = 2r + 1, the quantity t·ψ(s/t)/ψ(s). Factor it exactly over the primes ℓ dividing t — multiplicativity of ψ over coprime cyclic orders gives the identity

t·ψ(s/t)/ψ(s) = Π<sub>ℓ ∣ t</sub> ℓ<sup>j</sup> · ψ(ℓ<sup>b−j</sup>)/ψ(ℓ<sup>b</sup>),   j = v<sub>ℓ</sub>(t), b = v<sub>ℓ</sub>(s),

the product running over the distinct prime divisors ℓ of t. Each prime factor is bounded by the weighted drop

ℓ<sup>j</sup> · ψ(ℓ<sup>b−j</sup>)/ψ(ℓ<sup>b</sup>) ≤ (ℓ + 1)/ℓ<sup>j+1</sup>,

because substituting ψ(ℓ<sup>m</sup>) = (ℓ<sup>2m+1</sup> + 1)/(ℓ + 1) and cross-multiplying reduces the inequality to ℓ<sup>2b+1</sup> − ℓ<sup>2j+1</sup> + ℓ + 1 \> 0, which holds term by term since j ≤ b. The right side decreases in j trivially, and in ℓ because (ℓ + 1)/ℓ<sup>j+1</sup> = 1/ℓ<sup>j</sup> + 1/ℓ<sup>j+1</sup> decreases term by term; since the prime divisors of t, dividing s, are at least q, each factor is therefore at most (q + 1)/q<sup>2</sup>. Now t is not prime — a prime 2r + 1 \> r dividing |G| would contradict the maximality of r — and t is composite in one of two ways. Either t has two distinct prime divisors, whose two factors already contribute at most ((q + 1)/q<sup>2</sup>)<sup>2</sup> = (q + 1)<sup>2</sup>/q<sup>4</sup>, with every further factor below 1 only helping; or t = ℓ<sup>j</sup> is a power of a single prime with j ≥ 2, and then the single factor is at most

(ℓ + 1)/ℓ<sup>3</sup> = 1/ℓ<sup>2</sup> + 1/ℓ<sup>3</sup> ≤ 1/q<sup>2</sup> + 1/q<sup>3</sup> \< 1/q<sup>2</sup> + 2/q<sup>3</sup> + 1/q<sup>4</sup> = (q + 1)<sup>2</sup>/q<sup>4</sup>,

the middle inequality being term-by-term. Either way the product is at most (q + 1)<sup>2</sup>/q<sup>4</sup>.

Adding the two terms,

ψ′(G) ≤ 1/(r<sup>2</sup> − r + 1) + (q + 1)<sup>2</sup>/q<sup>4</sup>. ∎

If [G : ⟨x⟩] < 4r and q ≥ 5, then either [G : ⟨x⟩] = r, or the Sylow r-subgroup is cyclic and normal, or it is cyclic with 2r + 1 conjugates and normaliser ⟨x⟩. In the last case Lemma 6 applies. The rest of the proof is unchanged, with finite checks in place of the general inequalities of Theorem 5.

**Theorem 7.** *Let q = 7 or 13, and let p = 29 or 53 respectively. If G is a non-nilpotent group of odd order with smallest prime divisor q and q<sup>2</sup> ∣ \|G\|, then ψ′(G) ≤ B(q), with equality if and only if G ≅ (C<sub>p</sub> ⋊ C<sub>q²</sub>) × C<sub>m</sub>, where the action has kernel of order q and (m, pq) = 1. Here B(7) = 31547/569371 and B(13) = 610047/24372799.*

For q = 17 the same method, combined with an equality analysis for the second shape, gives ψ′(G) ≤ 25945/1096641, with equality exactly for (C<sub>47</sub> ⋊ C<sub>23</sub>) × C<sub>m</sub>, where C<sub>23</sub> acts faithfully and (m, 23 · 47) = 1. This is the first case in which the extremal group is not of the form in Theorem 5. It is also a special case of the next theorem.

### 5.3 General q

For an odd prime q let c(q) be the largest value of ψ′ over the groups C<sub>p</sub> ⋊ C<sub>q²</sub> (p prime, p ≡ 1 mod q, kernel of order q) and (C<sub>p′</sub> ⋊ C<sub>ℓ</sub>) × C<sub>q²</sub> (ℓ, p′ prime, q < ℓ, p′ ≡ 1 mod ℓ, faithful action). The maximum exists, because the values of the second family tend to 0 as ℓ grows, and for fixed q or ℓ the smallest admissible prime gives the largest value. Put T(q) = (q + 3)/(4q(q + 2)).

The two families are displayed in the table. In both rows u abbreviates the cyclic estimate u(r, 1) = r/(r<sup>2</sup> − r + 1) at the relevant prime r, and z<sub>0</sub> = ψ(q)/ψ(q<sup>2</sup>).

| family | group | conditions | value of ψ′ |
|---|---|---|---|
| first | C<sub>p</sub> ⋊ C<sub>q²</sub>, kernel of order q | p prime, q ∣ p − 1 | (1 − u)z<sub>0</sub> + u at r = p |
| second | (C<sub>p′</sub> ⋊ C<sub>ℓ</sub>) × C<sub>q²</sub>, faithful action | ℓ, p′ prime, q \< ℓ, ℓ ∣ p′ − 1 | (1 − u)/(ℓ<sup>2</sup> − ℓ + 1) + u at r = p′ |

Put τ(q) = (1 + (q + 1)<sup>2</sup>/(2q<sup>3</sup>))/(q<sup>2</sup> + 3q + 3) + (q + 1)<sup>2</sup>/q<sup>4</sup>, which is about 2/q<sup>2</sup>.

Two changes to the proof of Theorem 1 make it work in this generality. First, Step 1 only needs a cyclic subgroup ⟨x⟩ of index below qr, which (T1) provides as soon as c(q) > (q + 3)/(q<sup>2</sup>(q + 2)). If r divides the index, the cofactor is less than q and has no prime factor below q, so the index is r and (T4) applies. Otherwise the Sylow r-subgroup P is cyclic, its number of conjugates n<sub>r</sub> divides the index, and [N<sub>G</sub>(P) : C<sub>G</sub>(P)] ≤ [N<sub>G</sub>(P) : ⟨x⟩] < q, so N<sub>G</sub>(P) ≤ C<sub>G</sub>(P). Second, Lemma 6 extends to any number of conjugates.

**Lemma 6′.** *Under the hypotheses of Lemma 6, but with P cyclic and n<sub>r</sub> > 1 arbitrary, ψ′(G) ≤ R(r, a)(1 + (n<sub>r</sub>/(2r + 1))(q + 1)<sup>2</sup>/q<sup>4</sup>) + (q + 1)<sup>2</sup>/q<sup>4</sup>, where \|P\| = r<sup>a</sup>. In particular ψ′(G) ≤ τ(q) when n<sub>r</sub> < qr.*

*Proof.* The set-up is exactly as in Lemma 6, whose proof we use verbatim through the decomposition

ψ(G) = Σ<sub>y</sub> o(y) ψ(C<sub>M</sub>(y)), (†)

the sum over r-elements y of G, with M the normal Hall r′-subgroup of order s. The central r-elements again contribute at most ψ(Z<sub>r</sub>)ψ(M), with Z<sub>r</sub> = Z(G) ∩ P of order r<sup>e</sup>, e \< a. For each noncentral r-element y the index t<sub>y</sub> = [M : C<sub>M</sub>(y)] is congruent to 1 modulo r, odd, and not 1, by the fixed-point congruence and parity arguments of Lemma 6 — the only difference being that no upper bound is available now. Hence t<sub>y</sub> ≥ 2r + 1, the values r + 1 and 1 being excluded, and t<sub>y</sub> is composite: a prime t<sub>y</sub> ≡ 1 (mod r) is at least 2r + 1 \> r, yet t<sub>y</sub> divides s, whose prime divisors are at most r. Consequently the factorisation argument of Lemma 6 applies to every composite divisor t of s whose prime factors are at least q:

t·ψ(s/t)/ψ(s) ≤ (q + 1)<sup>2</sup>/q<sup>4</sup>, (1)

with the identical proof — the exact prime-factorisation identity, the weighted drop reducing to ℓ<sup>2b+1</sup> − ℓ<sup>2j+1</sup> + ℓ + 1 \> 0, and the two composite cases. Since t<sub>y</sub> ≥ 2r + 1, every noncentral r-element y therefore satisfies

ψ(C<sub>M</sub>(y)) ≤ ψ(s/t<sub>y</sub>) = (t<sub>y</sub>·ψ(s/t<sub>y</sub>)/ψ(s))·ψ(s)/t<sub>y</sub> ≤ ((q + 1)<sup>2</sup>/q<sup>4</sup>)·ψ(s)/(2r + 1). (2)

Now split the noncentral r-elements by order. An element y of order exactly r<sup>a</sup> lies in some Sylow r-subgroup P<sub>i</sub>, necessarily of order r<sup>a</sup>, so y generates P<sub>i</sub> and centralising y is centralising all of P<sub>i</sub>, whence C<sub>M</sub>(y) = C<sub>M</sub>(P<sub>i</sub>), of index exactly n<sub>r</sub> by the orbit–stabiliser argument of Lemma 6. In particular (1) applies with t = n<sub>r</sub>, which is composite by the same prime-divisor argument. The elements of order r<sup>a</sup> in one Sylow P<sub>i</sub> have order-sum at most ψ(P<sub>i</sub>) = ψ(r<sup>a</sup>), since P<sub>i</sub> is cyclic; counting over the n<sub>r</sub> Sylow subgroups, the full-order terms contribute at most

n<sub>r</sub> · ψ(r<sup>a</sup>) · ψ(s/n<sub>r</sub>). (3)

The remaining noncentral r-elements have order at most r<sup>a−1</sup>. In one Sylow P<sub>i</sub>, cyclic of order r<sup>a</sup> since P is, the elements of order at most r<sup>a−1</sup> are exactly the unique subgroup of order r<sup>a−1</sup> — this is where cyclicity enters — so their order-sum is exactly ψ(r<sup>a−1</sup>); counting over the Sylow subgroups and applying the uniform centraliser bound (2), the low-order terms contribute at most

n<sub>r</sub> · ψ(r<sup>a−1</sup>) · ((q + 1)<sup>2</sup>/q<sup>4</sup>) · ψ(s)/(2r + 1). (4)

The split is what gains the factor R(r, a) = ψ(r<sup>a−1</sup>)/ψ(r<sup>a</sup>) on the bulk of the elements: without it the order-sum of all noncentral elements of one Sylow is only bounded by ψ(r<sup>a</sup>), and the resulting estimate is too weak precisely by the missing ratio. Divide (†), bounded by the central term plus (3) plus (4), by ψ(n) = ψ(r<sup>a</sup>)ψ(s). The central term is at most R(r, a) exactly as in Lemma 6. The term (3) loses its factor ψ(r<sup>a</sup>) and is at most (q + 1)<sup>2</sup>/q<sup>4</sup> by (1) with t = n<sub>r</sub>. The term (4) contributes

(ψ(r<sup>a−1</sup>)/ψ(r<sup>a</sup>)) · (n<sub>r</sub>/(2r + 1)) · (q + 1)<sup>2</sup>/q<sup>4</sup> = R(r, a) · (n<sub>r</sub>/(2r + 1)) · (q + 1)<sup>2</sup>/q<sup>4</sup>.

Adding the three gives the first claim. For the second, since r \> q are odd primes, r ≥ q + 2, so R(r, a) ≤ R(r, 1) = 1/(r<sup>2</sup> − r + 1) ≤ 1/((q + 2)<sup>2</sup> − (q + 2) + 1) = 1/(q<sup>2</sup> + 3q + 3), the quadratic increasing in r; and n<sub>r</sub> \< qr gives n<sub>r</sub>/(2r + 1) \< qr/(2r + 1) \< q/2, hence (n<sub>r</sub>/(2r + 1))·(q + 1)<sup>2</sup>/q<sup>4</sup> \< (q + 1)<sup>2</sup>/(2q<sup>3</sup>). Substituting,

ψ′(G) ≤ (1 + (q + 1)<sup>2</sup>/(2q<sup>3</sup>))/(q<sup>2</sup> + 3q + 3) + (q + 1)<sup>2</sup>/q<sup>4</sup> = τ(q). ∎

The regime of Lemma 6′ is in fact far more rigid than the worst-case substitution suggests: the arithmetic of the coprime action forces the index n<sub>r</sub> to be large and, through it, forces r itself to be large. This is the content of the next lemma, which is ordinary mathematics and is not yet machine-checked (see Section 6).

**Lemma 6″.** *Under the hypotheses of Lemma 6′, suppose n<sub>r</sub> \< qr. Then every prime factor ℓ of n<sub>r</sub> has multiplicative order at least 3 modulo r; consequently n<sub>r</sub> ≥ q<sup>3</sup> and r \> q<sup>2</sup>, and*

ψ′(G) ≤ (1 + (q + 1)<sup>2</sup>/(2q<sup>3</sup>))/(q<sup>4</sup> + q<sup>2</sup> + 1) + (q + 1)<sup>2</sup>/q<sup>4</sup> =: τ<sub>2</sub>(q) \< τ(q).

*Proof.* The key step is an obstruction for coprime automorphisms, in integer form: **if M is a finite group of order coprime to a prime r, φ is an automorphism of M of r-power order, and a prime ℓ divides t = [M : C<sub>M</sub>(φ)], then t ≥ ℓ<sup>m</sup>, where m is the multiplicative order of ℓ modulo r.** For the proof, the number of Sylow ℓ-subgroups of M divides \|M\| and is therefore coprime to r; conjugation by φ permutes them in orbits of r-power size, so some orbit is a singleton — a φ-invariant Sylow ℓ-subgroup M<sub>ℓ</sub>. If φ centralised M<sub>ℓ</sub> then M<sub>ℓ</sub> ≤ C<sub>M</sub>(φ), the ℓ-parts of \|M\| and \|C<sub>M</sub>(φ)\| would agree, and ℓ would not divide t; so the restriction of φ to M<sub>ℓ</sub> has exact order r<sup>b′</sup> for some b′ ≥ 1. Write V = M<sub>ℓ</sub>/Φ(M<sub>ℓ</sub>) ≅ F<sub>ℓ</sub><sup>d</sup>, where Φ(M<sub>ℓ</sub>) is the Frattini subgroup. By Burnside's theorem on coprime automorphisms \[13\], an automorphism of order coprime to ℓ inducing the identity on V is the identity, so the automorphism induced on V still has exact order r<sup>b′</sup>. Fixed points lift through the quotient: a coset of Φ(M<sub>ℓ</sub>) fixed by φ is a φ-invariant set of size \|Φ(M<sub>ℓ</sub>)\|, coprime to r, so its decomposition into orbits of r-power size contains a fixed point; hence the fixed subgroup of the induced action on V is exactly the image of C<sub>M<sub>ℓ</sub></sub>(φ), and [V : C<sub>V</sub>] ≤ [M<sub>ℓ</sub> : C<sub>M<sub>ℓ</sub></sub>(φ)]. Since r<sup>b′</sup> is coprime to ℓ, Maschke's theorem makes V completely reducible for the cyclic group generated by the induced automorphism; the irreducible constituents on which the generator acts with exact order r<sup>b′</sup> correspond to primitive r<sup>b′</sup>-th roots of unity, whose minimal polynomials over F<sub>ℓ</sub> have degree ord<sub>r<sup>b′</sup></sub>(ℓ), the multiplicative order of ℓ modulo r<sup>b′</sup>. The order of the generator on V is the largest of its orders on the constituents, so at least one constituent has exact order r<sup>b′</sup>, and the moved part has order at least ℓ<sup>ord<sub>r<sup>b′</sup></sub>(ℓ)</sup>. Since ℓ<sup>k</sup> ≡ 1 (mod r<sup>b′</sup>) implies ℓ<sup>k</sup> ≡ 1 (mod r), the order modulo r<sup>b′</sup> is a multiple of the order modulo r, so [M<sub>ℓ</sub> : C<sub>M<sub>ℓ</sub></sub>(φ)] ≥ ℓ<sup>m</sup>. Finally M<sub>ℓ</sub>·C<sub>M</sub>(φ) is a subset of M of size \|M<sub>ℓ</sub>\|·\|C<sub>M</sub>(φ)\|/\|M<sub>ℓ</sub> ∩ C<sub>M</sub>(φ)\|, and M<sub>ℓ</sub> ∩ C<sub>M</sub>(φ) = C<sub>M<sub>ℓ</sub></sub>(φ) exactly, so

t = \|M\|/\|C<sub>M</sub>(φ)\| ≥ \|M<sub>ℓ</sub>·C<sub>M</sub>(φ)\|/\|C<sub>M</sub>(φ)\| = [M<sub>ℓ</sub> : C<sub>M<sub>ℓ</sub></sub>(φ)] ≥ ℓ<sup>m</sup>,

proving the key step. Now fix an element y of order r<sup>a</sup> as in the proof of Lemma 6′; conjugation by y restricts to an automorphism of M of r-power order whose centraliser in M has index exactly n<sub>r</sub>. A prime factor ℓ of n<sub>r</sub> divides s, so q ≤ ℓ \< r. The order of ℓ modulo r is not 1, since 1 \< ℓ \< r. It is not 2 either: that would make r divide (ℓ − 1)(ℓ + 1); the first factor is positive and smaller than r, and divisibility of the second forces ℓ + 1 = r, impossible for two odd primes. Hence the order is at least 3, and the key step gives n<sub>r</sub> ≥ ℓ<sup>3</sup> ≥ q<sup>3</sup>. Since n<sub>r</sub> \< qr, it follows that qr \> q<sup>3</sup>, that is r \> q<sup>2</sup>. For the last claim, r \> q<sup>2</sup> gives r ≥ q<sup>2</sup> + 1 and r<sup>2</sup> − r + 1 ≥ q<sup>4</sup> + q<sup>2</sup> + 1, the quadratic increasing; the substitution of the proof of Lemma 6′ now gives the displayed bound, and the comparison with τ(q) is term-by-term — the denominator q<sup>4</sup> + q<sup>2</sup> + 1 exceeds q<sup>2</sup> + 3q + 3 in the first summand and the second summand is unchanged. ∎

**Theorem 8.** *Let q ≥ 5 be a prime with c(q) > τ(q), and let G be a non-nilpotent group of odd order with smallest prime divisor q and q<sup>2</sup> ∣ \|G\|. Then ψ′(G) ≤ c(q). Equality holds if and only if either G ≅ (C<sub>p</sub> ⋊ C<sub>q²</sub>) × C<sub>m</sub> with (m, pq) = 1, or G ≅ (C<sub>p′</sub> ⋊ C<sub>ℓ</sub>) × C<sub>m</sub> with (m, ℓp′) = 1, where in each case the corresponding group of the two families has ψ′ = c(q).*

In the second case q<sup>2</sup> divides m, but the power of q in m is not restricted further.

*Proof.* Put c = c(q) and run the argument of Sections 3 and 4 with 3 replaced by q and the target constant replaced by c, in the parametric form displayed in the proof of Theorem 5, with the modified Step 1 of the preceding paragraph. The numerical input for Step 1 is the strict inequality c \> (q + 3)/(q<sup>2</sup>(q + 2)), which the hypothesis c \> τ(q) supplies because

τ(q) − (q + 3)/(q<sup>2</sup>(q + 2)) = (2q<sup>5</sup> + 7q<sup>4</sup> + 20q<sup>3</sup> + 45q<sup>2</sup> + 44q + 12)/(2q<sup>4</sup>(q<sup>2</sup> + 3q + 3)(q + 2)) \> 0,

numerator and denominator having all coefficients positive. The cyclic subgroup ⟨x⟩ of index below qr then exists by (T1). If r divides the index, the cofactor is less than q and has no prime factor below q, so the index is exactly r and (T4) applies; the proof then proceeds exactly as in the parametric argument, Steps 3 and 4 below. Otherwise the Sylow r-subgroup P is cyclic, its number of conjugates n<sub>r</sub> divides the index, so n<sub>r</sub> \< qr, and [N<sub>G</sub>(P) : C<sub>G</sub>(P)] ≤ [N<sub>G</sub>(P) : ⟨x⟩] \< q while every prime divisor of the index [N<sub>G</sub>(P) : C<sub>G</sub>(P)], dividing n, is at least q — so the index is 1 and N<sub>G</sub>(P) ≤ C<sub>G</sub>(P). If moreover P is not normal, Lemma 6′ applies, and since n<sub>r</sub> \< qr it gives ψ′(G) ≤ τ(q) \< c: no counterexample exists here. There remain the two cases of the parametric proof, in both of which P is a cyclic normal Sylow r-subgroup, G = P ⋊ F by Schur–Zassenhaus, and the numerical content is the pair of comparisons (H2), (H3) of the proof of Theorem 5 with c in place of B(q). The point is that both are now consequences of the maximality of c.

For (H2), the exceptional case of (T4), the chain of the proof of Theorem 5 reads ψ(H)/ψ(r<sup>α</sup>) ≤ f(r) \< u(r, 1), with some prime ℓ ≥ q dividing r − 1. If ℓ = q then r ≡ 1 (mod q), so the configuration C<sub>r</sub> ⋊ C<sub>q²</sub> is admissible in the first family, and its value exceeds u(r, 1):

qConfigValue(q, r) − u(r, 1) = (1 − u(r, 1))·(ψ(q)/ψ(q<sup>2</sup>)) \> 0.

If ℓ \> q then r ≡ 1 (mod ℓ), so the configuration (C<sub>r</sub> ⋊ C<sub>ℓ</sub>) × C<sub>q²</sub> is admissible in the second family — the coprime cyclic factor C<sub>q²</sub> multiplies both ψ and ψ(C<sub>n</sub>) by the same factor and does not change ψ′ — and its value exceeds u(r, 1):

sgConfigValue(ℓ, r) − u(r, 1) = (1 − u(r, 1))/(ℓ<sup>2</sup> − ℓ + 1) \> 0.

Either way the pair (ℓ, r) itself defines an admissible configuration whose value bounds u(r, 1) from above, so maximality of c gives u(r, 1) ≤ c, and the chain is strict at its second step: ψ′(G) \< c in the exceptional case. This is exactly the sense in which the condition follows from maximality: the quantity to be estimated is bounded by the value of a group of one of the two families, and c is the largest such value.

For (H3), case (4b), write u = u(r, a) and z = ψ(Z)/ψ(C<sub>s</sub>) as in Section 3, so ψ′(G) = (1 − u)z + uc′ with c′ ≤ 1, hence ψ′(G) ≤ (1 − u)z + u. Now the sharpening over the proof of Theorem 5: the dropping prime can be tied to the action. The quotient F/Z acts faithfully on P; for any prime ℓ dividing [F : Z] = s/d, an element of order ℓ in F/Z embeds in Aut P, so ℓ divides |Aut P| = r<sup>a−1</sup>(r − 1), and ℓ ≠ r since (r, |F|) = 1, whence ℓ ∣ r − 1. Choose such an ℓ dividing s/d — at least one prime divides s/d since d is a proper divisor — so the same prime controls both the drop of z and the congruence of r. The factorisation of z over the primes of s has every factor at most 1, with the ℓ-factor at most R(ℓ, b), decreasing in b. If ℓ = q then b ≥ 2 since q<sup>2</sup> ∣ s, so the factor is at most R(q, 2) = ψ(q)/ψ(q<sup>2</sup>) and z ≤ ψ(q)/ψ(q<sup>2</sup>). The corner expression (1 − u)z + u is a convex combination, increasing in z because 1 − u \> 0 and in u when z \< 1, and u ≤ u(r, 1) by the monotonicity in a displayed in the proof of Theorem 5; substituting both bounds,

ψ′(G) ≤ (1 − u(r, 1))·(ψ(q)/ψ(q<sup>2</sup>)) + u(r, 1) = qConfigValue(q, r) ≤ c,

the last inequality being maximality, since q ∣ r − 1 makes the configuration admissible. If instead ℓ \> q then b ≥ 1, the factor is at most R(ℓ, 1) = 1/(ℓ<sup>2</sup> − ℓ + 1), and z ≤ 1/(ℓ<sup>2</sup> − ℓ + 1). The same monotonicity gives

ψ′(G) ≤ (1 − u(r, 1))/(ℓ<sup>2</sup> − ℓ + 1) + u(r, 1) = sgConfigValue(ℓ, r) ≤ c,

since ℓ ∣ r − 1 makes the configuration admissible. In both cases ψ′(G) ≤ c, and the inequality chain of the proof is complete: no counterexample exists.

For the equality case, induct on n as in Section 4 with the weak inequality ψ′(G) ≥ c. The exceptional case is impossible because its chain is strict. In case (4a), F is a smaller group in the same scope — odd, non-nilpotent, smallest prime divisor q, q<sup>2</sup> ∣ |F| — and ψ′(F) = ψ′(G) = c, so by induction F is extremal, and P, cyclic of order prime to q and to the primes of the extremal configuration, is central: G = P × F has the stated form. In case (4b) equality forces equality at every step of the corner chains: u = u(r, 1) forces a = 1; c′ = 1 forces F cyclic by the equality case of (T3); and z attaining its bound forces the drop to occur at the single prime ℓ with the maximal exponent, with every other factor equal to 1. The two cases of the corner chain give the two families: if ℓ = q, then q<sup>2</sup> ∥ s and [F : Z] = q, so F ≅ C<sub>q²</sub> × C<sub>m′</sub> with the C<sub>q²</sub> factor acting on P ≅ C<sub>r</sub> with kernel of order q — the first family, the uniqueness of the action up to isomorphism following as in the proof of Theorem 5 — and if ℓ \> q, then ℓ ∥ s exactly, [F : Z] = ℓ, and F ≅ C<sub>ℓ</sub> × C<sub>m′</sub> with C<sub>ℓ</sub> acting faithfully on P ≅ C<sub>r</sub> — the second family, the coprime cyclic factors collecting into C<sub>m</sub>. In each case equality in the final step forces the configuration value itself to equal c, that is, the pair (ℓ, r) — or (q, r) — is a maximiser. Conversely every group of either family whose value is c attains the bound, since the coprime cyclic factor leaves ψ′ unchanged. ∎

**Remark.** Lemma 6″ sharpens the arithmetic input of Theorem 8. The comparison with τ(q) enters the proof only in the non-normal case of Lemma 6′ and, transitively, in supplying the input c \> (q + 3)/(q<sup>2</sup>(q + 2)) of Step 1. Since

τ<sub>2</sub>(q) − (q + 3)/(q<sup>2</sup>(q + 2)) = (2q<sup>6</sup> + 12q<sup>5</sup> + 11q<sup>4</sup> + 14q<sup>3</sup> + 11q<sup>2</sup> + 12q + 4)/(2q<sup>4</sup>(q + 2)(q<sup>2</sup> − q + 1)(q<sup>2</sup> + q + 1)) \> 0,

the numerator having all coefficients positive and q<sup>2</sup> − q + 1 = (q − 1)<sup>2</sup> + q \> 0, the identical proof gives the conclusion of Theorem 8 — the bound and the classification — under the weaker hypothesis c(q) \> τ<sub>2</sub>(q), with τ<sub>2</sub>(q) about 1/q<sup>2</sup> against τ(q) about 2/q<sup>2</sup>. Moreover, inspection of the substitution shows what the remaining slack is: with r \> q<sup>2</sup> the central term and the low-order term (4) contribute only O(q<sup>−4</sup>) and O(q<sup>−5</sup>), so the entire residual content of the non-normal case is the full-order estimate (1) applied with t = n<sub>r</sub> — a single term, constrained further by the arithmetic n<sub>r</sub> ≥ q<sup>3</sup>. What the witness conditions of Section 5.4 must beat is therefore one explicit estimate rather than the aggregate τ(q). Neither Lemma 6″ nor this relaxation is yet machine-checked; the formal verification of Section 6 covers Theorem 8 in the stronger-input form stated above.

### 5.4 The arithmetic input

**Theorem 9.** *Let q ≥ 5 be prime. Then c(q) > τ(q) holds in each of the following cases:*

(IC) *the least prime p ≡ 1 (mod q) satisfies p ≤ (q − 1)<sup>2</sup>;*

(NT) *q ≥ 11, and 2q + 1 is prime, or 4q + 1 is prime, or some prime ℓ with q < ℓ < 2q has 2ℓ + 1 prime, or q + 2 and 4q + 9 are both prime.*

*Proof.* For (IC), write the least prime p ≡ 1 (mod q) as p = mq + 1; since p and q are odd, m is even, so p = 2kq + 1. Then

p ≤ (q − 1)<sup>2</sup> ⟺ 2kq + 1 ≤ q<sup>2</sup> − 2q + 1 ⟺ 2k ≤ q − 2 ⟺ q ≥ 2k + 2.

The configuration C<sub>2kq+1</sub> ⋊ C<sub>q²</sub> is admissible in the first family, so c(q) is at least its value qConfigValue(q, 2kq + 1), and it suffices to show that this value exceeds τ(q). Writing the difference qConfigValue(q, 2kq + 1) − τ(q) as a single fraction, its denominator is positive and its numerator is

N(q, k) = 4kq<sup>11</sup> + 8kq<sup>10</sup> − 8k<sup>2</sup>q<sup>10</sup> − 4kq<sup>9</sup> − 12k<sup>2</sup>q<sup>9</sup> + 2q<sup>10</sup> − 18kq<sup>8</sup> − 52k<sup>2</sup>q<sup>8</sup> + 4q<sup>9</sup> − 26kq<sup>7</sup> − 16k<sup>2</sup>q<sup>7</sup> − 2q<sup>8</sup> − 8kq<sup>6</sup> + 16k<sup>2</sup>q<sup>6</sup> − 9q<sup>7</sup> + 8kq<sup>5</sup> − 8k<sup>2</sup>q<sup>5</sup> − 13q<sup>6</sup> − 4kq<sup>4</sup> − 36k<sup>2</sup>q<sup>4</sup> − 4q<sup>5</sup> − 18kq<sup>3</sup> − 52k<sup>2</sup>q<sup>3</sup> + 4q<sup>4</sup> − 26kq<sup>2</sup> − 24k<sup>2</sup>q<sup>2</sup> − 2q<sup>3</sup> − 12kq − 9q<sup>2</sup> − 13q − 6,

which has mixed signs, as it must — the inequality fails without the size constraint. Substituting k = t + 1 and then q = 2k + 2 + s = 2t + 4 + s, so that s, t ≥ 0 exactly encode q ≥ 2k + 2 and k ≥ 1, the numerator becomes a polynomial in s and t of total degree 12 whose 89 coefficients are all positive, the smallest being 4 — a finite computation checked by exact rational computer algebra. Hence N(q, k) \> 0 whenever q ≥ 2k + 2, that is, under (IC), and c(q) ≥ qConfigValue(q, 2kq + 1) \> τ(q).

For (NT), first compare the two thresholds. Writing T(q) − τ(q) as a single fraction, the numerator is q<sup>6</sup> − 2q<sup>5</sup> − 26q<sup>4</sup> − 79q<sup>3</sup> − 126q<sup>2</sup> − 88q − 24, and substituting q = s + 8 gives

s<sup>6</sup> + 46s<sup>5</sup> + 854s<sup>4</sup> + 8049s<sup>3</sup> + 39194s<sup>2</sup> + 85128s + 40872,

all of whose coefficients are positive, so T(q) \> τ(q) for q ≥ 8, hence for the primes q ≥ 11 at issue. It remains to produce, under each alternative of (NT), an admissible configuration whose value exceeds T(q).

(i) If 2q + 1 is prime, the first-family configuration C<sub>2q+1</sub> ⋊ C<sub>q²</sub> has value B(q). Writing B(q) − T(q) as a single fraction and substituting q = s + 11, the numerator becomes

4s<sup>7</sup> + 326s<sup>6</sup> + 11367s<sup>5</sup> + 219817s<sup>4</sup> + 2546292s<sup>3</sup> + 17669060s<sup>2</sup> + 68011849s + 112034546,

all positive, so B(q) \> T(q) for q ≥ 11.

(ii) If 4q + 1 is prime, the first-family configuration C<sub>4q+1</sub> ⋊ C<sub>q²</sub> is admissible since q ∣ 4q, and the same computation for qConfigValue(q, 4q + 1) − T(q) with q = s + 11 gives the numerator

48s<sup>6</sup> + 3243s<sup>5</sup> + 91167s<sup>4</sup> + 1365220s<sup>3</sup> + 11487814s<sup>2</sup> + 51509027s + 96159038,

all positive, so the value exceeds T(q) for q ≥ 11.

(iii) If q \< ℓ \< 2q with 2ℓ + 1 prime, the second-family configuration (C<sub>2ℓ+1</sub> ⋊ C<sub>ℓ</sub>) × C<sub>q²</sub> is admissible. Its value v(ℓ) = sgConfigValue(ℓ, 2ℓ + 1) decreases in ℓ: writing v(ℓ) − v(ℓ + 2) as a single fraction, the numerator is

16ℓ<sup>6</sup> + 144ℓ<sup>5</sup> + 432ℓ<sup>4</sup> + 528ℓ<sup>3</sup> + 248ℓ<sup>2</sup> + 112ℓ + 32,

all of whose coefficients are positive. Hence v(ℓ) \> v(2q), regarding ℓ and q as real variables for the comparison, and the endpoint value v(2q) = sgConfigValue(2q, 4q + 1) already exceeds T(q): writing the difference as a single fraction and substituting q = s + 5, the numerator is

140s<sup>3</sup> + 2082s<sup>2</sup> + 10321s + 17052,

all positive. So v(ℓ) \> T(q) for q \< ℓ \< 2q and every q ≥ 5.

(iv) If q + 2 and 4q + 9 are both prime, take ℓ = q + 2 and p′ = 4q + 9: then p′ − 1 = 4q + 8 = 4ℓ, so the second-family configuration (C<sub>4q+9</sub> ⋊ C<sub>q+2</sub>) × C<sub>q²</sub> is admissible, and writing sgConfigValue(q + 2, 4q + 9) − T(q) as a single fraction with q = s + 5 gives the numerator

16s<sup>4</sup> + 355s<sup>3</sup> + 2715s<sup>2</sup> + 7765s + 4668,

all positive. In each alternative some admissible configuration has value exceeding T(q) \> τ(q), so c(q) \> τ(q). ∎

With the original Step 1′ (index below 4r) the method needed c(q) > T(q), and for q ≥ 11 that is equivalent to (NT). The weaker Step 1 above replaces this by (IC), which involves no Sophie Germain primes.

The condition (IC) uses only the first family, and it is sharp for that family: C<sub>p</sub> ⋊ C<sub>q²</sub> exceeds τ(q) only when p is below a crossover of size q<sup>2</sup>(1 + O(1/q)), so (IC) has no room for a logarithmic factor. The second family allows a weaker condition, because any prime ℓ > q is admissible there, with no relation to q.

**Proposition 9′.** *Let q ≥ 13 be prime. Suppose there are primes ℓ and p with q < ℓ, ℓ ∣ p − 1 and 2p ≤ q<sup>2</sup>. Then c(q) \> τ(q).*

*Proof.* Since ℓ ∣ p − 1, the group (C<sub>p</sub> ⋊ C<sub>ℓ</sub>) × C<sub>q²</sub> with C<sub>ℓ</sub> acting faithfully belongs to the second family, and p \> ℓ \> q. So c(q) is at least its value (1 − u)/(ℓ<sup>2</sup> − ℓ + 1) + u, where u = u(p, 1) = p/(p<sup>2</sup> − p + 1). Exactly, since 1 − u = (p − 1)<sup>2</sup>/(p<sup>2</sup> − p + 1),

value − u = (1 − u)/(ℓ<sup>2</sup> − ℓ + 1) = (p − 1)<sup>2</sup>/((ℓ<sup>2</sup> − ℓ + 1)(p<sup>2</sup> − p + 1)) \> 0 and u − 1/p = (p − 1)/(p(p<sup>2</sup> − p + 1)) \> 0,

so the value exceeds 1/p ≥ 2/q<sup>2</sup>. Finally, as a single fraction,

2/q<sup>2</sup> − τ(q) = (q<sup>3</sup> − 10q<sup>2</sup> − 19q − 6)/(2q<sup>4</sup>(q<sup>2</sup> + 3q + 3)),

and substituting q = s + 13 turns the numerator into s<sup>3</sup> + 29s<sup>2</sup> + 228s + 254, which has positive coefficients. Hence c(q) \> 2/q<sup>2</sup> \> τ(q). ∎

The condition q ≥ 13 is needed for the constant 2: τ(q)q<sup>2</sup> decreases to 2 and exceeds 2 at q = 11 (it is 2.0025…). With the constant 3 in place of 2 the argument works for every q ≥ 5, since 3/q<sup>2</sup> − τ(q) has numerator 2q<sup>4</sup> + 7q<sup>3</sup> − 4q<sup>2</sup> − 19q − 6 over 2q<sup>4</sup>(q<sup>2</sup> + 3q + 3), which becomes 2s<sup>4</sup> + 47s<sup>3</sup> + 401s<sup>2</sup> + 1466s + 1924 at q = s + 5.

A computer search shows that (IC) holds for every prime 5 ≤ q ≤ 10<sup>8</sup>. The largest k that occurs is 142, at q = 73342163; the condition is tightest at q = 7, where k = 2. It fails at q = 3. One also checks that c(3) = 679/2623, c(5) = B(5) and c(7) = B(7), so Theorems 1, 3, 5 and 7 are the conclusion of Theorem 8 for q = 3, 5 and 7.

**Corollary 10.** *For every odd prime q ≤ 10<sup>8</sup>, the conclusion of Theorem 8 holds. For q ≤ 10<sup>4</sup> this is checked entirely in Lean.*

The hypothesis of Proposition 9′ can also be checked directly. For every prime 13 ≤ q ≤ 10<sup>8</sup> a search finds primes ℓ and p with q < ℓ, ℓ ∣ p − 1 and 2p ≤ q<sup>2</sup>, taking ℓ the least prime above q and p = 2jℓ + 1 for the least j that gives a prime with 2p ≤ q<sup>2</sup>, and passing to the next prime ℓ if there is none (at most three primes ℓ are ever tried, the maximum occurring at q = 13). The largest j that occurs is 142, at q = 73342091, where ℓ = 73342163. Each pair was certified in exact rational arithmetic, including the inequality value \> τ(q). This is a script (scripts/gt_tau_witness.py) and is not part of the Lean development.

For large q the hypothesis of Proposition 9′ follows from published results on the largest prime factor P(p − 1) of shifted primes. Put x = q<sup>2</sup>/2. Akbary and Hambrook \[9, Corollary 2.7(ii)\], an explicit form of a theorem of Harman \[12\], state that for x ≥ exp(exp(13.47)) there are more than 0.0531 x/log x primes p ≤ x with P(p − 1) \> x<sup>0.6</sup>. Since x<sup>0.6</sup> \> q exactly when q<sup>0.2</sup> \> 2<sup>0.6</sup>, which holds for q \> 8, any such p and ℓ = P(p − 1) satisfy the hypothesis of Proposition 9′, and 2p ≤ q<sup>2</sup>. Fouvry \[10, Théorème 1\] gives the same shape for δ = 0.6687 and all sufficiently large x, with an ineffective bound.

**Proposition 10′.** *For every prime q with q<sup>2</sup>/2 ≥ exp(exp(13.47)), that is, q larger than about 5.6 · 10<sup>153709</sup>, the conclusion of Theorem 8 holds. It also holds for every sufficiently large prime q, with a bound that cannot be computed from the argument.*

*Proof.* Proposition 9′ and the preceding paragraph give c(q) \> τ(q), and Theorem 8 applies. ∎

The two theorems used are published results that are not formalised here. The explicit threshold is far beyond any computation, so Corollary 10 and Proposition 10′ do not meet: for primes q between 10<sup>8</sup> and the explicit threshold the conclusion of Theorem 8 is not known.

### 5.5 The maximiser

**Which family attains c(q).** Write the smallest prime congruent to 1 mod 2q as 2kq + 1 and call k the index of q; so k = 1 exactly when q is a Sophie Germain prime. A group of the second family with prime p′ can only beat the first family if p′ < 2kq + 1, since otherwise both u and z in its value (1 − u)z + u are smaller than for C<sub>2kq+1</sub> ⋊ C<sub>q²</sub>. Writing p′ = 2jℓ + 1 forces j < k, and for each j only the smallest admissible ℓ matters. So c(q) is the largest of at most k explicit values, and the first family attains it, strictly, when q is a Sophie Germain prime.

Let ℓ₁ be the smallest Sophie Germain prime above q.

**Theorem 11.** *Let q ≥ 5 be a prime such that 2q + 1 or 4q + 1 is prime, or some Sophie Germain prime lies in (q, 2q − 3].*

(1) *c(q) is the larger of the value of C<sub>2kq+1</sub> ⋊ C<sub>q²</sub> and the value of (C<sub>2ℓ₁+1</sub> ⋊ C<sub>ℓ₁</sub>) × C<sub>q²</sub>, the second counting only if 2ℓ₁ + 1 < 2kq + 1.*
(2) *Exactly one group of the two families attains c(q), so for q ≥ 11 the equality case of Theorem 8 is a single explicit family.*
(3) *If k ≥ 2 and q ≥ 4k<sup>3</sup>, the second family attains c(q) if and only if ℓ₁ ≤ kq − 2(k<sup>2</sup> − 1). The implication from right to left holds for all q ≥ 3k.*

*Proof.* Write p₀ = 2kq + 1 for the least prime congruent to 1 modulo q, so the first-family maximum is attained at p₀ because qConfigValue(q, p) decreases strictly in p — the combination (1 − u)z₀ + u increases in u since z₀ \< 1, and u(p, 1) decreases strictly in p by the monotonicity displayed in the proof of Theorem 5.

For (1), consider a second-family configuration (C<sub>p′</sub> ⋊ C<sub>L</sub>) × C<sub>q²</sub> with p′ = 2jL + 1. If j ≥ 2, its value is at most the value at the smallest possible data: it decreases in j because u(p′, 1) decreases in p′, and in L because both u(2jL + 1, 1) and 1/(L<sup>2</sup> − L + 1) decrease, so it is at most the real-valued expression

J(x) = (4x<sup>3</sup> + 13x<sup>2</sup> + 3x + 1)/((x<sup>2</sup> − x + 1)(16x<sup>2</sup> + 4x + 1))

evaluated at x = q + 2 — no primality of the arguments is needed for the comparison, the bound being a term-by-term estimate. Write V(x) = (2x<sup>3</sup> + 3x<sup>2</sup> + x + 1)/((x<sup>2</sup> − x + 1)(4x<sup>2</sup> + 2x + 1)) for the closed form of the Sophie Germain pair value sgConfigValue(ℓ, 2ℓ + 1) = V(ℓ). The key comparison is J(q + 2) \< V(2q − 3): writing V(2q − 3) − J(q + 2) as a single fraction in q, its numerator of degree 6 is

128q<sup>6</sup> + 3840q<sup>5</sup> − 288q<sup>4</sup> − 26824q<sup>3</sup> + 11176q<sup>2</sup> + 53976q − 43024,

and substituting q = s + 5 this becomes

128s<sup>6</sup> + 7680s<sup>5</sup> + 143712s<sup>4</sup> + 1247416s<sup>3</sup> + 5565616s<sup>2</sup> + 12409936s + 10973256,

all of whose coefficients are positive, so the comparison holds for q ≥ 5. Now if some Sophie Germain prime ℓ lies in (q, 2q − 3], then V is decreasing — the numerator of V(ℓ) − V(ℓ + 2) is displayed in the proof of Theorem 9 — so V(ℓ) ≥ V(2q − 3) \> J(q + 2), and every index j ≥ 2 configuration is strictly below the Sophie Germain pair configuration at ℓ. If instead no Sophie Germain prime lies in (q, 2q − 3] but 2q + 1 or 4q + 1 is prime, the first-family configuration C<sub>2q+1</sub> ⋊ C<sub>q²</sub> (value B(q)), respectively C<sub>4q+1</sub> ⋊ C<sub>q²</sub> (value qConfigValue(q, 4q + 1)), is admissible and lies strictly above J(q + 2), so again every index j ≥ 2 configuration is strictly below an admissible configuration. Writing the differences as single fractions, B(q) − J(q + 2) has denominator (q<sup>2</sup> + 3q + 3)(4q<sup>2</sup> + 2q + 1)(16q<sup>2</sup> + 68q + 73)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1), positive, and numerator

16q<sup>9</sup> + 140q<sup>8</sup> + 600q<sup>7</sup> + 1264q<sup>6</sup> + 1068q<sup>5</sup> + 416q<sup>4</sup> + 976q<sup>3</sup> + 992q<sup>2</sup> + 448q + 128,

while qConfigValue(q, 4q + 1) − J(q + 2) has denominator (q<sup>2</sup> + 3q + 3)(16q<sup>2</sup> + 4q + 1)(16q<sup>2</sup> + 68q + 73)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1), positive, and numerator

128q<sup>8</sup> + 1344q<sup>7</sup> + 3968q<sup>6</sup> + 3888q<sup>5</sup> + 1600q<sup>4</sup> + 3472q<sup>3</sup> + 2912q<sup>2</sup> + 704q + 128;

every coefficient is positive in both, so both differences are positive for every q \> 0. In all three cases the second family contributes a candidate to the maximum only through its Sophie Germain pairs. The bound 2q − 3 is sharp for the argument: the same single-fraction computation at the endpoint x = 2q − 1 has leading coefficient −128 in its numerator, so J(q + 2) \< V(2q − 1) is false for large q — indeed already at q = 23 — and no larger interval is available to the endpoint comparison. Hence the second family contributes a candidate only through its Sophie Germain pairs (j = 1), and among those the value decreases strictly in ℓ, so the least Sophie Germain prime ℓ₁ \> q gives the family maximum. The first family contributes only its least-progression prime p₀ = 2kq + 1, by the same monotonicity in p; the second candidate is absent when 2ℓ₁ + 1 ≥ 2kq + 1, since then the first-family value already dominates — this is the displayed counting condition. This proves (1).

For (2), first note that a Sophie Germain prime ℓ ≥ 5 satisfies ℓ ≡ 2 (mod 3): it is not divisible by 3, and ℓ ≡ 1 (mod 3) would give 3 ∣ 2ℓ + 1, contradicting the primality of 2ℓ + 1 \> 3. For x ≡ 2 (mod 3), writing x = 3m + 2,

x<sup>2</sup> − x + 1 = 9m<sup>2</sup> + 12m + 4 − 3m − 2 + 1 = 3(3m<sup>2</sup> + 3m + 1),

and the second factor is congruent to 1 modulo 3, so x<sup>2</sup> − x + 1 is divisible by exactly one power of 3. Both ℓ and 2ℓ + 1 are congruent to 2 modulo 3, so the denominator (p′<sup>2</sup> − p′ + 1)(ℓ<sup>2</sup> − ℓ + 1) of the second-family value at p′ = 2ℓ + 1 is divisible by exactly 3<sup>2</sup>. The numerator 2ℓ<sup>3</sup> + 3ℓ<sup>2</sup> + ℓ + 1 is congruent to 2(−1)<sup>3</sup> + 0 + (−1) + 1 ≡ 1 (mod 3), hence prime to 3, so no cancellation occurs: the reduced denominator of every second-family value has exact 3-adic valuation 2. In the first family the denominator is (p<sup>2</sup> − p + 1)(q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1). The second factor is never divisible by 3 — checking q ≡ 0, 1, 2 (mod 3) gives values ≡ 1, 1, 2 — and the first is divisible by 3 only when p ≡ 2 (mod 3), and then by exactly one power of 3 as displayed. So the reduced denominator of every first-family value has 3-adic valuation at most 1, and no value of one family can equal a value of the other. Within each family the values at the candidate configurations are distinct by the strict monotonicity in p and in ℓ displayed above, so exactly one configuration of the two families attains c(q). The hypothesis that 2q + 1 or 4q + 1 is prime, or a Sophie Germain prime lies in (q, 2q − 3], is what places a candidate in the running; for q ≥ 11 the equality case of Theorem 8 is therefore the single explicit family of the unique maximiser. This proves (2).

For (3), the comparison is between qConfigValue(q, 2kq + 1) and V(ℓ), both decreasing in their parameters, so the sign of the difference is determined at the endpoint in ℓ. For the right-to-left implication, suppose ℓ ≤ kq − 2(k<sup>2</sup> − 1) = kq + 2 − 2k<sup>2</sup>. Then V(ℓ) ≥ V(kq + 2 − 2k<sup>2</sup>) by the monotonicity, and the endpoint comparison

V(kq + 2 − 2k<sup>2</sup>) \> qConfigValue(q, 2kq + 1)

holds for k ≥ 2 and q ≥ 3k: writing the difference as a single fraction in q and k with positive denominator, its numerator — of total degree 14, with 67 terms — becomes, after the substitution k = t + 2 and q = 3k + s = 3t + 6 + s encoding k ≥ 2 and q ≥ 3k, a polynomial in s and t whose 92 coefficients are all positive, the constant term being 143151840 — a finite computation checked by exact rational computer algebra, and machine-checked in the Lean development. Hence qConfigValue(q, 2kq + 1) \< V(ℓ), and the second family attains c(q). For the left-to-right implication under the stronger hypothesis q ≥ 4k<sup>3</sup>, suppose instead ℓ ≥ kq − 2(k<sup>2</sup> − 1) + 1 = kq + 3 − 2k<sup>2</sup>. Then V(ℓ) ≤ V(kq + 3 − 2k<sup>2</sup>), and the endpoint comparison reverses:

V(kq + 3 − 2k<sup>2</sup>) \< qConfigValue(q, 2kq + 1)

for k ≥ 2 and q ≥ 4k<sup>3</sup>: the numerator of the single-fraction difference — of total degree 14, with 69 terms — becomes, after the substitution k = t + 2 and q = 4k<sup>3</sup> + s = 4(t + 2)<sup>3</sup> + s, a polynomial in s and t whose 151 coefficients are all positive, the constant term being 14004359868856. So the second-family value is below the first-family value, and the first family attains c(q): the second family attains if and only if ℓ₁ ≤ kq − 2(k<sup>2</sup> − 1). The right-to-left implication used only q ≥ 3k. Since both endpoint certificates are genuinely two-variable — the coefficient polynomials in k of the numerators after substituting only q have nonpositive coefficients, so no one-variable positivity argument exists — the substitutions in both variables are the proof, and their positivity is the finite computation described. ∎

Another valuation argument separates the families more generally. If a prime P ≡ 2 (mod 3) divides q<sup>4</sup> − q<sup>3</sup> + q<sup>2</sup> − q + 1 and not p − 1, then the value of C<sub>p</sub> ⋊ C<sub>q²</sub> differs from that of every group in the second family, since prime factors of x<sup>2</sup> − x + 1 are 3 or ≡ 1 (mod 3). For p = 2kq + 1 this applies to about 91% of primes q < 10<sup>6</sup>. Two further facts are proved: no value of the first family equals one of the second when q ≡ p ≡ 2 (mod 3), and if q < ℓ < 2q a tie with p′ = 2jℓ + 1 forces j ≥ q<sup>3</sup>. An exact search over about a million configurations of each family found no ties.

We computed the winner for every prime 5 ≤ q ≤ 10<sup>7</sup>. The first family wins exactly when q is a Sophie Germain prime or q ∈ {7, 13}. Whenever the second family wins, the maximiser is the group built on ℓ₁, and there are no ties. Beyond q = 13 the prime ℓ₁ never comes closer than about two thirds of the threshold kq − 2(k<sup>2</sup> − 1), so a further change of family would need a far larger gap between Sophie Germain primes than any in this range. Figure 2 displays the computation in the range q ≤ 10<sup>4</sup>.

![Figure 2. The two families in exact rational arithmetic for the 1227 primes 5 ≤ q ≤ 10<sup>4</sup>. (a) the champions of each family scaled by q<sup>2</sup> (faint), the winning value saturated, and τ(q)q<sup>2</sup> dashed; (b) the ratio of the second-family to the first-family champion. The first family wins exactly at the Sophie Germain primes and at q = 7, 13, and the winning value stays above τ(q) throughout by a factor of at least 1.33.](paper/fig_families.png)

### 5.6 What is proved and what is open

The group theory is complete. For every prime q ≥ 5, the sharp bound and the classification follow from the single inequality c(q) \> τ(q) (Theorem 8), or indeed from the weaker c(q) \> τ<sub>2</sub>(q) of Lemma 6″ and the remark following Theorem 8, where τ<sub>2</sub>(q) is about 1/q<sup>2</sup>; the relaxation is ordinary mathematics, not yet machine-checked, and since it is uniform in q it does not by itself close any of the finite range below. The remaining problem is number-theoretic, and it is a finite one. The first-family condition (IC) says that the least prime p ≡ 1 (mod q) is at most (q − 1)<sup>2</sup>. It is sufficient, but it is not the natural boundary of the method: it is sharp for the first family, and it asks about the least prime in a single residue class, of the type studied by Linnik. It is open; heuristically the least such prime is of size about q log<sup>2</sup> q, far below (q − 1)<sup>2</sup>, but even on the Generalised Riemann Hypothesis the general bound for the least prime in an arithmetic progression, ((φ(q) log q)<sup>2</sup> by Lamzouri, Li and Soundararajan \[11, Corollary 1.2\]), exceeds (q − 1)<sup>2</sup> by a factor of about (log q)<sup>2</sup> for the class 1 modulo q. So (IC) for every q is not known to follow even from GRH. The weaker condition of Proposition 9′ does not have this difficulty. It asks only for some prime p ≤ q<sup>2</sup>/2 with a prime factor above q in p − 1, and it follows for every sufficiently large q from published theorems on large prime factors of shifted primes \[9, 10\], which are not formalised here. An earlier version of the method needed (NT) instead. (NT) for all q would imply that there are infinitely many Sophie Germain primes: by Dirichlet's theorem there are infinitely many primes q ≡ 1 (mod 15), and for these 3 divides 2q + 1 and q + 2, and 5 divides 4q + 1, so (NT) requires a Sophie Germain prime in (q, 2q). No such implication is known for (IC) or for the hypothesis of Proposition 9′. Sophie Germain primes still enter in Theorem 11, which describes the maximiser more precisely. What is established is: every odd prime q ≤ 10<sup>4</sup> (checked entirely in Lean), every q ≤ 10<sup>8</sup> (with a computer check of (IC), and of the hypothesis of Proposition 9′ for q ≥ 13), every Sophie Germain prime and q = 7, 13, 17 by direct arguments, and, resting on the cited theorems of \[9\] and \[10\], every sufficiently large q: explicitly every q with q<sup>2</sup>/2 ≥ exp(exp(13.47)), where the bound from \[10\] is ineffective. What is open is the range between 10<sup>8</sup> and that threshold. That the first family wins only for Sophie Germain primes and 7 and 13, that the winner always uses ℓ₁, and that ties never occur are, beyond the computed ranges, observations.

The position is summarised in the table; the rows overlap, since a prime can be reached by more than one route.

| primes q | how c(q) \> τ(q) is met | status |
|---|---|---|
| q ≤ 10<sup>4</sup> | (IC), one explicit certified prime for each q | machine-checked end to end in Lean |
| q ≤ 10<sup>8</sup> | (IC), or the hypothesis of Proposition 9′ for q ≥ 13 | unconditional; exact computation by script, outside Lean |
| Sophie Germain primes, and q = 7, 13, 17 | direct arguments (Theorems 5, 7) | machine-checked uniformly in q |
| q with q<sup>2</sup>/2 ≥ exp(exp(13.47)) | the witness primes exist by Akbary–Hambrook \[9\] | rests on a cited theorem, not formalised; effective threshold |
| all sufficiently large q | the witness primes exist by Fouvry \[10\] | rests on a cited theorem, not formalised; ineffective bound |
| 10<sup>8</sup> \< q below that threshold | nothing known | open |

**Question 12.** *Does the conclusion of Theorem 8 hold for every odd prime q? What is missing is the range of primes between 10<sup>8</sup> and the explicit threshold of Proposition 10′, where the hypothesis of Proposition 9′ is not known. Independently, is the least prime congruent to 1 modulo an odd prime q always at most (q − 1)<sup>2</sup> for q ≥ 5? This is a natural question about progressions, but it is no longer the route to Theorem 8 for every q.*

## 6. Formal verification

Theorem 1 is formalised in Lean 4 with mathlib \[8\] as

```lean
theorem PsiQ2.main (G : Type u) [Group G] [Fintype G] : ResidualQ2Statement G
```

where ResidualQ2Statement G says: if \|G\| is odd, its smallest prime factor is 3, 9 divides \|G\| and G is not nilpotent, then ψ(G)/ψ(\|G\|) ≤ 679/2623, with ψ(G) defined as the sum of orderOf g over g ∈ G and ψ(m) proved equal to ψ of an actual cyclic group of order m. The theorem takes no hypotheses beyond these, and \#print axioms reports only Lean’s standard axioms (propext, Classical.choice, Quot.sound). There is no sorry, no native_decide and no additional axiom. The formalisation proves all of the following:

- (T1), (T2) and the cyclic estimates u ≤ 7/43, z ≤ 7/61 and the computation (2.1), together with their equality cases u = 7/43, z = 7/61.

- The theorem of Amiri, Jafarian Amiri and Isaacs (T3), in its strict form, following the reproduction of the proof in \[6\].

- (T5), from first principles.

- Theorem 3.1 of \[3\] (T4) in full, including K ≤ X. Its proof needs the structure of p-groups, p odd, with a cyclic subgroup of index p; this was proved directly, not taken from a reference, and a Maschke-type step was replaced by an explicit eigenvector argument.

Theorem 3 is formalised as equality_iff, and the bound and the characterisation are packaged together as main_sharp:

```lean
theorem PsiQ2.main_sharp (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 3 →
    9 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ 679 / 2623 ∧ (psiRatio G = 679 / 2623 ↔ IsExtremal63 G)
```

where IsExtremal63 G says that G ≅ (C<sub>7</sub> ⋊ C<sub>9</sub>) × C<sub>m</sub> for some m ≥ 1 with (m, 63) = 1. Both depend only on Lean’s standard axioms.

The formalisation does not use the f(q) bound of \[4\]; the exceptional case uses (2.1) instead. It covers Theorems 1 and 3. The proof is organised as a parametric framework: the group theory is proved once for a general smallest prime q and target constant c, under explicit numerical hypotheses, and Theorems 1 and 3 are obtained by checking those hypotheses for q = 3 and c = 679/2623. Corollary 2 additionally relies on \[4\] and \[5\].

The inequality of \[4\] is now formalised as well, scoped to odd-order groups — exactly the form the corollary consumes:

```lean
theorem PsiQ2.thm9StatementOdd_proved : Thm9StatementOdd
```

where Thm9StatementOdd says: for every non-cyclic finite group H of odd order, ψ′(H) ≤ f(q) with q the smallest prime divisor of \|H\|. The q = 2 case of \[4\] passes through the 7/11 theorem of \[2\], which is not part of this statement and is treated below, and the equality classification of \[4\] is not part of the statement; the latter is not consumed by Corollary 2. The theorem takes no hypotheses beyond those displayed, and \#print axioms reports only Lean's standard axioms.

Theorem A of \[5\] at q = 3 — again exactly the form the corollary consumes — is formalised as well, both halves:

```lean
theorem PsiQ2.hlmTheoremAQ3Statement_proved : HlmTheoremAQ3Statement
```

where HlmTheoremAQ3Statement says: for every non-cyclic finite group H of odd order whose smallest prime divisor is 3 with 9 ∤ \|H\|, ψ′(H) ≤ 85/301, and equality holds if and only if H ≅ (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m</sub> with (m, 42) = 1. The exact division hypothesis is load-bearing in the proof, as it is in \[5\]. The q &gt; 3 parts of Theorem A, its part (2), and Corollaries B and C of \[5\] are not part of the statement; none is consumed by Corollary 2. The theorem takes no hypotheses beyond those displayed, and \#print axioms reports only Lean's standard axioms. With this, every external input of Corollary 2 is machine-checked in the form the proof consumes. The corollary itself is machine-checked as well, assembled from exactly these inputs:

```lean
theorem PsiQ2.hlmCorollary2Statement_proved : HlmCorollary2Statement
```

where HlmCorollary2Statement is the corollary verbatim: for H of odd order, ψ′(H) &gt; 85/301 implies H nilpotent, and a non-nilpotent H with ψ′(H) = 85/301 is (C<sub>7</sub> ⋊ C<sub>3</sub>) × C<sub>m</sub> with (m, 42) = 1. The proof is the case analysis of the introduction, nothing more: the smallest prime divisor is 3 or at least 5; at 5 or more the second-maximal inequality descends below 121/521, at 3 with 9 dividing the order Theorem 1 descends below 679/2623, and at exact division Theorem A at q = 3 is the classification itself. No input is re-proved or strengthened. The theorem takes no hypotheses beyond those displayed, and \#print axioms reports only Lean's standard axioms.

Beyond what the corollary consumes, the inequality content of \[5\] is now machine-checked in full: Theorem A part (2) at q &gt; 3 — the bound ψ′(G) ≤ f(p) for p the smallest prime above q — and Corollary B's uniform numerals 85/301 at q = 3 and 337/2101 at q &gt; 3, both unconditional with standard axioms. Neither is consumed by anything in this paper. The equality classifications at q &gt; 3, which depend on further results outside \[4\] and \[5\], are not formalised; the proof of the inequality half machine-checks the strong form of Bertrand's postulate — a prime strictly between n and 2n − 1 for n &gt; 3 — which the variable-q arithmetic pivot requires at exactly that strength.

The 7/11 theorem of \[2\] is machine-checked as well, together with the strict bound from which \[2\] derives its odd-order corollary. Both are stated for every non-cyclic finite group, of any order:

```lean
theorem PsiQ2.hlm711_theorem3 : Hlm711Theorem3Statement
theorem PsiQ2.hlm711_theorem1 : Hlm711Theorem1Statement
theorem PsiQ2.hlm711_proposition2 : Hlm711Proposition2Statement
```

where Hlm711Theorem3Statement says: for every non-cyclic finite group H, ψ′(H) \< 1/(q − 1) with q the smallest prime divisor of \|H\| — the bound is uniform in q and includes q = 2, where it reads ψ′(H) \< 1; Hlm711Theorem1Statement says: for every non-cyclic finite group H, ψ′(H) ≤ 7/11; and Hlm711Proposition2Statement says that ψ′(C<sub>2k</sub> × C<sub>2</sub>) = 7/11 for every odd k, so that the 7/11 bound is attained. The last is attainment only: no classification of the extremal groups is formalised, and none is claimed. In the formalisation, the p = 3 case of Theorem 1 of \[2\] consumes the strict bound (Theorem 3 of \[2\]). The solvability criteria of \[2\] are not part of the formalisation. For groups of odd order the strict bound gives ψ′(H) \< 1/2, which is also formalised (hlm711_corollary4). None of these is consumed by Corollary 2. All depend only on Lean’s standard axioms and take no hypotheses beyond those displayed.

With the 7/11 theorem the inequality of \[4\] is formalised without the restriction to odd order:

```lean
theorem PsiQ2.thm9Statement_proved : Thm9Statement
```

where Thm9Statement says: for every non-cyclic finite group H, ψ′(H) ≤ f(q) with q the smallest prime divisor of \|H\|. The proof is a case split on the parity of \|H\|: for even order q = 2, f(2) = 7/11, and the claim is Theorem 1 of \[2\]; for odd order it is thm9StatementOdd_proved. The equality classification of \[4\] remains outside the formalisation. The theorem takes no hypotheses beyond those displayed, and \#print axioms reports only Lean’s standard axioms. No part of the formalised argument for Corollary 2, or for the inequality of \[4\], now rests on a cited but unformalised input; the equality classifications at q \> 3 in \[5\] and in \[4\], and the solvability criteria of \[2\], remain unformalised and are not consumed here.

Theorem 5 is formalised in the same framework, with the numerical hypotheses checked for every Sophie Germain prime at once (no case split and no bound on q):

```lean
theorem PsiQ2.sophieGermain_sharp (q : ℕ) (hq : q.Prime) (hp : (2 * q + 1).Prime)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ sgBound q ∧
      (psiRatio G = sgBound q ↔ IsCyclicPrimePowerExtremalAt q (2 * q + 1) G)
```

Here sgBound q is B(q), defined from the extremal configuration, and a separate theorem, sophieGermain_attained, constructs C<sub>2q+1</sub> ⋊ C<sub>q²</sub> and proves that it meets every hypothesis with ψ′ = B(q). The q = 3 statement main_sharp is recovered as an instance.

Theorem 8 is

```lean
theorem PsiQ2.generalQ_sharp_of_tau (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q)
    (c : ℚ) (hc : IsConfigMax q c) (hτ : tau q < c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G)
```

where IsConfigMax q c says that c is the value of a group in one of the two families and no group in either family has a larger value; the existence of such c, and a group attaining it, are separate theorems. The correspondence between the numbered results of Section 5 and the Lean development is summarised in the table.

| paper result | Lean declaration(s) | notes |
|---|---|---|
| Theorem 5 | sophieGermain_sharp, sophieGermain_attained | uniform in the Sophie Germain prime q; main_sharp is the instance q = 3 |
| Lemma 6 | psiRatio_le_of_card_sylow_eq_two_mul_add_one | using mathlib's version of Burnside's theorem |
| Theorem 7 | q7_sharp, q13_sharp | each with an attainment theorem |
| the q = 17 result | q17_sharp | |
| Lemma 6′ | psiRatio_le_of_nonnormal_cyclic_sylow | |
| the modified Step 1 | step1_index_lt_q_mul_r | |
| Theorem 8 | generalQ_sharp_of_tau | c and the hypotheses on G explicit, as displayed above |
| Theorem 9 | tau_lt_configMax_of_IC, tau_lt_threshold, generalQ_sharp_of_IC, generalQ_sharp_of_NT_or_IC | the exact equivalence between c(q) \> T(q) and (NT) is configMax_gt_threshold_iff |
| Proposition 9′ | tau_lt_configMax_of_secondFamilyWitness, generalQ_sharp_of_largeFactorWitness | uniform conditional form generalQ_sharp_of_secondFamilyWitnesses, on the named unproved input SecondFamilyWitnessesFrom |
| Corollary 10, q ≤ 10<sup>4</sup> | generalQ_sharp_of_le_10000 | (IC) certified by one explicit prime for each q |
| Theorem 11 | configMax_eq_two_candidates, unique_maximiser_of_sgConditionStrict, familyB_wins_iff_all_index | with the uniform inequalities sg_pair_gt_familyA_of_le and sg_pair_lt_familyA_of_ge |
| the equality case as a single family | generalQ_sharp_explicit, generalQ_sharp_explicit_of_le_1000 | unconditional for 11 ≤ q ≤ 1000, the hypothesis of Theorem 11 checked by explicit prime witnesses |
| the valuation arguments | familyA_ne_sg_pair, familyA_ne_familyB_of_phi10_prime | |
| the (NT) reduction | infinite_sophieGermain_of_forall_NT | a reduction only: (NT) for all q would imply infinitely many Sophie Germain primes |

The cases q = 5 and 7 are also stated in the unified form. The searches up to 10<sup>6</sup>, 10<sup>7</sup> and 10<sup>8</sup> are scripts and are not part of the Lean development. All of these depend only on Lean’s standard axioms.

Proposition 9′ is machine-checked as tau_lt_configMax_of_secondFamilyWitness: the chain τ(q) \< 2/q<sup>2</sup> ≤ 1/p \< u \< (1 − u)/(ℓ<sup>2</sup> − ℓ + 1) + u ≤ c(q) is formalised exactly, and generalQ_sharp_of_largeFactorWitness assembles it with Theorem 8, the primes ℓ and p for the particular q remaining explicit hypotheses. What is not machine-checked is the existence of such primes. The statement that every prime q ≥ q₀ admits them is the named input SecondFamilyWitnessesFrom q₀, consumed only by the explicitly conditional generalQ_sharp_of_secondFamilyWitnesses; no instance of it is proved, and the search for pairs up to 10<sup>8</sup> is a script. The theorems of Akbary and Hambrook \[9\] and of Fouvry \[10\] behind Proposition 10′ are cited published results and are not machine-checked here, and neither is the Lamzouri–Li–Soundararajan bound \[11\] quoted in Section 5. Consequently Proposition 10′ rests on cited published results and on the machine-checked Proposition 9′ and Theorem 8, and is not a formalised endpoint. Lemma 6″ and the resulting relaxation of the input of Theorem 8 to c(q) \> τ<sub>2</sub>(q) are ordinary mathematics added after the machine-checked development, and are not yet formalised: the Lean development verifies Theorem 8 in the form stated in Section 5, with the stronger input c(q) \> τ(q), and nothing in the machine-checked development depends on Lemma 6″.

Code: github.com/Alby2007/mapematics-gt, folder lean/PsiQ2, tag gt-brief-12, Lean v4.36.0, mathlib commit fc4f59e; the group-theory development continues in this repository, forked from github.com/Alby2007/mapematics at tag brief-28. The build was reproduced from a clean checkout on a second machine.

## 7. How the result was found

The statement came from a computational survey. For invariants such as ψ′ and the commuting probability, we computed over the GAP small groups library the largest value attained by a group lacking a given property (nilpotent, supersolvable, and so on), under side conditions such as odd order. Each resulting threshold was then tested against infinite families that could approach it from below, since several thresholds that hold on all small groups turn out to fail in larger groups. The bound 679/2623 survived these tests, all odd orders up to 2000 were checked exhaustively, and the proof above was then written and formalised.

## 8. Use of AI and acknowledgements

This work was carried out with AI systems. Devin agents (Cognition) ran the computations and wrote the Lean formalisation. Claude (Anthropic) set the tasks, reviewed and rebuilt each stage independently, and drafted the proof in Section 3. An initial proof sketch for Step 4 came from a separate AI model given only the question. Every computational claim was rechecked, and the proofs of Theorems 1, 3, 5, 7, 8, 9 and 11, of Lemmas 6 and 6′ and of Proposition 9′ are machine-checked. The mathematics has not yet been reviewed by specialists in the area, and any errors are the author’s. We thank M. Herzog, P. Longobardi and M. Maj, whose papers supply the method and the main tools.

## References

1.  H. Amiri, S. M. Jafarian Amiri and I. M. Isaacs, Sums of element orders in finite groups, Comm. Algebra 37 (2009), 2978-2980.

2.  M. Herzog, P. Longobardi and M. Maj, An exact upper bound for sums of element orders in non-cyclic finite groups, J. Pure Appl. Algebra 222 (2018), 1628-1642. arXiv:1610.03669.

3.  M. Herzog, P. Longobardi and M. Maj, Sums of element orders in groups of order 2m with m odd, Comm. Algebra 47 (2019), 2035-2048.

4.  M. Herzog, P. Longobardi and M. Maj, The second maximal groups with respect to the sum of element orders, J. Pure Appl. Algebra 225 (2021), 106531. arXiv:1901.09662.

5.  M. Herzog, P. Longobardi and M. Maj, Sums of element orders in groups of odd order, Internat. J. Algebra Comput. (2021), doi:10.1142/S021819672140004X. arXiv:1905.12291.

6.  A. V. Marques, Sobre a soma das ordens de elementos de um grupo finito, MSc dissertation, Universidade de Brasília, 2020.

7.  M. Tărnăuceanu, A criterion for nilpotency of a finite group by the sum of element orders, arXiv:1903.09744.

8.  The mathlib Community, The Lean mathematical library, Proc. CPP 2020, 367-381.

9.  A. Akbary and K. Hambrook, A variant of the Bombieri-Vinogradov theorem with explicit constants and applications, Math. Comp. 84 (2015), 1901-1932. arXiv:1309.2730.

10.  E. Fouvry, Théorème de Brun-Titchmarsh; application au théorème de Fermat, Invent. Math. 79 (1985), 383-407.

11.  Y. Lamzouri, X. Li and K. Soundararajan, Conditional bounds for the least quadratic non-residue and related problems, Math. Comp. 84 (2015), 2391-2412; corrigendum, Math. Comp. 86 (2017), 2551-2554. arXiv:1309.3595.

12.  G. Harman, On the greatest prime factor of p-1 with effective constants, Math. Comp. 74 (2005), 2035-2041.

13.  D. Gorenstein, Finite Groups, Harper & Row, New York, 1968; second edition, Chelsea, 1980.
