# Sophie Germain primes and the arithmetic input of a group-theoretic bound

Albert Jemmett

*Draft, December 2026. Not yet reviewed by specialists.*

## Abstract

> In a companion paper we proved sharp upper bounds for the normalised sum of element orders ψ′(G) of non-nilpotent groups of odd order with smallest prime divisor q and q<sup>2</sup> ∣ \|G\|. One version of the argument needs an arithmetic condition NT(q). It holds when 2q + 1 or 4q + 1 is prime, when some Sophie Germain prime lies in (q, 2q), or when q + 2 and 4q + 9 are both prime. Here we record exactly how NT relates to Sophie Germain primes. If NT(q) holds for infinitely many primes q ≡ 1 (mod 15), or more generally for infinitely many q with 3 ∣ 2q + 1 and 4q + 1 composite, then there are infinitely many Sophie Germain primes. Conversely, a lower bound of the predicted order for Sophie Germain primes in dyadic intervals implies NT(q) for every large q. We also prove the local admissibility of the pair (n, 2n + 1) and the positivity of the associated singular product. With an explicit Selberg sieve we show π<sub>SG</sub>(x) ≤ 46 x/(log x)<sup>2</sup> for all x ≥ 2, so the sum of the reciprocals of the Sophie Germain primes converges, and π<sub>SG</sub>(x) ≤ 28 x/(log x)<sup>2</sup> for x ≥ 2<sup>99</sup> and ≤ 20 x/(log x)<sup>2</sup> for x ≥ 2<sup>1024</sup>. We bound how many sieve survivors, and how many primes n in general, have a prime factor of 2n + 1 in a given range, using an explicit Brun–Titchmarsh inequality derived from the same sieve, and we bound the primes n for which 2n + 1 is free of small prime factors or is a product of two large primes. In the other direction, Brun's pure lower-bound sieve is formalised with no analytic input anywhere. Unconditionally, the sieve survivors up to x at the explicit level z(x) = exp(log x/(320 log log x)) number at least c x (log log x)<sup>2</sup>/(log x)<sup>2</sup> for some positive c and all large x. This is the classical Brun rate, recovered through a self-contained explicit prime-reciprocal bound with leading constant exactly 1, and unboundedly many n satisfy Ω(n(2n + 1)) ≤ 3840 log log n. The finite combinatorial heart of Chen's weighting argument is machine-checked, the squarefull-exception count of the argument is bounded unconditionally by elementary counting, the classical sieve parameters are exhibited with the exception count dominated by any positive multiple of the weighted sum's scale, and the full Chen-type argument for 2p + 1 is machine-checked with no hypothesis: for all large X, at least a constant times X/(log X)<sup>2</sup> primes p ∈ (X, 2X] have Ω(2p + 1) ≤ 2 with every prime factor of 2p + 1 at least X<sup>13/94</sup>. Conditionally on an explicit, unproved distribution hypothesis for 2p + 1 at level x<sup>29/50</sup>, the same holds with X<sup>3/11</sup>. Part of the analytic machinery those inputs would need is machine-checked with explicit constants: three forms of the large sieve, Perron's truncated inversion formula, a type-II character-sum estimate, Vaughan's identity, and both halves of the Bombieri–Vinogradov argument for the primes. Their assembly gives the Bombieri–Vinogradov theorem for the primes conditional on one named hypothesis, the Siegel–Walfisz theorem, which is ineffective and is itself proved at the end. With the fundamental lemma of sieve theory, also formalised, the same hypothesis gives infinitely many primes p for which 2p + 1 has at most seven prime factors. Chen's constant comparison, the numerical inequality on which the positivity of his weighted sum rests, is machine-checked unconditionally for the explicit linear-sieve functions; by itself it proves nothing about primes. With the linear sieve taken as one named hypothesis, the main and small-prime terms of Chen's weighted sum are bounded with exactly the constants of that comparison, and the distribution of the switched sums is derived from the Siegel–Walfisz theorem, the linear sieve itself is proved, and so is the Siegel–Walfisz theorem, through Siegel's theorem in Goldfeld's form. So the whole of Chen's argument is machine-checked with no hypothesis: for all large X, at least K X/(log X)<sup>2</sup> primes p ∈ (X, 2X] have 2p + 1 with at most two prime factors, for an explicit K > 0. The threshold is ineffective. These are survivor and almost-prime counts, not lower bounds for π<sub>SG</sub>(x), and the factor-count bound grows with n. The upper bounds, Brun's lower-bound sieve, the Bombieri–Vinogradov argument and Chen's theorem for 2p + 1 are classical; the contribution here is a complete formalisation in Lean 4 with mathlib, with explicit constants wherever the arguments allow them. None of it bears on the existence of infinitely many Sophie Germain primes, which remains open.

## 1. Introduction

A prime p is a Sophie Germain prime if 2p + 1 is also prime. It is conjectured, but not known, that there are infinitely many. The Hardy–Littlewood heuristic \[4\] predicts

π<sub>SG</sub>(x) ∼ C<sub>SG</sub> ∫<sub>2</sub><sup>x</sup> dt/(log t)<sup>2</sup>,  C<sub>SG</sub> = 2 ∏<sub>p>2</sub> (1 − 1/(p − 1)<sup>2</sup>) ≈ 1.3203,

where π<sub>SG</sub>(x) counts Sophie Germain primes up to x.

The question arose for us in group theory. In \[6\] we studied ψ′(G) = ψ(G)/ψ(C<sub>n</sub>), where ψ(G) is the sum of the element orders of a group G of order n. For an odd prime q, let c(q) be the largest value of ψ′ on two explicit families of groups. We proved that c(q) is the sharp bound for non-nilpotent groups of odd order with smallest prime divisor q and q<sup>2</sup> ∣ \|G\|, whenever c(q) exceeds a threshold. With one version of the key step, the threshold is (q + 3)/(4q(q + 2)), and for q ≥ 11 that is equivalent to the following condition.

(NT) *2q + 1 is prime, or 4q + 1 is prime, or some prime ℓ with q < ℓ < 2q has 2ℓ + 1 prime, or q + 2 and 4q + 9 are both prime.*

A refinement of the argument in \[6\] lowers the threshold to about 2/q<sup>2</sup>. It is then enough that the least prime congruent to 1 modulo q is at most (q − 1)<sup>2</sup>, so the group-theoretic results no longer depend on Sophie Germain primes. The relation between NT and Sophie Germain primes is still natural, and this note records it precisely, together with what an upper-bound sieve gives.

The main explicit results are of two kinds. The first is valid on the whole natural range: π<sub>SG</sub>(x) ≤ 46 x/(log x)<sup>2</sup> for every x ≥ 2 (Corollary 12). The second is valid from a threshold, with smaller constants: for example π<sub>SG</sub>(x) ≤ 28 x/(log x)<sup>2</sup> for x ≥ 2<sup>99</sup> and π<sub>SG</sub>(x) ≤ 20 x/(log x)<sup>2</sup> for x ≥ 2<sup>1024</sup> (Theorem 11). Both are upper bounds of the order predicted by Hardy and Littlewood, with constants larger than the predicted one. They say nothing about whether there are infinitely many Sophie Germain primes.

Section 8 is in the other direction. Brun's pure sieve lower-bounds the survivors of the sieving process itself, and its formalisation needs no analytic input at all: the survivors up to x at an explicit slowly growing level number at least c x (log log x)<sup>2</sup>/(log x)<sup>2</sup> (Theorem 15). The survivors are not Sophie Germain primes (the sieve cannot detect primality), but the lower bound is unconditional, and it is the classical Brun rate rather than a weakening of it. The same section machine-checks the finite combinatorial core of Chen's weighting device and isolates, as named hypotheses, exactly the analytic inputs a Chen-type theorem for 2p + 1 would require. It also machine-checks unconditional inequalities of classical analysis that those inputs would consume: three forms of the large sieve, Perron's truncated inversion formula, a type-II character-sum estimate, Vaughan's identity, both halves of the Bombieri–Vinogradov argument for the primes, and its assembly into the Bombieri–Vinogradov theorem conditional on one named hypothesis, the Siegel–Walfisz theorem (Theorems 20–33), which is proved at the end of the section (Theorem 41). Those are inequalities about arbitrary finite sequences and prove nothing about primes by themselves. Combined with the fundamental lemma of sieve theory (Theorem 34), they give the first lower bound here for primes rather than survivors: conditional on the Siegel–Walfisz theorem, infinitely many primes p have Ω(2p + 1) ≤ 7 (Theorem 35). Finally, Theorem 36 machine-checks, unconditionally, the numerical constant comparison of Chen's method in the form given by Matomäki and Shao. It is a statement about explicit functions and proves nothing about primes by itself. Theorem 37 bounds the first two terms of Chen's weighted sum with those constants, conditional on the linear sieve and the Siegel–Walfisz theorem. With one more named hypothesis, on the switched sums, Theorem 38 completes Chen's argument for 2p + 1: infinitely many primes p have Ω(2p + 1) ≤ 2. Theorem 39 derives that hypothesis from the Siegel–Walfisz theorem, Theorem 40 proves the linear sieve, and Theorem 41 proves the Siegel–Walfisz theorem, so the result holds with no hypothesis, quantitatively, with an ineffective threshold. Theorem 42 gives the same count with every prime factor at least X<sup>3/11</sup>, conditionally on a named distribution hypothesis for 2p + 1 above level x<sup>1/2</sup> that is not known. The result is known; the formalisation is the contribution.

Every numbered result is formalised in Lean 4 (Section 10). The computations in Section 9 are supporting evidence and are not used in any proof.

## 2. The condition NT and Sophie Germain primes

**Theorem 1.** *Suppose there are infinitely many primes q such that NT(q) holds, 3 ∣ 2q + 1 and 4q + 1 is composite. Then there are infinitely many Sophie Germain primes. In particular this holds if NT(q) is true for infinitely many primes q ≡ 1 (mod 15).*

*Proof.* Let q > 3 be such a prime. Then 2q + 1 is a multiple of 3 greater than 3, so it is composite, and 4q + 1 is composite by assumption. Since 3 ∣ 2q + 1 we have q ≡ 1 (mod 3), so 3 ∣ q + 2 and q + 2 is composite. So the only alternative of NT(q) that can hold gives a Sophie Germain prime ℓ with q < ℓ < 2q. As q can be taken arbitrarily large, there are infinitely many such ℓ. If q ≡ 1 (mod 15), then 3 ∣ 2q + 1 and 5 ∣ 4q + 1, and Dirichlet's theorem gives infinitely many such primes q. ∎

The same argument works for any residue class a modulo 3r, with r a prime, such that 3 ∣ 2a + 1 and r ∣ 4a + 1. It does not work with NT(q) for infinitely many unrestricted q. The alternatives 2q + 1 prime and 4q + 1 prime might then account for all of them, and these say nothing about Sophie Germain primes in (q, 2q).

For the converse, consider the following density hypothesis.

(D) *There is c > 0 such that π<sub>SG</sub>(2x) − π<sub>SG</sub>(x) ≥ c x/(log x)<sup>2</sup> for all large x.*

**Theorem 2.** *If (D) holds, then NT(q) holds for every sufficiently large prime q.*

*Proof.* For large q, (D) gives a Sophie Germain prime in (q, 2q], and 2q is not prime. ∎

The Hardy–Littlewood asymptotic implies (D). So NT sits between two statements about Sophie Germain primes: it follows from a density statement of the predicted order, and its truth along one congruence class implies infinitude. Since infinitude is open, so is NT for all q.

## 3. Local admissibility

For a prime r, call a residue n modulo r *bad* if r ∣ n(2n + 1).

**Proposition 3.** *Modulo 2 exactly one residue is bad, and modulo an odd prime r exactly two are bad. So the local density of n(2n + 1) ≡ 0 is 1/2 at r = 2 and 2/r at odd r, and some residue is good for every prime r. The product ∏<sub>r>2</sub> (1 − 1/(r − 1)<sup>2</sup>) over odd primes converges to a positive limit.*

So there is no congruence obstruction to infinitely many Sophie Germain primes. The product in Proposition 3 is half the constant C<sub>SG</sub>.

## 4. An explicit upper-bound sieve

Sieve methods give upper bounds of the predicted order. Brun's method \[2\] gives π<sub>SG</sub>(x) = O(x (log log x)<sup>2</sup>/(log x)<sup>2</sup>), and Selberg's Λ<sup>2</sup> sieve \[8\] gives O(x/(log x)<sup>2</sup>). In both cases the sum of the reciprocals of the Sophie Germain primes converges. Because of the parity problem \[3\], sieves cannot give a lower bound of this kind for the primes themselves; what Brun's pure sieve does lower-bound unconditionally is the count of survivors, and that direction is taken up in Section 8. The closest unconditional result in the prime-valued direction comes from Chen's method \[1, 5\]: there are infinitely many primes p for which 2p + 1 has at most two prime factors. It is the case (a, b, c) = (2, 1, 1) of Friedlander and Iwaniec's linear-form Chen theorem \[3, Theorem 25.11\], in the form reproduced in \[17, Theorem 6\]; see also \[9\] and the remarks after Theorem 41.

We sift the integers n ≤ x by the primes p ≤ z, removing those with p ∣ n(2n + 1). A Sophie Germain prime greater than z survives. By Proposition 3 and the Chinese remainder theorem, the number of n ≤ x in the residue classes removed by a squarefree d ∣ P(z) = ∏<sub>p≤z</sub> p differs from x ν(d) by at most 2<sup>ω(d)</sup>. Here ν is multiplicative with ν(2) = 1/2 and ν(p) = 2/p. Let g be multiplicative with g(p) = ν(p)/(1 − ν(p)), so g(2) = 1 and g(p) = 2/(p − 2), and put

D(z, R) = Σ g(d), over squarefree d ∣ P(z) with d ≤ R.

**Proposition 4.** *For all x, z and all R ≥ 1,*

π<sub>SG</sub>(x) ≤ z + 1 + x/D(z, R) + R<sup>8</sup>.

*Proof sketch.* Use Selberg's optimal weights λ<sub>d</sub>, supported on d ≤ R. With these weights the main term of the Λ<sup>2</sup> sieve equals x/D(z, R), and \|λ<sub>d</sub>\| ≤ 1. The Λ<sup>2</sup> coefficients then satisfy \|λ<sup>2</sup><sub>d</sub>\| ≤ 4<sup>ω(d)</sup>. Together with the remainder bound 2<sup>ω(d)</sup>, the error term is at most the sum of 8<sup>ω(d)</sup> over d ≤ R<sup>2</sup>, which is at most R<sup>8</sup>. ∎

**Lemma 5.** *If 256 ≤ R ≤ z, then D(z, R) ≥ (log R)<sup>2</sup>/64.*

*Proof sketch.* Since R ≤ z, D(z, R) is the sum of g(d) over all squarefree d ≤ R. Let h be multiplicative with h(p<sup>k</sup>) = ν(p)<sup>k</sup>. Expanding g(p) = ν(p) + ν(p)<sup>2</sup> + … gives g(d) = Σ<sub>rad n = d</sub> h(n), so D(z, R) ≥ Σ<sub>n ≤ R</sub> h(n). For odd n, h(n) = 2<sup>Ω(n)</sup>/n ≥ τ(n)/n, where τ counts divisors. Then

Σ<sub>odd n ≤ R</sub> τ(n)/n = Σ<sub>a, b odd, ab ≤ R</sub> 1/(ab) ≥ (Σ<sub>odd a ≤ √R</sub> 1/a)<sup>2</sup>,

and the odd harmonic sum is at least ½ log(√R/2). ∎

No estimate of Mertens type is needed.

**Theorem 6.** *For every x ≥ 2,*

π<sub>SG</sub>(x) ≤ 20000 x/(log x)<sup>2</sup>,

*and π<sub>SG</sub>(x) ≤ 8000 x/(log x)<sup>2</sup> for x ≥ 2<sup>99</sup>. Consequently π<sub>SG</sub>(x) = o(π(x)), and*

Σ<sub>p Sophie Germain</sub> 1/p < ∞.

*Proof sketch.* Take R = z = 2<sup>k</sup> with k = ⌊log<sub>2</sub>x⌋/9, roughly x<sup>1/9</sup>, in Proposition 4 and apply Lemma 5. Then z + 1 and R<sup>8</sup> are O(x<sup>8/9</sup>), and x/D(z, R) ≤ 64 · 81 x/(log x)<sup>2</sup> up to a bounded factor. A larger constant covers every x ≥ 2. The comparison with π(x) uses Chebyshev's lower bound. For the series, the Sophie Germain primes in [2<sup>k</sup>, 2<sup>k+1</sup>) contribute at most π<sub>SG</sub>(2<sup>k+1</sup>)/2<sup>k</sup> = O((k + 1)<sup>−2</sup>). ∎

The constants in Theorem 6 were not optimised. Theorem 11 and Corollary 12 below give sharper ones.

## 5. Where the prime factors of 2n + 1 lie

**Structure of the survivors.** Call n ≤ x a *survivor at level z* if n(2n + 1) has no prime factor up to z. Survivors are automatically pairs of almost primes.

**Proposition 7.** *If z ≥ 3 and z<sup>s</sup> ≥ x, every survivor n ≤ x at level z satisfies Ω(n) < s and Ω(2n + 1) ≤ s.*

Here Ω counts prime factors with multiplicity. By Theorem 6, the survivors at level about x<sup>1/9</sup> number O(x/(log x)<sup>2</sup>). The sieve also controls where the prime factors of 2n + 1 lie. Sifting the progression of n with ℓ ∣ 2n + 1, for a prime ℓ above the sieving range, gives the bound of Proposition 4 with x replaced by x/ℓ + 1. Summing over ℓ needs only an upper estimate of Mertens type, Σ<sub>a<p≤b</sub> 1/p ≤ 8 log(log b/log a) + 8/log a for 2 ≤ a ≤ b, which follows from Chebyshev's bound by partial summation.

**Theorem 8.** *Let 0 < α < β ≤ 1/2. There are an integer M ≥ 19 with 1/M < α and an x<sub>0</sub> such that, with z = 2<sup>k</sup> and k = ⌊log<sub>2</sub> x⌋/M (roughly x<sup>1/M</sup>), for all x ≥ x<sub>0</sub> the number of prime survivors n ≤ x at level z for which 2n + 1 has a prime factor in (x<sup>α</sup>, x<sup>β</sup>] is at most*

(128 (M + 2)<sup>2</sup> (8 + 8/α) + 1)(log(β/α) + 1) · x/(log x)<sup>2</sup>.

The survivor condition matters. The same sieve, applied in one dimension to a single residue class, gives an explicit Brun–Titchmarsh inequality.

**Theorem 9.** *Let ℓ be an odd prime and a an integer with ℓ ∤ a. If x/ℓ ≥ 2<sup>256</sup>, the number of primes p ≤ x with p ≡ a (mod ℓ) is at most 26 x/((ℓ − 1) log(x/ℓ)).*

The sharp constant 2 is not claimed. Summing Theorem 9 over ℓ ∈ (x<sup>α</sup>, x<sup>β</sup>], with n ≡ (ℓ − 1)/2 (mod ℓ), bounds the full population with no survivor condition.

**Corollary 10.** *For 0 < α < β ≤ 1/2 and x larger than an explicit bound depending on α, the number of primes n ≤ x for which 2n + 1 has a prime factor in (x<sup>α</sup>, x<sup>β</sup>] is at most*

(416/(1 − β)) · (x/log x) · (log(β/α) + 1/(α log x)).

This is the true order. The sum of 1/ℓ over primes in (x<sup>α</sup>, x<sup>β</sup>] is about log(β/α), a constant, so no extra factor of log x appears. For (α, β) = (1/4, 1/2), the count divided by x/log x is 0.501, 0.498 and 0.494 at x = 10<sup>7</sup>, 10<sup>8</sup> and 10<sup>9</sup>, so about half of all primes n have such a factor. Restricting to survivors costs exactly one factor of log x: the survivors among them at level x<sup>1/10</sup>, divided by x/(log x)<sup>2</sup>, give 3.09, 3.51 and 3.29. No lower bound of order x/log x is proved; that would need Bombieri–Vinogradov-type input. Theorems 8 and 9 are upper bounds only. Chen's theorem rests on lower-bound sieves, level of distribution 1/2 and his switching argument, and passing from almost primes to primes runs into the parity problem \[3\].

## 6. Explicit constants

Theorem 6 already gives an explicit constant on the whole range, but a large one. This section improves it in two directions. Theorem 11 gives small constants from a threshold onwards, and Corollary 12 gives a moderate constant valid for every x ≥ 2. The proved pairs are:

| Range | Constant C in π<sub>SG</sub>(x) ≤ C x/(log x)<sup>2</sup> | Result |
|---|---|---|
| x ≥ 2 | 46 | Corollary 12 |
| x ≥ 2<sup>99</sup> | 28 | Theorem 11 |
| x ≥ 2<sup>160</sup> | 28 | Theorem 11 |
| x ≥ 2<sup>512</sup> | 24 | Theorem 11 |
| x ≥ 2<sup>1024</sup> | 20 | Theorem 11 |

They supersede the constants 20000 and 8000 of Theorem 6, which remain as the simplest complete argument. The two rows at 2<sup>99</sup> and 2<sup>160</sup> have the same constant: the second is the large-tail input of the first, re-proved with the denominator's quadratic coefficient exactly 1/3. Since a bound valid from one threshold holds at every later one, the rows first proved at the intermediate thresholds (48, then 40, then 30 at 2<sup>99</sup>, 40 at 2<sup>128</sup> and 2<sup>160</sup>, 30 at 2<sup>256</sup>) are superseded but remain valid, as do the all-range constants 200, 150, 110, 100, 84, 80, 70, 64, 60, 59, 55 and 50.

**A sharper denominator.** Lemma 5 loses in three places. It bounds the sum of 1/(ab) over odd a, b with ab ≤ R by the square √R × √R. It drops the even n from the expansion of D. And its error term R<sup>8</sup> forces R to be about x<sup>1/9</sup>. Each loss can be removed by elementary means.

For the first, let H<sub>odd</sub>(N) be the sum of 1/b over odd b ≤ N. Comparing 1/b with ½ log((b + 2)/b) gives H<sub>odd</sub>(N) ≥ ½ log(N + 1) + 1 − ½ log 3 for N ≥ 1. With F(a) = ¼ (max(log(R/a), 0))<sup>2</sup>, one checks log(R/a)/a ≥ F(a) − F(a + 2) for odd a ≤ R. Summing, the right-hand side telescopes, and the sum of log(R/a)/a over odd a ≤ R is at least (log R)<sup>2</sup>/4 + (1 − ½ log 3) log R + (log 3)<sup>2</sup>/4 for R ≥ 3. Writing Σ<sub>odd n ≤ R</sub> τ(n)/n as a sum of H<sub>odd</sub>(R/a)/a over odd a and combining the two bounds gives

Σ<sub>odd n ≤ R</sub> τ(n)/n ≥ (log R)<sup>2</sup>/8 + (9/20) log R + 7/20 for R ≥ 1.

For the second, h(2<sup>j</sup>m) = 2<sup>−j</sup>h(m), so the full sum at 2<sup>k</sup> is the odd part plus half the full sum at 2<sup>k−1</sup>. For the third, Σ 6<sup>ω(d)</sup> ≤ y(log y + 1)<sup>5</sup> over squarefree d ≤ y follows from τ<sub>6</sub>(d) ≥ 6<sup>ω(d)</sup>, which allows R close to x<sup>1/2</sup>.

Three further refinements enter the proofs of the sharper rows. First, the local factors at the primes 2 and 3 can be kept exact instead of being passed through the comparison h(n) ≥ τ(n)/n: in that comparison the 3-adic convolution contributes Σ (b + 1)/3<sup>b</sup> = 9/4, while the exact weight at 3 contributes Σ (2/3)<sup>b</sup> = 3, so the factor at 3 is 3 against 9/4, and keeping it exact raises the leading coefficient of the denominator bound from 1/4 to 1/3. The refined bound, proved for every k ≥ 2 when 2<sup>k</sup> ≤ z, is

D(z, 2<sup>k</sup>) ≥ (log 2<sup>k</sup>)<sup>2</sup>/3 + f<sub>1</sub> log 2<sup>k</sup> + f<sub>0</sub> − 4/2<sup>k</sup>,

with explicit constants f<sub>1</sub> ≈ −0.215 and f<sub>0</sub> ≈ 2.842. Second, the divisor-remainder estimate sharpens to

Σ<sub>d ≤ y, squarefree</sub> 6<sup>ω(d)</sup> ≤ y·Q<sub>6</sub>(log y),  Q<sub>6</sub>(x) = x<sup>5</sup>/120 + 5x<sup>4</sup>/24 + 5x<sup>3</sup>/3 + 5x<sup>2</sup> + 5x + 1,

for every y ≥ 1. The factor 1/5! that the crude convolution count drops is restored by inducting on the exact number of ordered factorisations into six factors, closing coefficient by coefficient at each level; no integrals enter. Third, part of the denominator mass beyond the coprime-to-6 initial segments can be accounted exactly through the prime-power factorisation at 2 and 3. Write n = 2<sup>a</sup>3<sup>b</sup>m with m prime to 6. Then rad(2<sup>a</sup>3<sup>b</sup>m) ≤ 2<sup>[a≥1]</sup>3<sup>[b≥1]</sup>m, so the powers of 2 and 3 cost nothing in the radical: for every a, b however large, 2<sup>a</sup>3<sup>b</sup>m contributes to the denominator sum whenever rad(m) ≤ R. The family {m, 2<sup>a</sup>m, 3<sup>b</sup>m, 2<sup>a</sup>3<sup>b</sup>m} with weights 1, 1, 2, 2 (the values of the geometric series in a and in b) therefore lower-bounds the denominator, its contribution factors exactly, and the resulting closed form, proved for every k ≥ 7 when 2<sup>k</sup> ≤ z, is

D(z, 2<sup>k</sup>) ≥ (log 2<sup>k</sup>)<sup>2</sup>/3 + c<sub>1</sub> log 2<sup>k</sup> + c<sub>0</sub> − 28·2<sup>−k</sup>((k log 2)/9 + 0.3087),

with explicit constants c<sub>1</sub> ≈ 1.133 and c<sub>0</sub> ≈ 0.680. The leading coefficient is again 1/3, but the linear coefficient is now positive, and the last term, the cost of the integer parts in the arguments 2<sup>k</sup>/3 and 2<sup>k</sup>/6, decays exponentially in k. No interval estimates enter any of the three refinements.

**Theorem 11.** *For every k ≥ 0 and z ≥ R = 2<sup>k</sup>,*

D(z, R) ≥ (log R)<sup>2</sup>/4 + (log R)/2 + 2/5,

*with the sharper forms of the preceding paragraph available for k ≥ 2 and k ≥ 7. Consequently π<sub>SG</sub>(x) ≤ C x/(log x)<sup>2</sup> for x ≥ x<sub>0</sub>, with (C, x<sub>0</sub>) = (28, 2<sup>99</sup>), (28, 2<sup>160</sup>), (24, 2<sup>512</sup>) and (20, 2<sup>1024</sup>). The earlier proved pairs (48, 2<sup>99</sup>), (40, 2<sup>128</sup>), (40, 2<sup>160</sup>) and (30, 2<sup>256</sup>) remain valid and follow from the 2<sup>99</sup> row.*

*Proof sketch.* The bound for D follows by induction on k from the recurrence and the bound for the odd divisor sum. No base computation is needed, since the margins in the inductive step are positive for every k. Write D<sub>k</sub> for the right-hand side with R = 2<sup>k</sup>, and ℓ = log 2. Proposition 4 with the sharper error, taking z = R = 2<sup>k</sup>, gives π<sub>SG</sub>(x) ≤ x/D<sub>k</sub> + E<sub>k</sub>, where E<sub>k</sub> = 4<sup>k</sup>Q<sub>6</sub>(2kℓ) + 2<sup>k</sup> + 1 does not depend on x. Multiply by (log x)<sup>2</sup>/x. If 2<sup>a</sup> ≤ x < 2<sup>b</sup>, then log x < bℓ, and the result is the fixed-level inequality

(F)  π<sub>SG</sub>(x) ≤ C<sub>k</sub>(a, b) x/(log x)<sup>2</sup>,  C<sub>k</sub>(a, b) = (bℓ)<sup>2</sup>/D<sub>k</sub> + E<sub>k</sub>(bℓ)<sup>2</sup>/2<sup>a</sup>.

A single k serves a whole range [2<sup>a</sup>, 2<sup>b</sup>). The first term grows with b, and the second is small once 2<sup>a</sup> is much larger than E<sub>k</sub>. So a range of x is covered by a few values of k, each on a short range. Above the largest range, k grows with log<sub>2</sub> x. Each constant C<sub>k</sub>(a, b) is a finite expression in log 2, and each is checked in Lean using rational bounds for log 2. For example, the threshold 2<sup>99</sup> uses k = 32, 33, 34, 35, 37, 39, 42, 46 and 52 on the nine dyadic ranges from [2<sup>99</sup>, 2<sup>100</sup>) to [2<sup>142</sup>, 2<sup>160</sup>), with constants at most 26.93. ∎

The method cannot go below 8C<sub>SG</sub> ≈ 10.6, since D(z, R) is asymptotic to (log R)<sup>2</sup>/(2C<sub>SG</sub>) and R is at most about x<sup>1/2</sup>. This is the constant Selberg obtained for twin primes in the same normalisation; Bombieri and Davenport halved it using the distribution of primes in progressions; see \[10\]. The constant 20 is about twice that limit and fifteen times the Hardy–Littlewood prediction C<sub>SG</sub> ≈ 1.32. The constant 28 from 2<sup>99</sup> improves the constant 8000 of Theorem 6 at the same threshold. At R = 2<sup>27</sup>, D(z, R) is 175.7 against the proved lower bound 138.6 of the family closed form (97.3 with the first clean form alone, 115.6 with the refined one).

**Corollary 12.** *For every x ≥ 2,*

π<sub>SG</sub>(x) ≤ 46 x/(log x)<sup>2</sup>.

*The earlier proved constants 200, 150, 110, 100, 84, 64 and 59, and the round intermediates 80, 70, 60, 55 and 50, are formalised as well and follow from this one.*

*Proof sketch.* The range x ≥ 2 splits into three parts.

*Small x: residue classes.* Let n > 5 be a Sophie Germain prime. Then n is odd and prime to 3 and 5. If n ≡ 1 (mod 3), then 3 divides 2n + 1, which is larger than 3. If n ≡ 2 (mod 5), then 5 divides 2n + 1, which is larger than 5. Both are impossible. Of the eight residues modulo 30 that are prime to 30, only 11, 23 and 29 remain. Each block of 30 consecutive integers therefore holds at most three such n, and with the Sophie Germain primes 2, 3 and 5 this gives π<sub>SG</sub>(x) ≤ x/10 + 6 for every x. The prime 7 excludes further classes in the same way: if n ≡ 3 (mod 7) then 7 divides 2n + 1, which is larger than 7. Only 15 residue classes modulo 210 remain admissible, of density 1/14, and counting them exactly over complete periods of 210, with the Sophie Germain primes 2, 3, 5 and 7, gives π<sub>SG</sub>(x) ≤ x/14 + 79/14 for every x. Since (log x)<sup>2</sup> ≤ x for x ≥ 1, it follows that π<sub>SG</sub>(x)(log x)<sup>2</sup>/x ≤ (log x)<sup>2</sup>/14 + 79/14. For 2 ≤ x < 2<sup>33</sup> this is less than (33 log 2)<sup>2</sup>/14 + 79/14 ≈ 43.02.

*Middle x: the fixed-level inequality.* For 2<sup>33</sup> ≤ x < 2<sup>99</sup>, apply (F) with D<sub>k</sub> the family closed form on fourteen ranges:

| k | range of x | C<sub>k</sub>(a, b) at most |
|---|---|---|
| 7 | [2<sup>33</sup>, 2<sup>34</sup>) | 45.04 |
| 7 | [2<sup>34</sup>, 2<sup>35</sup>) | 45.14 |
| 8 | [2<sup>35</sup>, 2<sup>36</sup>) | 45.31 |
| 8 | [2<sup>36</sup>, 2<sup>37</sup>) | 43.16 |
| 8 | [2<sup>37</sup>, 2<sup>38</sup>) | 43.04 |
| 8 | [2<sup>38</sup>, 2<sup>39</sup>) | 44.03 |
| 9 | [2<sup>39</sup>, 2<sup>41</sup>) | 43.59 |
| 9 | [2<sup>41</sup>, 2<sup>43</sup>) | 44.24 |
| 10 | [2<sup>43</sup>, 2<sup>46</sup>) | 43.59 |
| 11 | [2<sup>46</sup>, 2<sup>50</sup>) | 43.71 |
| 13 | [2<sup>50</sup>, 2<sup>56</sup>) | 44.14 |
| 15 | [2<sup>56</sup>, 2<sup>65</sup>) | 44.55 |
| 18 | [2<sup>65</sup>, 2<sup>78</sup>) | 44.87 |
| 24 | [2<sup>78</sup>, 2<sup>99</sup>) | 45.04 |

*Large x.* For x ≥ 2<sup>99</sup>, Theorem 11 gives the constant 28. ∎

The weaker counting bounds x/2 + 2 and x/6 + 3 give the constants 200, 150 and 110 in the same way, with fewer cases. The numerical floor of the cover above is 45.245 at the cutover 2<sup>33</sup>, so 46 is the best integer constant it permits. What further improvement needs is denominator mass, not a stronger counting bound: the counting bound now reaches into the sieve window, and the worst piece of the cover is a sieve piece, not the small range.

## 7. Rough companions

Call 2n + 1 *y-rough* if all of its prime factors exceed y. If 2n + 1 is x<sup>θ</sup>-rough and 2n + 1 < (⌊x<sup>θ</sup>⌋ + 1)<sup>k</sup>, then Ω(2n + 1) < k. For θ > 1/3 this forces 2n + 1 to be a prime or a product of two primes.

**Theorem 13.** *Let 0 < θ, M = ⌈1/θ⌉ + 20 and C(θ) = 128(M + 2)<sup>2</sup> + 2. For x above an explicit bound depending on θ:*

*(1) the number of primes n ≤ x with 2n + 1 x<sup>θ</sup>-rough is at most C(θ) x/(log x)<sup>2</sup>;*

*(2) if θ < 1/2, the number of primes n ≤ x with 2n + 1 = p<sub>1</sub>p<sub>2</sub>, where p<sub>1</sub> ≤ p<sub>2</sub> are primes and p<sub>1</sub> > x<sup>θ</sup>, is at most C(θ)(log(1/(2θ)) + 1) x/(log x)<sup>2</sup>.*

These are upper bounds of the expected order. Chen's method gives a lower bound for a closely related count, and Theorem 13 does not. The constants are crude.

## 8. Brun's lower-bound sieve for survivors

Everything so far is an upper bound. Brun's pure sieve \[2, 13\] also gives lower bounds: not for Sophie Germain primes, which no sieve can isolate, but for the survivors of the sieving process itself. This section formalises that lower bound with no analytic input anywhere, and then machine-checks exactly where the deep inputs of a Chen-type theorem would enter.

Sift the integers n ≤ x by the primes p ≤ z as in Section 4, and write S(x, z) for the number of survivors. Brun's truncation is a pointwise fact: for odd truncation level t,

S(x, z) ≥ Σ (−1)<sup>#s</sup> A(∏ s),

the sum over subsets s of the primes up to z with at most t members, where A(d) counts n ≤ x with d ∣ n(2n + 1). Each A(d) is exactly equidistribution of integers in residue classes, with no prime number theory, and the truncated sum splits into a main term and an explicitly bounded remainder. The main term compares against the Euler product V(z) = ∏<sub>p≤z</sub> (1 − ν(p)) by exact finite algebra with a Rankin-type tail bound. What remains is a lower bound for V(z), and the exponent on the answer is exactly the leading constant of the prime-reciprocal input.

**Lemma 14.** *For every n ≥ 4,*

Σ<sub>p≤n</sub> 1/p ≤ log log n + C,

*with leading constant exactly 1 and an explicit additive constant C ≈ 3.74.*

*Proof sketch.* Fully discrete elementary algebra: the exact swap Σ<sub>k≤n</sub> log k = Σ<sub>d≤n</sub> Λ(d)⌊n/d⌋, the prime form Σ<sub>p≤n</sub> (log p)/p ≤ log n + log 4 with Chebyshev's explicit θ(x) ≤ (log 4) x inside the error only, an exact discrete Abel decomposition with positive coefficients, and the exact telescope 1/(k log k) ≤ log log k − log log(k − 1). No integrals and no little-o machinery enter. ∎

An earlier formalised version used the cruder input Σ<sub>p≤z</sub> 1/p ≤ 8 log log z + 20; the leading constant 8 propagates through the dimension-2 Euler product and gives the exponent 16 in place of 2 below. Both endpoints remain formalised; the improvement is in the input, not the machine.

**Theorem 15.** *There are c > 0 and x<sub>0</sub> such that for all x ≥ x<sub>0</sub>, with z(x) = ⌊exp(log x/(320 log log x))⌋,*

S(x, z(x)) ≥ c x (log log x)<sup>2</sup>/(log x)<sup>2</sup>.

*Proof sketch.* Take the truncation level t(z) odd of size about 80 log log z. At the level z(x) the remainder constraint is met with half of log x to spare. The truncated main term is a positive proportion of the Euler product, and the Euler product satisfies V(z) ≥ c′/(log z)<sup>2</sup> by Lemma 14 through the per-prime comparison. Since log z(x) is log x/(320 log log x) up to lower-order terms, the factor 1/(log z)<sup>2</sup> is already (320 log log x)<sup>2</sup>/(log x)<sup>2</sup>: the logarithmic factors of the rate come from the subpower sieve level itself. ∎

The exponent 2 is the classical Brun rate. Two honest caveats define what Theorem 15 is not. First, z(x) grows more slowly than any positive power of x, so survival at this level does not bound the number of prime factors uniformly: the theorem is not a bounded almost-prime result. Second, survivors are integers whose companion pair has no small prime factor; the sieve cannot detect whether n itself is prime. What the theorem does give unconditionally is a positive-density-of-survivors statement with explicit level, and a factor-count corollary.

**Corollary 16.** *For unboundedly many n,*

Ω(n(2n + 1)) ≤ 3840 log log n.

*Proof sketch.* A survivor n counted by Theorem 15 can be taken in the upper dyadic range (√x, x]. Every prime factor of n(2n + 1) exceeds z(x), so Ω(n(2n + 1)) ≤ log(n(2n + 1))/log z(x), which is O(log log x) since log z(x) is log x up to a factor of order log log x. The constant 3840 is crude; no tightening was attempted. ∎

The factor count grows with n. This is the correct framing of the gap to Chen's theorem: Chen's method, with its level of distribution 1/2, weighted sieve and switching argument, produces primes p with 2p + 1 having at most two prime factors, a bounded factor count at prime arguments. The finite heart of that argument is the weighting device, and it is pure combinatorics.

**Theorem 17.** *Let z ≤ y and N < z y<sup>3</sup>. If m ≤ N has no prime factor below z and no squared prime factor in [z, y), and Chen's weight*

*w(m) = 1 − ½ #{p<sub>1</sub> ∈ [z, y) : p<sub>1</sub> ∣ m} − ½ #{m = p<sub>1</sub>p<sub>2</sub>p<sub>3</sub> : z ≤ p<sub>1</sub> < y ≤ p<sub>2</sub>, p<sub>1</sub>p<sub>2</sub><sup>2</sup> ≤ N} − #{m = p<sub>1</sub>p<sub>2</sub>p<sub>3</sub> : y ≤ p<sub>1</sub> ≤ p<sub>2</sub>, p<sub>1</sub>p<sub>2</sub><sup>2</sup> ≤ N}*

*is positive, then Ω(m) ≤ 2.*

This is the combinatorial core of Chen's theorem exactly as in the literature \[5, 11, 12\], machine-checked as finite arithmetic with no analytic content. The numerology N < z y<sup>3</sup> abstracts the classical exponents x<sup>1/10</sup> and x<sup>1/3−ε</sup>. The rest of Chen's method separates into what is elementary, which the formalisation discharges unconditionally, and what is genuinely analytic. The squarefull collisions of the weighting argument are elementary:

**Theorem 18.** *For 2 ≤ z, the number of primes p ≤ x for which 2p + 1 has no prime factor below z and some prime q ∈ [z, y) satisfies q<sup>2</sup> ∣ 2p + 1 is at most (2x + 1)/(z − 1).*

*Proof sketch.* Exact floor counting: the parametrisation m = 2p + 1 is injective, a union bound over q enlarges the witness primes to all integers, and the telescoping sum of inverse squares closes. No prime distribution input enters anywhere: the argument counts integers in residue classes, never primes. At the literature's parameters the bound is of order x<sup>9/10</sup>. ∎

**Theorem 19.** *Let z(x) = ⌊x<sup>1/10</sup>⌋ and y(x) = ⌊x<sup>19/60</sup>⌋. Then z(x) → ∞, the numerology 2x + 1 < z(x) y(x)<sup>3</sup> holds for every x > 48<sup>20</sup>, and for every c > 0 there is an extractible threshold x<sub>0</sub>(c) beyond which (2x + 1)/(z(x) − 1) < c x/(log x)<sup>2</sup>.*

*Proof sketch.* Explicit inequality chaining throughout, with no asymptotic machinery: the power-log comparison log x ≤ 30 x<sup>1/30</sup> for x ≥ 1, chained through real-power algebra, with the threshold (2700/c + 2)<sup>30</sup> visible in the proof; the numerology is the exponent sum 1/10 + 3 · 19/60 = 63/60 > 1 against the linear growth of 2x + 1. ∎

The exponent 19/60 is 1/3 − ε at ε = 1/60, inside the admissible polytope of the literature's constraints. Theorem 19 therefore exhibits the classical parameters concretely and shows the exception count is eventually dominated by *any* positive multiple of the weighted sum's scale: the parameter cluster of the argument is consistent, with explicit witnesses.

The algebraic heart of the method is machine-checked as exact finite algebra: twice Chen's weighted sum is exactly twice the main sifted count, minus the small-prime correction, minus the first triple-product correction and twice the second, the corrections in their switched forms. The analytic remainder input of the method is the well-factorable Bombieri–Vinogradov estimate: distribution in arithmetic progressions weighted by coefficient sequences factorisable at every level split. The formalisation defines well-factorability exactly as the literature does, proves the rearrangement algebra connecting the factored remainder to bilinear sums, and machine-checks that the pointwise bound sometimes imposed as an extra condition is in fact automatic. In the conditional chain these inputs appear as explicitly named hypotheses at sieve-output level, each named for the piece of the linear sieve with well-factorable error term that would discharge it; the transformation into the required sieve-output estimates is one theorem, that sieve, instantiated in four distinct chains, a specification recorded in the repository. From the hypotheses there are infinitely many primes p with 2p + 1 a product of at most two primes, and the chaining is machine-checked; the hypotheses themselves are unproved, nothing is assumed silently, and they are now exactly the analytic input, every elementary obligation of the chain discharged by theorems. The corresponding sieve dimension for the sequence 2p + 1 over odd primes is 1, and the shifted pair {n + 1, 2n + 3} of the literature application is admissible; both facts are proved.

**Theorem 20.** *For every sequence a of complex numbers supported in a window [M, M + N) and every Q ≥ 1,*

*Σ<sub>q≤Q</sub> Σ<sub>h mod q, (h,q)=1</sub> |Σ<sub>n</sub> a<sub>n</sub> e(hn/q)|² ≤ (πN + Q²) · Σ<sub>n</sub> |a<sub>n</sub>|²,*

*where e(t) = exp(2πit). In fact the sharper constant Q² + 2π⌊N/2⌋ is what is proved; the sharp constant N − 1 + Q² is not.*

*Proof sketch.* The Gallagher calculus route, machine-checked in full. The midpoint Sobolev inequality |f(x<sub>0</sub>)| ≤ (1/δ)∫|f| + (1/2)∫|f′| (by integration by parts against the tent weight on the two half-intervals), applied to |U|² on arcs of length δ = 1/Q² centred at the Farey points; the arcs are disjoint modulo one since distinct Farey fractions are circularly separated by at least 1/Q², the wraparound at the end of the circle handled explicitly, so the arc integrals sum to at most the integral over the whole circle; the cross term is separated by Cauchy–Schwarz for integrals into the two Parseval identities ∫|U|² = Σ|a<sub>n</sub>|² and ∫|U′|² = 4π²Σ(n − m<sub>0</sub>)²|a<sub>n</sub>|², the frequency deviation |n − m<sub>0</sub>| ≤ ⌊N/2⌋ at the integer centre m<sub>0</sub>, the integrality of the centre being exactly what keeps the translated sum periodic on the circle. ∎

This is an unconditional inequality about finite exponential sums, with no arithmetic content beyond the coprimality of the Farey fractions. It is not a distribution estimate, it proves nothing about primes in arithmetic progressions by itself, and it advances no Chen-type claim. It is recorded here because it is the first machine-checked piece of the machinery that would enter the proofs of the analytic inputs named above: the additive large sieve feeds the character form, which feeds the bilinear estimates inside the proofs of distribution in arithmetic progressions. The constant is the relaxed one the Gallagher method delivers; the project's audit of how the large sieve is consumed in Bombieri–Vinogradov-type arguments records that the constant in the N coefficient passes verbatim through the character-form amplification but is absorbed in every actual consumption, all of which is unspecified-constant analysis. That expectation has since been borne out in the project's own consumption: Theorem 24 uses the relaxed constant and still closes with an explicit one.

**Theorem 21.** *For every sequence a of complex numbers supported in a window [M, M + N) and every Q ≥ 1,*

*Σ<sub>q≤Q</sub> (q/φ(q)) Σ<sub>χ mod q primitive</sub> |Σ<sub>n</sub> a<sub>n</sub> χ(n)|² ≤ (πN + Q²) · Σ<sub>n</sub> |a<sub>n</sub>|²,*

*and in fact with the constant Q² + 2π⌊N/2⌋ of Theorem 20.*

*Proof sketch.* The passage from Theorem 20 is direct, with no duality argument and no Cauchy–Schwarz step. For a primitive character χ mod q the Gauss-sum expansion χ(n) τ(χ̄) = Σ<sub>h mod q</sub> χ̄(h) e(hn/q) holds for every integer n, coprime to q or not, so τ(χ̄) · Σ a<sub>n</sub> χ(n) = Σ<sub>h</sub> χ̄(h) S(h/q) with S the exponential sum of Theorem 20, and |τ(χ̄)|² = q. Enlarging the sum over primitive characters to all characters mod q only adds non-negative terms, and orthogonality of characters then gives, as an exact equality, φ(q) Σ<sub>(h,q)=1</sub> |S(h/q)|². The weight q/φ(q) cancels the factor φ(q)/q, and the sum over q ≤ Q is exactly the left side of Theorem 20. The constant therefore passes through unchanged. ∎

The Gauss-sum norm |τ(χ)|² = q at composite moduli is taken from mathlib, where it is proved through the functional equation of the Dirichlet L-function; an elementary finite Fourier derivation exists but was not written. The sum over all characters of all moduli up to Q is also machine-checked to regroup by conductor, each character being induced by a unique primitive character of its conductor, a bookkeeping identity needed for the coprime form of the large sieve. Like Theorem 20, Theorem 21 is an inequality about finite sums, with no arithmetic content beyond character orthogonality and Gauss sums.

**Theorem 22.** *For every sequence a of complex numbers supported in a window [M, M + N) and every Q ≥ 1, writing Z(q, a) = Σ<sub>n≡a (q)</sub> a<sub>n</sub> for the windowed class sum,*

*Σ<sub>q≤Q</sub> q · Σ<sub>(a,q)=1</sub> |Z(q, a) − (1/φ(q)) Σ<sub>(n,q)=1</sub> a<sub>n</sub>|² ≤ Q(Q + N) · Σ<sub>n</sub> |a<sub>n</sub>|²,*

*with constant exactly 1.* The proof gives the sharper form NQ + Q(Q + 1)/2, by summing a per-modulus bound over q ≤ Q; that form is not stated as a separate formal result.

*Proof sketch.* Elementary throughout; no sieve input enters anywhere. The mean subtracted is the coprime mean, so the variance expansion is exact and the cross term collapses: the squared deviations sum to Σ<sub>(a,q)=1</sub> |Z(q, a)|² − φ(q)|M<sub>q</sub>|² ≤ Σ |Z(q, a)|². Each class meets the length-N window in at most N/q + 1 integers, since two elements of one class inside a length-≤-q interval would differ by a positive multiple of q below q. Cauchy–Schwarz per class, the exact partition of the coprime integers into the coprime classes, and multiplication by q give the per-modulus bound (N + q) · Σ<sub>n</sub> |a<sub>n</sub>|². Summing over q ≤ Q closes at NQ + Q(Q + 1)/2 ≤ Q(Q + N). ∎

This is the coprime form of the large sieve in its unconditional baseline part, Harper's Theorem 7.2 part 1, and its content is precisely that no large sieve is needed for it: no characters, no Gauss sums and no divisor expansions enter the proof. Like Theorems 20 and 21 it is an inequality about finite sums of arbitrary coefficients, not a distribution estimate. It was the first of the registered analytic-input obligations to be discharged. Part 2 of the same theorem in the literature, the equidistribution-conditional refinement where genuine sieve content enters, is not proved here, and the route taken below does not need it.

What lies between Theorem 21 and the distribution inputs was first audited, then built. Tracing the literature proofs of those inputs placed them within classical Bombieri–Vinogradov territory: the character large sieve, elementary bilinear identities and the Siegel–Walfisz theorem, with no spectral or Kloosterman input. The Siegel–Walfisz theorem is the one ingredient of a different kind. It rests on zero-free regions and Siegel's theorem and is ineffective, so any derivation along these lines carries a non-effective constant at the small moduli, ending the explicit-constants discipline of the sieve sections at exactly that point. Along the way the project machine-checked the variance identity behind the coprime large sieve, the reduction of imprimitive characters to their primitive inducers, and the divisor-arithmetic inputs of the assembly, at exact elementary strengths: the sums of r/φ(r) and 1/φ(r) up to R are at most eR and e(1 + log R), the divisor-square sum up to N is at most N(1 + log N)<sup>4</sup>, and the dyadic-absorption series is summed in closed form. A first route, through Harper's general-sequence form of the coprime large sieve, stalled. A full literature extraction found no classical proof of its part 2 in the generality the statement uses, and a paper-level test suggested, in a way that depends on the arrangement, that the dilated pieces it produces cannot be controlled by coprime-class input. The project therefore switched to Koukoulopoulos's frame \[13, ch. 26\]. Its type-II estimate, Theorem 26.6, holds for general sequences with the primitive-character large sieve as its only non-elementary input, and the convolution structure of Vaughan's decomposition makes the coprimality condition factor at no cost. The rest of this section follows that frame: the Perron lemma, the type-II estimate, Vaughan's identity, the type-I bounds and the assembly, conditional on the small-conductor input that carries the Siegel–Walfisz theorem.

The type-II estimate is now proved. Its one analytic tool beyond Theorem 21 is Perron's truncated inversion formula, which the project had not formalised before.

**Lemma 23.** *Let y > 0, α > 0 and T ≥ 1. If y ≠ 1, then*

*|(1/2πi) ∫<sub>α−iT</sub><sup>α+iT</sup> y<sup>−s</sup> ds/s − 1<sub>y<1</sub>| ≤ 2 y<sup>−α</sup>/max(1, T|log y|).*

*For y = 1 the integral equals arctan(T/α)/π, which lies within α/(πT) of 1/2.*

*Proof sketch.* Close the segment into a rectangle, to the left when y < 1 and to the right when y > 1. On the left the pole at s = 0 contributes exactly 1. This is computed directly from the arctan values of the integral of 1/s along the rectangle's boundary, so no residue theorem is needed. On the right, Cauchy–Goursat gives 0. The horizontal sides and the far side are estimated elementarily, and the far side is moved to infinity. When T|log y| < 1, a rectangle of width T and a length-times-supremum bound replace the logarithmic estimate. When α ≥ T, the segment itself is short enough to bound directly. Each case gives a constant at most 1 + 1/π, so 2 works uniformly. ∎

**Theorem 24.** *Let f and g be complex sequences supported on [1, M] and [1, N]. Then for x ≥ 2 and Q ≥ 1,*

*Σ<sub>q≤Q</sub> (q/φ(q)) Σ<sub>χ mod q primitive</sub> max<sub>y≤x</sub> |Σ<sub>n≤y</sub> (f ∗ g)(n) χ(n)| ≤ 150 (√(MN) + Q√M + Q√N + Q<sup>2</sup>)(log x) ‖f‖<sub>2</sub> ‖g‖<sub>2</sub>,*

*Proof sketch.* This is Koukoulopoulos's argument \[13, Theorem 26.6\], with the constants made explicit. Only n ≤ x matter, so f and g may be cut off at x, and then M, N ≤ x without loss. Evaluating the truncation at y + ½ ensures that no product mn equals the cut-off, which keeps |log((y + ½)/(mn))| ≥ 1/(4y). Lemma 23 with α = 1/log x and T = x<sup>2</sup> then turns the condition mn ≤ y + ½ into an integral over t. The double sum factors into twisted sums F<sub>t</sub>(χ)G<sub>t</sub>(χ), with an error of at most 8e<sup>2</sup>(y + ½)/x<sup>2</sup> for each pair (m, n). For each t, Cauchy–Schwarz and Theorem 21, applied once to each twisted sequence, bound the sum over moduli and characters uniformly in t. The twist has modulus at most 1, so it does not increase the ℓ<sup>2</sup> norms. Finally, ∫<sub>−x²</sub><sup>x²</sup> dt/max(α, |t|) ≤ 2 + 6 log x, and the constants collect to (9/2)e<sup>2</sup> + 10e<sup>2</sup>/log 2 < 150. ∎

Like Theorems 20–22, Theorem 24 is an inequality about arbitrary sequences. It has no arithmetic content beyond character orthogonality and the large sieve. It is not a distribution estimate and proves nothing about primes. Its only non-elementary input is Theorem 21.

**On the bracket.** The source prints the middle terms as √M·Q and √N·Q, with each radical covering M or N alone. An earlier registration of this target in the project's obligation register read them as √(MQ) and √(NQ). That form is stronger than the argument gives, and a numerical test indicates that it is false. The project's obligation in that form is therefore recorded as not discharged and listed among the corrections. Theorem 24 is the statement in the form the source and its proof support, and the obligation re-registered in that form is discharged. Every use the project's earlier analysis made of the misread bracket was re-derived with the true one, and each survives, as does the book's own deduction of the Bombieri–Vinogradov theorem from Theorem 24, which uses it in the printed form.

Theorem 24 applies to convolutions of general sequences. The prime sequence acquires that structure through Vaughan's identity, which is exact algebra.

**Lemma 25.** *For all real U and V and every n ≥ 1,*

*Λ(n) = Λ<sub>≤U</sub>(n) + (μ<sub>≤V</sub> ∗ log)(n) − (μ<sub>≤V</sub> ∗ Λ<sub>≤U</sub> ∗ 1)(n) + Λ<sup>♭</sup>(n),  Λ<sup>♭</sup> = μ<sub>>V</sub> ∗ Λ<sub>>U</sub> ∗ 1,*

*where Λ<sub>≤U</sub> and Λ<sub>>U</sub> are Λ restricted to n ≤ U and n > U, and similarly for μ.*

*Proof sketch.* Expand (μ − μ<sub>≤V</sub>) ∗ (Λ − Λ<sub>≤U</sub>) ∗ 1 using Λ ∗ 1 = log and μ ∗ 1 = δ. ∎

For n ≤ x and r ≥ 1, cutting the first factor of Λ<sup>♭</sup> into dyadic blocks gives the exact decomposition Λ<sup>♭</sup>(n)1<sub>(n,r)=1</sub> = Σ<sub>j</sub> (α<sub>j</sub> ∗ β<sub>j</sub>)(n). Here α<sub>j</sub>(k) = (Λ<sub>>U</sub> ∗ 1)(k)·1[K<sub>j−1</sub> < k ≤ K<sub>j</sub>]·1<sub>(k,r)=1</sub> and β<sub>j</sub>(ℓ) = μ<sub>>V</sub>(ℓ)·1[ℓ ≤ x/K<sub>j−1</sub>]·1<sub>(ℓ,r)=1</sub>, where K<sub>j</sub> = 2<sup>j</sup>. The cut-off on ℓ removes no term, so the identity is exact. Applying Theorem 24 to each block gives the bilinear part of the Bombieri–Vinogradov argument for the primes.

**Theorem 26.** *For x, Q ≥ 2, U, V ∈ [1, x] and every natural number r,*

*Σ<sub>q≤Q</sub> (q/φ(q)) Σ<sub>χ mod q primitive</sub> max<sub>y≤x</sub> |Σ<sub>n≤y</sub> Λ<sup>♭</sup>(n)χ(n)1<sub>(n,r)=1</sub>| ≤ 1800 (x + Qx/√U + Qx/√V + Q<sup>2</sup>√x)(log x)<sup>3</sup>.*

*Proof sketch.* This is Koukoulopoulos's Corollary 26.7 \[13\]. A block with 2<sup>j</sup> ≤ U, or with x/2<sup>j−1</sup> ≤ V, vanishes identically. For any other block, Theorem 24 with M = 2<sup>j</sup> and N = ⌊x/2<sup>j−1</sup>⌋ applies, together with |α<sub>j</sub>| ≤ log and |β<sub>j</sub>| ≤ 1. Each block is then at most 600(x + Qx/√U + Qx/√V + Q<sup>2</sup>√x)(log x)<sup>2</sup>, and there are at most 3 log x blocks. ∎

Theorem 26 is the type-II half of the Bombieri–Vinogradov theorem for the primes, with an explicit constant. It is not a distribution estimate. What it leaves open is the short pieces Λ − Λ<sup>♭</sup> and the small-conductor characters. The short pieces need no analytic input at all.

Write Δ<sub>f</sub>(y; q, a) = Σ<sub>n≤y, n≡a (q)</sub> f(n) − (1/φ(q)) Σ<sub>n≤y, (n,q)=1</sub> f(n) for the discrepancy of a sequence f in a progression.

**Theorem 27.** *Let v ≥ 0, let f be supported on [1, D], and let x ≥ 2, q ≥ 1 and (a, q) = 1. Then*

*|Δ<sub>g</sub>(x; q, a)| ≤ 2 (log x)<sup>v</sup> Σ<sub>k≤D</sub> |f(k)|  for g = f ∗ (log)<sup>v</sup>.*

*Consequently, writing Λ<sup>♯</sup> = μ<sub>≤V</sub> ∗ log − Λ<sub>≤U</sub> ∗ μ<sub>≤V</sub> ∗ 1, for U, V ≥ 1 and x ≥ 2,*

*max<sub>y≤x</sub> max<sub>(a,q)=1</sub> |Δ<sub>g</sub>(y; q, a)| ≤ 3 UV log x  for g = Λ<sup>♯</sup>,*

*and the same maximum is at most (log 4 + 4) U for g = Λ<sub>≤U</sub>.*

*Proof sketch.* Expanding the convolution gives Σ<sub>d</sub> f(d) times a weighted count of m ≤ y/d in one residue class. If (d, q) > 1 the count is empty, because (a, q) = 1. If (d, q) = 1, the class and the average over the φ(q) coprime classes differ by at most (log y)<sup>v</sup>, since the elements of two residue classes interleave and the weight is increasing. For Λ<sup>♯</sup>, the coefficients μ<sub>≤V</sub> are bounded by 1 and supported on [1, V], and Λ<sub>≤U</sub> ∗ μ<sub>≤V</sub> is bounded by log and supported on [1, UV]. The bound for Λ<sub>≤U</sub> is Chebyshev's. ∎

This is Koukoulopoulos's Theorem 26.2 and Corollary 26.3 \[13\]. Summed over q ≤ Q, it gives the contributions 3Q·UV log x and (log 4 + 4)Q√x (for U ≤ √x) that enter his proof of the Bombieri–Vinogradov theorem. Together with Theorem 26, both the bilinear and the short pieces of that proof are now machine-checked with explicit constants. What remains is the small-conductor characters, where the Siegel–Walfisz theorem enters and explicit constants end. The assembly of all the pieces is machine-checked, conditional on that input.

**Hypothesis (S).** *For all A, C ≥ 1 there are K > 0 and x<sub>0</sub> such that for integers x ≥ x<sub>0</sub>, U ∈ [1, x], V ∈ [e<sup>√log x</sup>, x], every q ≤ (log x)<sup>C</sup>, every character χ mod q and every r ≤ x,*

*max<sub>y integer, √x≤y≤x</sub> |Σ<sub>n≤y</sub> Λ<sup>♭</sup>(n) χ(n) 1<sub>(n,r)=1</sub>| ≤ K x/(log x)<sup>A</sup>.*

This is the shape of Koukoulopoulos's Theorem 26.4 \[13\]. The book sketches its proof from Corollary 13.4 and leaves the details as an exercise. Theorem 29 below writes them out.

**Theorem 28.** *Assume Hypothesis (S). Then for every A ≥ 1 there are B, K > 0 and x<sub>0</sub> such that for integers x ≥ x<sub>0</sub> and Q ≤ √x/(log x)<sup>B</sup>,*

*Σ<sub>q≤Q</sub> max<sub>y≤x</sub> max<sub>(a,q)=1</sub> |Δ<sub>Λ</sub>(y; q, a)| ≤ K x/(log x)<sup>A</sup>.*

*Proof sketch.* Write Λ = Λ<sub>≤U</sub> + Λ<sup>♯</sup> + Λ<sup>♭</sup> with U = V = e<sup>√log x</sup>. Theorem 27 handles the first two pieces. For Λ<sup>♭</sup> and y < √x, a trivial bound suffices. For y ≥ √x, expand Δ in the non-principal characters and replace each character by the primitive character ξ mod d that induces it, carrying a coprimality condition. Then regroup q = dm using φ(dm) ≥ φ(d)φ(m). Conductors d ≤ (log x)<sup>A+5</sup> are bounded by Hypothesis (S). Larger conductors are bounded in dyadic ranges by Theorem 26, and the sum of 1/φ(m) is at most e(1 + log Q). The remaining inequalities, comparing e<sup>√log x</sup> with powers of log x, hold for all large x. ∎

Theorem 28 is the Bombieri–Vinogradov theorem for Λ in the form (26.5) of \[13\], with the maximum over all y ≤ x. The proof takes B = A + 3, as in \[13\], but the formal statement asserts only that some B works. Without Hypothesis (S) it proves nothing about primes in progressions. It is not a statement about Sophie Germain primes. By itself it is not the weighted, level-of-distribution input that a Chen-type theorem for 2p + 1 needs; Theorem 33 below derives the level-1/2 part of that input from it.

**Hypothesis (M).** *For all A, C ≥ 1 and 0 < ε ≤ 1/2 there are K > 0 and x<sub>0</sub> such that for integers x ≥ x<sub>0</sub> and all q, a, m with 1 ≤ q ≤ (log x)<sup>C</sup>, m ≥ 1 and ω(m) ≤ exp((log x)<sup>1−ε</sup>),*

*|Σ<sub>n≤x, n≡a (mod q), (n,m)=1</sub> μ(n)| ≤ K x/(log x)<sup>A</sup>.*

This is Koukoulopoulos's Corollary 13.4 \[13\], in a form that his printed statement implies. The book proves it from a mean-value theorem for multiplicative functions (Theorem 13.2) and the Siegel–Walfisz theorem (Theorem 12.1), so K is not effective. In the formal development it follows from the Siegel–Walfisz theorem (Theorems 30 and 32), which Theorem 41 proves.

**Theorem 29.** *Hypothesis (M) implies Hypothesis (S). Hence Theorem 28 holds under Hypothesis (M).*

*Proof sketch.* Write Λ<sup>♭</sup> = (1 ∗ Λ<sub>>U</sub>) ∗ μ<sub>>V</sub> with the Möbius variable inside. The restricted sum becomes Σ<sub>k≤y</sub> a(k) χ(k) 1<sub>(k,r)=1</sub> M(⌊y/k⌋), where |a(k)| ≤ log k and M(t) is the sum of μ(ℓ) χ(ℓ) 1<sub>(ℓ,r)=1</sub> over V < ℓ ≤ t. Split M by the class of ℓ mod q. Each class contributes a difference of two sums of the kind in Hypothesis (M), at sizes s ≥ ⌊V⌋, so log s ≥ (√log x)/2. At such sizes q ≤ (log s)<sup>2C+1</sup>, ω(r) ≤ 2 log x ≤ exp((log s)<sup>1/2</sup>), and (log s)<sup>−A′</sup> ≤ 2<sup>A′</sup> (log x)<sup>−A′/2</sup>. Taking A′ = 2(A + C + 2) and summing over the q classes and over k ≤ y gives Hypothesis (S). The case r = 0 is trivial. ∎

So the one unproved input behind Theorem 28 is now Hypothesis (M), a statement the book proves, rather than Hypothesis (S), which it leaves as an exercise. Theorem 29 writes out that exercise; it is not a new result.

The book's own proof of Corollary 13.4 is also formalised. It uses two inputs.

**Hypothesis (SW)** (Siegel–Walfisz). *For every A > 0 there are C, c > 0 and x<sub>0</sub> such that for integers x ≥ x<sub>0</sub>, 1 ≤ q ≤ (log x)<sup>A</sup> and (a, q) = 1,*

*|π(x; q, a) − li(x)/φ(q)| ≤ C x e<sup>−c√log x</sup>.*

This is Koukoulopoulos's Theorem 12.1 \[13\], in a form that his printed statement implies; li(x) is the integral of 1/log t from 2 to x. Its proof rests on Siegel's theorem, so C is not effective. It is proved here in Theorem 41.

**Hypothesis (T).** *Let κ ∈ {0, −1}, ε > 0 and J ≥ 1. Suppose f is multiplicative, |f(n)| ≤ 1, Q ≥ 2, and for every A > 0 there is C<sub>A</sub> with*

*|Σ<sub>p≤x</sub> f(p) log p − κx| ≤ C<sub>A</sub> x/(log x)<sup>A</sup> for all x ≥ Q.*

*Then Σ<sub>n≤x</sub> f(n) ≪ x (log Q)<sup>J+1</sup>/(log x)<sup>J+1−κ</sup> for integers x ≥ exp((log Q)<sup>1+ε</sup>), with an implied constant depending only on ε, J, κ and the constants C<sub>A</sub>.*

This is the case k = 1, κ ∈ {0, −1} of Koukoulopoulos's Theorem 13.2 \[13\], a mean-value theorem for multiplicative functions. Its main terms carry the factor 1/Γ(κ − j), which vanishes at these κ (his Remark 13.3), so only the error term remains. Its proof in the book uses complex analysis and the non-vanishing of ζ(s) on Re s = 1. That proof is not formalised here; Theorems 31 and 32 below give an elementary route to the case used, from Hypothesis (SW).

**Theorem 30.** *Hypotheses (T) and (SW) imply Hypothesis (M). Hence Theorem 28 holds under Hypotheses (T) and (SW).*

*Proof sketch.* Following \[13\]: with d = (a, q), the sum in Hypothesis (M) is μ(d) times a sum over a reduced class mod q/d, with the coprimality condition widened to dm. Expand that class in characters χ mod q/d, and apply Hypothesis (T) to f = 1<sub>(n,dm)=1</sub> μ χ, with κ = −1 for the principal character and κ = 0 otherwise. Its hypothesis on primes follows from Hypothesis (SW). Partial summation turns prime counts into sums of log p, orthogonality turns classes into characters, and the primes dividing dm cost at most ω(dm) log x. The condition on ω(m) is what keeps that cost small, and fixes Q. The book leaves the partial-summation step to the reader; the formal proof writes it out. ∎

So the one assumption behind Theorem 28 that mentions primes is now Hypothesis (SW). Hypothesis (T) is a statement about multiplicative functions in general.

Half of Hypothesis (T) is now proved. Write τ<sub>k</sub> for the k-fold divisor function.

**Theorem 31.** *Let k ∈ {1, 2} and A ≥ k. There are c<sub>1</sub>, c<sub>2</sub> ≥ 0 such that for every multiplicative f with |f| ≤ τ<sub>k</sub> and every M ≥ 0, if |Σ<sub>p≤x</sub> f(p) log p| ≤ M x/(log x)<sup>A</sup> for all x ≥ 2, then |Σ<sub>n≤x</sub> f(n)| ≤ (c<sub>1</sub>M + c<sub>2</sub>) x/(log x)<sup>A−k+1</sup> for all integers x ≥ 2. In particular the case κ = 0 of Hypothesis (T) holds, for all integers x ≥ 2.*

*Proof sketch.* This is Koukoulopoulos's Exercise 14.8 \[13\], with the dependence on M made explicit. Write f = τ<sub>f</sub> ∗ r<sub>f</sub>, where τ<sub>f</sub>(p<sup>m</sup>) is the binomial coefficient of f(p) + m − 1 over m and r<sub>f</sub> is supported on squarefull numbers with Σ |r<sub>f</sub>(n)| n<sup>−3/4</sup> bounded. For F = τ<sub>f</sub>, the function Λ<sub>F</sub> defined by F log = Λ<sub>F</sub> ∗ F satisfies |Λ<sub>F</sub>| ≤ kΛ, and Σ<sub>n≤x</sub> F(n) log n = Σ<sub>ab≤x</sub> Λ<sub>F</sub>(a)F(b). Split at a ≤ x<sup>ε</sup> and argue by strong induction on x. The small-a range returns at most a quarter of the inductive constant, M enters only through the large-a range and only linearly, and passing from F log to F costs a factor 1/log x. For the case κ = 0 of (T), the prime-sum hypothesis below Q follows from Chebyshev's bound θ(x) ≤ x log 4, with M = C<sub>J+1</sub> + (log 4)(log Q)<sup>J+1</sup>. ∎

Theorem 31 is unconditional and elementary. Its hypothesis is that the prime sum is already small, so by itself it says nothing about the distribution of primes. The case κ = −1 needs an input about primes.

**Theorem 32.** *(a) Suppose that for every A > 0 there is C<sub>A</sub> with |ψ(y) − y| ≤ C<sub>A</sub> y/(log y)<sup>A</sup> for all y ≥ 2. Then for every A > 0, Σ<sub>n≤x</sub> μ(n) ≪<sub>A</sub> x/(log x)<sup>A</sup> for all integers x ≥ 2, and the case κ = −1 of Hypothesis (T) holds. (b) Hypothesis (SW) implies the hypothesis of (a). Hence Hypothesis (SW) implies Hypothesis (T), and Theorem 28 holds under Hypothesis (SW) alone.*

*Proof sketch.* For (a), μ log = −μ ∗ Λ = −μ ∗ (Λ − 1) − δ, and Σ<sub>b≤y</sub> (Λ(b) − 1) = ψ(y) − ⌊y⌋ is small. Split the convolution at b ≤ x<sup>ε</sup> and argue by strong induction on x as in Theorem 31. The small-b range costs a factor 2ε(1 − ε)<sup>−A</sup> of the inductive constant, so the saving A is not reduced. For the case κ = −1, write f = μ ∗ g with g = f ∗ 1, as in Koukoulopoulos's Exercise 14.9 \[13\]. Then |g| ≤ τ<sub>2</sub>, and the prime sum of g is the prime sum of f plus θ(x), which is small, so Theorem 31 with k = 2 bounds the partial sums of g. Split Σ f(n) = Σ<sub>ab≤x</sub> g(a)μ(b) by the hyperbola method, and use the range x ≥ exp((log Q)<sup>1+ε</sup>) to trade powers of log Q for powers of log x. For (b), Hypothesis (SW) at q = 1 gives π(x) = li(x) + O(x e<sup>−c√log x</sup>), partial summation gives the same error for θ, ψ − θ ≪ √x (log x)<sup>2</sup>, and a trivial bound covers small y. ∎

The deduction in (a) of a Möbius bound from the Prime Number Theorem with log-power error is a standard kind of elementary argument, written out here; it is not new. So Theorem 28, the Bombieri–Vinogradov theorem for the primes, is machine-checked conditional on the Siegel–Walfisz theorem alone, and Hypotheses (S), (M) and (T) are all consequences of it in the formal development. The Siegel–Walfisz theorem is proved in Theorem 41. Its proof rests on Siegel's theorem, so no constant in Theorem 28 is effective.

The Chen chain of this section needs distribution input for the sequence 2p + 1 itself. Write R(x, r) for the number of primes p ∈ (x, 2x] with r ∣ 2p + 1, minus (1/φ(r)) Σ<sub>x≤n<2x</sub> 1/log(n + 1).

**Theorem 33.** *Assume Hypothesis (SW). For every A > 0 and ε > 0, and all large integers x,*

*Σ<sub>r ≤ Q, r odd</sub> |R(x, r)| ≤ x/(log x)<sup>A</sup>, where Q = 2x<sup>1/2−ε</sup>,*

*and the same bound holds for |Σ c<sub>r</sub> R(x, r)| over any set of odd r ≤ 2x<sup>1/2−ε</sup> with |c<sub>r</sub>| ≤ τ(r). Consequently the well-factorable distribution hypothesis 6.3(1) of Matomäki and Shao \[12\] for 2p + 1 at level x<sup>1/2−ε</sup>, in both of its coefficient shapes, holds, and so do the type-I and type-II forms of the remainder sum named in the conditional chain.*

*Proof sketch.* For odd r, r ∣ 2p + 1 exactly when p ≡ (r − 1)/2 (mod r), a class coprime to r. Theorem 28 at 2x + 1 bounds the discrepancies of Λ against the coprime mean. The Prime Number Theorem with log-power error (Theorem 32) replaces the coprime mean by t/φ(r) up to the primes dividing r. Prime powers are negligible, partial summation passes from θ to π with the maximum over t, and the sum of 1/log(n + 1) differs from li by O(1). For weights bounded by τ(r), Cauchy–Schwarz against the trivial bound |R(x, r)| ≪ x/φ(r) and Σ τ(r)<sup>2</sup>/φ(r) ≪ (log x)<sup>4</sup> reduces to the unweighted sum. Well-factorable coefficients of level x<sup>1/2−ε</sup> are bounded by 1, those in convolution form by τ, and grouping the bilinear sums by d = mn gives coefficients bounded by τ(d). ∎

At level x<sup>1/2−ε</sup> well-factorability is not needed; it matters only beyond level 1/2. So the conditional chain for 2p + 1 now assumes Hypothesis (SW), the distribution of the switched almost-prime sums (Hypothesis 6.3(2) of \[12\]), a non-concentration condition, and the linear sieve with its constant comparison, which is where the positivity of Chen's weighted sum is decided. No positive weighted count is proved here. The non-concentration condition of the chain, as registered, turned out to hold trivially at this instance, since the two counts it compares coincide; the density it was meant to carry is not part of the statement, and the repository records this as a correction.

A positive count of a weaker kind is within reach without the linear sieve. The fundamental lemma of sieve theory is formalised in the following form.

**Theorem 34.** *Let P be a finite set of primes at most y, and g a function on P with 0 ≤ g < 1 such that for 3/2 ≤ v ≤ y,*

*∏<sub>q∈P, q>v</sub> (1 − g(q))<sup>−1</sup> ≤ (1 + C/log v) log y/log v,*

*and let 2 ≤ w ≤ y with C/log w ≤ 1/10000. There is a family 𝒟 of subsets S of P, each with log ∏<sub>q∈S</sub> q ≤ (799/201) log y + (log 4) w, such that the following holds. If (a<sub>i</sub>) is a finite sequence of positive integers and X ≥ 0, and for every S ∈ 𝒟 the number of i with ∏<sub>q∈S</sub> q ∣ a<sub>i</sub> equals X ∏<sub>q∈S</sub> g(q) + R<sub>S</sub>, then*

*#{i : no q ∈ P divides a<sub>i</sub>} ≥ (X/5) ∏<sub>q∈P</sub> (1 − g(q)) − Σ<sub>S∈𝒟</sub> |R<sub>S</sub>|.*

*Proof sketch.* This is Koukoulopoulos's Theorem 19.1 \[13\] in dimension one, in a weaker form with a fixed constant. Truncate the Möbius inversion of the indicator by Brun's device at the thresholds y raised to the powers α<sup>j</sup>, with α = 299/500, so that the weights λ<sup>−</sup> satisfy λ<sup>−</sup> ∗ 1 ≤ 1<sub>n=1</sub> on integers built from P, and are supported on the family 𝒟. The main-term loss is a series in the elementary symmetric sums of g over the primes above each threshold. The dimension condition bounds each term, and the series is at most 0.7925, from an exact partial sum of nineteen terms and a Stirling bound for the tail. ∎

It is unconditional and has no arithmetic content of its own. Applied to the sequence 2p + 1, with Theorem 33 as the remainder input, it gives a lower bound for primes.

**Theorem 35.** *Assume Hypothesis (SW). There is c > 0 such that for all large integers x, the number of primes p ∈ (x, 2x] for which 2p + 1 has no prime factor at most x<sup>50/399</sup> is at least c x/(log x)<sup>2</sup>. In particular there are infinitely many primes p with Ω(2p + 1) ≤ 7.*

*Proof sketch.* Apply Theorem 34 with P the odd primes up to z = x<sup>50/399</sup>, g(q) = 1/(q − 1), the sequence 2p + 1 for primes p ∈ (x, 2x], and X = Σ<sub>x≤n<2x</sub> 1/log(n + 1), so that the remainders are the R(x, d) of Theorem 33. The dimension condition follows from a two-sided Mertens estimate, Σ<sub>Y<p≤N</sub> 1/p ≤ log log N − log log Y + 6/log Y, proved elementarily. Every modulus in 𝒟 is at most x<sup>39950/80199</sup> e<sup>(log 4)w</sup>, which is below 2x<sup>1/2−1/1000</sup> for large x, so Theorem 33 makes the remainder sum at most x/(log x)<sup>3</sup>. The product ∏(1 − 1/(q − 1)) is at least c<sub>0</sub>/log z by the same Mertens estimate, and X is of order x/log x, so the main term is of order x/(log x)<sup>2</sup>. Every prime factor of a surviving 2p + 1 exceeds z, and z<sup>8</sup> = x<sup>400/399</sup> > 4x + 1 ≥ 2p + 1, so Ω(2p + 1) ≤ 7. ∎

This is the first lower bound in this paper for primes rather than sieve survivors. It is conditional on Hypothesis (SW), which Theorem 41 proves, so it holds unconditionally, with c not effective. It is a known result of the type of Koukoulopoulos's Corollary 18.13, which treats p + 2, and it is much weaker than Chen's theorem, which gives Ω(2p + 1) ≤ 2. It says nothing about primes p for which 2p + 1 is itself prime.

The last result of this section is the numerical heart of Chen's method. Write I(s) = ∫<sub>2</sub><sup>s−1</sup> log(u − 1) du/u.

**Theorem 36.** *Let F<sub>0</sub>(s) = (1 + I(max(s, 3)))/s, and for 4 ≤ s ≤ 6 let f<sub>0</sub>(s) = (log(s − 1) + ∫<sub>3</sub><sup>s−1</sup> I(t) dt/t)/s. Let δ<sub>1</sub>(ε) and δ<sub>2</sub>(ε) be the integrals of 1/(α<sub>1</sub>α<sub>2</sub>(1 − α<sub>1</sub> − α<sub>2</sub>)) over the regions 1/10 ≤ α<sub>1</sub> ≤ 1/3 − ε ≤ α<sub>2</sub> ≤ (1 − α<sub>1</sub>)/2 and 1/3 − ε ≤ α<sub>1</sub> ≤ α<sub>2</sub> ≤ (1 − α<sub>1</sub>)/2, α<sub>1</sub> ≤ 1/3, and put*

*M(ε) = f<sub>0</sub>(5 − 10ε) − ½ ∫<sub>1/10</sub><sup>1/3−ε</sup> F<sub>0</sub>(5 − 10ε − 10t) dt/t − (3/5) F<sub>0</sub>(3 − 6ε) (½δ<sub>1</sub>(ε) + δ<sub>2</sub>(ε)).*

*Then M(1/1000) ≥ 1/100.*

On the ranges used, F<sub>0</sub> and f<sub>0</sub> are the upper and lower linear-sieve functions divided by 2e<sup>γ</sup>. This is checked in Lean against their defining system: sF<sub>0</sub>(s) = 1 on [1, 3], sf<sub>0</sub>(s) = 0 on [1, 2], the derivative of sF<sub>0</sub>(s) is f<sub>0</sub>(s − 1) on (3, 5), the derivative of sf<sub>0</sub>(s) is F<sub>0</sub>(s − 1) on (2, 6), and both functions are continuous on (0, ∞). M(ε) is the constant comparison at the end of Appendix A of \[12\], divided by 2e<sup>γ</sup>. There the weighted sum is S<sub>1</sub> − ½S<sub>2</sub> − ½T<sub>1</sub> − T<sub>2</sub>, the switched sums are sifted at x<sup>1/6</sup>, and the factor 3/5 is the limit of the ratio of the sieve products at x<sup>1/6</sup> and x<sup>1/10</sup>. \[12\] prints the comparison only at ε = 0; the coefficient 1 on δ<sub>2</sub> is read from the weights. Numerically M(0) ≈ 0.0172 and M(1/1000) ≈ 0.0166.

*Proof sketch.* Integrating in α<sub>2</sub> reduces δ<sub>1</sub> and δ<sub>2</sub> to single integrals of logarithms. The integral in t is split at t = 1/5. On [1/5, 1/3 − ε] the argument of F<sub>0</sub> is at most 3, so F<sub>0</sub>(s) = 1/s and the integral equals log(2.98103)/4.99 exactly. On [1/10, 1/5] it is bounded by a monotone Riemann sum with 100 steps, using upper bounds for I at 99 points. The term f<sub>0</sub>(4.99) is at least log(3.99)/4.99, since the double integral is nonnegative; δ<sub>1</sub> is bounded by a monotone sum with 60 steps and δ<sub>2</sub> pointwise. Every logarithm is bounded by rational inequalities from truncated exponential series, and the bounds together give M(1/1000) ≥ 0.0118. ∎

Theorem 36 is unconditional and purely numerical. It does not prove that Chen's weighted sum for 2p + 1 is positive. That needs the linear sieve, to supply the sieve-output estimates with these constants, and the distribution of the switched sums; both are formalised below (Theorems 37–41). The positivity of this constant is classical \[5, 12\].

The linear sieve is proved in Theorem 40. Until then it enters as one named hypothesis, in the form Koukoulopoulos prints it \[13, p. 202\].

**Hypothesis (LS)** (the linear sieve). *Let a<sub>n</sub> ≥ 0 be weights on [1, N], P a set of primes at most y, and δ a function on primes with 0 ≤ δ(p) < 1 and ∏ (1 − δ(p))<sup>−1</sup> ≤ (1 + C/log v) log w/log v over the p ∈ P in (v, w], for 3/2 ≤ v ≤ w. For squarefree d composed of primes of P write r<sub>d</sub> = Σ<sub>d∣n</sub> a<sub>n</sub> − X ∏<sub>p∣d</sub> δ(p), and V = ∏<sub>p∈P</sub> (1 − δ(p)). Fix u, and let y, X → ∞ along a family with y<sup>u</sup> ≤ X and, for every A > 0, the sum of |r<sub>d</sub>| over d ≤ y<sup>u</sup> is at most X/(log X)<sup>A</sup> eventually. Then for every η > 0, eventually, the sum S of the a<sub>n</sub> over n with no prime factor in P satisfies S ≥ XV(f(u) − η) if 2 ≤ u ≤ 6, and S ≤ XV(F(u) + η) if 1 ≤ u ≤ 5, where F = 2e<sup>γ</sup>F<sub>0</sub> and f = 2e<sup>γ</sup>f<sub>0</sub>.*

This is the classical linear sieve of Jurkat–Richert and Iwaniec in dimension one. The book states it without proof and refers to Friedlander and Iwaniec \[3\]. Read literally, the printed statement omits the factor X, leaves the range of u and the exponent A open, and does not say what the o(1) is uniform in. Hypothesis (LS) is a reading that the printed statement implies: it restores X, adds hypotheses, bounds the range of u, and asks for the limit along one family at a time. It is also implied by Iwaniec's linear sieve in the form stated by Kumchev and Tolev \[14, §4.2\]: their bounds hold for a general set of sifting primes under the same one-sided dimension condition, for s ≥ 1 above and s ≥ 2 below, and the error term depends only on the density, not on the sequence. The few reductions needed (dropping primes of density zero, placing the sifting limit just above y, and absorbing the remainder) are short arguments on paper and are not formalised.

**Theorem 37.** *Assume Hypotheses (LS) and (SW). For primes p ∈ (x, 2x] let S<sub>1</sub>(x) count those for which 2p + 1 has no odd prime factor below x<sup>1/10</sup>, and S<sub>2</sub>(x) the pairs (p, q) with p counted in S<sub>1</sub>(x), q prime, x<sup>1/10</sup> ≤ q < x<sup>997/3000</sup> and q ∣ 2p + 1. Let X = Σ<sub>x≤n<2x</sub> 1/log(n + 1) and V the product of 1 − 1/(q − 1) over the odd primes q below x<sup>1/10</sup>. Then for every η > 0 and all large x,*

*2S<sub>1</sub>(x) − S<sub>2</sub>(x) ≥ 2e<sup>γ</sup> X V (2f<sub>0</sub>(4.99) − ∫<sub>1/10</sub><sup>997/3000</sup> F<sub>0</sub>(4.99 − 10t) dt/t − η).*

*Proof sketch.* For S<sub>1</sub>, apply Hypothesis (LS) to the sequence 2p + 1, p ∈ (x, 2x], with δ(q) = 1/(q − 1), y = x<sup>1/10</sup> and u = 4.99, so that the level is x<sup>0.499</sup>. The dimension condition is the Mertens estimate of Theorem 35, and the remainder condition is Theorem 33. For S<sub>2</sub>, split the range of q into J pieces. On each piece, weight each value 2p + 1 by the number of primes q of the piece dividing it, and sieve that single sequence at the level x<sup>0.499</sup> divided by the largest q of the piece. Its remainders are convolutions, bounded by the divisor-weighted form of Theorem 33. A lower Mertens estimate gives the sum of 1/(q − 1) over each piece, and the pieces give an upper Riemann sum for the integral, which converges as J grows because F<sub>0</sub> is monotone. ∎

The right-hand side is exactly the part of 2M(1/1000) of Theorem 36 that does not involve the switched sums. Theorem 37 is not a positive count. What remains for Chen's weighted sum is the switched terms T<sub>1</sub> and T<sub>2</sub>. There the extraction found a gap in the conditional chain as registered. The switched sequence must be sifted by the prime 2 to reach the printed constant, which needs distribution in even moduli. The switched hypothesis registered earlier, read faithfully from \[12\], covers odd moduli only, and with it the switched terms double and the margin is lost.

So the chain uses a switched hypothesis in the form the argument consumes. For j = 1, 2 let a<sub>j</sub>(m) be the number of triples of primes p<sub>1</sub>p<sub>2</sub>p<sub>3</sub> = m in the ranges of the two triple corrections of Theorem 17, with z = x<sup>1/10</sup>, y = x<sup>997/3000</sup> and N = 4x + 3, and W<sub>j</sub><sup>(r)</sup> the sum of a<sub>j</sub>(m) over m ∈ [2x + 3, 4x + 3) coprime to r.

**Hypothesis (SD)** (switched distribution). *For j = 1, 2 and every A > 0, for all large x,*

*Σ<sub>r</sub> |Σ<sub>m≡1 (mod 2r)</sub> a<sub>j</sub>(m) − W<sub>j</sub><sup>(r)</sup>/φ(2r)| ≤ x/(log x)<sup>A</sup>,*

*the outer sum over squarefree r ≤ x<sup>0.499</sup> and the inner over m ∈ [2x + 3, 4x + 3).*

With m = 2n + 3, the condition m ≡ 1 (mod 2r) is r ∣ n + 1, so this is the switched hypothesis 6.3(2) of \[12\] with absolute values, triple weights, and even moduli included. It is a Bombieri–Vinogradov statement for a convolution of a sequence supported on p<sub>1</sub>p<sub>2</sub> with the primes, of a classical kind, and Theorem 39 below derives it from Hypothesis (SW). A numerical check at x = 10<sup>6</sup> and 10<sup>7</sup> for r ≤ 200 supports the main term 1/φ(2r), while 1/φ(r) is off by about 150%; it is evidence only.

**Theorem 38.** *Assume Hypotheses (LS), (SW) and (SD). Then there are infinitely many primes p with Ω(2p + 1) ≤ 2.*

*Proof sketch.* Work on the dyadic support of 2p + 1, p ∈ (x, 2x], free of odd prime factors below x<sup>1/10</sup>. Twice Chen's weighted sum is exactly 2S<sub>1</sub> − S<sub>2</sub> − T<sub>1</sub> − 2T<sub>2</sub>, where T<sub>j</sub> counts the triples. Theorem 37 bounds 2S<sub>1</sub> − S<sub>2</sub>. For T<sub>j</sub>, switch to the sequence n + 1 = p weighted by a<sub>j</sub>(2n + 3), sift it by all primes below x<sup>1/6</sup>, the prime 2 included at density 1/2, and apply Hypothesis (LS) at level x<sup>0.499</sup>, u = 2.994, with the remainder condition from Hypothesis (SD). The total weight W<sub>j</sub> is at most D<sub>j</sub> · 2x/log x, with D<sub>1</sub> = 23/40 and D<sub>2</sub> = 7/5000, by the prime number theorem and a two-dimensional partial summation. The factor 2 here cancels the local factor 1/2 at the prime 2, and the ratio of the sieve products at x<sup>1/6</sup> and x<sup>1/10</sup> tends to 3/5. Altogether, twice the weighted sum is at least 2e<sup>γ</sup>XV times 2f<sub>0</sub>(4.99) − ∫F<sub>0</sub> − (6/5)F<sub>0</sub>(2.994)(D<sub>1</sub>/2 + D<sub>2</sub>) minus 1/200, and the bracket is at least 1/100 by the enclosures of Theorem 36. This exceeds the squarefull exceptions, at most (4x + 3)/(x<sup>1/10</sup> − 1). A value with positive weight has Ω ≤ 2 by Theorem 17. ∎

The explicit densities D<sub>j</sub> replace the limits δ<sub>1</sub> ≈ 0.499 and δ<sub>2</sub> < 0.0001 of Theorem 36 and cost about half the margin, which is still enough. Theorem 38 is the analogue of Chen's theorem for 2p + 1, which is known: it is the case (a, b, c) = (2, 1, 1) of \[3, Theorem 25.11\], as reproduced in \[17, Theorem 6\]. It is conditional on three hypotheses, which Theorems 39, 40 and 41 remove. It is not a statement about Sophie Germain primes, which would need 2p + 1 prime.

The switched hypothesis is not an additional assumption.

**Theorem 39.** *Hypothesis (SW) implies Hypothesis (SD). Hence, assuming Hypotheses (LS) and (SW), there are infinitely many primes p with Ω(2p + 1) ≤ 2.*

*Proof sketch.* The triple weight factors exactly as a convolution: a<sub>j</sub>(m) is the sum over kn = m of α<sub>j</sub>(k)β(n), where α<sub>j</sub>(k) counts the prime pairs p<sub>1</sub>p<sub>2</sub> = k satisfying the pair constraints, and β is the indicator of the primes at least x<sup>1/10</sup>. Every k with α<sub>j</sub>(k) ≠ 0 lies in [x<sup>2/5</sup>, 7x<sup>2/3</sup>]. A general Bombieri–Vinogradov inequality for such window convolutions is proved first, with no hypotheses. Expand the discrepancy in each class 1 mod q, q = 2r, in characters, reduce to primitive characters ξ mod d with d ∣ q, and regroup q = dl. For d up to a power L of log x, orthogonality gives |Σ<sub>p≤T</sub> ξ(p)| ≤ d · max |π(T; d, a) − li(T)/φ(d)|, which Hypothesis (SW) makes smaller than any power of log T, uniformly for the inner sums, which start above x<sup>1/25</sup>. For d > L, split k dyadically and apply Theorem 24 to each conductor shell; the contributions are x/L, x<sup>1/2</sup>(K<sup>1/2</sup> + (x/K)<sup>1/2</sup>) and Q x<sup>1/2</sup>, each at most x<sup>999/1000</sup> up to logarithms or, for the first, x/L. With L = (log x)<sup>⌈A⌉+5</sup> the total is at most x/(log x)<sup>A</sup>. ∎

So the formal development reaches the analogue of Chen's theorem for 2p + 1 from two inputs: the linear sieve, which is elementary but long and is proved below (Theorem 40), and the Siegel–Walfisz theorem, which rests on Siegel's theorem, makes every constant ineffective, and is proved below (Theorem 41). The result is known, and the argument is the textbook one.

Hypothesis (LS) is proved in the formal development; this and the next paragraphs describe the proof. Its combinatorial core is Rosser's sieve. For a finite set P of primes and a level D, Rosser's weights at β = 2 are λ<sup>±</sup>(d) = μ(d) for d = p<sub>1</sub> ⋯ p<sub>r</sub> with p<sub>1</sub> > ⋯ > p<sub>r</sub> in P such that p<sub>1</sub> ⋯ p<sub>m−1</sub>p<sub>m</sub><sup>3</sup> < D for every odd m (for λ<sup>+</sup>) or every even m (for λ<sup>−</sup>), and 0 otherwise \[14, §4.2\]. They satisfy Σ<sub>d∣n</sub> λ<sup>−</sup>(d) ≤ 1<sub>(n,P)=1</sub> ≤ Σ<sub>d∣n</sub> λ<sup>+</sup>(d) for every n, and |λ<sup>±</sup>| ≤ 1. Consequently XG<sup>−</sup> − R ≤ S ≤ XG<sup>+</sup> + R, where G<sup>±</sup> is the sum of λ<sup>±</sup>(d) ∏<sub>p∣d</sub> δ(p) and R is the sum of |r<sub>d</sub>| over d < D; for the lower bound every prime of P is below D, since λ<sup>−</sup>(p) = −1 for every prime. What remains is the analysis of the main terms: G<sup>+</sup> ≤ V(F(s) + o(1)) and G<sup>−</sup> ≥ V(f(s) − o(1)), with s = log D/log y. The main terms are controlled through functions f<sub>n</sub>, in terms of which F = 1 + Σ<sub>n odd</sub> f<sub>n</sub> and f = 1 − Σ<sub>n even</sub> f<sub>n</sub> \[15, §2\]: f<sub>1</sub>(s) = (3 − s)/s on [1, 3], and sf<sub>n</sub>(s) is the integral of f<sub>n−1</sub>(t − 1) over t ≥ max(s, c<sub>n</sub>), with c<sub>n</sub> = 3 for odd n and 2 for even n. These are now machine-checked, with no hypothesis: f<sub>n</sub> vanishes for s ≥ n + 2, is continuous, nonnegative and decreasing, and satisfies f<sub>n</sub>(s) ≤ 2e<sup>2</sup>(0.9607)<sup>n−1</sup>h(s) for an explicit function h, so both series converge. The constant 0.9607 holds with a margin of about 5·10<sup>−6</sup>, and the proof needs E<sub>1</sub>(3) = ∫<sub>3</sub><sup>∞</sup> e<sup>−t</sup>/t dt to about seven digits. A numerical evaluation of the two series agrees with the closed forms of Theorem 36 to within 2.1·10<sup>−6</sup>; it is evidence only. The sums themselves, 𝔽 = 1 + Σ<sub>n odd</sub> f<sub>n</sub> and 𝕗 = 1 − Σ<sub>n even</sub> f<sub>n</sub> (with 𝕗 = 0 below 2), are machine-checked to be continuous and to satisfy the system in integral form: s𝔽(s) = A on [1, 3], s𝔽(s) = A + ∫<sub>3</sub><sup>s</sup> 𝕗(t − 1) dt for s ≥ 3, and s𝕗(s) = ∫<sub>2</sub><sup>s</sup> 𝔽(t − 1) dt for s ≥ 2. Here A = 3𝔽(3), and 𝕗(2) = 0 is proved: with P(s) = s(𝔽(s) − 𝕗(s)), the function (s − 1)P(s) − ∫<sub>s−1</sub><sup>s</sup> P is constant on [3, ∞) and tends to 0, and its value at 3 is −2𝕗(2). Both 𝔽 − 1 and 𝕗 − 1 are at most a constant times e<sup>−s</sup>/s for s ≥ 3. Finally A = 2e<sup>γ</sup> is proved. With Ein(x) = ∫<sub>0</sub><sup>x</sup> (1 − e<sup>−t</sup>)/t dt, φ = e<sup>−Ein</sup> and q(s) = ∫<sub>0</sub><sup>∞</sup> e<sup>−sx</sup>φ(x) dx, one has sq′(s) = −q(s + 1), so that sP(s)q(s) + ∫<sub>s−1</sub><sup>s</sup> P(t)q(t + 1) dt is constant on [2, ∞) for P = 𝔽 + 𝕗. Its limit at infinity is 2 and its value at 2 is A·q(1), and q(1) = lim xφ(x) = e<sup>−γ</sup> because Ein(x) − log x tends to −∫<sub>0</sub><sup>∞</sup> e<sup>−t</sup> log t dt = γ. Each convergence and boundary step is a separate machine-checked lemma. Consequently 𝔽 = 2e<sup>γ</sup>F<sub>0</sub> on [1, 5] and 𝕗 = 2e<sup>γ</sup>f<sub>0</sub> on [2, 6], so the closed forms of Theorem 36 and of Hypothesis (LS) are exactly the sieve functions of the Rosser–Iwaniec analysis on those ranges. The main terms are also controlled. Grouping the sets d by the first position at which Rosser's condition fails gives G<sup>+</sup> = V + Σ<sub>n odd</sub> T<sub>n</sub> and G<sup>−</sup> = V − Σ<sub>n even</sub> T<sub>n</sub>, with a recursion for T<sub>n</sub> in which the largest prime of d is removed. Partial summation against the product V turns sums over primes into integrals, and an induction on n gives T<sub>n</sub> ≤ V(z)(f<sub>n</sub>(s) + ετ<sub>n</sub>e<sup>2</sup>h(s)), with τ<sub>n</sub> satisfying a linear recursion of ratio 0.9913. The outcome, machine-checked with no hypothesis beyond those it states, is that if P is a finite set of primes below z, 0 ≤ δ < 1 on P, and V(u) ≤ (1 + ε)(log v/log u)V(v) for all 1 < u ≤ v with 0 ≤ ε ≤ 1/150, then G<sup>+</sup> ≤ V(z)(𝔽(s) + 29600ε) for s ≥ 1 and G<sup>−</sup> ≥ V(z)(𝕗(s) − 29600ε) for s ≥ 2. The constant 29600 is crude and immaterial, because ε can be made as small as desired by removing finitely many small primes. Several steps are cited in the sources to Nathanson's book; here each was derived in the notes and then checked in Lean. One hypothesis the printed partial-summation lemma omits, that the integrand be nonnegative at the left end, is needed and is assumed. It remains to pass from the (1 + ε) condition to the condition of Hypothesis (LS), and from these bounds for the main terms to the sifted sum.

**Theorem 40.** *Hypothesis (LS) holds. Consequently, assuming Hypothesis (SW) alone, there are infinitely many primes p with Ω(2p + 1) ≤ 2.*

*Proof sketch.* Fix η > 0, take ε = min(1/150, η/10<sup>5</sup>), and remove from P the primes below w = exp(1 + 6C/ε), whose product is at most 4<sup>w</sup>. By inclusion–exclusion over the removed primes, the sifted sum is unchanged when the weights are restricted to n coprime to them, the main term X becomes X∏(1 − δ) over the removed primes, so that XV is unchanged, and each new remainder is a signed sum of old remainders, so that the remainder sum below level y<sup>u</sup>/4<sup>w</sup> is at most the old one below y<sup>u</sup>. On the remaining primes the dimension condition of Hypothesis (LS) gives the (1 + ε) condition for all 1 < u ≤ v. Sift with z = 2y and level D′ = y<sup>u</sup>/4<sup>w</sup>, so that s′ = log D′/log z tends to u. Rosser's reduction and the main-term bounds then give the conclusion with 𝔽(s′) and 𝕗(s′), which tend to 2e<sup>γ</sup>F<sub>0</sub>(u) and 2e<sup>γ</sup>f<sub>0</sub>(u) by continuity and the identification. At u = 2 the lower bound is trivial since f<sub>0</sub>(2) = 0. At u = 1 one sifts only up to D′ and compares the two products by the dimension condition. The remainder is at most X/(log X)<sup>2</sup>, while V ≫ 1/log y ≥ 1/log X, so it is negligible. The consequence is Theorem 39. ∎

With Theorem 40 the formal Chen argument for 2p + 1 assumes only the Siegel–Walfisz theorem, and Theorem 41 proves it.

**Theorem 41.** *Hypothesis (SW) holds. Consequently, with no hypothesis, there is X<sub>0</sub> such that for every integer X ≥ X<sub>0</sub> at least K X/(log X)<sup>2</sup> primes p ∈ (X, 2X] have 2p + 1 with at most two prime factors, counted with multiplicity, each at least X<sup>13/94</sup>. Here K = 2e<sup>γ</sup>c<sub>0</sub>/1600 with c<sub>0</sub> = exp(−(6/log 2 + 2 − log log 2)), and X<sub>0</sub> is not effective. In particular there are infinitely many primes p with Ω(2p + 1) ≤ 2.*

*Proof sketch.* The route is that of Koukoulopoulos's chapters 7, 8, 11 and 12 \[13\], arranged so that the functional equation is never used. First, Perron's formula for Dirichlet series (his Theorem 7.2) and a residue theorem for rectangles with poles of any finite order. Second, for every character χ mod q, partial summation continues L(s, χ) to Re s > 0 with bounds polynomial in q and |s|, uniformly in q, and on Re s > 1 the Euler product gives |L(s, χ)| ≥ (σ − 1)/σ. Landau's lemma (his Lemma 8.6) then gives L′/L near Re s = 1 as a sum over nearby zeros up to O(log(q(|t| + 2))), and the inequality 3 + 4 cos θ + cos 2θ ≥ 0 gives the zero-free region σ ≥ 1 − c/log(q max(1, |t|)) for all characters mod q together, with at most one exceptional zero β<sub>1</sub>, real and simple, of a real character χ<sub>1</sub> (his Theorem 12.3), together with Landau's and Page's theorems. Third, instead of the explicit formula, the truncated Perron integral of −L′/L is moved only into the zero-free region, which gives, with β = β<sub>1</sub>,

ψ(x; q, a) = x/φ(q) − χ<sub>1</sub>(a)x<sup>β</sup>/(βφ(q)) + O(x e<sup>−c√log x</sup>) for (a, q) = 1 and q ≤ e<sup>√log x</sup>,

the exceptional term being present only if β<sub>1</sub> exists (his Theorem 12.4). No source we opened proves Theorem 12.4 this way, and the derivation is written out in the repository. Fourth, Siegel's theorem: for every ε > 0 there is c(ε) > 0 with 1 − β ≥ c(ε)q<sup>−ε</sup> for every real zero β of every real non-principal L(s, χ). The proof is Goldfeld's \[13, pp. 125–127\], with the weight (1 − n/x)<sup>5</sup> in place of a smooth one, so that the contour can stop at Re s = −1/2 where the bounds of the second step apply. The nonnegativity of the coefficients of ζ(s)L(s, χ)L(s, χ<sub>1</sub>)L(s, χχ<sub>1</sub>) is checked prime by prime; Theorem 12.8 and the Pólya–Vinogradov inequality are not needed. With ε = 1/(4A) the exceptional term is negligible for q ≤ (log x)<sup>A</sup>. Finally ψ is replaced by θ, at a cost of O(√x log x), and θ by π(x; q, a), by partial summation; the main term of the transform differs from li(x)/φ(q) by at most 3/φ(q). The consequence is Theorem 40, and the count follows from the same argument: Chen's weighted sum over p ∈ (X, 2X] is at least 2e<sup>γ</sup>c<sub>0</sub>X/(400(log X)<sup>2</sup>), each weight is at most 2, every p of positive weight outside the exceptions of Theorem 18 is counted, and the exceptions are of smaller order. Run with Chen's parameters x<sup>1/10</sup> and x<sup>997/3000</sup> of Theorems 36 to 39, this gives the count with prime factors at least X<sup>1/10</sup>. The formal count runs the same weights at sifting level x<sup>13/94</sup> with y = x<sup>289/1000</sup>: the sieve and switched estimates, and the final assembly with the margin budget as a parameter, are proved in the repository for general exponents under explicit side conditions, the constant comparison of Theorem 36 is re-proved at the new exponents, the switched densities are bounded on a finer grid (10,039 cells), the margin keeps the same budget, and the lower bound for the sieve product V holds unchanged, so K is the same. ∎

Two remarks on the source. Koukoulopoulos prints the exceptional term of his Theorem 12.4 as χ<sub>1</sub>(a)x<sup>β</sup>/φ(q). His proof, and Davenport \[16, ch. 20\], give x<sup>β</sup>/β, and the printed form does not follow from the proof uniformly in q without a further bound on β; the repository records this as a source note. Siegel's theorem is ineffective, and so is every constant that depends on it.

With Theorem 41 the Chen argument for 2p + 1 is machine-checked with no hypothesis: there are infinitely many primes p for which 2p + 1 has at most two prime factors, counted with multiplicity. The result is known. Friedlander and Iwaniec \[3, Theorem 25.11\] prove a form of Chen's theorem for ap + b = cs with a, b, c pairwise coprime, a, c ≥ 1 and 2 ∣ abc, in which s has at most two prime factors; in the form reproduced by Garcia, Luca, Shi and Udell \[17, Theorem 6\], it gives at least a constant times t/(log t)<sup>2</sup> such primes p ≤ t, with every prime factor of s above t<sup>3/11</sup>. The endpoint is the case (a, b, c) = (2, 1, 1). We have not consulted \[3\] itself, and \[17\] does not say whether its prime factors are counted with multiplicity; we read it with multiplicity, as is standard for Chen-type theorems, and the formal statement counts with multiplicity. The formal theorem gives the count in the dyadic form of Theorem 41, with an explicit but very small K (about 3.6 · 10<sup>−8</sup>) and an ineffective X<sub>0</sub>, and with the size condition X<sup>13/94</sup>, which is weaker than the t<sup>3/11</sup> of \[17\]. The size condition is the sifting level of the argument: the weight reduces, but does not exclude, a prime factor just above it. Chen's parameters, which Theorems 36 to 39 follow, sift at x<sup>1/10</sup>, and the X<sup>13/94</sup> count implies the X<sup>13/96</sup>, X<sup>1/8</sup> and X<sup>1/10</sup> ones with the same K. Trading the constant for exponent, the formal proof also gives the count with every prime factor at least X<sup>7/48</sup>, with constant 21K/100 in place of K. At X<sup>1/8</sup>, with y = x<sup>147/500</sup>, the formal proof also gives the larger constant 3K/2. With Chen's weights, or with any coefficients for which the combinatorial argument of Theorem 17 still works, the constant comparison of Theorem 36 is positive at sifting level x<sup>0.15</sup> and negative from x<sup>0.158</sup> on; with the exact switched densities it keeps the full budget, and so the same K, up to about x<sup>0.1416</sup>, and any positive constant up to about x<sup>0.1513</sup> (all by interval computation, not in Lean). A lower-bound sieve at level x<sup>1/2</sup> cannot sift beyond x<sup>1/4</sup>, so t<sup>3/11</sup> is out of reach of this weighting. Green and Tao \[18, §6\] attribute a proof of Chen's theorem for p + 2 with the exponent 3/11 to unpublished lecture notes of Iwaniec; we have not found its derivation in a source we could open. A computation with the weights used here (by interval computation, not in Lean) indicates what it requires: sifting to x<sup>3/11</sup> needs the remainders of the linear sieve for {2p + 1} at a level close to x<sup>4/7</sup>, beyond the x<sup>1/2</sup> available here, and, with grid bounds for the switched densities as in the formal proof, the switched sums at a level above x<sup>0.53</sup> as well; and the theorems above level x<sup>1/2</sup> that we located with an error term strong enough for the sieve are stated for a fixed integer residue class, whereas d | 2p + 1 puts p in the class of −1/2 modulo d. Its threshold is ineffective, so no numerical threshold for p follows, and it says nothing about primes p for which 2p + 1 is itself prime. Whether there are infinitely many Sophie Germain primes remains open.

**Hypothesis (WF<sub>θ</sub>)** (a level of distribution for 2p + 1 with well-factorable weights). *For an integer x let X be the sum of 1/log(n + 1) over x ≤ n < 2x, and let r(d) be the number of primes p ∈ (x, 2x] with d ∣ 2p + 1, minus X/φ(d). Write t = θ − ε. Call λ factorable at the split μ if there are a<sub>m</sub> and b<sub>n</sub>, supported on squarefree m < ⌈x<sup>μ</sup>⌉ and n < ⌈x<sup>t−μ</sup>⌉ whose prime factors are odd and below z, with \|a<sub>m</sub>\| ≤ 1 and \|b<sub>n</sub>\| ≤ 1, such that λ(d) is the sum of a<sub>m</sub>b<sub>n</sub> over coprime m and n with mn = d. For every ε with 0 < ε < θ there is τ with 0 < τ ≤ t/2 such that for every A > 0 the following holds for all large integers x: if z ≤ x<sup>t/2</sup> and λ is factorable at every split μ with τ ≤ μ ≤ t − τ, then the sum of λ(d)r(d) over d < ⌈x<sup>t</sup>⌉ is at most C(ε, A) X/(log x)<sup>A</sup> in absolute value.*

**Theorem 42** (conditional). *Assume Hypothesis (WF<sub>29/50</sub>). Then there is X<sub>0</sub> such that for every integer X ≥ X<sub>0</sub> at least K X/(log X)<sup>2</sup> primes p ∈ (X, 2X] have 2p + 1 with at most two prime factors, counted with multiplicity, each at least X<sup>3/11</sup>, with K as in Theorem 41.*

*Proof sketch.* Iwaniec's form of the linear sieve \[19, Theorem 1\] bounds a sifted count by the Jurkat–Richert main term plus a number, depending only on ε, of bilinear forms. Each of them is a sum of λ(d)r(d) for a weight λ that does not depend on the split and is factorable at every split, so the hypothesis applies to it. The formal proof builds his interval weights, proves his splitting lemma and the comparison of main terms, removes the primes below a fixed w by inclusion–exclusion, shows that the resulting weights are factorable at every split in the window of the hypothesis, and bounds their sums by it. This gives the lower bound for S<sub>1</sub> at every level below x<sup>29/50</sup>, used here at x<sup>579/1000</sup>. At sifting level z = x<sup>3/11</sup> with y = z, the term S<sub>2</sub>, the first triple sum and the exceptions of Theorem 18 all vanish, and the switched sums stay at level x<sup>1/2</sup>, where Hypothesis (SD) holds by Theorems 39 and 41. With the switched density bounded on a grid of 494 cells, the constant comparison exceeds the budget of Theorem 41, so K is the same. ∎

Hypothesis (WF<sub>θ</sub>) is open. For well-factorable weights and primes in a fixed residue class, levels up to x<sup>4/7</sup> are known \[20\]. But d ∣ 2p + 1 puts p in the class of −1/2 modulo d, which varies with d, and we know of no proof of Hypothesis (WF<sub>θ</sub>) at any level above x<sup>1/2</sup>. For θ ≤ 1/2 it does hold, as a consequence of the Siegel–Walfisz theorem, so the hypothesis is consistent, and Theorem 42 needs it at θ = 29/50. Its weights are well factorable in the sense of \[20\], within a window of splits and with squarefree support; for a fixed residue class, the level x<sup>4/7−ε</sup> of \[20, Theorem 10\] is below the x<sup>29/50</sup> needed here. If the hypothesis held only at θ = 4/7, the same argument would still reach 3/11 with the exact switched densities, but with a positive margin of only about 2·10<sup>−4</sup>, so a much smaller K; with the grid used in the formal proof it reaches only about 0.267 (both by interval computation, not in Lean). The fixed-class proofs use bounds for sums of Kloosterman sums from the spectral theory of automorphic forms, which is not available in Lean. Theorem 42 is therefore a conditional derivation of the exponent 3/11 of \[17\] along the route of this paper. It says nothing about the method of \[3\], and the unconditional exponent remains 13/94 (Theorem 41). With the grid of the formal proof and the same K, the least level at which the argument works is about x<sup>289/500</sup>; with the same K and the exact densities it is about x<sup>0.5746</sup> (by interval computation, not in Lean).

## 9. Computations

Nothing in this section is used in any proof. The numbers are checks on the statements above, and the comparisons with limiting shapes are heuristic.

π<sub>SG</sub>(10<sup>10</sup>) = 26,569,515, which is about 0.966 times C<sub>SG</sub> ∫<sub>2</sub><sup>x</sup> dt/(log t)<sup>2</sup> at x = 10<sup>10</sup>. The largest gap between consecutive Sophie Germain primes below 10<sup>10</sup> is 6798, starting at 8110676663. Among survivors at level x<sup>1/4</sup>, the share with both n and 2n + 1 prime is 22.8%, 22.1% and 21.8% at x = 10<sup>7</sup>, 10<sup>8</sup> and 10<sup>9</sup>. The condition NT(q) holds for every prime 5 ≤ q ≤ 10<sup>6</sup> (and, in an independent check, up to 5 · 10<sup>7</sup>), and its first three alternatives already suffice in this range.

For prime n ≤ 10<sup>9</sup> with 2n + 1 being X<sup>θ</sup>-rough, where X = 2 · 10<sup>9</sup> + 1, the table compares the number with Ω(2n + 1) = 2 to the number with 2n + 1 prime. It also gives the limiting shape log((1 − θ)/θ), and that shape averaged over the sizes of 2n + 1 in the sample.

| θ | observed | log((1 − θ)/θ) | size-averaged |
|---|---|---|---|
| 1/3 | 0.601 | 0.693 | 0.613 |
| 0.35 | 0.525 | 0.619 | 0.537 |
| 0.40 | 0.310 | 0.405 | 0.318 |
| 0.45 | 0.113 | 0.201 | 0.118 |

Most of the difference from the limiting shape comes from companions 2n + 1 much smaller than X. For those, the fixed cut X<sup>θ</sup> is a larger power of 2n + 1.

## 10. Formal verification

Every numbered result is formalised in Lean 4 with mathlib \[7\], in the folders lean/PsiQ2/SophieGermain and lean/PsiQ2/Analytic of github.com/Alby2007/mapematics, tag brief-116. The main declarations are:

- sgInfinite_of_NT_infinitely_often_in_class and sgInfinite_of_NT_infinitely_often_mod_fifteen (Theorem 1);
- eventually_NT_of_sgDyadic (Theorem 2), with (D) stated as the named hypothesis SGDyadic and used only in a file marked as conditional;
- exists_admissible_residue_mod_prime, card_sgBadResidues_two, card_sgBadResidues_odd_prime, sgSingularProduct_multipliable and sgSingularProduct_pos (Proposition 3);
- piSG_le_truncated_optimal_crude_error (Proposition 4);
- truncatedSelbergDenominator_ge_log_sq (Lemma 5);
- piSG_le_20000_of_two_le, piSG_le_8000_of_two_pow99_le, piSG_isLittleO_primeCounting and summable_inv_sophieGermain (Theorem 6);
- survivor_almostPrime (Proposition 7), piSG_AP_le and primeReciprocalSum_sub_le_eight_log_log_ratio_add_eight_inv_log (the ingredients of Theorem 8), and sgSurvivorFactorIntervalCount_le_width_sieve_bound_exists (Theorem 8);
- primeCountingAP_le (Theorem 9), and sgFactorIntervalCount_le and sgFactorIntervalCount_isBigO (Corollary 10);
- half_log_succ_add_c_le_sum_inv_odd, sum_odd_log_div_ge, oddTauSum_ge_log_sq_div_eight_add_linear, sgHIccSum_two_pow_ge_quarter_log_sq_add, truncatedSelbergDenominator_ge_log_sq_div_four, sum_squarefree_six_pow_primeFactors_card_le and piSG_le_of_denominator_bound (Theorem 11, the first bound for D and its ingredients);
- truncatedSelbergDenominator_ge_refined (the refined denominator with exact local factors at 2 and 3), truncatedSelbergDenominator_ge_family and truncatedSelbergDenominator_ge_family_closed (the family bound and its closed form), sum_squarefree_six_pow_primeFactors_card_le_refined and piSG_le_truncated_optimal_refined_error (the sharper divisor remainder and its sieve packaging);
- piSG_le_of_fixed_dyadic_interval_clean, piSG_le_48_of_two_pow99_le, piSG_le_40_of_two_pow128_le, piSG_le_30_of_two_pow256_le, piSG_le_24_of_two_pow512_le and piSG_le_20_of_two_pow1024_le (Theorem 11, the earlier threshold bounds), piSG_le_28_of_two_pow99_le, piSG_le_28_of_two_pow160_le_family and piSG_le_28_of_two_pow160_le (Theorem 11, the sharpened bounds), with piSG_le_30_of_two_pow99_le, piSG_le_40_of_two_pow99_le and piSG_le_80_of_two_pow99_le alongside;
- piSG_le_tenth_add, piSG_le_fourteenth_add and piSG_le_46_of_two_le, with piSG_le_50_of_two_le, piSG_le_55_of_two_le and piSG_le_100_of_two_le, and piSG_le_half_add, piSG_le_sixth_add, piSG_le_200_of_two_le, piSG_le_150_of_two_le and piSG_le_110_of_two_le (Corollary 12);
- omega_companion_le_of_rough, roughCompanionCount_le and P2CompanionCount_le (Theorem 13);
- sum_primesLE_reciprocal_le_log_log_add (Lemma 14);
- sg_brun_lower_bound_exp_two (Theorem 15), with sgBrunSieveLevel the explicit sieve level in the statement, and sg_brun_lower_bound the earlier exponent-16 endpoint, retained unchanged;
- sg_brun_omega_corollary_exp_two and sg_brun_omega_unbounded_exp_two (Corollary 16), with sg_brun_omega_corollary and sg_brun_omega_unbounded the exponent-16 versions;
- chenWeight2_pos_length_le_two (Theorem 17), card_chenBadClasses_odd_prime and exists_admissible_residue_shifted_pair (the dimension and admissibility facts), and exists_prime_almostPrime_two_mul_add_one_of_chenInput (the conditional chain), the last using the explicitly named hypothesis ChenWeightedSieveInput in a file marked as conditional;
- chenExceptions_card_le (Theorem 18);
- chenWitnessZ_tendsto, chenWitness_numerology_pointwise and chenWitness_dominance_eventually (Theorem 19), with chen_exception_dominance_witnessed, a weaker existential form that any fast-growing z satisfies, closing what the consistency audit had isolated as the chain's one open elementary item, with chenWeightedSum_gt_exceptions_at_witness the end-to-end artifact whose hypotheses are exactly the analytic estimates;
- two_mul_chenWeightedSum_eq (the exact weighted-sum decomposition), WellFactorable and weightedRemainder_le_of_bilinear_control (the well-factorable interface and its rearrangement algebra), msWellFactorable_iff_wellFactorable (the automatic pointwise bound), and chenWeightedSieveInput_of_sieveOutput with exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap (the decomposed conditional chain and its typed named gap).
- large_sieve_inequality and large_sieve_inequality_uniform (Theorem 20), with midpoint_sobolev, arc_sum_le_circle, parseval_translated and cross_term_bound (its ingredients), and largeSieveUniform_holds with largeSieve_obligation_implies_uniform (the amended relaxed-constant obligation discharged exactly, and its machine-checked relationship to the canonical sharp-constant form, which remains an unproved Prop).
- characterLargeSieve_holds and characterLargeSieve_primary (Theorem 21), with additiveToCharacterTransfer_holds, primitive_expansion, orthogonality_V and per_modulus_inequality (the transfer and its ingredients), and conductorReorganization_holds (the regrouping of all characters by conductor).
- variance_identity_coprime_classes and characterSum_changeLevel_expansion with norm_sq_characterSum_changeLevel_le (the variance identity and the imprimitive reduction, used as machinery; they are not themselves a large-sieve bound);
- sum_div_totient_le_exp_mul, sum_inv_totient_le_exp_mul_one_add_log, sum_tau_sq_le, dyadic_series_exact and dyadic_series_le_26, sum_tau_div_totient_le and tau_mul_le (the divisor-arithmetic inputs of the coprime large sieve assembly, at exact elementary strengths; machinery only);
- coprimeVarianceLargeSieve_holds (Theorem 22, discharging the registered obligation coprimeVarianceLargeSieve_obligation exactly as written), with variance_expansion_algebra, card_window_modEq_le, norm_sq_sum_le_card_mul and perModulus_coprime_variance_le (its elementary ingredients);
- perron_lemma and perronMean_one_sub_half (Lemma 23), with perronMean_deformation, perronMean_right_deformation, perronMean_sub_one_le, perronMean_norm_le_right and perronMean_norm_le_right_small (the contour deformations and the side estimates);
- typeIICharacterSum_holds_QsqrtM (Theorem 24), with maxTruncated_le_uniform, mainTerm_eq_integral, twisted_first_moment_le and integral_inv_max_le (the Perron expansion, the sieve step for each t, and the t-integral). The obligation in the form the source prints, typeIICharacterSumCorrected_obligation, is discharged by typeIICharacterSumCorrected_holds. The earlier registration typeIICharacterSum_obligation, whose bracket misread the source, is not discharged; typeIICharacterSum_obligation_implies_corrected records that it would imply the corrected form.
- vaughan_identity (Lemma 25), with lambdaFlat_mul_coprime_indicator and lambdaFlat_dyadic_decomposition (the coprimality factorization and the exact dyadic decomposition);
- corollary26_7_holds and corollary26_7_holds_windowed (Theorem 26), with vaughanAlpha_sum_norm_sq_le and vaughanBeta_sum_norm_sq_le (the ℓ<sup>2</sup> bounds of the blocks).
- theorem26_2_holds, corollary26_3_holds and lambdaSharp_apDiscrepancy_le (Theorem 27), with apDiscrepancy_conv_one_le, apDiscrepancy_conv_log_le, sum_maxDiscrepancy_lambdaSharpBook_le and sum_maxDiscrepancy_truncMangoldtBelow_le_sqrt (the type-I bounds and their sums over moduli).
- bombieriVinogradov_of_smallConductorInput (Theorem 28), whose one hypothesis is the registered obligation smallConductorInput_obligation (Hypothesis (S)), with sum_maxDiscrepancy_mangoldtSeq_le (the explicit bound before the choice of parameters), small_conductor_sum_le and large_conductor_sum_le.
- smallConductorInput_of_corollary13_4 (Theorem 29) and bombieriVinogradov_of_corollary13_4 (Theorem 28 under Hypothesis (M)), whose one hypothesis is the registered obligation corollary13_4_obligation (Hypothesis (M)).
- corollary13_4_of_theorem13_2 (Theorem 30) and bombieriVinogradov_of_theorem13_2_and_siegelWalfisz (Theorem 28 under Hypotheses (T) and (SW)), whose two hypotheses are the registered obligations theorem13_2_obligation (Hypothesis (T)) and siegelWalfisz_obligation (Hypothesis (SW)).
- exercise14_8_linear and theorem13_2_kappa_zero (Theorem 31), with theorem13_2_obligation_iff (Hypothesis (T) is exactly its two κ cases) and the identities of Koukoulopoulos §14.1 for Λ<sub>f</sub>, τ<sub>f</sub> and r<sub>f</sub>.
- pntLogPowerError_of_siegelWalfisz, moebius_sum_le_of_pnt and theorem13_2_case_neg_one_of_pnt (Theorem 32), with theorem13_2_obligation_of_siegelWalfisz, corollary13_4_of_siegelWalfisz and bombieriVinogradov_of_siegelWalfisz (Theorem 28 under Hypothesis (SW) alone), whose one hypothesis is the registered obligation siegelWalfisz_obligation.
- chenRemainder_sum_le_of_siegelWalfisz and divisorWeighted_remainder_le_of_siegelWalfisz (Theorem 33), with wellFactorableBV_of_siegelWalfisz, typeI_of_siegelWalfisz and typeII_of_siegelWalfisz (the three registered distribution obligations of the Chen chain, from Hypothesis (SW)) and exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap (the chain with its four remaining hypotheses).
- nonConcentration_obligation_holds (the registered non-concentration condition, degenerate at this instance) and exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_switched (the chain with three remaining hypotheses).
- fundamental_lemma_lower and Dset_log_le (Theorem 34), with sum_prime_reciprocal_Ioc_le, prod_inv_one_sub_le and prod_one_sub_ge (the two-sided Mertens estimates and the dimension condition).
- chenType_positiveCount_of_siegelWalfisz and exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz (Theorem 35), whose one hypothesis is siegelWalfisz_obligation.
- chenMargin_ge and chenMargin_pos (Theorem 36), with chenDelta1_eq and chenDelta2_eq (the single-integral forms) and mul_sieveF0_of_mem, mul_sieveSmallF0_of_mem, hasDerivAt_mul_sieveF0, hasDerivAt_mul_sieveSmallF0 and the continuity lemmas (the sieve-function system). None of them assumes a hypothesis.
- linearSieve_obligation (Hypothesis (LS)), with linearSieveHyp_nonvacuous (its hypotheses are satisfiable), and chenMain_lower, chenSmall_upper and chenMainSmall_combined (Theorem 37), whose two hypotheses are linearSieve_obligation and siegelWalfisz_obligation, with two_chenMargin_eq (the comparison with Theorem 36).
- switchedDistribution_obligation (Hypothesis (SD)); switchedMass_le (the densities, under siegelWalfisz_obligation), switched_upper_normalised, chenMarginD_ge (the margin with D<sub>1</sub>, D<sub>2</sub>, with no hypothesis) and exists_prime_almostPrime_two_mul_add_one_of_linearSieve (Theorem 38), whose three hypotheses are linearSieve_obligation, siegelWalfisz_obligation and switchedDistribution_obligation.
- sum_norm_apDiscrepancy_windowConv_le (the convolution Bombieri–Vinogradov inequality, with no hypothesis), primeCharSum_small_of_siegelWalfisz, switchedDistribution_of_siegelWalfisz and exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz (Theorem 39), whose two hypotheses are linearSieve_obligation and siegelWalfisz_obligation.
- rosserLower_sandwich, rosserUpper_sandwich, abs_rosserLam_le, siftedSum_le_rosser and siftedSum_ge_rosser (Rosser's weights and the reduction to G<sup>±</sup>), with no hypothesis.
- fn_eq_zero, fn_recursion, Hfn_le, fn_le_of_odd, fn_le_of_even and fn_summable_and_tsum_le (the functions f<sub>n</sub>, their support and decay), with no hypothesis.
- FF_continuousOn, ff_continuousOn_Ioi, mul_FF_eq_Aconst, mul_FF_eq_integral, mul_ff_eq_integral_of_two, tendsto_sq_mul_FF_sub_one and ff_two_eq_zero (the series 𝔽 and 𝕗, their integral system, decay and 𝕗(2) = 0), with no hypothesis.
- mul_deriv_qfun, tendsto_Ein_sub_log, qfun_one_eq, Adj_const, Aconst_eq_two_exp_eulerMascheroni, FF_eq_sieveF0 and ff_eq_sieveSmallF0 (the constant A = 2e<sup>γ</sup> and the identification with the closed forms), with no hypothesis.
- rosserG_upper_eq, rosserG_lower_eq, Tn_succ, partial_summation, Tn_le, rosserG_upper_le and rosserG_lower_ge (the main terms), whose hypotheses are those stated in each theorem and no named obligation.
- linearSieve_proved (Theorem 40: linearSieve_obligation holds, with no hypothesis), and exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz (Theorem 40, the consequence), whose one hypothesis is siegelWalfisz_obligation.
- perronDirichlet, rectBoundary_residue and rectBoundary_shift (Perron's formula for Dirichlet series and residues on rectangles), with no hypothesis.
- LFunction_eq_Lps, LFunction_norm_le_nonprincipal, LFunction_norm_ge_right, landau_lemma, lzero_logDeriv and lemma12_2 (bounds for L(s, χ), Landau's lemma and its consequences near Re s = 1), with no hypothesis.
- theorem12_3, exceptionalZero_option, landau_theorem12_5 and page_corollary12_7 (the zero-free region with at most one exceptional zero, and Landau's and Page's theorems), with no hypothesis.
- psiChi_estimate_sqrt and theorem12_4 (the contour shift and the prime number theorem in progressions with the exceptional term), with no hypothesis.
- goldF_nonneg, goldfeld_inequality, siegel_theorem12_10 and siegel_exData (Siegel's theorem, with an ineffective constant), and siegelWalfisz_psi, siegelWalfisz_theta and primeCountAP_sub_li_le, with no hypothesis.
- chenCount1394_lower and chenCount1394_lower_omega (Theorem 41, the count with every prime factor at least X<sup>13/94</sup>, the second with Ω written out), chenCount748_lower and chenCount748_lower_omega (the count with factors at least X<sup>7/48</sup> and constant 21K/100), chenCount1394_le_chenCount1396 and chenCount748_le_chenCount1394 (the comparisons), chenCount1396_lower (the same with X<sup>13/96</sup>), chenCount1396_chain (the comparison of the counts), chenCount8_lower and chenCount8_lower_omega (the count with factors at least X<sup>1/8</sup>), chenCount8b_lower (the same with constant 3K/2), chenCount8_chain, chenCount_lower, chenCount_lower_plain and chenCountUpTo_lower (the count with factors at least X<sup>1/10</sup>: the dyadic form with and without the size condition, and the cumulative form), chenCountExp_lower (the count with factors at least X<sup>51/500</sup>) and chenCountExp2_lower (factors at least X<sup>103/1000</sup>), with no hypothesis.
- chenCount311_lower_of_wf and chenCount311_lower_of_wf_omega (Theorem 42, conditional on Hypothesis (WF<sub>29/50</sub>), registered as the open obligation wellFactorableWeights_obligation, which wellFactorableWeights_of_le_half proves for θ ≤ 1/2), with piece_wf (the sieve's weights are factorable at every split), iwaniecSieve_lower (Iwaniec's sieve with bilinear remainders) and chenMainGenWFW_lower (the lower bound for S<sub>1</sub> under the hypothesis).
- siegelWalfisz_proved (Theorem 41: siegelWalfisz_obligation holds), and exists_prime_almostPrime_two_mul_add_one and infinite_prime_almostPrime_two_mul_add_one (Theorem 41, the consequence), with no hypothesis.

The large-sieve development of Theorem 20 and the Perron lemma of Lemma 23 live in the track-independent folder lean/PsiQ2/Analytic; the transfer of Theorem 21 lives in lean/PsiQ2/SophieGermain/LowerBound. The lower-bound development lives in the subfolder lean/PsiQ2/SophieGermain/LowerBound. It reuses the sieve setup and elementary local data of the upper-bound track (the congruence sieve, its arithmetic-progression restriction, admissibility, almost-prime structure) but none of the Selberg weight machinery: Brun's pure sieve needs no weights at all, only the truncation combinatorics, exact finite algebra, and the explicit prime-reciprocal input.

The sieve proof builds on mathlib's Selberg sieve framework. Part of the finite algebra for the optimal weights is adapted from a public Apache-2.0 licensed repository; the original author, the source commits and the licence are recorded in the repository's third-party notices. Every listed declaration depends only on Lean's standard axioms. There is no sorry and no additional axiom. A machine-checked audit in the repository lists, for each headline theorem, exactly which named hypotheses it assumes, and the project's integrity check fails if that list changes; docs/STATUS.md summarises it.

The proof of Corollary 12 was traced through its full dependency closure. It uses 898 declarations of the project, all in the folder SophieGermain (32177 constants in all, including mathlib), and mathlib's Selberg sieve framework. It uses no conditional hypothesis and no unfinished file. Its only numerical inputs are finitely many rational inequalities, checked in Lean from the bounds 0.6931471803 < log 2 < 0.6931471808. No computation from Section 9 enters any proof.

## 11. Use of AI

This work was carried out with AI systems. Devin agents (Cognition) and, from Lemma 25 onward, Claude Code (Anthropic) wrote the Lean formalisation and ran the computations. Claude (Anthropic) set the tasks, reviewed each stage and rebuilt it independently, and drafted this note. The mathematics has not been reviewed by specialists, and any errors are the author's.

## References

1.  J. R. Chen, On the representation of a larger even integer as the sum of a prime and the product of at most two primes, Sci. Sinica 16 (1973), 157–176.

2.  V. Brun, La série 1/5 + 1/7 + 1/11 + 1/13 + … où les dénominateurs sont nombres premiers jumeaux est convergente ou finie, Bull. Sci. Math. 43 (1919), 100–104, 124–128.

3.  J. Friedlander and H. Iwaniec, Opera de Cribro, Amer. Math. Soc. Colloq. Publ. 57, 2010.

4.  G. H. Hardy and J. E. Littlewood, Some problems of 'Partitio numerorum' III: On the expression of a number as a sum of primes, Acta Math. 44 (1923), 1–70.

5.  H. Halberstam and H.-E. Richert, Sieve Methods, Academic Press, 1974.

6.  A. Jemmett, A sharp bound for sums of element orders in non-nilpotent groups of odd order, draft, December 2026.

7.  The mathlib Community, The Lean mathematical library, Proc. CPP 2020, 367–381.

8.  A. Selberg, On an elementary method in the theory of primes, Norske Vid. Selsk. Forh. 19 (1947), 64–67.

9.  D. A. Goldston, S. W. Graham, J. Pintz and C. Y. Yıldırım, Small gaps between almost primes, the parity problem, and some conjectures of Erdős on consecutive integers, Int. Math. Res. Not. IMRN 2011, no. 7, 1439–1450.

10.  Y. Cai and M. Lu, On the upper bound for π<sub>2</sub>(x), Acta Arith. 110 (2003), 275–298.

11.  H. Halberstam, A proof of Chen's theorem, Astérisque 24–25 (1975), 281–293.

12.  K. Matomäki and X. Shao, Vinogradov's three primes theorem with almost twin primes, Compos. Math. 153 (2017), 1220–1256.

13.  D. Koukoulopoulos, The distribution of prime numbers, Grad. Stud. Math. 203, Amer. Math. Soc., 2019.

14.  A. V. Kumchev and D. I. Tolev, An invitation to additive prime number theory, Serdica Math. J. 31 (2005), 1–74.

15.  M. Bordignon, D. R. Johnston and V. Starichkova, An explicit version of Chen's theorem and the linear sieve, arXiv:2207.09452 (v6).

16.  H. Davenport, Multiplicative Number Theory, 2nd ed., revised by H. L. Montgomery, Grad. Texts in Math. 74, Springer, 1980.

17.  S. R. Garcia, F. Luca, K. Shi and G. Udell, Primitive root bias for twin primes II: Schinzel-type theorems for totient quotients and the sum-of-divisors function, J. Number Theory 208 (2020), 400–417.
18.  B. Green and T. Tao, Restriction theory of the Selberg sieve, with applications, J. Théor. Nombres Bordeaux 18 (2006), 147–182.
19.  H. Iwaniec, A new form of the error term in the linear sieve, Acta Arith. 37 (1980), 307–320.
20.  E. Bombieri, J. B. Friedlander and H. Iwaniec, Primes in arithmetic progressions to large moduli, Acta Math. 156 (1986), 203–251.
