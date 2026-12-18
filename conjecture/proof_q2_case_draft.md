# Draft proof: the residual q² case of HLM Theorem A (q = 3)

**Status: draft, reviewer-written, 2026-12-18. Adversarially reviewed the same day by an
external AI model, then given a referee-style review by a second one (no fatal
gap found; presentation fixes applied below).
Not checked by any group theorist. Candidate, pending expert review.** Theorem 3.1 of [13] has now been read in
the original; see "Open dependency" below.

**Lean status (Brief 20, 2026-12-18).** The q = 3 case is proved in Lean
**with no external inputs**: `PsiQ2.main : ∀ G, ResidualQ2Statement G`, axioms
propext, Classical.choice, Quot.sound only. AAI, HLM Lemma 2.4, HLM Thm 3.1 and
the classification of odd p-groups with a cyclic maximal subgroup are all
formalised along the way; Thm 9 is not used. Independently rebuilt by the
reviewer. The q ≥ 5 case below (one line from HLM Thm 9) and the equality
remark are not formalised.

## Statement

**Proposition.** Let G be a non-nilpotent group of odd order n, let q be the
smallest prime divisor of n, and suppose q² ∣ n. Then

  ψ(G) / ψ(C_n) ≤ 679/2623.

The bound is attained by C7 ⋊ C9 (order 63; the action of C9 on C7 has kernel
the subgroup of order 3). Since
679/2623 < 85/301, this gives HLM's 85/301 nilpotency criterion in the case HLM
Theorem A leaves open.

Write ψ′(G) = ψ(G)/ψ(C_n) and f(x) = (x⁴+x³−x²+1)/(x⁵+1).

## Results used (all from HLM, arXiv:1905.12291, read in the source)

- **Thm 9** (HLM, "The second maximal groups with respect to the sum of element
  orders", arXiv:1901.09662, JPAA 225 (2021); cited as [14] in 1905.12291):
  G non-cyclic, smallest prime q ⇒ ψ′(G) ≤ f(q). (Not the earlier JPAA 2018
  paper arXiv:1610.03669, which has only the 7/11 and 1/(q−1) bounds.)
- **Lemma 2.1**: f is strictly decreasing for x ≥ 2. f(5) = 121/521.
- **Lemma 2.3(2),(3)**: ψ is multiplicative over coprime direct factors, and
  ψ(C_n) = ∏ ψ(C_{p^a}).
- **Lemma 2.3(1)**: ψ(C_{p^a}) = (p^{2a+1}+1)/(p+1).
- **Lemma 2.3(4)**: q, p smallest and largest primes of n ⇒ ψ(C_n) ≥ q n²/(p+1).
- **Lemma 2.3(6)**: G = P ⋊ F, P a cyclic p-group, (p,|F|) = 1, Z = C_F(P) ⇒
  ψ(G) = ψ(P)ψ(Z) + |P|·ψ(F∖Z).
- **Lemma 2.3(7)**: in that setting each element of F acts on P trivially or
  fixed-point-freely. (Not used directly below; it is the key step in the proof
  of Lemma 2.3(6), so it matters for the Lean formalisation.)
- **Lemma 2.4**: G = (⟨a⟩×⟨b⟩) ⋊ ⟨y⟩ as in Thm 3.1 case (iii) below, p odd ⇒
  ψ(G) < ψ(⟨a⟩×⟨b⟩)ψ(⟨y⟩).
- **AAI** (Amiri–Jafarian Amiri–Isaacs 2009): ψ(H) ≤ ψ(C_|H|) for every finite H,
  with equality iff H is cyclic.
- **Thm 3.1 of [13]** (HLM, Comm. Algebra 47 (2019) 2035–2048). As quoted by
  the second reviewer: let G be finite and r the largest prime divisor of |G|,
  and suppose G has a cyclic subgroup X of index r. Then G = P ⋊ K with P the
  Sylow r-subgroup and K ≤ X (so K is cyclic and P is normal), and either (i) P is cyclic, (ii) G is nilpotent, or
  (iii) G = (⟨a⟩×⟨b⟩) ⋊ ⟨y⟩ with o(a) = r^{α−1}, α > 1, o(b) = r,
  (o(y), r) = 1, a^y = a, b^y = b^k with k ≢ 1 (mod r).

None of these uses the hypothesis that q divides n exactly once.

## Proof

**Case q ≥ 5.** G is non-nilpotent, so non-cyclic. By Thm 9 and Lemma 2.1,
ψ′(G) ≤ f(q) ≤ f(5) = 121/521 < 679/2623.

**Case q = 3.** Suppose the Proposition fails, and let G be a counterexample of
least order: G odd, non-nilpotent, smallest prime 3, 9 ∣ n, ψ′(G) > 679/2623.
Let r be the largest prime divisor of n. As G is non-nilpotent, n has at least
two prime divisors, so r ≥ 5.

*Step 1 (an element of small index).* By Lemma 2.3(4),
ψ(G) > (679/2623)·(3/(r+1))·n² = (2037/2623)·n²/(r+1), so some x ∈ G has
o(x) > (2037/2623)·n/(r+1), i.e.

  [G:⟨x⟩] < (2623/2037)(r+1) < 2r,

the last inequality being 2623 < 1451·r, true for r ≥ 2.

*Step 2 (r ∤ [G:⟨x⟩]).* Then ⟨x⟩ contains a Sylow r-subgroup P, which is
cyclic. Since ⟨x⟩ ≤ N_G(P), [G:N_G(P)] < 2r and [G:N_G(P)] ≡ 1 (mod r), so
[G:N_G(P)] ∈ {1, 1+r}; 1+r is even and n is odd, so P ⊴ G. Go to Step 4.
(This is HLM's argument verbatim.)

*Step 3 (r ∣ [G:⟨x⟩]).* Then [G:⟨x⟩] = r and Thm 3.1 of [13] applies.
Case (ii) is excluded since G is non-nilpotent. In case (iii), Lemma 2.4 and
Thm 9 applied to the non-cyclic r-group H = ⟨a⟩×⟨b⟩ give
ψ(G) < ψ(H)ψ(⟨y⟩) ≤ f(r)·ψ(C_{|H|})·ψ(C_{o(y)}) = f(r)·ψ(C_n) ≤ f(5)·ψ(C_n),
using ψ(⟨y⟩) = ψ(C_{o(y)}) (⟨y⟩ is cyclic), ψ(C_{|H|})ψ(C_{o(y)}) = ψ(C_n)
(H is an r-group and (o(y), r) = 1), and r ≥ 5. So ψ′(G) < 121/521, a contradiction. (Case (iii) really
occurs: SmallGroup(441,5), identified in the outside review as C7 × (C7 ⋊ C9)
(confirmed by GAP in Brief 18), has a cyclic subgroup of index 7
and a normal non-cyclic Sylow 7-subgroup; HLM's Lemma 2.4 formula gives
ψ = 36·7 + 7·43·61 = 18613, so ψ′ = 18613/128161 ≈ 0.145 < f(7) = 337/2101,
matching Brief 16e T4.) In case (i), P is
a cyclic normal Sylow r-subgroup. Go to Step 4.

*Step 4 (cyclic normal Sylow r-subgroup).* By Schur–Zassenhaus, G = P ⋊ F with
|F| = s = n/|P|. Since r ≠ 3, 9 ∣ s. Let Z = C_F(P).

(4a) If Z = F, then G = P × F and, by Lemma 2.3(2) and ψ′(P) = 1,
ψ′(F) = ψ′(G) > 679/2623. F has odd order, is non-nilpotent (else G would be),
and has smallest prime 3 with 9 ∣ |F|. As |F| < |G|, this contradicts
minimality.

(4b) If Z < F, put u = |P|/ψ(P), z = ψ(Z)/ψ(C_s), c = ψ(F)/ψ(C_s). Lemma
2.3(6) and ψ(C_n) = ψ(P)ψ(C_s) give

  ψ′(G) = z + u(c − z) = (1−u)z + uc.

- c ≤ 1 by AAI.
- **u ≤ 7/43.** Some f ∈ F acts nontrivially on P; a suitable power of f
  induces an automorphism of P of prime order ℓ. ℓ ≠ r and ℓ divides
  |Aut(P)| = r^{a−1}(r−1), so ℓ ∣ r−1. ℓ is odd, r−1 is even, so r−1 ≥ 2ℓ ≥ 6
  and r ≥ 7. For P = C_{r^a}, u(r,a) = r^a(r+1)/(r^{2a+1}+1). It decreases in a,
  since u(r,a+1)/u(r,a) = r(r^{2a+1}+1)/(r^{2a+3}+1) < 1, and u(r,1) =
  r/(r²−r+1) decreases in r for r ≥ 1. So u ≤ u(7,1) = 7·8/344 = 7/43.
- **z ≤ 7/61.** By AAI, ψ(Z) ≤ ψ(C_d) with d = |Z| a proper divisor of s.
  ψ(C_d)/ψ(C_s) factors over primes as ∏ ψ(C_{ℓ^{b_ℓ}})/ψ(C_{ℓ^{a_ℓ}}) with
  b_ℓ ≤ a_ℓ, each factor ≤ 1 and at least one strict. A strict factor is at
  most R(ℓ, a_ℓ) := ψ(C_{ℓ^{a_ℓ−1}})/ψ(C_{ℓ^{a_ℓ}}) = (ℓ^{2a_ℓ−1}+1)/(ℓ^{2a_ℓ+1}+1).
  R(ℓ,a) > R(ℓ,a+1) is equivalent after cross-multiplication to ℓ⁴+1 > 2ℓ²,
  i.e. (ℓ²−1)² > 0, so R decreases in a. For ℓ = 3 we have a_3 ≥ 2 (as 9 ∣ s),
  giving at most R(3,2) = ψ(C3)/ψ(C9) = 7/61. Since s is odd, ℓ ≠ 2 (this is
  needed: for s = 18, d = 9 the ratio is 1/3; caught by the Lean formalisation).
  For ℓ ≥ 5 it is at most
  R(ℓ,1) = 1/(ℓ²−ℓ+1) ≤ 1/21 < 7/61.

Since ψ′ = (1−u)z + uc is increasing in z and c, and (1−u)·(7/61) + u is
increasing in u,

  ψ′(G) ≤ (1 − 7/43)(7/61) + 7/43 = (252 + 427)/2623 = 679/2623,

a contradiction. ∎

**Sharpness.** For C7 ⋊ C9 whose action has kernel the unique subgroup of
order 3: u = 7/43, z = ψ(C3)/ψ(C9) = 7/61,
c = 1, so ψ′ = 679/2623 (check: ψ = 43·7 + 7·54 = 679, ψ(C63) = 43·61 = 2623).

**Equality (remark, not yet written carefully).** Route, agreed by both
reviewers: run the same induction with ≥ in place of >. Step 1 still gives
[G:⟨x⟩] < 2r because (2623/2037)(r+1) < 2r strictly, so the reduction to a
cyclic normal Sylow r-subgroup survives. Case (iii) is impossible (ratio
< 121/521). Trivial action: peel off the central cyclic Sylow factor and induct.
Nontrivial action: equality forces u = 7/43 (P ≅ C7), c = 1 (F cyclic, by AAI
equality) and z = 7/61 (the only exponent drop is 3² → 3, so v₃(|F|) = 2 and
[F:Z] = 3). Writing F ≅ C9 × C_m gives C_m ≤ Z, hence G ≅ (C7 ⋊ C9) × C_m with
gcd(m, 63) = 1, matching the computed equality set (Brief 16e, T3). The
inductive absorption of central cyclic factors whose primes exceed 7 still
needs writing out.

## What changed relative to HLM's proof of Prop. D(1)

HLM's q = 3 proof uses "3 divides n exactly once" in three places:
1. to split off G = M × C (not needed here);
2. to apply induction to G/P and conclude F cyclic, so that their Lemma 2.5
   applies. That induction fails here, because G/P may be a non-cyclic
   nilpotent group with large ψ′ (e.g. ψ′(C3×C3) = 25/61);
3. to get p₂ ≡ 1 (mod 3) from "C not normal".

This draft replaces (2) by the direct estimate in 4b, which needs no
structure on F beyond AAI, plus a minimality argument for trivial action
(4a). It replaces (3) by the parity argument giving r ≥ 7, and replaces the
85/301 constant by the q²-specific bound z ≤ 7/61. Steps 1–3 are HLM's
argument unchanged.

## Open dependency: closed (2026-12-18)

The reviewer has now read Theorem 3.1 in the original (open-access copy,
University of Salerno repository, handle 11386/4734155). Its statement matches
the quote in "Results used" exactly. The paragraph below is kept for the record.

### Earlier note

Theorem 3.1 of [13] is used exactly as HLM invoke it for odd-order groups in
their Prop. D proof. The second reviewer quoted its statement (above) and says
it holds for arbitrary finite groups. That quote agrees with how HLM use it and
with the opening sentence visible in a public abstract snippet ("Let G be a
finite group and p be the largest prime divisor of |G|. Suppose that G contains
a cyclic subgroup X of index p."). The reviewer said it read a copy in the
repository; no copy was found there, so the original (Comm. Algebra 47(5),
2019, 2035–2048) has still not been read by us. A related published statement (cited as
[5, Prop. 2.5] in arXiv:1905.00815) says: if [G:⟨x⟩] < 2p with p the largest
prime divisor of |G|, then G has a normal cyclic Sylow p-subgroup, or G is
solvable and ⟨x⟩ is maximal of index p or p+1. Before sending this anywhere
as a proof, the exact statement of Thm 3.1 should be confirmed.

## Computational cross-checks (Brief 16e)

T1 confirmed Lemma 2.3(6) on 18,254 groups; T2 confirmed u ≤ 7/43, z ≤ 7/61,
c ≤ 1 on all 578 relevant cases; T3 confirmed the Proposition for every
odd-order group of order ≤ 2000 (689 groups in scope); T4 found every group
above 121/521 lands in Step 4 via Step 2. **None of the high groups exercises
the index-r branch (Step 3)**: all 14 have r ∤ [G:⟨x⟩]. Step 3 is supported by
the argument only, plus the below-cutoff example SmallGroup(441,5).
