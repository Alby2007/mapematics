# Proofs 16b — elementary proofs for entries 3 and 8

Written out in full for Brief 16b. Both are tagged `implied` (elementary): no
originality is claimed — these are short arguments from standard facts, written
down so the expert sheet can cite them. Each step is checked, and the boundary
cases are verified in GAP (see `tests/test_brief16b.py`).

## Proof 1 — Entry 8: z_ratio > 1/12 implies metabelian

**Statement.** Let G be a finite group with |Z(G)|/|G| > 1/12, i.e.
|G : Z(G)| < 12. Then G is metabelian (derived length at most 2). Sharp:
SL(2,3) has |Z| = 2, index exactly 12, and derived length 3.

**Proof.** Write Z = Z(G) and Q = G/Z, so |Q| <= 11.

*Step 0.* Q is never cyclic nontrivial: if G/Z is cyclic then G is abelian and
Z = G. So either Q = 1 (G abelian, done) or Q is a non-cyclic group of order
in {4, 6, 8, 9, 10} — the non-cyclic orders below 12 (orders 4 and 9 give only
abelian groups; the non-abelian ones have order 6, 8 or 10).

*Case A: Q abelian.* Then [G, G] <= Z, so G is nilpotent of class at most 2.
Then G' <= Z(G) is abelian, hence G″ = 1: G is metabelian. (This includes all
the order-4 and order-9 cases.)

*Case B: Q non-abelian.* The non-abelian groups of order at most 11 are exactly
S3 (order 6), D8 and Q8 (order 8), D10 (order 10) — direct inspection of the
small-groups list. Four subcases:

*Q = D8 or Q = Q8.* Both are nilpotent of class 2. If G/Z(G) is nilpotent of
class c then G is nilpotent of class at most c+1 (standard: the lower central
series of G covers that of G/Z with a one-step shift, since
gamma_i(G)Z/Z = gamma_i(G/Z), so gamma_3(G) <= Z and gamma_4(G) = 1). By the
commutator inclusion [gamma_i, gamma_j] <= gamma_{i+j},

    G″ = [gamma_2(G), gamma_2(G)] <= gamma_4(G) = 1,

so G is metabelian. (Remark: the Q8 case is in fact empty — Q8 is not capable,
i.e. never occurs as a central quotient, a classical result of Baer — but the
uniform argument above makes even the conditional case unnecessary to exclude.)

*Q = S3 or Q = D10.* In both, Q' is cyclic (C3 and C5 respectively). Now

    G'/(G' ∩ Z) ≅ G'Z/Z = (G/Z)' = Q'

is cyclic, and G' ∩ Z is central in G, hence central in G'. But a group cyclic
modulo a central subgroup is abelian: if H/U is cyclic with U <= Z(H), and xU
generates H/U, then every element of H has the form x^i u, and any two such
commute. Applied with H = G', U = G' ∩ Z, this gives G' abelian, i.e. G″ = 1.

All cases covered. ∎

**Sharpness.** SL(2,3): Z = {±I} of order 2, |G : Z| = 12, and the derived
series is SL(2,3) ⊳ Q8 ⊳ C2 ⊳ 1 — derived length exactly 3. So the strict
threshold 1/12 cannot be weakened to non-strict. Its coprime direct multiples
C_m × SL(2,3) sit at exactly 1/12 for (m, 6) = 1 — matching the extremal set
found in the data.

## Proof 2 — Entry 3: squarefree order, orders_ratio > 3/4 implies cyclic

**Statement.** Let G have squarefree order N. If the number of distinct element
orders exceeds (3/4)τ(N) — where τ(N) is the number of divisors of N — then G
is cyclic. Sharp: S3 × C_m with (m, 6) = 1 has ratio exactly 3/4.

**Proof.** Write eta(G) for the number of distinct element orders. Suppose G is
not cyclic; we show eta(G) <= (3/4)τ(N).

*Step 1 (Hölder).* A group of squarefree order is metacyclic: G ≅ C_m ⋊ C_n
with gcd(m, n) = 1, C_m normal in G, both factors cyclic. If the action of C_n
on C_m were trivial then G = C_m × C_n ≅ C_{mn} would be cyclic (coprimality),
contradiction. So the action homomorphism C_n → Aut(C_m) is nontrivial.

*Step 2 (a non-centralizing prime pair).* Since the action is nontrivial, there
is a prime q | n whose (unique) subgroup C_q <= C_n acts nontrivially on C_m
(here we use that n is squarefree, so the Sylow q-subgroup of the complement is
cyclic of order q). Since Aut(C_m) ≅ ∏_{p|m} Aut(C_p), nontriviality projects:
there is a prime p | m such that C_q acts nontrivially on C_p. Fix this pair
(p, q). Note Aut(C_p) ≅ C_{p−1}, so the action is multiplication by some
r ≢ 1 (mod p) of order q; in particular q | p − 1, and the action is
fixed-point-free on C_p \ {1} (if r·a ≡ a then (r−1)a ≡ 0 (mod p), forcing
a ≡ 0).

*Step 3 (every element of order q acts nontrivially on C_p).* C_p is the unique
Sylow p-subgroup of G — it is characteristic in the normal subgroup C_m, hence
normal in G, and p ∤ n by coprimality. The Sylow q-subgroups of G have order q
(N squarefree) and are all conjugate; one of them acts nontrivially on C_p by
Step 2. If some other Sylow q-subgroup Q' = gQg⁻¹ acted trivially on C_p, then
Q would act trivially on g⁻¹C_pg = C_p by normality — contradiction. Hence
every element of order q acts on C_p as a nontrivial, fixed-point-free
automorphism.

*Step 4 (no element order is divisible by pq).* Suppose x ∈ G has order pq.
Then x^q has order p, so x^q ∈ C_p (the unique Sylow p-subgroup), and x^q ≠ 1.
But x^p has order q and commutes with x^q — so the order-q element x^p
centralizes a nontrivial element of C_p, contradicting Step 3. Hence no element
has order exactly pq. If y had order divisible by pq, a power of y would have
order exactly pq — impossible. So no element of G has order divisible by pq.

*Step 5 (counting).* Every element order divides N (Lagrange), so omega(G)
consists of divisors of N, and eta(G) <= τ(N). Because N is squarefree with k
distinct prime factors, τ(N) = 2^k. The divisors of N divisible by pq number
exactly 2^{k−2} = τ(N)/4 (choose any subset of the remaining k − 2 primes).
By Step 4 none of these divisors is an element order, so at least τ(N)/4
divisors are missing from the spectrum:

    eta(G) <= τ(N) − τ(N)/4 = (3/4)τ(N).   ∎

**Sharpness.** In S3 the pair is (p, q) = (3, 2): the divisors of 6 are
{1, 2, 3, 6}, the spectrum is {1, 2, 3}, ratio 3/4 exactly. Coprime direct
products preserve the ratio exactly (eta and τ are both multiplicative over
coprime direct factors), so S3 × C_m with (m, 6) = 1 attains exactly 3/4.
The same count applies to any squarefree metacyclic group in which exactly one
pair (p, q) interacts non-trivially and all other primes act trivially —
including the dihedral groups D_{2p} of twice-prime order (spectrum
{1, 2} ∪ {divisors of p}, ratio 3/4) and C7 ⋊ C3 at order 21 (spectrum
{1, 3, 7}, missing 21). These match the extremal set in the data (orders 6, 10,
14, 21, 22, 26, and coprime multiples such as 30 = (D10 × C3)). For groups
with two independent interacting pairs the missing-order count doubles, so the
ratio drops strictly below 3/4 — consistent with the extremal set being exactly
the one-pair cases times coprime cyclic factors.

## Verification protocol

- Proof 1: enumerate all groups in the extended data (orders <= 255 complete,
  stratified sample to 2000) with |G : Z(G)| <= 11 and check all are metabelian
  (derived_length <= 2); plus a GAP sweep over all small groups of order <= 2000
  with index <= 11 verifying derived length <= 2 and the capability exclusion
  of Q8 concretely.
- Proof 2: check every squarefree-order group in the data: non-cyclic implies
  ratio <= 3/4; and verify the counting identity on examples in GAP directly.
