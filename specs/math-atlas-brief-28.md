# Math Atlas: Brief 28

**Weakening the arithmetic hypothesis: from Sophie Germain primes to the least prime ≡ 1 (mod q)**

## Why this brief, and not a direct attack on the condition

Brief 27 proved that the group theory needs exactly one numerical input,
T(q) < c(q) with T(q) = (q + 3)/(4q(q + 2)), and that this input is equivalent
to NT(q). It also proved that NT(q) for all q would imply infinitely many Sophie
Germain primes. So proving NT, or the strict condition, for every q is out of
reach. Proving that the extra clause (q + 2, 4q + 9 prime) implies SGCondition is
a statement about prime constellations of the same kind. It would also change
nothing in the theorem, whose hypothesis is already NT.

The productive move is to **weaken the input the group theory needs**. The
input T(q) < c(q) comes from Step 1′, which insists on a cyclic subgroup of
index below 4r. The reviewer's calculation below shows the argument survives
with index below **q·r**. The input then drops from about 1/(4q) to about 2/q².
That is implied by a statement about the least prime ≡ 1 (mod q), with no
Sophie Germain primes involved.

## The mathematics (reviewer's; re-derive, do not cite)

Notation: n = |G| odd, q = minFac n, r = the largest prime divisor of n,
c = c(q) with `IsConfigMax q c`, and k = `primeIndex q`, so
p_A = 2kq + 1 = `familyAPrime q`. Write R(r, a) = ψ(r^{a−1})/ψ(r^a), so that
R(r, a) ≤ R(r, 1) = 1/(r² − r + 1).

### Step 1″: index below q·r

Suppose c > (q + 3)/(q²(q + 2)). Then (r + 1)/(qc) < qr for every prime
r ≥ q + 2, so by (T1) some x has [G : ⟨x⟩] < qr.

- **r divides the index.** Write the index as rt. Then t is odd, t < q, and
  every prime factor of t is at least q, so t = 1. The index is r, and Theorem
  3.1 applies as before; case (iii) and Step 4 come from maximality, as in
  Brief 25.
- **r does not divide the index.** Then a Sylow subgroup P is cyclic and
  contained in ⟨x⟩ ≤ N_G(P), and n_r divides the index. So n_r = jr + 1 with
  j even. If n_r = 1, go to Step 4. Otherwise 2r + 1 ≤ n_r < qr, and
  [N_G(P) : ⟨x⟩] < qr/(2r + 1) < q/2. Since ⟨x⟩ ≤ C_G(P), the index
  [N_G(P) : C_G(P)] is less than q, while all its prime factors are at least q.
  So N_G(P) ≤ C_G(P), and Burnside gives G = M ⋊ P.

### Refined non-normal lemma (general n_r)

This is Brief 24's Lemma 6, with the r-elements split by whether they generate
their Sylow subgroup. Let |P| = r^a, let r^e be the order of the r-part of Z(G)
(e < a), and let s = |M|.

- **Central y**: total ≤ ψ(r^e)ψ(s).
- **Generators of some P_i** (n_r·φ(r^a) elements, each of order r^a):
  C_M(y) = C_M(P_i) has index exactly n_r. Total
  ≤ n_r(ψ(r^a) − ψ(r^{a−1}))·ψ(s/n_r).
- **Other non-central y** (order ≤ r^{a−1}): t_y = [M : C_M(y)] is odd,
  ≡ 1 (mod r), greater than 1, divides s (so is composite, with prime factors in
  [q, r]), and t_y ≥ 2r + 1. Total ≤ n_r(ψ(r^{a−1}) − ψ(r^e))·ψ(s/t_y).
- Brief 24's factor-by-factor estimate gives t·ψ(s/t)/ψ(s) ≤ (q + 1)²/q⁴ for
  every composite t ∣ s whose prime factors are at least q.

Dividing by ψ(r^a)ψ(s):

**ψ′(G) ≤ R(r, a)·(1 + (n_r/(2r + 1))·(q + 1)²/q⁴) + (q + 1)²/q⁴.**

The point is that the generators, which dominate, see index exactly n_r, so
n_r no longer multiplies the main term. With r ≥ q + 2 and n_r/(2r + 1) < q/2:

ψ′(G) ≤ τ(q) := (1 + (q + 1)²/(2q³))/(q² + 3q + 3) + (q + 1)²/q⁴ ≈ 2/q².

### The new single hypothesis

τ(q) > (q + 3)/(q²(q + 2)) for every q ≥ 3 (reviewer's numerical check). So:

> **If τ(q) < c(q), the full sharp theorem holds** (bound and equality, with
> IsGeneralQExtremal). Step 1″ needs only c > (q + 3)/(q²(q + 2)), the
> non-normal case gives ψ′ ≤ τ(q) < c, and Steps 3 and 4 come from maximality.

### What implies τ(q) < c(q)

- **Family A, the index condition.** A(q, 2kq + 1) > τ(q) whenever
  q ≥ 2k + 2. The reviewer's sympy check: substitute k = t + 1 and
  q = 2k + 2 + s, clear denominators, and every coefficient is positive. For
  odd q this is q ≥ 2k + 3. So define

  `IC q := 2 * primeIndex q + 2 ≤ q`.

  In words: the least prime p ≡ 1 (mod q) is at most (q − 1)². IC holds for
  every prime 5 ≤ q < 2·10⁵ (it fails only at q = 3). The closest cases are
  q = 7 (k = 2) and q = 5 (k = 1).
- **NT.** T(q) > τ(q) for q ≥ 8, so NT(q) implies τ(q) < c(q) for q ≥ 11.
  The new theorem therefore contains Brief 25–27's.
- **Family B** contributes too: any ℓ slightly above q with a prime
  p′ ≡ 1 (mod 2ℓ), p′ ≲ q², suffices. Document this, but don't formalise it
  beyond what is cheap.

The reviewer's understanding of status, for the docs, to be stated cautiously:
IC for all q is a Linnik-type statement (least prime ≡ 1 mod q below q²). It is
open, but it does not imply anything about Sophie Germain primes, and it is
believed with an enormous margin (conjecturally the least prime is about
q·log² q). Do not claim anything about GRH or about "almost all q" without a
citation; the reviewer will check the literature.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-26 stay identical; add
   `FINGERPRINT_brief27.txt` at tag `brief-27`.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-27-scoring-results.md`;
- `paper/Sharp bound sums of element orders odd order.md`;
- `paper/Sharp bound sums of element orders odd order.docx`;
- `specs/math-atlas-brief-28.md`.

Also add the missing caveat sentence to `docs/frontiers.md`: a Sophie Germain
prime at exactly 2q − 1 can lose to the pair (q + 2, 4q + 9) for q ≥ 20.

## T1. Refined non-normal lemma (`General/NonNormalSylowGeneral.lean`)

- `psiRatio_le_of_nonnormal_cyclic_sylow`: odd order, every prime divisor ℓ
  with q ≤ ℓ ≤ r, r ∣ |G|, normalizer ≤ centralizer, P cyclic, n_r ≠ 1 ⟹ the
  displayed bound with R(r, a) and n_r.
- `psiRatio_le_tau`: with n_r < q·r and r ≥ q + 2 ⟹ ψ′(G) ≤ τ(q).
- Reuse Brief 24's pieces (Burnside, decomposition, factor estimate). The new
  part is the generator/non-generator split.

## T2. Step 1″ (`General/SylowIndexQ.lean`)

`step1_index_lt_q_mul_r`, for q ≥ 3: index < q·r ⟹ either the index is r, or
P is cyclic and normal, or P is cyclic with N_G(P) ≤ C_G(P) and
2r + 1 ≤ n_r < q·r.

## T3. The v4 framework

- `Q2HypothesesV4 q c`: `q_prime`, `q_ge_five`, `c_pos`,
  `tau : tau q < c`, and `case3`, `step4b` as in v2.
- `step1Weak_of_tau : tau q < c → ∀ r prime, q < r → (r+1) < q*q*r*c`.
- `parametric_bound_v4`, `Q2EqualityHypothesesV4`, and the v4 equality theorem
  (reuse the v3 proofs; only the Step 1 and non-normal call sites change).

## T4. The general theorem

- `configMax_hypotheses_v4 : q.Prime → 5 ≤ q → IsConfigMax q c → tau q < c → Q2HypothesesV4 q c`.
- `generalQ_sharp_of_tau` (q ≥ 5): bound and `IsGeneralQExtremal`
  classification under τ(q) < c.

## T5. The arithmetic inputs

- `tau_lt_familyA_of_index : 2 ≤ ... → 2*k + 2 ≤ q → tau q < qConfigValue q (2*k*q+1)`
  (uniform certificate, substitution as above).
- `IC`, `tau_lt_configMax_of_IC`, `generalQ_sharp_of_IC` (q ≥ 5).
- `tau_lt_threshold` (q ≥ 8) and `generalQ_sharp_of_NT_or_IC` (q ≥ 11 for the
  NT branch).
- `ic_of_le`: certificates for every prime 5 ≤ q ≤ N. A certificate is one prime
  2jq + 1 with 2j + 2 ≤ q, plus `primeIndex_spec` minimality. Target
  **N = 10⁴**; stretch 10⁵.
- `generalQ_sharp_of_le_N`: unconditional, 5 ≤ q ≤ N, from `ic_of_le`.

## T6. Data

- For every prime 5 ≤ q ≤ 10⁸ (or as far as runs in an hour), compute k(q)
  and record the largest k, the largest (2k + 2)/q, and every q (if any) where
  IC fails. For comparison, record max p_A/(q·log²q).
- Record min over q of c(q)/τ(q) for q ≤ 10⁶ (using the Brief 26 candidate
  rule).

## T7. Documentation (`docs/frontiers_v4.md`)

One page that:

- explains Step 1″ and the refined lemma in words;
- states the new frontier (IC, or NT, or other configurations beating τ);
- says plainly that IC for all q is open, that it is a statement about the least
  prime in one residue class, and that, unlike NT, no implication to the
  infinitude of Sophie Germain primes is known;
- separates proved, open and observed, as in `frontiers.md`.

## T8. Secondary (only if time remains): general ties

Continue the cross-family tie problem: any A(q, p) versus any S(ℓ, p′). Try
3-adic, 5-adic and Φ₆-prime valuations together. Lean only for what is proved.
Report partial progress honestly.

## Out of scope

- Proving NT, SGCondition, the strict condition, IC, or the redundancy of the
  (q + 2, 4q + 9) clause. Record that redundancy only as an observation with
  data.
- Claims about GRH or almost-all results.
- The paper; any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; `#print tau`, `#print IC`,
`#print Q2HypothesesV4`; fingerprints for all baselines.

## Report

T0 to T8 status, audit output, the N reached in T5 and the data bound in T6,
commit hashes, tag `brief-28` on the final pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
