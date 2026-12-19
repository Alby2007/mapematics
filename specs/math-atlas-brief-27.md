# Math Atlas: Brief 27

**One winner, one threshold, no ties, and the exact frontier of the method**

Four priorities, in this order. Each has a reviewer-checked route below; re-derive
everything in Lean, and treat the arithmetic here as a guide, not a citation.

Notation as in Brief 26:

- u(p) = p/(p² − p + 1), R = (q³ + 1)/(q⁵ + 1);
- A(q, p) = `qConfigValue q p`, S(ℓ, p′) = `sgConfigValue ℓ p′`;
- k = `primeIndex q`, p_A = 2kq + 1 = `familyAPrime q`;
- ℓ₁ = the least Sophie Germain prime above q, when there is one;
- T(q) = (q + 3)/(4q(q + 2)), the Step 1′ threshold.

## Priority 1. Family-B winners have j = 1

The data (q ≤ 10⁷) never shows a j ≥ 2 winner. An unconditional proof for all q
would need Sophie Germain primes in short intervals, which is not known. So prove
the strongest clean version: j = 1 wins whenever a Sophie Germain prime lies in
(q, 2q − 3].

**Route.** Every j ≥ 2 configuration has ℓ ≥ q + 2 and p′ ≥ 4ℓ + 1 ≥ 4q + 9.
S is decreasing in ℓ and in p′, so S(ℓ, p′) ≤ S(q + 2, 4q + 9), with q + 2
treated as a real number. The difference S(2q − 3, 4q − 5) − S(q + 2, 4q + 9) is
positive for all q ≥ 2 (largest real root ≈ 1.08). Monotonicity in ℓ then
covers every Sophie Germain ℓ ≤ 2q − 3.

The cutoff is sharp: S(2q − 1, 4q − 1) < S(q + 2, 4q + 9) for q ≥ 20 (root ≈
19.06). So a Sophie Germain prime at exactly 2q − 1 can lose to a j = 2 pair
(q + 2, 4q + 9). Record this in the docs.

**Deliverables (`GeneralQ/JOne.lean`):**

- `SGConditionStrict q := (2q+1).Prime ∨ (4q+1).Prime ∨ ∃ ℓ, ℓ.Prime ∧ (2ℓ+1).Prime ∧ q < ℓ ∧ ℓ ≤ 2q − 3`,
  and `SGConditionStrict q → SGCondition q`.
- `sg_pair_beats_j_ge_two`: for every prime q, every Sophie Germain ℓ with
  q < ℓ ≤ 2q − 3 and every family-B configuration (L, 2jL + 1) with j ≥ 2,
  `sgConfigValue L (2jL+1) < sgConfigValue ℓ (2ℓ+1)`.
- `configMax_eq_two_candidates`: under `SGConditionStrict q` and `IsConfigMax q c`,
  c = max(A(q, p_A), S(ℓ₁, 2ℓ₁ + 1)), with the second term present only when
  2ℓ₁ + 1 < p_A. If 2q + 1 is prime, c = A; if 4q + 1 is prime, only j = 1
  competes. State the case split honestly in the docstring.
- `sgConditionStrict_of_le`: certificates for 5 ≤ q ≤ 1000, generated like
  Brief 25's (reviewer: the strict condition holds for every prime
  5 ≤ q < 10⁶).

## Priority 2. The transition for every index k

**Route.** Treat ℓ as a real variable and clear denominators in
D(ℓ) = S(ℓ, 2ℓ + 1) − A(q, 2kq + 1). The reviewer checked, in sympy, two
uniform two-variable certificates:

- **Sufficiency.** At ℓ = kq − 2(k² − 1), substitute k = t + 2 and q = 3k + s.
  The numerator of D is a polynomial in (s, t) with **all 108 coefficients
  positive**, and the denominator likewise. So D > 0 for every k ≥ 2 and
  q ≥ 3k.
- **Necessity.** At ℓ = kq − 2k² + 3, substitute k = t + 2 and q = 4k³ + s.
  The numerator of −D has **all 183 coefficients positive**. So D < 0 for every
  k ≥ 2 and q ≥ 4k³.

The single-variable largest roots behave like ≈ 2k (sufficiency) and ≈ 4k³ from
below (necessity): for k = 2 to 8 the latter are 27.9, 103.7, 251, 494, 857, 1364,
2040. kq − 2(k² − 1) has the parity of kq, and ℓ is odd, so the next odd ℓ above
the cutoff satisfies the necessity bound.

**Deliverables (`GeneralQ/TransitionAllK.lean`):**

- `sg_pair_gt_familyA_of_le`: k ≥ 2, q ≥ 3k, ℓ ≤ kq − 2(k² − 1) ⟹
  S(ℓ, 2ℓ + 1) > A(q, 2kq + 1). This supersedes Brief 26's k ≤ 6 theorem; keep
  that one unchanged.
- `sg_pair_lt_familyA_of_ge`: k ≥ 2, q ≥ 4k³, ℓ ≥ kq − 2k² + 3 ⟹
  S(ℓ, 2ℓ + 1) < A(q, 2kq + 1).
- `familyB_wins_iff_all_index`: for q with index k ≥ 2, q ≥ 4k³ and
  `SGConditionStrict q`, family B attains c(q) ⟺ ℓ₁ ≤ kq − 2(k² − 1). Without
  the strict condition, also give the version that says S(ℓ₁, 2ℓ₁ + 1) > A ⟺
  ℓ₁ ≤ kq − 2(k² − 1).
- Check that Brief 26's index-2 theorem is consistent with these (k = 2 gives
  2q − 6, so odd ℓ ≤ 2q − 7, with q ≥ 32 from 4k³; the old q ≥ 29 bound was
  sharper; fine).

The substitution approach worked in sympy; if `positivity` struggles with
100-plus terms, split into monomial groups or use `nlinarith` with the explicit
expansion. No case split on k.

## Priority 3. Ties

**Route 1 (3-adic; covers every tie that can occur at the maximum under
`SGConditionStrict`).** For a Sophie Germain prime ℓ ≥ 5, ℓ ≡ 2 (mod 3), so
p′ = 2ℓ + 1 ≡ 2 (mod 3). Then:

- Φ₆(x) = x² − x + 1 satisfies Φ₆(x) ≡ 3 (mod 9) for x ≡ 2 (mod 3), so the
  denominator Φ₆(p′)Φ₆(ℓ) of S has 3-adic valuation exactly 2;
- the numerator p′Φ₆(ℓ) + (p′ − 1)² ≡ 0 + (2ℓ)² ≡ 1 (mod 3).

So v₃(S) = −2. For family A, the denominator Φ₆(p)·Φ₁₀(q) has v₃ ≤ 1: Φ₆
never has 9 as a factor, and 3 ∤ Φ₁₀(q) = q⁴ − q³ + q² − q + 1 (its prime factors
are 5 or ≡ 1 mod 10). So v₃(A) ≥ −1, and A ≠ S.

**Route 2 (Φ₁₀ primes; covers every family-B configuration).** Write
A(q, p) = [pΦ₁₀(q) + (p − 1)²Φ₆(q)] / [Φ₆(p)Φ₁₀(q)] and
S(ℓ, p′) = [p′Φ₆(ℓ) + (p′ − 1)²] / [Φ₆(p′)Φ₆(ℓ)]. Prime factors of any Φ₆
value are 3 or ≡ 1 (mod 3). Let P ≡ 2 (mod 3) be a prime factor of Φ₁₀(q)
(P = 5 when q ≡ 4 mod 5, or P ≡ 11 mod 30). Then P never divides S's
denominator. Also gcd(Φ₁₀(q), Φ₆(q)) = 1 (the resultant of Φ₁₀ and Φ₆ is 1),
so P ∤ A's numerator unless P ∣ p − 1. So v_P(A) < 0 ≤ v_P(S): **A(q, p) differs
from every family-B value whenever Φ₁₀(q) has a prime factor P ≡ 2 (mod 3)
with P ∤ p − 1.** For p = p_A, p − 1 = 2kq, so the condition is P ∤ k. Example:
q ≡ 4 (mod 5) and 5 ∤ k.

**Deliverables (`GeneralQ/TiesComplete.lean`):**

- `familyA_ne_sg_pair`: route 1, for every prime q ≥ 5, every prime p with
  q ∣ p − 1, and every Sophie Germain prime ℓ ≥ 5 (no hypothesis linking ℓ to q).
- `sg_pair_strict_antitone`: S(ℓ, 2ℓ + 1) is strictly decreasing in ℓ, so
  distinct Sophie Germain pairs never tie.
- `familyA_ne_familyB_of_phi10_prime`: route 2.
- `unique_maximiser_of_sgConditionStrict`: under `SGConditionStrict q`, exactly
  one configuration attains c(q).
- `generalQ_sharp_explicit` (q ≥ 11, `SGConditionStrict q`): ψ′(G) ≤ c(q), with
  equality iff G ≅ H × C_m for **the** maximising group H (either
  C_{p_A} ⋊ C_{q²} or (C_{2ℓ₁+1} ⋊ C_{ℓ₁}) × C_{q²}), (m, |H|) = 1. Plus the
  unconditional version for 11 ≤ q ≤ 1000.
- Data (Python): for primes q < 10⁶, how often route 2 applies to p_A. Attempt a
  proof of the general cross-family no-tie statement and report honestly; Lean
  only if proved.

## Priority 4. The exact frontier of the method

The group theory needs exactly one numerical input: T(q) < c(q) (Step 1′).
Everything else follows from maximality (Brief 25). Determine exactly when that
input holds.

**Route.** c(q) > T(q) iff some configuration value exceeds T(q). Each
configuration type, compared with T(q) (sympy; largest real roots in brackets):

- A(q, 2q + 1) and A(q, 4q + 1) exceed T for q ≥ 5 (Brief 25).
- A(q, 6q + 1) falls below T for q ≥ 10 (root ≈ 9.32), and so does any larger p.
- S(ℓ, 2ℓ + 1) exceeds T for ℓ ≤ 2q − 1 (root ≈ 0.38), and falls below it for
  ℓ ≥ 2q + 1 (no positive root).
- S(ℓ, 4ℓ + 1) exceeds T at ℓ = q + 2 (root ≈ 4.20), and falls below it at
  ℓ = q + 4 (no positive root).
- S(ℓ, 6ℓ + 1) falls below T already at ℓ = q + 2 (no positive root), and so
  does every j ≥ 3.

So, for q ≥ 11: **T(q) < c(q) ⟺ NT(q)**, where

```
NT q := SGCondition q ∨ ((q+2).Prime ∧ (4q+9).Prime)
```

(the extra clause is the j = 2 pair at ℓ = q + 2). For primes q ≡ 1 (mod 15),
3 ∣ 2q + 1, 5 ∣ 4q + 1 and 3 ∣ q + 2, so NT(q) forces a Sophie Germain prime
in (q, 2q). Hence NT for all q implies infinitely many Sophie Germain primes.
(The reviewer found no q < 10⁶ where NT holds but SGCondition fails.)

**Deliverables (`GeneralQ/Frontier.lean`):**

- `generalQ_sharp_of_threshold`: q ≥ 11 prime, `IsConfigMax q c`, T(q) < c ⟹ the
  full sharp theorem. This is the purely group-theoretic statement, with one
  numerical hypothesis.
- `configMax_gt_threshold_iff : 11 ≤ q → IsConfigMax q c → (T(q) < c ↔ NT q)`.
- `generalQ_sharp_of_NT` (a strengthening of Brief 25's endpoint; keep the old
  one unchanged).
- `infinite_sophieGermain_of_forall_NT`.
- `docs/frontiers.md`: one page, written for a mathematician. It separates what
  is proved unconditionally (the group theory, the reduction to T(q) < c(q), the
  exact equivalence with NT, the finite range), what is equivalent to or implied
  by open problems, and what is only observed in data.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-25 stay identical; add
   `FINGERPRINT_brief26.txt` at tag `brief-26`.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-26-scoring-results.md`;
- `paper/Sharp bound sums of element orders odd order.md`;
- `paper/Sharp bound sums of element orders odd order.docx`;
- `specs/math-atlas-brief-27.md`.

## Audit

- `#check` and `#print axioms` for every new endpoint.
- `#print` of `SGConditionStrict` and `NT`.
- Fingerprints for all baselines.

## Out of scope

- Proving SGCondition, NT or any Sophie Germain gap statement.
- The paper: the reviewer restructures it around Priority 4 after scoring.
- Any mathlib PR.

## Report

Status of Priorities 1 to 4 item by item, audit output, commit hashes, tag
`brief-27` on the final pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
