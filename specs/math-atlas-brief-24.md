# Math Atlas: Brief 24

**Beyond Sophie Germain: the sharp bounds for q = 7 and q = 13, and the first switched case q = 17**

## Objective

Brief 23 proved the sharp bound for every Sophie Germain prime q. The proof breaks
for other q at Step 1: with c = B(q), the averaging argument only gives a cyclic
subgroup of index less than about 2.6r (q = 7) or 3.1r (q = 13), not 2r, so the
largest Sylow subgroup need not be normal. This brief replaces Step 1 with a
weaker index bound, handles the one extra case that appears, and proves in Lean:

> For q ∈ {7, 13}, with p = 29 and p = 53 respectively (the smallest prime
> ≡ 1 mod q), and every finite group G of odd order with smallest prime divisor
> q, q² ∣ |G| and G not nilpotent: ψ′(G) ≤ B(q) = `qConfigValue q p`, with
> equality if and only if G ≅ (C_p ⋊ C_{q²}) × C_m, the action having kernel of
> order q, gcd(m, pq) = 1.

B(7) = 31547/569371 and B(13) = 610047/24372799. For q = 7 this matches the
small-group data (the only maximiser of order ≤ 2000 is C₂₉ ⋊ C₄₉).

Stretch: q = 17, where B(q) is not the maximum and the extremal group has a
different shape.

## The mathematics (reviewer's proof; re-derive, do not cite)

Notation as before: n = |G| odd, q = minFac n, r = the largest prime divisor of n,
u(r, a) = rᵃ/ψ(rᵃ), R(ℓ, b) = ψ(ℓ^{b−1})/ψ(ℓ^b), c the target constant.

### Step 1′ (index < 4r)

Assume ψ′(G) > c (or ≥ c for the equality argument) and r + 1 < 4qrc. By (T1),
some x has k = [G : ⟨x⟩] < (r + 1)/(qc) < 4r. Since k divides the odd number n
and every prime factor of n is ≥ q ≥ 5:

- If r ∣ k, then k = r·t with t odd, t < 4, and t has no prime factor below 5,
  so t = 1 and k = r. Theorem 3.1 applies exactly as before.
- If r ∤ k, then ⟨x⟩ contains a Sylow r-subgroup P, which is cyclic, and
  ⟨x⟩ ≤ N_G(P). So n_r = [G : N_G(P)] divides k, is odd, is ≡ 1 mod r and is
  < 4r. Hence n_r = 1 (P normal: go to Step 4 as before) or **n_r = 2r + 1**.

### Step 2′ (the new case n_r = 2r + 1)

Here [N_G(P) : ⟨x⟩] = k/(2r + 1) < 4r/(2r + 1) < 2, so N_G(P) = ⟨x⟩ is cyclic
and N_G(P) ≤ C_G(P). By **Burnside's normal p-complement theorem** (in mathlib
at our commit: `ker_transferSylow_isComplement'` in
`Mathlib/GroupTheory/Transfer.lean`), G = M ⋊ P with M normal of order s,
|P| = rᵃ, n = rᵃ s, gcd(r, s) = 1. Then:

1. Every r′-element lies in M (its image in G/M ≅ P is trivial). Every element
   is g = y·c with y its r-part and c ∈ C_M(y), so
   ψ(G) = Σ_{y an r-element} o(y)·ψ(C_M(y)).
2. Let Z_r be the set of r-elements of Z(G), of order rᵉ. It lies in every Sylow
   r-subgroup, and e < a (otherwise P is central and n_r = 1). For y ∈ Z_r,
   C_M(y) = M, so these terms give ψ(rᵉ)·ψ(M) ≤ ψ(rᵉ)ψ(s) by AAI.
3. For an r-element y ∉ Z_r, lying in a Sylow subgroup Pᵍ:
   - C_M(y) ≠ M (else y centralises M and the abelian Pᵍ, so y ∈ Z(G));
   - [M : C_M(y)] ≡ 1 (mod r) by the fixed-point congruence for ⟨y⟩ acting on M
     by conjugation (`IsPGroup.card_modEq_card_fixedPoints`), and it is odd,
     so it is at least 2r + 1;
   - C_M(Pᵍ) ≤ C_M(y), and [M : C_M(Pᵍ)] = n_r = 2r + 1 (because
     N_G(Pᵍ) ∩ M = C_M(Pᵍ) and N_G(Pᵍ) = C_M(Pᵍ)Pᵍ).
   So [M : C_M(y)] = 2r + 1 exactly, and by AAI ψ(C_M(y)) ≤ ψ(s/(2r + 1)).
4. Summing over the 2r + 1 Sylow subgroups (overcounting is fine), the r-elements
   outside Z_r contribute Σ o(y) ≤ (2r + 1)(ψ(rᵃ) − ψ(rᵉ)).

Hence, with t = 2r + 1 and ψ(n) = ψ(rᵃ)ψ(s),

ψ′(G) ≤ ψ(rᵉ)/ψ(rᵃ) + t·ψ(s/t)/ψ(s).

Bounding the two terms:

- ψ(rᵉ)/ψ(rᵃ) ≤ R(r, a) ≤ R(r, 1) = 1/(r² − r + 1).
- t divides s, so its prime factors are between q and r. t is not prime, since a
  prime t = 2r + 1 > r cannot divide n. Factor by factor,
  ψ(ℓ^{b−j})/ψ(ℓ^b) ≤ (1 + 1/ℓ)ℓ^{−2j}, so
  t·ψ(s/t)/ψ(s) ≤ ∏_{ℓ^j ∥ t} (1 + 1/ℓ)ℓ^{−j}. Every factor is at most
  (q + 1)/q² < 1, and since t is composite either one factor has j ≥ 2 or there
  are at least two factors. Either way the product is ≤ (q + 1)²/q⁴.

**Non-normal bound:** ψ′(G) ≤ 1/(r² − r + 1) + (q + 1)²/q⁴, and r ≥ q + 2.
For q = 7 this is at most 1/111 + 64/2401 ≈ 0.0357 < B(7) ≈ 0.0554. For
q = 13 it is at most 1/273 + 196/28561 ≈ 0.0105 < B(13) ≈ 0.0250. It is
strict, so this case is also impossible when ψ′(G) = c.

Sanity check, outside scope (q = 3): (C₃)³ ⋊ C₁₃ has n₁₃ = 27 = 2·13 + 1 and
ψ′ = 4291/85879 ≈ 0.0500. The intermediate bound gives 1/157 + 27/547 ≈ 0.0557.

### Steps 3, 4a, 4b

These are unchanged. They use the existing `case3` and `step4b` hypotheses
(v2 form), which for q = 7 and 13 come down to finite checks plus a crude tail.

**q = 7, c = B(7), p = 29.**
- case3: r > 7 prime with a prime ℓ ≥ 7 dividing r − 1 forces r ≥ 23, and
  hlmF r < u r 1 ≤ u 23 1 = 23/507 < c.
- step4b, by ℓ (ℓ ∣ r − 1 with r odd, so r ≡ 1 mod 2ℓ):
  - ℓ = 7: r ≥ 29 and z ≤ R(7, 2). This gives exactly B(7), with equality only
    at r = 29, a = 1, v₇(s) = 2, s/d = 7.
  - ℓ = 11: r ≥ 23 and z ≤ R(11, 1) = 1/111, giving 3037/56277 ≈ 0.05397 < c.
  - ℓ ≥ 13: r ≥ 29 and z ≤ 1/157, giving ≤ u(29) + 1/157 ≈ 0.042 < c.
- step1: 4·7·c ≈ 1.55 > (r + 1)/r for all r ≥ 11.

**q = 13, c = B(13), p = 53.**
- case3: r ≥ 47 (2·23 + 1), and u(47) = 47/2163 ≈ 0.0217 < c.
- step4b:
  - ℓ = 13: r ≥ 53, giving exactly B(13).
  - ℓ = 17: r ≥ 103 (35 and 69 are composite).
  - ℓ = 19: r ≥ 191.
  - ℓ = 23: r ≥ 47 and z ≤ 1/507, giving 25945/1096641 ≈ 0.02366 < c ≈ 0.02503.
  - ℓ ≥ 29: r ≥ 59, giving ≤ 7333/397557 ≈ 0.0184.
- step1: 4·13·c ≈ 1.30 > (r + 1)/r for all r ≥ 17.

Equality analysis for 4b is the same as in Brief 23, with p = 4q + 1 in place
of 2q + 1.

## Constraints (unchanged)

1. Every declaration in `FINGERPRINT_brief21.txt` and `FINGERPRINT_brief22.txt`
   keeps its exact name, type and (where recorded) value. Add
   `FINGERPRINT_brief23.txt` at tag `brief-23` and check it too.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. Add new declarations alongside old ones. Re-routing an old proof is allowed
   only if its statement and fingerprint stay identical; say so in the report.

## T0. Housekeeping (own commit)

Commit unchanged: `review/independent_scoring/brief-23-scoring-results.md`,
`paper/Sharp bound sums of element orders odd order.md`,
`paper/Sharp bound sums of element orders odd order.docx`,
`specs/math-atlas-brief-24.md`.

## T1. The non-normal Sylow lemma (`General/NonNormalSylow.lean`)

Prove Step 2′ as general group theory. Suggested statement (adjust the form, not
the strength):

```
theorem psiRatio_le_of_card_sylow_eq_two_mul_add_one
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card G → q ≤ ℓ ∧ ℓ ≤ r)
    (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) (hNC : (P : Subgroup G).normalizer ≤ Subgroup.centralizer (P : Set G))
    (hcount : Nat.card (Sylow r G) = 2 * r + 1) :
    psiRatio G ≤ 1 / ((r:ℚ)^2 - r + 1) + ((q:ℚ) + 1)^2 / (q:ℚ)^4
```

Prove it in stages, each its own lemma:

- (a) the normal complement M from Burnside;
- (b) the decomposition ψ(G) = Σ_y o(y)ψ(C_M(y));
- (c) the index facts in item 3;
- (d) the counting bound;
- (e) the arithmetic bound on t·ψ(s/t)/ψ(s), stated for general t ∣ s with prime
  factors ≥ q and t not prime.

## T2. Step 1′ and the v3 framework

- `exists_index_lt_four_mul` (or similar): the Step 1′ trichotomy. Either the
  Sylow r-subgroup is cyclic and normal, or there is a cyclic subgroup of index
  r, or the Sylow r-subgroup is cyclic with n_r = 2r + 1 and normalizer ≤
  centralizer.
- `Q2HypothesesV3 q c`: fields `q_prime`, `q_ge_five : 5 ≤ q`, `c_pos`, and:
  - `step1 : ∀ r, r.Prime → q < r → (r:ℚ) + 1 < 4 * q * r * c`
  - `nonnormal : 1 / ((q:ℚ)^2 + 3*q + 3) + ((q:ℚ)+1)^2/(q:ℚ)^4 < c`
  - `case3` and `step4b` exactly as in `Q2HypothesesV2`.
- `parametric_bound_v3`, `Q2EqualityHypothesesV3`,
  `cyclicPrimePower_equality_iff_at_v3`.
- A lemma showing `Q2HypothesesV2 q c ∧ 5 ≤ q → Q2HypothesesV3 q c` is not
  required. Prove it only if it is a few lines.

## T3. q = 7

- `q7_hypotheses : Q2HypothesesV3 7 (qConfigValue 7 29)` and
  `q7_equality_hypotheses`.
- `qConfigValue_seven : qConfigValue 7 29 = 31547 / 569371`.
- Endpoint:

```
theorem q7_sharp (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = 7 →
    49 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ qConfigValue 7 29 ∧
      (psiRatio G = qConfigValue 7 29 ↔ IsCyclicPrimePowerExtremalAt 7 29 G)
```

- `q7_attained`: C₂₉ ⋊ C₄₉ with kernel of order 7 is in scope and attains the bound.

## T4. q = 13

The same as T3 with p = 53: `q13_hypotheses`, `q13_equality_hypotheses`,
`qConfigValue_thirteen : qConfigValue 13 53 = 610047 / 24372799`, `q13_sharp`
and `q13_attained`. The step4b check needs the explicit ℓ = 17, 19, 23
exceptions listed above; prove the composite numbers composite with `norm_num`.

## T5. Survey (Python, exact rationals, no Lean)

For every prime 5 ≤ q ≤ 300, compute:

- B(q), the value of the standard group C_p ⋊ C_{q²};
- W(q), the largest value of (1 − u(p′))/(ℓ² − ℓ + 1) + u(p′) over primes
  ℓ > q and primes p′ ≡ 1 (mod ℓ). For each ℓ the smallest such p′ is the best;
  the tail over large ℓ needs a written bound;
- c(q) = max(B(q), W(q)), and which shape attains it;
- whether the four v3 numerical hypotheses hold with c = c(q). The step4b check
  must cover every ℓ, so use the same tail bound.

Output `data/brief24_survey.csv` and a short `docs/brief24_survey.md` with the
script and the tail argument. Report the table only; draw no conclusions about q
beyond the range.

## T6. Stretch: q = 17 (the first switched case)

For q = 17, B(17) ≈ 0.0132 is beaten by (C₄₇ ⋊ C₂₃) × C₂₈₉ with value
S = 25945/1096641 ≈ 0.02366. With c = S:

- step1: 4·17·S > (r + 1)/r. In fact 3·17·S > (r + 1)/r already holds, but use
  the v3 form.
- nonnormal: 1/343 + 324/83521 ≈ 0.0068 < S.
- case3: r ≥ 47 and hlmF(47) ≈ 0.02172 < S. Check this one exactly; the margin
  is about 8%.
- step4b: the maximum is exactly S, at ℓ = 23, r = 47, a = 1. The other cases:
  - ℓ = 17: r ≥ 103, giving ≈ 0.0132;
  - ℓ = 19: r ≥ 191;
  - ℓ = 23 with r ≠ 47: r ≥ 139;
  - ℓ ≥ 29: r ≥ 59, giving ≤ 0.0184.

The bound part follows from `parametric_bound_v3`. The equality case needs a
**new extremal shape**: G ≅ (C₄₇ ⋊ C₂₃) × C_m with faithful action and
gcd(m, 23·47) = 1. Equality forces:

- in 4b: r = 47, |P| = 47, F cyclic, s/d = 23 and 23 ∥ s;
- in 4a: induction, with r ∉ {23, 47} by coprimality.

The automorphism group of C₄₇ has a unique subgroup of order 23, so the
semidirect product is unique up to isomorphism.

Deliver, as far as it goes:

- `PrimePrimeConfig ℓ p` (the group C_p ⋊ C_ℓ with faithful action);
- `IsPrimePrimeExtremalAt ℓ p G`;
- a parametric equality theorem for this shape;
- `q17_sharp` with `psiRatio G = 25945 / 1096641 ↔ IsPrimePrimeExtremalAt 23 47 G`;
- `q17_attained`.

If only the bound is done, ship `q17_bound` and say so.

## T7. Audit

- `#check` and `#print axioms` for every new endpoint, and for the T1 lemma.
- Fingerprint output for all three baselines.
- `#print` of `Q2HypothesesV3` and of any new extremal definitions.
- State plainly whether the Burnside step used the mathlib theorem or a new
  proof.

## Out of scope

- A theorem for general non-Sophie-Germain q. The proof needs a Sophie Germain
  prime in a short interval above q, which is not known in general.
- q = 3 with the v3 framework (v3 needs q ≥ 5).
- The paper (the reviewer updates it).
- Any mathlib PR.

## Report

T0 to T7 status, the audit output, commit hashes, tag `brief-24` on the final
pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
