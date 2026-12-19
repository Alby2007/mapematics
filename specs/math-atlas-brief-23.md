# Math Atlas: Brief 23

**The complete extremal classification for every Sophie Germain prime**

## Objective

Prove, in Lean, with no inputs beyond the stated arithmetic conditions:

> For every prime q with 2q + 1 prime, and every finite group G of odd order
> with smallest prime divisor q, q² ∣ |G| and G not nilpotent,
> ψ′(G) ≤ B(q), with equality if and only if
> G ≅ (C_{2q+1} ⋊ C_{q²}) × C_m, where C_{q²} acts with kernel of order q and
> gcd(m, q(2q+1)) = 1.

Here B(q) = (1 − u)z + u with p = 2q + 1, u = p/(p² − p + 1) and
z = ψ(q)/ψ(q²); this is `qConfigValue q (2q+1)`. At q = 3 it is 679/2623, so
`main_sharp` is the first case. The interface is exactly
`Nat.Prime q ∧ Nat.Prime (2*q+1)`, with no other hypothesis on q.

## Why this should work (reviewer's arithmetic)

The framework from Brief 22 needs four numerical facts. With p = 2q + 1:

1. **Prime lower bound.** If r is prime, q < r, and some prime ℓ ≥ q divides
   r − 1, then r ≥ p: r is odd, so r = 1 + kℓ with k even and k ≥ 2, giving
   r ≥ 2ℓ + 1 ≥ 2q + 1.
2. **Step 1, for every q ≥ 3 at once.** Every prime r > q satisfies r ≥ q + 2
   (both are odd), so (r + 1)/r ≤ (q + 3)/(q + 2), and it suffices that
   2q·B(q) > (q + 3)/(q + 2). Clearing denominators, this is
   N(q) = 4q⁶ + 9q⁵ − 12q⁴ + 20q³ − 4q² − 3 > 0, with the denominator
   (q + 2)(4q² + 2q + 1)(q⁴ − q³ + q² − q + 1) positive. Substituting
   q = t + 3 gives a polynomial in t with all coefficients positive:
   4, 81, 663, 2846, 6818, 8697, 4632. So N(q) > 0 for every q ≥ 3. No finite
   check is needed.
3. **Case (iii).** For r ≥ p: hlmF r < u r ≤ u p < B(q), because
   u r − hlmF r = (r − 1)³ / ((r² − r + 1)(r⁴ − r³ + r² − r + 1)) > 0, u is
   decreasing in r, and B(q) − u p = 4q²(q² − q + 1) / ((4q² + 2q + 1)(q⁴ − q³ + q² − q + 1)) > 0.
4. **Step 4b.** u r a ≤ u p 1 by fact 1 and the monotonicity of u in r and
   a; and ψ(d)/ψ(s) ≤ z for every odd s with minFac q, q² ∣ s and d a proper
   divisor. A drop at q costs at most R(q, 2) = z. A drop at a prime ℓ > q
   costs at most 1/(ℓ² − ℓ + 1). Since ℓ ≥ q + 2, ℓ² − ℓ + 1 ≥ q² + 3q + 3,
   while 1/z = q² − (q − 1)/(q² − q + 1) < q².
   Equality cases: u r a = u p 1 forces r = p and a = 1 (strict
   monotonicity); ψ(d)/ψ(s) = z forces v_q(s) = 2 and d·q = s (every other
   drop, and every second drop, is strictly smaller).

Re-derive each of these in Lean; treat this section as a guide, not as
something to cite.

## Constraints (unchanged)

1. Every declaration in `FINGERPRINT_brief21.txt` keeps its exact name and type.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never
   move a pushed tag. Small commits, each building green.

## T0. Housekeeping (first, own commit)

Commit unchanged: `review/independent_scoring/brief-22-scoring-results.md`,
`paper/Sharp bound sums of element orders odd order.md`,
`paper/Sharp bound sums of element orders odd order.docx`,
`specs/math-atlas-brief-23.md`.

## T1. Close the fingerprint gap and extend the freeze

The current fingerprint records types only, so a definition's body could
change unnoticed (the reviewer checked brief-21 → brief-22 by hand: no change).

- Extend `fingerprint.sh` to also print the **value** of every `def`/`abbrev`
  and the fields of every `structure` (pretty-printed, same options).
- Generate `FINGERPRINT_brief22.txt` at tag `brief-22` with this extended
  format, excluding only the `GeneralQ` definitions corrected in T2.
- `check.sh` checks both baselines.

## T2. Fix the GeneralQ definitions

`IsSGConfigurationValue` currently allows ℓ = q. It should require **q < ℓ**:
with ℓ = q, the C_{q²} factor is not coprime to C_p ⋊ C_q, so
`sgConfigValue q p` is not the ψ′ of a group in scope (and the encoded maximum
at q = 3 becomes 85/301 instead of 679/2623). Correct it in place (it is a new,
unused definition from Brief 22), and record the correction in
`docs/corrections.md`. Docstrings must still say the conjecture is not a
theorem.

## T3. The v2 hypothesis bundles

`Q2Hypotheses.case3` requires `hlmF r ≤ c` for every prime r > q, which is
stronger than the proof needs and false for q = 5 at r = 7. Add:

- `exists_prime_dvd_sub_one_of_primeIndexCase3`: in case (iii) of Theorem 3.1,
  inside the scope (odd order, minFac q), there is a prime ℓ ≥ q with
  ℓ ∣ r − 1 (y acts nontrivially on ⟨b⟩, so the order of k mod r is > 1,
  divides r − 1 and divides o(y), whose prime factors are ≥ q).
- `Q2HypothesesV2 q c`: as `Q2Hypotheses` but with
  `case3 : ∀ r, r.Prime → q < r → (∃ ℓ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → hlmF r ≤ c`.
- `Q2Hypotheses.toV2 : Q2Hypotheses q c → Q2HypothesesV2 q c`.
- `parametric_bound_v2 : Q2HypothesesV2 q c → ∀ G, ResidualQ2ParamStatement q c G`.
- `Q2EqualityHypothesesV2 q p c` (with `base : Q2HypothesesV2 q c`, other
  fields as in `Q2EqualityHypotheses`) and the v2 classification
  `cyclicPrimePower_equality_iff_at_v2`.

Reuse the existing proofs; only the case (iii) call site should need new work.
Existing v1 declarations stay unchanged.

## T4. Sophie Germain arithmetic (`Parametric/SophieGermain.lean`)

All for q prime with 2q + 1 prime (handle q = 2 separately where needed; the
group-theoretic scope is empty for q = 2 because the order is odd):

- **SG1** `sgBound q := qConfigValue q (2*q+1)` and a closed form for it.
- **SG2** `prime_ge_two_mul_add_one`: fact 1.
- **SG3** `sg_step1`: fact 2, as a universal statement for q ≥ 3, via the
  shifted polynomial (or any other general argument; no case split on q).
- **SG4** `sg_case3`: fact 3.
- **SG5** `sg_u_bound`, `sg_u_bound_eq`, `sg_z_bound`, `sg_z_bound_eq`: fact 4
  and its equality cases, for general q (the z-bound and its equality case hold
  for every odd prime q, not just Sophie Germain ones; state them that way).
- **SG6** `sg_hypotheses : Q2HypothesesV2 q (sgBound q)` and
  `sg_equality_hypotheses : Q2EqualityHypothesesV2 q (2*q+1) (sgBound q)`.

## T5. The theorem

```
theorem sophieGermain_sharp (q : ℕ) (hq : q.Prime) (hp : (2 * q + 1).Prime)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ sgBound q ∧
      (psiRatio G = sgBound q ↔ IsCyclicPrimePowerExtremalAt q (2 * q + 1) G)
```

plus, so the theorem is visibly not vacuous:

- `sophieGermain_attained`: for every such q, the standard configuration
  group `C_{2q+1} ⋊ C_{q²}` (kernel of order q) is in scope (odd, minFac q,
  q² ∣ order, not nilpotent) and has `psiRatio = sgBound q`;
- `sgBound_three : sgBound 3 = 679 / 2623`, and a short derivation showing
  `main_sharp`'s bound is the q = 3 instance (a new lemma; do not change
  `main_sharp`).

## T6. Audit

- `#check` and `#print axioms` for `sophieGermain_sharp`,
  `sophieGermain_attained`, `parametric_bound_v2`,
  `cyclicPrimePower_equality_iff_at_v2`, `sg_hypotheses`,
  `sg_equality_hypotheses`.
- Fingerprint output for both baselines.
- `#print` of `sgBound`, `IsCyclicPrimePowerExtremalAt`,
  `CyclicPrimePowerConfig` (or whatever defines the extremal group), and the
  corrected `IsSGConfigurationValue`.
- Data cross-check (no Lean): confirm `sgBound 5 = 7831/57831` and that this
  matches the Brief 21 T4 maximum for q = 5.

## Out of scope

Non-Sophie-Germain q; the paper (the reviewer updates it); any mathlib PR.

## Report

T0–T6 status, the audit output, commit hashes, tag `brief-23` on the final
pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`,
  `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
