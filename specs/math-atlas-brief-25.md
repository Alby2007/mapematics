# Math Atlas: Brief 25

**The general-q theorem, conditional on one statement about primes**

## Prerequisite

Brief 24 must be complete. This brief needs:

- the v3 framework (`Q2HypothesesV3`, `parametric_bound_v3`, the non-normal Sylow lemma);
- the second extremal shape (`PrimePrimeConfig`, `IsPrimePrimeExtremalAt` and its parametric equality theorem).

Brief 24 shipped only the q = 17 bound, so this brief starts by building the second shape (T0b).

## Objective

Prove, in Lean, for every prime q ≥ 11:

> If **SGCondition q** holds, and c is the largest value of a configuration
> allowed by q, then every non-nilpotent group G of odd order with smallest prime
> divisor q and q² ∣ |G| has ψ′(G) ≤ c. Equality holds if and only if G is
> isomorphic to a maximising configuration group times a coprime cyclic group.

where

```
SGCondition q :=
  (2q+1).Prime ∨ (4q+1).Prime ∨ ∃ ℓ, ℓ.Prime ∧ q < ℓ ∧ ℓ < 2q ∧ (2ℓ+1).Prime
```

SGCondition q follows from "there is a Sophie Germain prime in (q, 2q)". That
statement is open: it implies there are infinitely many Sophie Germain primes. The
point of this brief is to show that it is the **only** missing input. The group
theory is complete.

A second deliverable is unconditional: the full theorem for every prime q in a
finite range, by checking SGCondition there.

## The mathematics (reviewer's; re-derive, do not cite)

### Configurations

For an odd prime q, a **configuration value** is either

- `qConfigValue q p` = (1 − u(p))·R(q, 2) + u(p), for a prime p with q ∣ p − 1
  (the group C_p ⋊ C_{q²}, kernel of order q); or
- `sgConfigValue ℓ p` = (1 − u(p))/(ℓ² − ℓ + 1) + u(p), for primes q < ℓ and p
  with ℓ ∣ p − 1 (the group (C_p ⋊ C_ℓ) × C_{q²}, faithful action).

This is `IsGeneralQConfigurationValue q v` in `GeneralQ/Main.lean`, as corrected in
Brief 23. Both groups are in scope for q (odd order, smallest prime q, q² divides
the order, not nilpotent), and their ψ′ equals the value.

**The maximum exists.** Every value is positive. Shape-B values satisfy
sgConfigValue ℓ p ≤ u(2ℓ + 1) + 1/(ℓ² − ℓ + 1), which tends to 0 as ℓ grows.
For fixed q or ℓ the value is decreasing in p, so only the smallest admissible p
matters. Such a p exists for every modulus: mathlib has primes ≡ 1 mod n, look
for `Nat.exists_prime_gt_modEq_one` or its current name. So the supremum is a
maximum over a finite set. Write `IsConfigMax q c` for: c is a configuration
value and every configuration value is ≤ c.

### The v3 hypotheses follow from maximality, plus one inequality

Let c satisfy `IsConfigMax q c`.

- **case3.** If r > q is prime and a prime ℓ ≥ q divides r − 1, then (ℓ, r) is a
  configuration: shape A if ℓ = q, shape B if ℓ > q. Its value is
  ≥ u(r, 1) > hlmF r (the u − hlmF identity from Brief 23). So hlmF r < c.
- **step4b.** With ℓ as in the hypothesis:
  - u(r, a) ≤ u(r, 1);
  - ψ(d)/ψ(s) ≤ R(q, 2) if ℓ = q, or ≤ R(ℓ, 1) = 1/(ℓ² − ℓ + 1) if ℓ > q
    (the factor at ℓ; Brief 23's z-bound argument);
  - (1 − u)z + u is increasing in u and in z.
  So the step4b expression is at most the configuration value of (ℓ, r), which is
  at most c. **Equality** forces a = 1, the drop exactly at ℓ with v_ℓ(s) = 2 if
  ℓ = q and v_ℓ(s) = 1 if ℓ > q, and (ℓ, r) a maximising configuration.
- **step1.** The v3 form needs r + 1 < 4qrc for every prime r > q. The worst
  case is r = q + 2, so it is enough that **(q + 3) < 4q(q + 2)c**.
- **nonnormal.** 1/(q² + 3q + 3) + (q + 1)²/q⁴ < (q + 3)/(4q(q + 2)) for
  q ≥ 11. Clearing denominators gives
  q⁶ − 2q⁵ − 24q⁴ − 71q³ − 116q² − 84q − 24 > 0. Under q = t + 11 every
  coefficient is positive. So nonnormal follows from step1 when q ≥ 11. It fails
  for q = 5 and 7, which is why the theorem starts at 11; 5 and 7 are already
  done.

### SGCondition gives step1

Let T(q) = (q + 3)/(4q(q + 2)). It suffices that **some** configuration value
exceeds T(q), because c is at least that value.

- 2q + 1 prime: Brief 23's N(q) argument, with 4 in place of 2.
- 4q + 1 prime: qConfigValue q (4q + 1) > T(q). The difference has numerator
  48q⁶ + 75q⁵ − 78q⁴ + 142q³ − 14q² − 2q − 3, positive for q ≥ 5 (shift
  q = t + 5: all coefficients positive) over a positive denominator.
- ℓ prime with q < ℓ < 2q and 2ℓ + 1 prime: sgConfigValue ℓ (2ℓ + 1) is
  decreasing in ℓ, so take the worst case ℓ = 2q − 1 (treated as a real number).
  The difference from T(q) has numerator 32q⁴ + 212q³ − 322q² + 161q − 27,
  positive for q ≥ 5 (shift q = t + 5).

The reviewer checked all three with sympy. The window cannot be pushed to ℓ = 2q + 1
with K = 4. A larger K in Step 1′ would widen it; that is out of scope here.

Equality: Steps 2′ (non-normal) and 3(iii) give strict inequalities, Step 4a
inducts, and Step 4b's equality case above gives the structure. The group is
C_r ⋊ F with F cyclic and the drop of index ℓ, which gives the shape-A group
(ℓ = q, kernel q) or the shape-B group (ℓ > q, faithful action), times a
cyclic group of coprime order. Do not assume the maximiser is unique: two
configurations could tie.

## Constraints (unchanged)

1. Fingerprint baselines brief-21, brief-22 and brief-23 stay identical; add
   `FINGERPRINT_brief24.txt` at tag `brief-24`.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.

## T0. Housekeeping (own commit)

Commit unchanged: `review/independent_scoring/brief-24-scoring-results.md`,
`paper/Sharp bound sums of element orders odd order.md`,
`paper/Sharp bound sums of element orders odd order.docx` and
`specs/math-atlas-brief-25.md`.

## T0b. The second extremal shape (carried over from Brief 24 T6)

- `PrimePrimeConfig ℓ p`: the group C_p ⋊ C_ℓ with a faithful action (an
  automorphism of C_p of order ℓ).
- `IsPrimePrimeExtremalAt ℓ p G := ∃ m, 0 < m ∧ m.Coprime (ℓ * p) ∧ ∃ E, Nonempty (G ≃* E.group × cyclicZMod m)`.
- A parametric equality theorem for this shape, in the style of
  `cyclicPrimePower_equality_iff_at_v3`. Its bundle has the v3 hypotheses, plus
  u-equality at (ℓ, p), the z-equality case R(ℓ, 1) (forcing v_ℓ(s) = 1 and
  s/d = ℓ), and strict step4b off (ℓ, p).
- `q17_sharp` with `psiRatio G = 25945 / 1096641 ↔ IsPrimePrimeExtremalAt 23 47 G`,
  and `q17_attained` for (C₄₇ ⋊ C₂₃) × C₂₈₉.

The math is in Brief 24, T6. Note that m in the q = 17 extremal family must be
divisible by 289, but the scope hypotheses force that, so the definition does
not need to say so.

## T1. The configuration maximum (`GeneralQ/ConfigMax.lean`)

- `IsConfigMax q c`, and `exists_configMax : q.Prime → q ≠ 2 → ∃ c, IsConfigMax q c`.
- Uniqueness of c (trivial, but state it).
- `configMax_pos`, and `configMax_attained`: some G in scope has ψ′(G) = c.

## T2. Maximality discharges the hypotheses

- `configMax_case3`, `configMax_step4b`, and the step4b equality lemma.
- `nonnormal_of_step1 : 11 ≤ q → (q+3) < 4q(q+2)c → nonnormal inequality`.
- `configMax_hypotheses : q.Prime → 11 ≤ q → IsConfigMax q c → (q+3) < 4q(q+2)c → Q2HypothesesV3 q c`.

## T3. The prime condition (`GeneralQ/SGCondition.lean`)

- `SGCondition q` as above, with a docstring that says plainly the interval
  statement is an open problem.
- `sgCondition_of_sg_prime_in_interval` (the trivial implication).
- `step1_of_sgCondition : q.Prime → 5 ≤ q → SGCondition q → IsConfigMax q c → (q+3) < 4q(q+2)c`,
  with the three cases via the shifted polynomials. No case split on q.

## T4. Unified equality

- `IsGeneralQExtremal q c G`: G ≅ (the group of some configuration with value c)
  × C_m, with m coprime to that group's order. Cover both shapes.
- `generalQ_equality_iff`: under the v3 hypotheses with c = the configuration
  maximum, ψ′(G) = c ↔ IsGeneralQExtremal q c G. Reuse the two parametric
  equality theorems. The new work is routing the step4b equality case to the
  right shape.

## T5. The conditional theorem

```
theorem generalQ_sharp_of_sgCondition (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (hcond : SGCondition q) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G)
```

If `GeneralQ/Main.lean` already states a general conjecture, add a lemma showing
the theorem above proves it under SGCondition (for q ≥ 11), provided the
statements genuinely match. If they don't match, say how they differ; do not edit
the conjecture.

Consistency checks, as new lemmas:

- for q = 13, the c from T5 equals `qConfigValue 13 53` (agreeing with Brief 24);
- for q = 17, it equals 25945/1096641.

## T6. Unconditional finite range

- `sgCondition_of_le : ∀ q, q.Prime → 5 ≤ q → q ≤ N → SGCondition q`, in Lean,
  for N as large as builds in reasonable time. Target **N = 1000**; stretch
  N = 10000. Use explicit witnesses and `norm_num` primality, not `decide` on
  big numbers and not `native_decide`. A generated certificate file is fine if
  the generator script is committed and documented.
- `generalQ_sharp_le : 11 ≤ q → q ≤ N → …` (T5 with the condition discharged).
- Python (not Lean): check SGCondition for all primes up to the largest bound
  that runs in a few minutes. Report the bound, any failures, and the largest
  ratio ℓ/q among cases needing the interval witness.

## T7. Stretch: q = 5 and q = 7 in the same form

Show that `generalQ_sharp_of_sgCondition`'s conclusion also holds for q = 5 and 7,
from `sophieGermain_sharp` and `q7_sharp`. That needs IsConfigMax for those c:
it follows because every configuration group is in scope, so its ψ′ is bounded
by the theorem. It also needs that no tie produces an extremal group of the other
shape. Skip this if it gets long.

## T8. Audit

- `#check` and `#print axioms` for `generalQ_sharp_of_sgCondition`,
  `generalQ_sharp_le`, `exists_configMax`, `configMax_hypotheses`,
  `step1_of_sgCondition`, `generalQ_equality_iff`.
- `#print` of `SGCondition`, `IsConfigMax`, `IsGeneralQExtremal`.
- Fingerprints for all baselines.

## Out of scope

- Proving SGCondition in general, or any attempt at the Sophie Germain interval
  statement.
- Raising K above 4 in Step 1′ (a possible later brief).
- The paper (the reviewer updates it); any mathlib PR.

## Report

T0 to T8 status, the audit output, the N reached in T6 and the Python bound,
commit hashes, tag `brief-25` on the final pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
