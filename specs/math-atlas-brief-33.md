# Math Atlas: Brief 33

**Rough companions: the distribution of Ω(2n + 1) under P⁻(2n + 1) > x^θ, and a sharper upper constant**

## Framing

For prime n, let P⁻(m) be the smallest prime factor of m and Ω(m) the number of
prime factors counted with multiplicity. Sophie Germain primes need
Ω(2n + 1) = 1, and Chen-type results give Ω(2n + 1) ≤ 2. This brief studies the
population in between, under the roughness condition P⁻(2n + 1) > x^θ, along
three tracks:

| Track | Question | Nature |
|---|---|---|
| Distribution | How does Ω(2n + 1) behave as θ varies? | data plus precise heuristics |
| Density | Sharper upper bounds for the rough population | formal (main work) |
| Structure | The contribution of companions with exactly two prime factors | formal (light) |

**Lower bounds remain out of scope.** They need a lower-bound sieve and
Bombieri–Vinogradov, and they run into the parity problem. Nothing here is
progress towards the Sophie Germain conjecture, and nothing is to be described
that way.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-32-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
- `specs/math-atlas-brief-33.md`.

Freeze `FINGERPRINT_brief32.txt`.

## T1. Distribution (data and heuristics; `scripts/brief33_rough.*`, no Lean)

Let X = 2x + 1. For x = 10⁷, 10⁸, 10⁹ (10¹⁰ if feasible) and
θ ∈ {0.20, 0.25, 0.30, 1/3, 0.35, 0.40, 0.45}, count the primes n ≤ x with
P⁻(2n + 1) > X^θ, split by Ω(2n + 1) = 1, 2, 3, ….

Compare with two predictions, stated precisely in the docs.

- **Asymptotic (Buchstab-type).** Relative to the Ω = 1 count:
  - Ω = 2 has ratio ∫_θ^{1/2} du/(u(1 − u)) = log((1 − θ)/θ). This is
    exact for θ > 1/3, where Ω ≤ 2.
  - Ω = 3 has ratio ∫∫ du dv/(u v (1 − u − v)) over θ ≤ u ≤ v ≤ (1 − u)/2,
    and it vanishes for θ ≥ 1/3.
- **Finite-x.** Replace the integrals by the corresponding sums over primes,
  for example Ω = 2 ≈ Σ_{X^θ < p ≤ √X} (1/p)·(log X/log(X/p)), so that the
  slow convergence is visible.

Report observed ratios against both predictions. Do not claim agreement beyond
what the numbers show.

## T2. Structure (formal, light; `SophieGermain/RoughCompanion.lean`)

Definitions:

- `minFacAbove (m : ℕ) (y : ℝ) : Prop`, meaning every prime factor of m is
  greater than y;
- `roughCompanionCount x θ` = #{n ≤ x prime : every prime factor of 2n + 1
  exceeds x^θ};
- `P2CompanionCount x θ` = #{n ≤ x prime : 2n + 1 = p₁p₂ with p₁, p₂ prime,
  x^θ < p₁ ≤ p₂}.

Results:

1. **`omega_companion_le_of_rough`**: if every prime factor of 2n + 1 exceeds
   x^θ and n ≤ x, then Ω(2n + 1) ≤ ⌊1/θ⌋ + 1 (or the sharp form you can prove
   for large x).
2. **`roughCompanionCount_le`**: for fixed θ > 0, ≤ C(θ)·x/(log x)² for
   x ≥ x₀(θ). For θ ≥ 1/9 this follows by monotonicity from Brief 31's
   `card_survivors_le` (n > x^θ prime is automatically rough). For θ < 1/9, rerun
   the sieve with level x^θ.
3. **`P2CompanionCount_le`**: for 0 < θ < 1/2, ≤ K(θ)·(log(1/(2θ)) + 1)·x/(log x)².
   If 2n + 1 = p₁p₂ with x^θ < p₁, then n(2n + 1) is free of primes ≤ x^θ, so n
   is counted by Brief 31's survivor theorem with α = θ and β = 1/2. Handle the
   edge p₁ ∈ (√x, √(2x + 1)] separately; it is a short range.

## T3. Density: a sharper upper constant (formal, main work)

Brief 30 gives π_SG(x) ≤ 8000·x/(log x)² (from 2⁹⁹). The losses come from three
places:

- the box estimate Σ_{a, b ≤ √R} instead of the hyperbola ab ≤ R (a factor 2);
- the crude error R⁸, which forces R = x^{1/9} (a factor 81/4 against
  R = x^{1/2−ε});
- slack constants.

Target:

1. **Hyperbola denominator.**
   Σ_{odd n ≤ R} τ(n)/n ≥ (1/8)(log R)² − c₁·log R − c₂, with explicit c₁ and
   c₂. This gives D(z, R) ≥ (1/8)(log R)² − O(log R) for R ≤ z.
2. **Divisor-type error.** Σ_{d ≤ y, d squarefree} 6^{ω(d)} ≤ y(log y + 1)⁵. Use
   6^{ω(d)} ≤ τ₆(d) and the elementary bound Σ_{d≤y} τ_k(d) ≤ y(log y + 1)^{k−1}.
   The Λ²-error is then ≤ R²(2 log R + 1)⁵, in place of R⁸.
3. **Packaging.** With R = ⌊x^{1/2}/(log x)⁴⌋ (or a dyadic analogue) and z = R:
   **π_SG(x) ≤ C·x/(log x)²** for x ≥ x₀, with explicit C. The method should give
   C close to 32; aim for C ≤ 40, and report the C and x₀ actually proved.

In the notebook, report the classical constant from the literature for
Selberg's sieve applied to a pair of linear forms, with a citable source (for
example Halberstam–Richert, ch. 3–5). Compare the proved C with it and with the
Hardy–Littlewood prediction C_SG ≈ 1.32. Make no claim you cannot cite.

## T4. Documentation

Update `docs/sophie_germain_notebook.md`:

- the three tracks and their results;
- the data tables with both predictions;
- a plain statement that the Ω = 1 and Ω ≤ 2 populations are both O(x/(log x)²)
  from above. Distinguishing them from below is exactly where the parity problem
  sits.

Add the divisor-sum lemmas of T3(2) to `docs/mathlib_readiness.md` if they are
generic.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-31 stay identical; add brief-32.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.
5. No external code without a recorded licence check.

## Out of scope

- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The papers; any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; `#print` of the new
definitions; fingerprints.

## Report

T0 to T4 status, the constants (C(θ), K(θ), the new C and x₀), data headlines,
audit, commit hashes, tag `brief-33`.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
