# Brief 32: independent scoring results

Scored 2026-12-20 against `holdout/brief-32-expectations.md`.
Tag `brief-32` = `56499ebb01c2dfa26bed7ce3bc5898e59c7a83cc` (= master). `brief-31` = `53760f4`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-31.
- Lean diff: 7 files, +78868, **0 deletions**.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8306 jobs). `check.sh` passes, with eleven fingerprint baselines.
- Forbidden-token grep outside Blueprint: nothing.
- `#print` and `#check` by me:
  - `primeCountingAP x ℓ a = #{n ≤ x : n prime, n ≡ a (mod ℓ)}`.
  - `brunTitchmarshY0 = 2^256`.
  - `primeCountingAP_le`: ℓ odd prime, ℓ ∤ a, x/ℓ ≥ 2^256 ⟹ count ≤ 26x/((ℓ − 1)·log(x/ℓ)). C is uniform in x, ℓ and a.
  - `sgFactorIntervalCount` = primes n ≤ x with some prime ℓ ∈ (⌊x^α⌋, ⌊x^β⌋] dividing 2n + 1. **No survivor clause** (failure mode 1 avoided).
  - `sgFactorIntervalCount_le`: 0 < α < β ≤ 1/2, x ≥ cutoff(α) ⟹ count ≤ 416/(1 − β)·(x/log x)·(log(β/α) + 1/(α log x)).
  - `sgFactorIntervalCount_isBigO`: O(x/log x).
- `#print axioms`: standard three for all three endpoints.
- Paper at the tag is the reviewer's version (T0).

## Data cross-check

Devin's (1/4, 1/2) counts at 10⁷ and 10⁸ (310,595 and 2,705,078) match my independent C scan exactly. N/(x/log x) ≈ 0.50, 0.50, 0.49 for (1/4, 1/2); about 0.81–0.83 for (1/10, 1/2); about 0.34 for (1/3, 1/2). Survivors at z = x^{1/10}, divided by x/log²x: 3.09, 3.51, 3.29. Survivor share × log x is roughly constant, about 6.2–7.0 at z = x^{1/10} and about 3.2–3.3 at z = x^{1/4}. Among all counted n, Ω(2n + 1) = 3 or 4 is most common, and Ω = 2 falls from about 18% to 14% as x grows.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 | done | Done |
| T1 Brun–Titchmarsh, prime modulus | done; C 8–30 | Done; C = 26, y₀ = 2^256 |
| T1 general modulus | ~40% | Not attempted |
| T2 full-population bound | done | Done; K(β) = 416/(1 − β), explicit cutoff |
| T3 data | flat ≈ 0.5; share × log x constant | Confirmed |
| T4 docs | done | Done; the notebook records the correction and that no lower bound is proved |

## Failure modes

1. Survivor clause smuggled into the definition: no.
2. C depending on x or ℓ: no.
3. Sharp constant or lower bound claimed: no.
4. Old edits, paper edits, "new" wording: none.

## Verdict

All required tasks are done (the general-modulus stretch was not attempted). The project now has a generic, explicit, formally verified Brun–Titchmarsh inequality for prime moduli, built from its own Selberg sieve. That is the most mathlib-relevant piece so far, alongside the corrected full-population bound at the true order x/log x.
