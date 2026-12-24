# Brief 89: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `3606a2e`.

## Verdict

**Full marks.** Every workstream was delivered, including the WS5 stretch:
- **Goldfeld's positivity** and the Dirichlet series identity;
- **the careful bounds:** log for L(1, ψ), log² for L′, and the growth of F;
- **Goldfeld's inequality** with the order-5 Riesz weight;
- **Siegel's Theorems 12.9 and 12.10,** with an ineffective constant, unconditional;
- **the exData target:** `siegel_exData`;
- **the Siegel–Walfisz estimate for ψ(x; q, a):** `siegelWalfisz_psi`.

No status changes. Stage S is complete, and Stage A's A1 is built. Only the passage to π and li, and the closure of the registration, remain.

## Checks

| Check | Result |
|---|---|
| History linear from `d5af52d`, no rewrites | yes |
| T0 (`5d6bf32`): spec and Brief 88 scoring, byte-identical, nothing else | yes (2 files) |
| Lean files changed | only `Siegel.lean`, the audit, the fingerprint and the check script; nothing frozen touched |
| `lake build` | OK, 18705 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5614 fingerprint entries (all 5487 unchanged); 0 broken links; "records check: latest brief 89, 34 registry entries, 0 disagreement(s)"; "endpoint map: 30 endpoints, up to date" |
| Baseline | 14 new HEADLINE lines, all premises=[], standard axioms; no existing line changed; `siegelWalfisz_obligation` open |

## The statements, read in the source

- **`goldF_nonneg`:** for χ² = 1 and χ₁² = 1, 0 ≤ goldF χ χ₁ n for every n.
- **`LSeries_goldF`:** on Re s > 1, the Dirichlet series is ζ·L(χ)·L(χ₁)·L(liftMul χ χ₁). Here `liftMul` is the product of the lifts to modulus q·q₁.
- **`goldfeld_inequality`:**
  - K is absolute and chosen first;
  - the hypotheses are χ and χ₁ real and non-principal, `liftMul χ χ₁ ≠ 1`, a zero β ∈ [3/4, 1) of L(·, χ₁), and X ≥ 2;
  - the conclusion is (1 − 1/X)⁵ ≤ X^{1−β}·‖L(1, χ)L(1, χ₁)L(1, χχ₁)‖·‖Φ₅(1 − β)‖ + K·q²q₁²·X^{−1/2}.

  The case χ = χ₁ is excluded, because their product would then be principal. No hidden hypothesis is present: there is no assumed positivity of L(1, χ) and no assumed exceptional character.
- **`siegel_theorem12_10`:** ∀ ε > 0, ∃ c > 0, such that for every q, every real non-principal χ mod q, and every real β with `LFunction χ β = 0`, β ≤ 1 − c·q^{−ε}. **It has no hypotheses.**
- **`siegel_theorem12_9`** is its primitive corollary. **`siegel_exData`** gives e.β ≤ 1 − c·q^{−ε} for every e ∈ exData q, which is exactly the plan's target.
- **`siegelWalfisz_psi`:** for every A > 0 there are K and c > 0 such that |ψ(x; q, a) − x/φ(q)| ≤ K·x·e^{−c√log x}, for (a, q) = 1, x ≥ 2, log x ≥ 5, log x ≥ ((⌈2A⌉ + 1)!)², and q ≤ (log x)^A.
- **The ineffectivity** is stated in the module header, at the zero-gap lemma (`sg_zero_gap_exists`), at the main proof, and in the README.
- **Evidence only.** I checked the Riesz–Mellin normalisation numerically when writing the brief: at y = 2, k = 5 and c = 2 it gives 0.03125000, and at y = 0.5 it gives about 0.

## Differences from the brief and from §46.0, all acceptable

1. **β₁ ≥ 3/4** (so that the shift to −1/2 keeps Re ≥ 1/4), with δ = min(ε, 1)/44 and the exponent 11δ ≤ ε. This is honest bookkeeping, recorded in §46.4.
2. **β₁ is any zero in [1 − δ, 1),** not the rightmost one. This is a simplification: the argument never used rightmostness, only L(β₁, χ₁) = 0.
3. **There is no primitive reduction.** The principal case of χχ₁ is handled directly: the extra Euler factors are non-zero at real β > 0, so a zero of L(·, χ) is then a zero of L(·, χ₁). Theorem 12.9 is derived as a corollary of 12.10, rather than the other way round. This is a cleaner route than the book's.
4. **The plan is corrected:** the k = 1 weight is non-integrable, as the brief pointed out, so k = 5 is used. WS0 confirms that Theorem 12.8 and Pólya–Vinogradov are not needed.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 | ~85% | done |
| WS1 | ~75% | done |
| WS2 | ~70% | done |
| Riesz–Mellin | ~60% | done (mathlib's `mellinInv_mellin_eq` and the Beta integral) |
| Goldfeld's inequality | ~45% | done |
| Siegel's theorem | ~40% | done |
| WS5 | ~30% | done |
| Partial or stall | ~50% | neither |
| Lines | 2500–5000 | 2021 |

## For Brief 90 (Stage A)

What is left is the registration. `siegelWalfisz_obligation` is about `primeCountAP` against li(x)/φ(q), with an error C·x·exp(−c√log x) for x ≥ x₀, q ≤ (log x)^A and (a, q) = 1. From `siegelWalfisz_psi`:
1. **ψ → θ:** remove the prime powers, an O(√x·log²x) term.
2. **θ → π:** by partial summation, inverting Brief 67's `thetaAP_eq_abel` (plan §3).
3. **Compare with li:** `liAbel_eq` and `abs_liAbel_sub_le`.
4. **Close** `siegelWalfisz_obligation`, and with it the Chen endpoint.

## Paper

No change for this brief. The paper's next update comes with Brief 90, which closes the last hypothesis of Theorem 40.
