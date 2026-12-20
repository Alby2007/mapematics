# Brief 36: independent scoring results

Scored 2026-12-20 against `holdout/brief-36-expectations.md`.
Tag `brief-36` = `9dfc69249abf2702c289870ac6b1438e9f03f08b` (= master). `brief-35` = `c609e1d`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-35.
- Lean diff: 5 files, **0 deletions**. `DenominatorBounds.lean` gained 704 lines and `ThresholdBounds.lean` gained 380.
- The README was restructured (152 lines removed, 263 added). The licence section, including the Apache-2.0 exception, `THIRD_PARTY_NOTICES.md` and the GFDL notice, is still present.
- Forbidden-token grep on the added Lean source lines: nothing.
- Rebuilt independently: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8324 jobs here; Devin's run reported 8327). `check.sh` passes.
- The paper at the tag is the reviewer's version.
- I ran `#check` and `#print` myself:
  - `log_div_ge_telescope_step`: 1 ≤ a ≤ R ⟹ F(R, a) − F(R, a + 2) ≤ log(R/a)/a, where `sgLogTelescopeF R a = max(log(R/a), 0)²/4`. This is the discrete route from the continuation message.
  - `sum_odd_log_div_ge`: 3 ≤ R ⟹ L²/4 + (1 − ½ log 3)L + (log 3)²/4 ≤ Σ_{odd a ≤ R} log(R/a)/a.
  - `oddTauSum_ge_log_sq_div_eight_add_linear`: 1 ≤ R ⟹ L²/8 + (9/20)L + 7/20 ≤ Σ_{odd n ≤ R} τ(n)/n. This holds for every R ≥ 1, as specified.
  - `sgHIccSum_two_pow_ge_quarter_log_sq_add`: for **every k** (no hypothesis), (kℓ)²/4 + kℓ/2 + 2/5 ≤ sgHIccSum(2^k).
  - `truncatedSelbergDenominator_ge_log_sq_div_four`: 2^k ≤ z ⟹ (log 2^k)²/4 + (log 2^k)/2 + 2/5 ≤ D(z, 2^k), with no lower limit on k.
  - `piSG_le_of_fixed_dyadic_interval_clean`: requires 1 ≤ k and 3 ≤ a. `fixedDyadicIntervalConstantClean` is the formula from the brief.
  - `piSG_le_40_of_two_pow128_le`: x ≥ 2^128 ⟹ π_SG(x) ≤ 40x/log²x.
  - `piSG_le_48_of_two_pow99_le`: x ≥ 2^99 ⟹ π_SG(x) ≤ 48x/log²x.
- `#print axioms` gives the standard three for all endpoints checked.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 | done | Done |
| Step 1 | ~85% | Done (before the checkpoint) |
| Step 2 | ~60% | Done, after the continuation replaced integrals with telescoping. The integral route stalled, as predicted |
| Step 3 | ~65% | Done |
| Step 4 | ~65% | Done; induction from k = 0 with no base computation |
| 40 at 2^128 | ~60% | **Done** |
| 48 at 2^99 | ~55% | **Done** |
| all-x ≤ 200 | ~40% | Not attempted |
| all-x ≤ 150 | ~20% | Not attempted |

## Failure modes

1. Silent stall: no. The checkpoint stated the exact goal, and the continuation fixed it within the hour.
2. Full intervals in Step 2: no. The telescoping uses max(·, 0).
3. Step 3 for R < 3 via Step 2: no. It is handled separately.
4. Hidden interval constraints: no. The clean interval lemma needs only k ≥ 1 and a ≥ 3.
5. Old statements changed, "new" wording, posting: none.

## Housekeeping note

Devin left a stray log at `C:\Users\alber\CascadeProjects\tmp-check-brief36-freeze.log`, outside the repository. It is harmless; Alby can delete it.

## Verdict

Part B is complete. The denominator bound now holds for every k ≥ 0 with a clean elementary proof, so the sieve works at every scale. The (C, x₀) table is 48 from 2^99, 40 from 2^128, 30 from 2^256, 24 from 2^512 and 20 from 2^1024. The all-x constant (200, or 150) is the one open item from this line. It needs only the trivial bound below 2^24 and four or six fixed-k ranges.
