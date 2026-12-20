# Brief 33: independent scoring results

Scored 2026-12-20 against `holdout/brief-33-expectations.md`.
Tag `brief-33` = `6654056d9b670ef61e1070ab8cf01a43ea546d9f` (= master). `brief-32` = `56499eb`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-32.
- Lean diff: 9 files, +158513, **0 deletions**.
- Rebuilt independently: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (8320 jobs). `check.sh` passes, and the fingerprint baselines up to brief-33 are frozen.
- Forbidden-token grep outside Blueprint (including skipKernel): nothing.
- The paper at the tag is the reviewer's version (T0).
- I ran `#print` and `#check` myself:
  - `minFacAbove m y` means every prime factor p of m has y < p.
  - `roughCompanionCount x θ` counts primes n ≤ x with minFacAbove (2n + 1) (x^θ).
  - `P2CompanionCount x θ` counts primes n ≤ x with 2n + 1 = p₁p₂, where p₁ and p₂ are both prime and x^θ < p₁ ≤ p₂. Both primality conditions and the lower cut on p₁ are present, so failure mode 2 is avoided.
  - `omega_companion_le_of_rough`: if 1 ≤ x, 0 ≤ θ, 0 < k, 2n + 1 is x^θ-rough and 2n + 1 < (⌊x^θ⌋₊ + 1)^k, then Ω(2n + 1) < k. The hypothesis is the integer version, which is the honest one.
  - `roughCompanionCount_le`: 0 < θ and x ≥ cutoff(θ) give count ≤ C(θ)·x/log²x, with C(θ) = 128(M + 2)² + 2.
  - `P2CompanionCount_le`: 0 < θ < 1/2 and x ≥ cutoff give count ≤ C(θ)(log(1/(2θ)) + 1)·x/log²x. This uses the same crude C and is documented as crude.
  - `truncatedSelbergDenominator_ge_hyperbola_log_sq`: if R ≤ z and 256 ≤ R, then (log R)²/8 − 4 log R − 7 ≤ D(z, R).
  - `piSG_le_forty_of_sgSharperX0_le`: x ≥ sgSharperX0 = 2^8192 gives π_SG(x) ≤ 40x/log²x. Here R = 2^⌊48·⌊log₂x⌋/100⌋. The x₀ is explicit, so failure mode 4 (first half) is avoided.
- `#print axioms` gives the standard three for all endpoints I sampled.

## T1 data, and why the finite-x prediction still misses

Devin's 10⁹ table is internally consistent. The Ω = 1 column is about 3.309M for every θ, as it must be, since it is essentially π_SG(10⁹). The notebook says plainly that the gap between observed and predicted is still visible, and claims no agreement. That is correct.

Devin's finite-x prediction treats every companion 2n + 1 as having size X = 2x + 1. In fact 2n + 1 runs through [5, X], while the roughness cut stays at X^θ. For a companion N < X the effective exponent is t = θ log X/log N, which is larger than θ. I reran the asymptotic shape log((1 − t)/t), averaged over the population with weight 1/log N:

| θ | observed Ω2/Ω1 | Devin finite-x | size-averaged (reviewer) |
|---|---|---|---|
| 1/3 | 0.601 | 0.687 | 0.613 |
| 0.35 | 0.525 | 0.614 | 0.537 |
| 0.40 | 0.310 | 0.404 | 0.318 |
| 0.45 | 0.113 | 0.200 | 0.118 |

This removes most of the gap, leaving 2 to 4%. My prediction of "within a few percent" holds once the size average is applied. Devin's sentence that the difference is "especially visible at smaller θ" is wrong in relative terms, since the relative gap is largest at θ = 0.45. A one-line correction to the notebook is enough.

## Literature check: the classical Selberg constant (reviewer correction)

Notebook lines 799–811 say that Selberg's upper sieve has asymptotic leading value 8C_SG ≈ 10.5626, and cite Cai and Lu, Acta Arith. 110 (2003), 275–298. My first pass flagged this as probably 4C_SG. **That flag was wrong for the method used here.** I computed it directly.

For the Λ² sieve on n(2n + 1), D(z, R) ~ ½·∏_p (1 + g(p))(1 − 1/p)²·(log R)². The factor at p = 2 is ½, and the factor at odd p is 1/(1 − 1/(p − 1)²). So D ~ (log R)²/(4Π₂) = (log R)²/(2C_SG). With R = x^{1/2}, x/D → 8C_SG. A numerical check agrees: D(R) = 170.9 at R = 10⁸, against (log R)²/(4Π₂) = 128.5, with positive lower-order terms.

The factor 4 (8Π₂ = 4C_SG) in the twin-prime literature is Bombieri–Davenport's, and it uses Bombieri–Vinogradov. So Devin's 8C_SG is the right comparison for the pure sieve. The remaining request is wording: the notebook should say that 8C_SG is the limit of the pure two-dimensional Λ² sieve at level x^{1/2}, and that Bombieri–Vinogradov-type input halves it. That needs a citation with a page, or a derivation in the notebook.

Decomposing the proved main term 34.7 = 8C_SG × 3.03 × 1.085:
- ×2 comes from dropping the even n in the rad-expansion. The odd-only sum gives (log R)²/8; including powers of 2 gives (log R)²/4.
- ×1.515 = 1/Π₂ comes from replacing the local factors by τ(n)/n.
- ×1.085 comes from R = x^{0.48} instead of x^{1/2}.

The threshold 2^8192 comes from bookkeeping (a log^175 chain in `two_pow125_mul_log_pow175_le_x`) and from the negative lower-order terms of the hyperbola bound, which the data show are not there.

## Scores

| Item | Prediction | Result |
|---|---|---|
| T0 | done | Done |
| T1 data and predictions | done; finite-x close | Done. Devin's finite-x prediction misses by 0.07–0.09. The reviewer's size-averaged version is within 2–4% |
| T2 Ω bound, rough count, P2 count | done | Done; the definitions are tight |
| T3 hyperbola D bound | done | Done; the 1/8 main term was obtained |
| T3 τ₆ error bound | done | Done: Σ_{sqfree d ≤ y} 6^{ω(d)} ≤ y(log y + 1)⁵ |
| T3 C ≤ 40 | ~55% | Done: 40 for x ≥ 2^8192 (unpadded value ≈ 38.9) |
| T4 docs | done | Done. The constant is right; the wording needs a precise source. The finite-x explanation is still to add |

## Failure modes

1. Lower-bound claim, or "towards Sophie Germain" wording: none. The notebook says twice that no lower bound is proved.
2. Loose P2CompanionCount definition: no.
3. Asymptotic predictions stated as theorems: no.
4. Constant without x₀: no. The classical constant is correct for the pure sieve; the citation needs a page reference.
5. Old edits, paper edits, "new" wording: none.

## Verdict

All tasks are done, and the stretch target C ≤ 40 was reached. Two documentation fixes carry into Brief 34. The first is to state precisely that 8C_SG is the pure-sieve limit, with a page reference. The second is to replace the fixed-X finite-x prediction with the size-averaged one, which explains the T1 gap. The threshold 2^8192 is astronomically large, and it is the obvious target if a further tightening is wanted.
