# Brief 84: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `4ad5577`.

## Verdict

**Full marks.** All five workstreams were delivered, including the WS4 stretch:
- the source was recorded at the page;
- a complete blueprint was written;
- `perronDirichlet` was built as the brief's exact statement, with no fallback;
- the residue lemma covers poles of any finite order, and the shift form is included;
- `perronPsiChi` was built with an absolute constant.

No status changes. One planning point (a departure from the book in Stage E) is recorded below for Brief 85 and later; it is not a defect of this brief.

## Checks

| Check | Result |
|---|---|
| History linear from `ac0ee8e`, no rewrites | yes |
| T0 (`aaee47b`): spec and Brief 83 scoring, byte-identical, nothing else | yes (2 files) |
| Frozen `Perron.lean`, `AnalyticObligations.lean` touched | no |
| Forbidden tokens in the three new files | none |
| `lake build` | OK, 18681 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5118 fingerprint entries (all 5036 unchanged); 0 broken links in 63 files; "records check: latest brief 84, 34 registry entries, 0 disagreement(s)"; "endpoint map: 30 endpoints, up to date" |
| Baseline | only additions: 7 HEADLINE lines (and closures), all premises=[], standard axioms; no existing line changed; `siegelWalfisz_obligation` still open |

## The statements, read in the source

- **`perronDirichlet`** (PerronDirichlet.lean:989) is character-for-character the brief's statement:
  - K is chosen before f, x, T and α;
  - the sum runs over `Icc 1 ⌊x⌋₊`;
  - both error terms are present;
  - the hypotheses are exactly −1 ≤ θ, 0 ≤ A, 0 ≤ C, 2 ≤ x, 2 ≤ T and α ≥ θ + 1 + 1/log x;
  - `LSeries f` is used.

  The constant is K = C(172·4^A + 48(4(A+1))^A + 3^A).
- **Normalisation check, evidence only.** For f = δ₁, LSeries f ≡ 1. The integral (2π)⁻¹∫_{−T}^{T} x^{α+it}/(α+it) dt, computed numerically at x = 5, α = 1 + 1/log 5, T = 2000, gave 1.00042, against the sum 1. There is no 2π or i slip.
- **The interchange** is proved (`integral_tsum_of_summable_integral_norm`), not assumed.
- **`rectBoundary`** is literally mathlib's four-term boundary expression.
  - `InOpenRect` gives strict interior.
  - `principalPart` is Σ_{p∈P} Σ_{j∈Icc 1 J} c(p, j)((s − p)^j)⁻¹.
  - **`rectBoundary_residue`** takes h continuous on the closed rectangle and differentiable on the open one off a countable set, and concludes 2πi Σ_p c(p, 1). Its proof is additivity, the explicit principal-part evaluation, and mathlib's Cauchy–Goursat. This is the right statement.
- **`rectBoundary_inv_sub`** (2πi) and **`rectBoundary_pow_inv_sub`** (0 for j ≥ 2) are as specified.
- **`rectBoundary_shift`** is in the (2π)⁻¹∫dt normalisation.
- **`perron_boundary_inv_of_rectBoundary`** recovers Brief 61's lemma.
- **`perronPsiChi`**: K is chosen before N, χ, x and T, so it is absolute. The statement is in terms of `LSeries (χ ·)` and its derivative, which is mathlib's `LSeries_twist_vonMangoldt_eq` form on Re s > 1. The error is K(x log²x/T + log x), consistent with A = 1 (x^α = e·x).

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 | ~90% | done |
| WS1 | ~85% | done |
| WS2 uniform in α | ~60% | done (no fallback) |
| WS3 with higher-order poles and the shift form | ~70% | done |
| WS4 | ~35% | done |
| Lines | 1500–3000 | 1675 |

**Where I was wrong.** I predicted a double pole at s = 0 for even χ, and that crude Gamma bounds would be needed. WS0 shows otherwise:
- the book uses (x^s − 1)/s, so every contour shift meets only simple poles;
- the plan avoids the functional equation and complex Stirling altogether (below).

The higher-order case of WS3 is therefore insurance, not a requirement.

## Planning notes for Briefs 85 onward

1. **Stage E departs from the book.** GSM 203 proves Theorem 12.4 from the full explicit formula (11.5) (p. 122, (12.8)), which needs Lemma 11.4 to the far left and so the functional equation and Gamma bounds. The plan instead shifts the truncated Perron integral of −L′/L only into the zero-free region (E1–E3). This is a standard alternative route, and it removes the Gamma factor from the critical path, which is a real simplification. But it is recorded as a derivation (§41.1 item 4), not at the page.

   **Recommendation:** when Stage E is briefed (88), require either an opened source that proves Theorem 12.4 (or a ψ(x, χ) estimate) by shifting into the zero-free region, or a complete paper derivation in the notes before any Lean. The derivation must cover the horizontal sides uniformly in q and the treatment of the exceptional zero as a residue (risk E2).
2. **Stage B (Brief 85) carries the identification risk** the plan names: mathlib's `LFunction` (via Hurwitz zeta) must be identified with the partial-summation continuation on 0 < Re s ≤ 1. This is the right first target.
3. **Two inputs the survey missed** are now in the plan:
   - Pólya–Vinogradov, whose trivial form suffices for q ≤ (log x)^A;
   - the smooth Mellin pair of Exercise 7.2, for Siegel.
4. **The reduction to the registration** (plan §3) names Brief 67's `thetaAP_eq_abel`, `liAbel_eq` and `abs_liAbel_sub_le`. This is concrete enough.

## Paper

No change for this brief: these are classical analytic lemmas with no bearing on the paper's theorems. The paper will be updated when the Siegel–Walfisz programme changes an endpoint.
