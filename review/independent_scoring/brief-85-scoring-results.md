# Brief 85: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `0d76455`.

## Verdict

**Full marks.**
- **WS1:** mathlib's `LFunction` is identified with the partial-summation continuation on Re s > 0, by uniqueness of analytic continuation.
- **WS2:** the three upper bounds hold on Re s ≥ σ₀ with constants depending only on σ₀.
- **WS3:** the four statements on Re s > 1 are proved; the lower bound is twice the plan's.
- **WS4:** Option (b) was taken: an honest negative search, then a full paper derivation of E3.

No status changes. The derivation is sound. Three points for Briefs 86 and 88 are recorded below: one parameter-range gap, one small arithmetic slip and two Lean-facing notes.

## Checks

| Check | Result |
|---|---|
| History linear from `4ad5577`, no rewrites | yes |
| T0 (`791f606`): spec and Brief 84 scoring, byte-identical, nothing else | yes (2 files) |
| Lean files changed | only the two new files, the audit, the fingerprint and the check script; no frozen file touched |
| `lake build` | OK, 18687 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5192 fingerprint entries (all 5118 unchanged); 0 broken links; "records check: latest brief 85, 34 registry entries, 0 disagreement(s)"; "endpoint map: 30 endpoints, up to date" |
| Baseline | 12 new HEADLINE lines and closures, all premises=[], standard axioms; no existing line changed; `siegelWalfisz_obligation` open |

## The statements, read in the source

- **`LFunction_eq_Lps`** (χ ≠ 1, 0 < Re s) is stated with `LFunction`, not `LSeries`. Lps is a `tsum` whose summability on Re s > 0 is proved, and `differentiableOn_Lps` is a separate headline.
- **`LFunction_norm_le_nonprincipal`:** ∃ K, ∀ q χ ≠ 1, ∀ s with σ₀ ≤ Re s, ‖L‖ ≤ K·q·(‖s‖ + 2). K is chosen before q, χ and s.
- **`sub_one_mul_riemannZeta_norm_le`** and **`sub_one_mul_LFunction_one_norm_le`** hold for every q, with the q factor, and s ≠ 1. Both are as specified.
- **`LFunction_norm_ge_right`** gives (σ − 1)/σ ≤ ‖L(s, χ)‖ for every χ, principal and imprimitive included.
- **`logDeriv_LFunction_norm_le`** is in the `deriv (LFunction χ) / LFunction χ` form, bounded by `vmSum σ`.
- **`vmSum_eq`** identifies `vmSum σ` with −ζ′/ζ(σ).
- **`vmSum_le_pole`** and **`neg_logDeriv_riemannZeta_le`** give 1/(σ − 1) + K on (1, 2], with K absolute.
- **No headline uses `LSeries` on Re s ≤ 1.**
- **Evidence only.** For q = 5, the quadratic character and s = 1/2 + 10i, I computed |L(s, χ)| = 0.265 with mpmath (via Hurwitz ζ), against the bound 3·5·(|s| + 2) = 180.2.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 sum bound and differentiability | ~85% | done |
| WS1 identification | ~70% | done, not split |
| WS2 transferred | ~65% | done |
| WS3 items 1–3 | ~80% | done |
| WS3 item 4 | ~70% | done |
| WS4 | (a) ~45% / (b) the rest | (b) |
| Lines | 1200–2500 | 917 (below range) |

## WS4: the derivation of E3, checked line by line

The search is honest:
- GSM 203 Theorems 8.1 and 12.4 use the explicit formula;
- Davenport ch. 20 uses the explicit formula;
- GSM 203 Exercise 8.4(d) has the right structure, for ζ and μ only;
- the lecture notes were not opened and are not cited.

The derivation is correct in structure, and E1 is rightly dropped: the whole rectangle lies in the zero-free region, so no zero is crossed. I checked each step.

- **Z1 with L = log(q(T + 2)).** This region is contained in the book's region σ ≥ 1 − c₁/log(q·max{1, |t|}) for |t| ≤ T + 1, so it follows from Theorem 12.3, and the uniqueness of β₁ carries over.
- **Step 2.** The two-edge switch is right: if |β₁ − a| < c₁/(12L), then β₁ < 1 − 5c₁/(12L), and b − β₁ > c₁/(12L).
- **Steps 3–4.** The residues are x at s = 1 and −x^{β₁}/β₁ at β₁. s = 0 is excluded because σ₁ ≥ 1/2. On the horizontal sides |s − 1|, |s − β₁| ≥ T ≥ 2.
- **Step 6.** For β₁ ≤ σ₁, the bound x^{β₁}/β₁ ≤ 2x^{σ₁} needs β₁ ≥ 1/2. That holds, since β₁ ≥ 1 − c₁/L ≥ 9/10. The final exponent c₃ = c₁/18 checks out: L ≤ 3√log x needs log x ≥ 1, and (log x)^{3/2}e^{−(c₁/9)√log x} ≪ e^{−(c₁/18)√log x}.

**Points to carry into Briefs 86 and 88:**

1. **A parameter-range gap in (B4′).** The derivation applies B4 at s with σ ∈ [1 − c₁/(2L), 1 + 1/log x], centred at w₀ = 1 + η + it with η = 1/L and radius 1/5. That needs:
   - η + c₁/(2L) ≤ 1/5, true for L ≥ 6;
   - |1/log x − η| ≤ 1/5, true for log x ≥ 5 and L ≥ 5.

   For small q and T (L = log(q(T + 2)) can be as small as log 4), η = 1/L ≈ 0.72, and s is not within 1/5 of w₀. The final application has L ≍ √log x, so nothing is lost. But **E3 must be stated for L ≥ L₀ and x ≥ x₀**, or **B4 (Brief 86) must be stated with the centre offset η as a free parameter in (0, η₀]**, for example η := min(1/L, 1/10). I recommend the latter, fixed in Brief 86's statement of B3–B4.
2. **An arithmetic slip, harmless.** In Step 5, when σ₁ = b, 1 − σ₁ = c₁/(3L), so 1/|s − 1| ≤ 3L/c₁, not 2L/c₁. It is still O(L), and nothing downstream changes. Brief 88 should use 3L/c₁. This is not errata-worthy, since the notes are living, but it should be corrected in place.
3. **Two Lean-facing notes for Brief 88:**
   - **Removable singularities.** `rectBoundary_residue` needs h continuous on the closed rectangle. F has removable singularities at 1 and β₁ after subtracting the principal parts, so h must be the extended function, for example via `Function.update` with the limit value, or via mathlib's removable-singularity theorem (`Complex.differentiableOn_update_limUnder_of_bddAbove` or similar). It is not literally F minus the principal part.
   - **The right edge.** `perronPsiChi` is stated with `deriv (LSeries χ) / LSeries χ` on Re s = α > 1, while the horizontal and left sides need `LFunction`. A transfer lemma on Re s > 1 is needed. It is easy, from `LFunction_eq_LSeries`, but it is a separate step.

## Paper

No change for this brief.
