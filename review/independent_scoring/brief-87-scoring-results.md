# Brief 87: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `2c1c9f3`.

## Verdict

**Full marks.**
- **Z1, Theorem 12.3**, is built with both of the book's clauses: the shape of the zero (real, simple, from a real non-principal character) and uniqueness across all characters mod q. The s = 1 guard is in place.
- The `Option (ExceptionalData)` package is built.
- **Z2, Landau's Theorem 12.5**, is built.
- **Z3, Page's Corollary 12.7**, is built, with a non-vacuous "same character" conclusion.

All are unconditional and effective. The exceptional zero is not excluded. No status changes. Stage Z of the blueprint is complete.

## Checks

| Check | Result |
|---|---|
| History linear from `9135877`, no rewrites | yes |
| T0 (`735a134`): spec and Brief 86 scoring, byte-identical, nothing else | yes (2 files) |
| Lean files changed | only `ZeroFreeRegion.lean`, the audit, the fingerprint and the check script; nothing frozen touched |
| `lake build` | OK, 18697 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5367 fingerprint entries (all 5228 unchanged); 0 broken links; "records check: latest brief 87, 34 registry entries, 0 disagreement(s)"; "endpoint map: 30 endpoints, up to date" |
| Baseline | 12 new HEADLINE lines, all premises=[], standard axioms; no existing line changed; `siegelWalfisz_obligation` open |

## The statements, read in the source

- **`InZeroRegion c χ ρ`** is ρ ≠ 1, 1 − c/log(q·max 1 |Im ρ|) ≤ Re ρ, and `LFunction χ ρ = 0`. It uses the book's region (12.2) exactly, with the guard against mathlib's junk value at the pole.
- **`theorem12_3`.** ∃ c₁ > 0 such that for all q ≥ 3:
  - every zero in the region has χ ≠ 1, χ² = 1, Im ρ = 0, and `analyticOrderAt (LFunction χ) ρ = 1`;
  - any two zeros in the region, possibly of different characters, have χ = χ′ and ρ = ρ′.

  Neither clause is vacuous: the region is a genuine half-plane strip, since log(q·max{1, |t|}) > 0 for q ≥ 3, and nothing in the hypotheses is unsatisfiable.
- **`ExceptionalData`** records χ, β, χ² = 1, χ ≠ 1, 0 < β < 1, L(β) = 0, simplicity, and β ≥ 1 − c/log q.
- **`exceptionalZero_option`** says that every zero ρ ≠ 1 of every L(·, χ) mod q is either outside the region or is `e.β` of `e.χ` for the recorded e. This is the form Stage E needs.
- **`zeta_zeroFreeRegion`** and **`principal_zeroFreeRegion`** are as specified. The latter quantifies over all ρ ≠ 1; the trivial and Euler-factor zeros satisfy the conclusion because Re ρ ≤ 0.
- **`three_four_one`** is in the `LFunction` form (`negLogDerivRe` is −Re(deriv LFunction / LFunction)).
- **`landau_theorem12_5`:**
  - the characters are real and non-principal, with arbitrary moduli q₁ and q₂;
  - "not induced by the same primitive character" is stated as the product of the `changeLevel` lifts to q₁q₂ being ≠ 1, with the equivalence for real characters argued in §44.4;
  - real zeros β₁ and β₂ are arbitrary;
  - the conclusion is min ≤ 1 − c/log(q₁q₂), in log(q₁q₂), not restricted to q₁ = q₂.
- **`page_corollary12_7`:**
  - the hypotheses are Q ≥ 3, primitive real characters with moduli ≤ Q, and zeros 1 − c/log Q < βᵢ < 1;
  - the conclusion is q₁ = q₂ ∧ HEq χ₁ χ₂;
  - the βᵢ < 1 guard is justified, because the trivial character mod 1 is primitive and real, and ζ's junk value must not be used.

  This says "the same character", and it is not vacuous.
- **§42.4 (Z1)** cites the built theorems. The implication to the L = log(q(T + 2)) region is correct, since log(q(T + 3)) ≤ 2L.
- **Evidence only.** For the real character mod 5, mpmath gives min over σ ∈ [0.5, 1) of L(σ, χ) = 0.232 > 0, so there is no real zero there. This is consistent with the theorem, not a test of it.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 | ~85% | done (classical form) |
| WS2 | ~70% | done (small-|γ| radius from `riemannZeta_residue_one`, not explicit) |
| Z1 shape | ~60% | done |
| Z1 uniqueness | ~55% | done |
| Option package | ~55% | done |
| Landau | ~50% | done |
| Page | ~40% | done |
| Stall | ~35% | none |
| Lines | 1500–3500 | 1345 |

## Notes

1. **Constants.** c₁ = 1/(2M²) with M = 10 + 4K₁ + 10/r. It is absolute but not explicit, because r (the ζ-zero-free disc at 1) comes from a limit. This is fine for Siegel–Walfisz, which is ineffective in any case, but it means no explicit c₁ is available from this build. The plan should record that.
2. **The conjugate-pair split** at 1/(2Mℓ) with ℓ = log(q(|γ| + 2)), rather than the book's 1/(2M log q), is a harmless variant and is recorded in §44.2.
3. **For Brief 88 (Stage E):**
   - (Z1) and (B4′) are now theorems;
   - the remaining assumptions of the §42.4 derivation are all built;
   - the two Lean-facing notes from the Brief 85 scoring (removable singularities in `rectBoundary_residue`; the `LSeries` to `LFunction` transfer for `perronPsiChi` on Re s > 1) are the main technical points.

## Paper

No change for this brief.
