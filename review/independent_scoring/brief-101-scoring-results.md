# Brief 101: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `c2b0d0f`.

## Verdict

**Full marks.** It is a records-only brief that answers the question cleanly:
- **The same K,** with the current weight, reaches 3/23 ≈ 0.130 using the existing lemmas, or 13/96 ≈ 0.135 at resolution 1/400 with one small new cover lemma. Finer grids reach about 0.139.
- **A positive K** reaches about 0.149, but only at 0.4–4% of K.
- **No weight in the family** the Lean combinatorial core supports has a positive margin at α ≥ 0.158, at any level ≤ ½.

The fidelity regeneration for v54 is done and correct. The two wording points it flags are fair. No Lean changed.

## Checks

| Check | Result |
|---|---|
| History linear from `72e7167`, no merges, 6 commits | yes |
| T0 (`216dc46`): spec, Brief 100 scoring, paper v54 md and docx; byte-identical (`cmp`); nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Lean | no change; `FINGERPRINT_brief101.txt` identical to Brief 100's (`cmp`); baseline unchanged |
| `lake build` | OK, 18767 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 101; 39 endpoints; gen_fidelity up to date |
| Fidelity map, Theorem 41 | `chenCount8_lower` and `_omega` have the role *statement*; the 1/10 counts are *consequence*; `chenCountExp*` and `chenCount8_chain` are *supporting* |
| Freeze commit | freeze files only; message describes them |

## Re-runs (mine)

- **`frontier.py`** (exit 0) reproduces the reported table and scan. Its rigorous verification of the scan endpoints matches:
  - 3/23 at 1/400: grid margin ≥ 0.005147, so K_α/K = 1.03;
  - 13/96 at 1/400 with cover 2001/2000: ≥ 0.005074;
  - 5/36 at 1/1600 with cover 2001/2000: ≥ 0.005109;
  - 11/74 at 1/1600: ≥ 1.9·10⁻⁵, so 0.0037 K;
  - 3/20: negative at every resolution.
- **`weights.py`** (exit 0) reproduces the coefficient-family bounds and the threshold scan. Chen's (½, ½, 1) gives 0.0005 at 0.157 and −0.00005 at 0.158.
- **My own mpmath evaluation of `chenMarginGen`** gives:
  - 0.0085574 at (2/15, 291/1000);
  - 0.0038900 at (1/7, 36/125);
  - 0.00028065 at (3/20, 57/200);
  - 0.0114794 at (1/8, 3/10).
  Each lies inside the builder's interval.

## Assessment

- **The cover-threshold finding** is the useful technical point. About 0.0022 of the shortfall at every resolution comes from the frozen numerology slack 201/200. A 20-line lemma at 2001/2000 recovers most of it.
- **The coefficient constraint** (λ ≥ ½, λ + μ ≥ 1, ν ≥ 1) is labelled our analysis, read from the case split in `ChenWeight.lean`. I accept it as stated. The conclusion that Chen's own coefficients are optimal in that family is consistent with the bounds.
- **The cheap side observation:** re-instantiating 1/8 at β = 147/500 instead of 3/10 would give K₈ ≈ 1.5 K. This improves the constant, not the exponent.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Fidelity, Theorem 41 exact | ~90% | yes |
| v54 wording flagged | ~35% | yes (two phrases, both fair) |
| Regression exact | ~90% | yes |
| Full-budget α in [1/8, 0.135] at a Lean-feasible grid | ~70% | yes: 3/23 (existing lemmas), 13/96 (new lemma) |
| Around 2/15 itself | ~45% | 2/15 needs 1/1600 or the new lemma; borderline, as predicted |
| Positive-budget α in [0.138, 0.148] | ~65% | yes (1/7 to 9/61) |
| 3/20 negative at every resolution | ~85% | yes |
| (λ, μ) constraint derived | ~70% | yes |
| A weight passes 0.15 rigorously | ~20% | no (the family stops below 0.158) |
| Opened source above 1/8 at level ½ | ~25% | no |
| (a) ranked first | ~60% | yes |

## Paper v55 (reviewer)

Edited on the device, uncommitted, for the next T0. Exported to `Downloads/… 55.docx`, and p. 23 render-checked; 0 nested sub/sup; 0 em dashes.
- **The proof sketch:**
  - "for general exponents" becomes "for general exponents under explicit side conditions";
  - "the margin keeps the same budget, so K is the same" becomes "the margin keeps the same budget, and the lower bound for the sieve product V holds unchanged at x<sup>1/8</sup>, so K is the same".
- **The remark:** "stays positive only for sifting levels up to about x<sup>0.15</sup>" becomes the following, all labelled "by interval computation, not in Lean":
  - with Chen's weights, or any coefficients for which Theorem 17's combinatorial argument still works, the comparison is positive at x<sup>0.15</sup> and negative from x<sup>0.158</sup> on;
  - with grid bounds for the switched densities, as in the formal proof, the full budget and so the same K hold only up to about x<sup>0.139</sup>.

Theorem 41's statement is unchanged, so the fidelity check should pass after the next T0.
