# Brief 88: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `d5af52d`.

## Verdict

**Full marks.** Every workstream was delivered, and nothing was left for Brief 89:
- **WS0:** the source note on the exceptional term, with a sound verdict;
- **WS1:** the transfers, the exceptional data for every q, and orthogonality;
- **(B4′)** on the rectangle;
- **E3:** in general form, and specialised at T = e^{√log x};
- **E4:** Theorem 12.4, with the x^{β₁}/β₁ term, plus the (log x)^A form.

Stage E of the blueprint is complete. No status changes.

## Checks

| Check | Result |
|---|---|
| History linear from `2c1c9f3`, no rewrites | yes |
| T0 (`8d16ce6`): spec and Brief 87 scoring, byte-identical, nothing else | yes (2 files) |
| Lean files changed | only `PerronShift.lean`, the audit, the fingerprint and the check script; nothing frozen touched |
| `lake build` | OK, 18701 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5487 fingerprint entries (all 5367 unchanged); 0 broken links; "records check: latest brief 88, 34 registry entries, 0 disagreement(s)"; "endpoint map: 30 endpoints, up to date" |
| Baseline | 11 new HEADLINE lines, all premises=[], standard axioms; no existing line changed; `siegelWalfisz_obligation` open |

## The statements, read in the source

- **`exData q`** is Brief 87's choice for q ≥ 3 (with zfC1, via `exceptionalZero_option_zfC1`) and `none` otherwise.
  - `exEps`, `exBeta` and `exChar` are 0 when there is no exceptional zero, so every exceptional term vanishes then. No hypothesis is involved.
  - **`exData_spec`:** every zero ρ ≠ 1 with |Im ρ| ≤ T + 1 has Re ρ < 1 − zfC1/log(q(T + 2)), or is (e.χ, e.β).
- **`psiChi`** and **`psiAP`** are the plain sums over Icc 1 ⌊x⌋₊ of χ(n)Λ(n), and of Λ(n) on n ≡ a. **`psiAP_orthogonality`** is in the χ(a)⁻¹ form.
- **`logDeriv_rect_bound`:**
  - K is chosen before q, χ, x, T and s;
  - the range is exactly 1 − zfC1/(2L) ≤ Re s ≤ 1 + 1/log x, |Im s| ≤ T;
  - non-vanishing is proved off the exceptional point and the pole;
  - the bound is K·L².

  This is as specified.
- **`psiChi_estimate`:** the error is K(x log²x/T + log x + L²x/T + L²x^b log T), with b = 1 − zfC1/(3L). It needs no T ≤ x hypothesis, which is slightly stronger than asked.
- **`psiChi_estimate_sqrt`:** for q ≤ e^{√log x}, the bound is K x e^{−(zfC1/18)√log x}.
- **`theorem12_4`:** ‖ψ(x; q, a) − x/φ(q) + χ₁(a)·(x^{β₁}/β₁)/φ(q)‖ ≤ K x e^{−(zfC1/18)√log x}, for (a, q) = 1, x ≥ 2, log x ≥ 5 and 1 ≤ q ≤ e^{√log x}. The exceptional term has the x^{β₁}/β₁ form.
- **`theorem12_4_logPower`** gives the same for q ≤ (log x)^A, once log x ≥ ((⌈2A⌉ + 1)!)². That threshold is crude but explicit.
- **Removable singularities.** The zero at β₁ is divided out of lzeroFn with `dslope`, and the principal parts are filled with `dslope`. The resulting `shiftH` is differentiable on the closed rectangle and goes to `rectBoundary_residue` with S = ∅. The unfilled difference is never passed.
- **Evidence only.** Computing directly in Python, ψ(10⁶; 4, 1) = 499368.8 against x/2 = 500000, a relative error of 0.13%. There is no exceptional zero mod 4, so this is consistent.

## WS0: the verdict, checked

§45.0 opens three sources:
- GSM 203 p. 121 (the statement);
- GSM 203 p. 122 (the proof, which ends at x^{β₁}/β₁. It also notes the proof display omits 1/φ(q), a misprint there);
- Davenport ch. 20 (9), p. 123, which has the x^{β₁}/β₁ form.

**The derivation:**
- η e^{−ηℓ} is largest at η = 1/ℓ.
- Theorem 12.3 admits that η when log q ≤ c₁ log x.
- Theorem 12.8's lower bound, 1 − β₁ ≫ q^{−1/2}(log q)^{−4}, falls below 1/log x for q ≍ (log x)³.
- So the difference can be ≫ x/(log x)⁴, which is not O(x e^{−c₂√log x}).
- There is also a converse remark: the printed form would imply a lower bound on 1 − β₁ far stronger than any known.

**Verdict: "does not follow without an extra input; not shown false".** This is exactly right. S7 is in `docs/corrections.md`.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 | ~90% | done; the verdict as I expected |
| WS1 | ~80% | done |
| WS2 | ~70% | done |
| E3 general | ~50% | done |
| E3 specialised | ~45% | done (no extra threshold) |
| E4 | ~40% | done |
| Partial or stall | ~45% | neither |
| Lines | 2000–4000 | 1754 |

## The plan's Stage A step, checked

Brief 89's target is:

∀ ε > 0, ∃ c > 0, ∀ q ≥ 1, ∀ e ∈ exData q: e.β ≤ 1 − c·q^{−ε}

This is Siegel's Theorem 12.10, p. 127, applied to e.χ. With q ≤ (log x)^A and ε = 1/(4A), q^{−ε} ≥ (log x)^{−1/4}, so x^{β₁−1} ≤ exp(−c(log x)^{3/4}) ≤ exp(−c√log x) for log x ≥ 1. The arithmetic is correct.

**One point for Brief 89.** The target quantifies over e ∈ exData q, that is, over exceptional zeros only. That is exactly what is needed, and it is weaker than the book's Theorem 12.10, which covers all real zeros of all real characters. Brief 89 may prove either, but the headline used by Stage A should be the exData form.

## Paper

No change for this brief. The paper will be updated when Stage A closes `siegelWalfisz_obligation` and the Chen endpoint becomes unconditional.
