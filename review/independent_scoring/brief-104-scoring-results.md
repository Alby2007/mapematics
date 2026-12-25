# Brief 104: independent scoring results

Scored 2026-12-25 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `add00d5`.

## Verdict

**Full marks.** The design brief delivers everything asked for:
- **Iwaniec 1980** is read from page images and recorded. It corrects my summary, which had left out the sum over l < exp(8ε⁻³).
- **θ\* = 289/500** for the lower sieve only, rigorous at grid 1/400 with the full budget. The upper sieve is irrelevant, since S₂ is empty at β = α.
- **The side conditions at 3/11** are all mechanical. The level is the only real limit.
- **H is stated in Lean** as a definitions-only file. It builds, and the obligation is registered as **open**.
- **The class analysis** finds a clean identity, S(2̄m, n; q) = (−1)^m·S(m, 2n; 2q), but leaves the Deshouillers–Iwaniec step honestly unsettled.
- **Job 2 is costed** at about 35–80 briefs, with mathlib's gaps listed.
- **A Job 1 roadmap** covers Briefs 105–109.

## Checks

| Check | Result |
|---|---|
| History linear from `9b1e689`, no merges, 11 commits | yes |
| T0 (`ccb1905`): spec, Brief 103 scoring, paper v57 md and docx; byte-identical (`cmp`); nothing else | yes (4 files) |
| Paper changed after T0 | no |
| Lean | one new file, `WellFactorableHyp.lean`, with definitions only (5 `def`s; the two "theorem" matches are docstring prose), plus the audit registries |
| Obligation baseline | one added line: `HYP PsiQ2.wellFactorableLevel_obligation … status=open`; nothing removed |
| PDFs in git | none (`git ls-files`) |
| `lake build` | OK, 18791 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken links; records at brief 104, 36 registry entries; 41 endpoints; fidelity up to date |
| Freeze commit | freeze files only; message describes them |

## H, read in the source

- **`IwaniecCoeff z M a`:** |a m| ≤ 1, and support on squarefree 1 ≤ m < M whose prime factors are odd and below z.
- **`bilinearRemainder x M N a b`:** Σ_{m<M} Σ_{n<N, (m,n)=1} a_m·b_n·`msRemainder x (mn)`. `msRemainder` is the project's existing remainder (`AnalyticObligations.lean`), so H plugs into the same quantity the linear-sieve statements use.
- **`wellFactorableLevel_obligation θ`:** for every ε > 0 there is a split exponent μ with 0 < μ < θ − ε such that, for every A, eventually, for every z ≤ x^{(θ−ε)/2} and all such coefficients on M = ⌈x^μ⌉ and N = ⌈x^{θ−ε−μ}⌉, |bilinearRemainder| ≤ C·X₁/(log x)^A.
- **The existential split is right.** Theorem 1 lets its user choose M and N. A universal split would include M ≈ 1, which is an absolute-value statement at level θ that no source gives above ½. Bounding each bilinear form is enough, because Iwaniec's R^ν is a sum of at most exp(8ε⁻³) of them.

## Re-runs (mine)

- **`run_levels104.py`** (exit 0) reproduces:
  - θ\* = 289/500 at 1/400 with the full budget, margin ≥ 0.0053689 (rigorous); 577/1000 gives float 0.0039 (evidence);
  - the lower-level scan, with the upper level ≥ 0.547 everywhere;
  - the robustness values: 3/11 − 1/1000 at 289/500 gives ≥ 0.00713;
  - the largest α: 25/89 at 10/17 and 20/69 at 3/5.
- **The Kloosterman identity,** checked by me independently: S(2̄m mod q, n; q) = (−1)^m·S(m, 2n; 2q) for every odd q < 80 and 0 ≤ m, n < 12. That is 5,616 cases, with 0 failures.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| Iwaniec 1980 recorded | ~85% | yes, with the l-sum I had omitted |
| θ\* in [0.578, 0.595] | ~60% | yes, 0.578 |
| θ\* ≤ 10/17 | ~50% | yes |
| α ≤ 1/6 is a real limit | ~40% | no, mechanical (Mertens gives 6α for any α) |
| The θ conditions are mechanical | ~85% | yes |
| Definitions file builds, obligation open | ~85% | yes |
| WS4 "not settled" | ~50% | yes |
| mathlib lacks Weil/Kloosterman/spectral | ~90% | yes (it has Gauss sums, holomorphic Γ₀ forms, J_a, Poisson) |
| Job 2 > 40 briefs | ~70% | 35–80 |
| Job 1 at 6–12 briefs | ~65% | 5 briefs (105–109), 6,000–9,500 lines |

My prediction that the upper level would not matter (S₂ empty) was right. So H is a lower-sieve-only hypothesis.

## A point for the Job 1 design

The margin at θ\* = 289/500 leaves only about 0.0004 above the budget, and Iwaniec's error E must also fit there. **Since H is unproved for our class at any level above ½,** stating it at a slightly higher level costs little in credibility and buys a lot of room. For example:
- θ = 29/50 (0.58) gives margin ≥ 0.0083;
- θ = 10/17 gives about 0.022.

**Recommendation:** build Job 1 with θ as a parameter, instantiate it at a level with comfortable slack (0.58 or 10/17), and record the minimal 289/500 as the computed threshold. Alby's call.

## Paper

No change. H and the conditional route are not yet results; the paper gains them when `chenCount311_lower_of` exists.
