# Math Atlas: Brief 85

Siegel–Walfisz, part 2 (Stage B, first half): L(s, χ) on Re s > 0, uniform bounds, and the half-plane Re s > 1

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 84 built Stage P of the blueprint (`docs/siegel_walfisz_plan.md`):
- Perron's formula for Dirichlet series (`perronDirichlet`);
- the residue lemma on rectangles (`rectBoundary_residue`, `rectBoundary_shift`);
- `perronPsiChi`.

The next stage, B, supplies the analytic facts about L(s, χ) near Re s = 1 that the zero-free region (Stage Z) and the contour shift (Stage E) need. The plan does this **without the functional equation**: partial summation against the trivial character-sum bound gives everything on Re s > 0.

This brief covers B1 and B2, plus the log-derivative facts on Re s > 1 that Lemma 12.2 and Theorem 12.3 use. Brief 86 will cover B3–B5 (zero counting and the partial-fraction formula).

**This brief does four things:**
1. **Identifies mathlib's `DirichletCharacter.LFunction`** with the partial-summation continuation on Re s > 0, for non-principal χ.
2. **Proves upper bounds on Re s ≥ σ₀ > 0, uniform in the modulus,** for:
   - L(s, χ) with χ non-principal;
   - (s − 1)ζ(s);
   - (s − 1)L(s, χ₀).
3. **Proves the facts on Re s > 1 from the Euler product and Dirichlet series:**
   - the lower bound for |L(s, χ)|;
   - the upper bound for |L′/L(s, χ)| by −ζ′/ζ(σ);
   - −ζ′/ζ(σ) ≤ 1/(σ − 1) + K on (1, 2].
4. **Scouts the source for Stage E,** records only. This closes the planning point in the Brief 84 scoring: the plan's Stage E departs from the book's route to Theorem 12.4.

**The honesty frame:**
- No obligation changes status.
- These are classical facts about L-functions. Nothing about primes follows from them on their own.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `docs/siegel_walfisz_plan.md`:
  - §1, Stage B, items B1 and B2;
  - §4, the uniformity table;
  - §7, the risk named for B1.
- §41.1 of `docs/sg_character_large_sieve.md`: Lemma 11.2 (p. 113), and item 4, the Gamma factor avoided.
- In the pinned mathlib:
  - `NumberTheory/LSeries/DirichletContinuation.lean`: `LFunction`, `LFunction_eq_LSeries`, `differentiable_LFunction` (non-principal), `LFunctionTrivChar_eq_mul_riemannZeta`;
  - `NumberTheory/LSeries/SumCoeff.lean`: `LSeries_eq_mul_integral`, which requires `LSeriesSummable`, so in practice Re s > 1;
  - `NumberTheory/EulerProduct/DirichletLSeries.lean`: `DirichletCharacter.LSeries_eulerProduct` and `riemannZeta_eulerProduct`;
  - `LSeries_twist_vonMangoldt_eq` and `LSeries_vonMangoldt_eq`;
  - `riemannZeta_ne_zero_of_one_le_re`;
  - uniqueness of analytic continuation (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, or the `DifferentiableOn` analogue).

**A trap to avoid.** Mathlib's `LSeries f s` is a `tsum`. Off the half-plane of absolute convergence it returns the junk value 0. For 0 < Re s ≤ 1, `LSeries ↗χ s` is **not** L(s, χ). Every statement on Re s ≤ 1 must use `LFunction`, never `LSeries`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-84` tag** (at `4ad5577`), and verify `master` and the tags `brief-65` to `brief-84` with `git ls-remote`. Create `brief-85` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-85.md`;
- `review/independent_scoring/brief-84-scoring-results.md`.

## WS1. The continuation by partial summation (own commits)

New file `lean/PsiQ2/Analytic/LFunctionBounds.lean`. Earlier files are frozen.

Write S_χ(y) := Σ_{n ∈ Icc 1 ⌊y⌋₊} χ(n).

1. **The character-sum bound:** for non-principal χ mod q, ‖S_χ(y)‖ ≤ q for all y. The sum over any q consecutive integers vanishes; use orthogonality, which is in mathlib or the project since Brief 61. φ(q) or q are both acceptable; state which.
2. **A continuation that is analytic on Re s > 0.** Define a function Lps(χ, s) and prove it is complex-differentiable on {Re s > 0}. Either form below is acceptable; say which you chose and why.
   - **(a) The discrete Abel form:** Lps(χ, s) := Σ_{n≥1} S_χ(n)·(n^{−s} − (n+1)^{−s}). Use the termwise bound ‖n^{−s} − (n+1)^{−s}‖ ≤ ‖s‖·n^{−σ−1}, locally uniform convergence on Re s > 0, and the theorem that a locally uniform limit of differentiable functions is differentiable (`TendstoLocallyUniformlyOn.differentiableOn`). This is likely the easier route.
   - **(b) The integral form:** Lps(χ, s) := s·∫_{(1,∞)} S_χ(t)·t^{−s−1} dt, with differentiation under the integral sign.
3. **The identification.** For non-principal χ mod q (q ≥ 1) and Re s > 0, `LFunction χ s = Lps χ s`. The route:
   - on Re s > 1, both equal `LSeries ↗χ s`: by `LFunction_eq_LSeries`, and by Abel summation or `LSeries_eq_mul_integral`;
   - both are differentiable on the connected open set {Re s > 0};
   - uniqueness of analytic continuation finishes it.

   **This is the headline of WS1, and the risk the plan names.** If it resists, split it: prove differentiability of Lps alone, then the identification, as separate commits.

## WS2. Upper bounds on Re s ≥ σ₀, uniform in q (own commits)

Each constant is chosen before q, χ and s, and may depend only on σ₀.

1. **Non-principal characters (B1).** For 0 < σ₀ there is K with ‖LFunction χ s‖ ≤ K·q·(‖s‖ + 2) for every q ≥ 1, every non-principal χ mod q, and every s with σ₀ ≤ Re s. The proof is immediate from WS1 and the character-sum bound: ‖Lps‖ ≤ q·‖s‖·Σ n^{−σ−1} ≤ q·‖s‖·(1 + 1/σ₀).
2. **The Riemann zeta function.** For 0 < σ₀ there is K with ‖(s − 1)·riemannZeta s‖ ≤ K·(‖s‖ + 2)² for s ≠ 1 with σ₀ ≤ Re s. Use the same method, with ⌊y⌋ in place of S_χ: ζ(s) = s/(s − 1) − s·∫_1^∞ {t} t^{−s−1} dt, or its discrete analogue. Identify it with mathlib's `riemannZeta` as in WS1, on Re s > 1 and then by uniqueness on the punctured half-plane, which is connected.
3. **The principal character mod q.** For 0 < σ₀ there is K with ‖(s − 1)·LFunction (1 : DirichletCharacter ℂ q) s‖ ≤ K·q·(‖s‖ + 2)² for every q ≥ 1 and s ≠ 1 with σ₀ ≤ Re s. Use `LFunctionTrivChar_eq_mul_riemannZeta`, item 2, and ∏_{p∣q} ‖1 − p^{−s}‖ ≤ 2^{ω(q)} ≤ q.

These exponents are the plan's. A sharper exponent is welcome but not required. The statements must be exactly as strong as written, with the constants uniform as stated.

## WS3. The half-plane Re s > 1 (own commits)

New file `lean/PsiQ2/Analytic/LFunctionRightHalf.lean`, or the same file if it stays readable.

1. **The lower bound (B2).** For every q ≥ 1, every χ mod q (principal included) and every s with 1 < Re s = σ: ‖LFunction χ s‖ ≥ (σ − 1)/(2σ). Use the Euler product: each local factor satisfies ‖(1 − χ(p)p^{−s})^{−1}‖ ≥ (1 + p^{−σ})^{−1}, so ‖L‖ ≥ ζ(2σ)/ζ(σ) ≥ 1/ζ(σ) ≥ (σ − 1)/σ. The plan's weaker constant is also acceptable. State the constant you prove.
2. **The trivial upper bound:** ‖LFunction χ s‖ ≤ ζ(σ) ≤ σ/(σ − 1) for 1 < σ.
3. **The log-derivative domination:** for every χ mod q and Re s = σ > 1,

   ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ Σ_n Λ(n) n^{−σ} = −ζ′(σ)/ζ(σ),

   from `LSeries_twist_vonMangoldt_eq` and `LSeries_vonMangoldt_eq`. Work in the `LFunction` form; identify with the `LSeries` forms on Re s > 1.
4. **The pole term.** There is an absolute K with −ζ′(σ)/ζ(σ) ≤ 1/(σ − 1) + K for 1 < σ ≤ 2. Write h(s) := (s − 1)ζ(s). It is differentiable near [1, 2] and nonvanishing there:
   - at s = 1, h(1) = 1;
   - on (1, 2], use `riemannZeta_ne_zero_of_one_le_re`.

   Then −ζ′/ζ(σ) = 1/(σ − 1) − h′(σ)/h(σ), and h′/h is bounded on the compact interval by continuity. Mathlib may already have the needed regularity of (s − 1)ζ(s) at s = 1 (look near `riemannZeta_residue_one`); use it if so.

## WS4. Stage E source scouting (own commit; records only, no Lean)

GSM 203 proves Theorem 12.4 from the full explicit formula (11.5) (p. 122, (12.8)). The plan's Stage E instead shifts the truncated Perron integral of −L′/L only into the zero-free region (E1–E3, plan §1). That route avoids the functional equation, but the plan records it as a derivation, not at the page.

In a new §42.4 of the notes, do one of the following.
- **(a) Find an opened source** that proves an estimate for ψ(x, χ) or ψ(x; q, a), with error x·e^{−c√log x}, uniformly in q, by shifting a truncated Perron integral into a zero-free region. The exceptional zero must be treated as a residue or a separate term.

  Look first in the sources already in the local `tmp/` folder (gitignored): Davenport, Montgomery–Vaughan volume 1 or 2, and the GSM 203 chapter 8 proof of the prime number theorem with error term (Theorem 8.4 or its analogue), which may already have this structure for ζ. Then try openly available lecture notes. Record the statement verbatim, with pages, and how it maps onto E1–E4.
- **(b) If none is found,** write a complete paper derivation of E3 in the notes, at the level of detail of a textbook proof. It must cover:
  - the rectangle;
  - the choice of T′ (E1);
  - the bounds on the horizontal sides and the left side, uniform in q (from B4 and Z1, stated as assumptions);
  - the residue at s = 1 for χ = χ₀;
  - the residue at β₁ for χ = χ₁, including the case where β₁ is within 1/log x of σ₁;
  - the final optimisation of T.

  Then state in the plan that Brief 88 will formalise this derivation.

Either way, update `docs/siegel_walfisz_plan.md` §1 Stage E with the reference. Do not start Stage E in Lean.

## WS5. Audit, records and freeze

**Audit.**
- Add the headlines:
  - WS1: the character-sum bound, the differentiability of Lps, the identification;
  - WS2: the three bounds;
  - WS3: the lower bound, the trivial upper bound, the log-derivative domination, the pole-term bound.
- All have no premises.
- Regenerate the baseline deliberately. No existing line changes; `siegelWalfisz_obligation` stays `status=open`.
- The records check and the endpoint check must pass.

**Records.**
- §42 of the notes: §42.1 WS1, §42.2 WS2, §42.3 WS3, §42.4 WS4.
- `docs/siegel_walfisz_plan.md`: mark B1 and B2 as built, with the declaration names, and the Stage E reference from WS4.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`, and the README's latest-frozen-brief line.

**Freeze.**
- `FINGERPRINT_brief85.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.** Commit the README line and the fingerprint file together.
- The local tag `brief-85`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **Never state a result on Re s ≤ 1 with `LSeries`.** If a statement seems to need it, stop and restate it with `LFunction`.
- **If the identification (WS1 item 3) stalls,** commit what compiles and freeze. The WS2 bounds may then be stated for Lps and recorded as not yet transferred to `LFunction`, but they must not be presented as bounds for `LFunction`.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-85-stall.md` with the verbatim goal.
- **WS4 is required before the freeze,** whatever happens in the Lean.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- Zero counting, Borel–Carathéodory, the partial-fraction formula (B3–B5, Brief 86).
- The functional equation, the Gamma factor, and bounds on Re s ≤ 0.
- Any change to `siegelWalfisz_obligation`.
- The paper (the reviewer updates it).

## Report

- WS1: which continuation form was used; the identification theorem as built.
- WS2: the three statements as built, with their constants or exponents.
- WS3: the four statements, and the constant in the lower bound.
- WS4: (a) or (b); the source and pages, or a summary of the derivation.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
