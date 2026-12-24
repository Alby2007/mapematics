# Math Atlas: Brief 84

Siegel–Walfisz, part 1: the source, the blueprint, Perron's formula for Dirichlet series, and residues on rectangles

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Since Brief 82, Chen's argument for 2p + 1 has been machine-checked conditional on one named hypothesis:

```
exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz (hSW)
```

Brief 83's survey (`docs/siegel_walfisz_survey.md`) laid out the textbook route to `siegelWalfisz_obligation` through GSM 203 chapters 5–8, 11 and 12. It proposed SW1–SW6, roughly 10,000–16,000 lines. This is the first brief of that programme.

**This brief does four things:**
1. **Fixes the source at the page.** Every statement on the route is recorded verbatim, with its exact quantifiers and uniformity.
2. **Writes a complete blueprint,** in the way Brief 77 did for the linear sieve.
3. **Builds SW1, which is unconditional complex analysis:**
   - GSM 203 Theorem 7.2, the truncated Perron formula for Dirichlet series, from the project's `perron_lemma`;
   - a residue lemma for rectangles with finitely many poles of finite order, the tool for every contour shift later in the programme.
4. **As a stretch goal, specialises Theorem 7.2** to ψ(x, χ) against −L′/L(s, χ). This is the opening line of the explicit formula (Theorem 11.3).

**The honesty frame:**
- No obligation changes status in this brief.
- Everything built here is a classical analytic lemma. By itself it says nothing about primes in progressions.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `docs/siegel_walfisz_survey.md` in full, and the stub `docs/siegel_walfisz_plan.md`.
- `lean/PsiQ2/Analytic/Perron.lean` (Brief 61):
  - `perronIntegrand` and `perronMean`, the (2π)⁻¹ ∫_{−T}^{T} normalisation;
  - `perron_lemma`;
  - `perronMean_one_sub_half_eq`;
  - `perron_boundary_inv`, the explicit 2πi computation for 1/s on one rectangle shape;
  - `perronMean_deformation`.
- In the pinned mathlib:
  - `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` (`Analysis/Complex/CauchyIntegral.lean`);
  - `LSeries`, `LSeriesSummable` and `LSeries_twist_vonMangoldt_eq` (`NumberTheory/LSeries/Dirichlet.lean`).
- The local GSM 203 copy (`tmp/koukoulopoulos.pdf`, gitignored). The zero-based PDF index is the book page + 10.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-83` tag** (at `ac0ee8e`), and verify `master` and the tags `brief-65` to `brief-83` with `git ls-remote`. Create `brief-84` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-84.md`;
- `review/independent_scoring/brief-83-scoring-results.md`.

The paper is unchanged since v46 and is not part of T0.

## WS0. The source (own commit, before any Lean)

In a new §41.1 of the notes (`docs/sg_character_large_sieve.md`), record verbatim, with book pages, the statements of GSM 203 that the route uses:

1. **Lemma 7.1, Theorem 7.2 and (7.2)** (p. 71), and the proof of Theorem 7.2 at the end of chapter 7. Record exactly how the sum R = Σ|f(n)|/(n^α max{1, T|log(x/n)|}) is bounded: the split of n into ranges, and where θ ≥ −1 and α ≥ θ + 1 + 1/log x are used.
2. **The contour-shifting step** of the proof of (5.11) in chapter 5, and its analogue in the proof of Theorem 11.3 (p. 114 onward). Record:
   - which rectangle is used;
   - which poles are crossed: s = 1; s = 0 and the trivial zeros, with their multiplicities; the nontrivial zeros;
   - how T is chosen to avoid zeros;
   - how the horizontal and far-left sides are bounded.

   This decides how general the WS3 residue lemma must be. In particular, record whether any pole of order two or more occurs, for example at s = 0 for even χ.
3. **The statements, with their quantifiers and which constants are absolute:**
   - Theorem 11.1 (p. 111);
   - Lemmas 11.2 and 11.4 (pp. 113–114);
   - Theorem 11.3 (p. 114);
   - Lemmas 8.2, 8.5 and 8.6 (pp. 84–90);
   - Lemma 12.2, Theorem 12.3, Theorem 12.4, Theorem 12.5 and Corollaries 12.6 and 12.7 (pp. 119–124);
   - Theorem 12.8, Theorem 12.9 and Theorem 12.10 (pp. 124–127);
   - Theorem 12.1 (p. 118).
4. **Where the Gamma factor enters,** in the proofs of Lemma 11.2 and Lemma 11.4 and in the passage to Re s ≤ −10. Record the bounds on Γ used there (Stirling-type or cruder), and check in the pinned mathlib what exists for complex Γ: `Mathlib/Analysis/SpecialFunctions/Stirling.lean`, the Gamma folder, and `Gammaℝ` in the completed L-functions. This is the survey's named hardest step; resolve it on paper here.
5. **What Goldfeld's argument for Theorem 12.9 needs,** at the page: the auxiliary product of L-functions, and the nonnegativity of its coefficients. Record whether the pinned mathlib has anything for it, such as Dedekind zeta functions of quadratic or biquadratic fields, or Kronecker symbols as Dirichlet characters, or whether the coefficient positivity must be proved by hand from multiplicativity.

**Stop rule:** if a statement cannot be found at the page, or the book's route needs an input not listed in the survey, record it and continue. Do not proceed from memory for any statement you cite.

## WS1. The blueprint (own commit, before any Lean beyond WS2 and WS3)

Replace the stub `docs/siegel_walfisz_plan.md` with a complete blueprint from Perron to `siegelWalfisz_obligation`. It must include:

1. **Every lemma,** stated in Lean-ready form with the project's and mathlib's objects:
   - `DirichletCharacter.LFunction`;
   - `LSeries`, and `vonMangoldt` twisted by χ;
   - `primeCountAP` and `logIntegral`.

   Give each its source page and a one-line proof idea.
2. **The dependency graph,** with what already exists in the project or in mathlib, citing the declarations.
3. **The reduction to the registration,** written out. Theorem 12.1 is stated for ψ (or π) with li(x)/φ(q), an absolute c, and q ≤ (log x)^A. The registration has `primeCountAP`, x natural with x ≥ x₀, c allowed to depend on A, and `Nat.Coprime a q`. Show the passage ψ → θ → π and the comparison with li, reusing Brief 67's partial summation (`primeInputForThm13_2_of_siegelWalfisz` and `MoebiusProgressions.lean`) where it applies. This confirms on paper that the chain ends exactly at the registered statement.
4. **Uniformity bookkeeping.** For each constant in the chain, say whether it is absolute, depends on A or ε, or is ineffective, and where each dependence is discharged. Say how the primitive reduction (11.7) and imprimitive characters are handled.
5. **The design decisions** that later briefs inherit:
   - how zeros are counted with multiplicity in Lean: the order of vanishing, or a finite multiset from Jensen;
   - how "T avoids zeros" is arranged;
   - how the exceptional character and zero are carried through Theorem 12.4: an explicit `Option`, or a disjunction.
6. **The proposed sequence of briefs (85 onward),** each with its deliverable, size estimate and risk, revising the survey's SW2–SW6 in the light of WS0. Aim for briefs of 1500–3000 lines, each ending at a frozen, meaningful theorem.
7. **Risks.** Name the steps most likely to stall in Lean, and how each could be split.

## WS2. Perron's formula for Dirichlet series (own commits)

New file `lean/PsiQ2/Analytic/PerronDirichlet.lean`. `Perron.lean` is frozen; import it.

**The headline: GSM 203 Theorem 7.2, with the constant uniform in f, x, T and α.** In the project's normalisation:

```
theorem perronDirichlet (A C θ : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hθ : -1 ≤ θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℕ → ℂ,
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n:ℝ) ^ θ * (1 + Real.log n) ^ A) →
      ∀ x T α : ℝ, 2 ≤ x → 2 ≤ T → θ + 1 + 1 / Real.log x ≤ α →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
          - (∫ t in (-T)..T, LSeries f (α + t * I) * (x:ℂ) ^ ((α:ℂ) + t * I) / ((α:ℂ) + t * I))
              / (2 * Real.pi)‖
        ≤ K * (x ^ α * Real.log x ^ (A + 1) / T + x ^ (α - 1) * Real.log x ^ A)
```

Adjust the surface syntax as Lean requires: the power form, `cpow` versus `exp(s·log x)` to match `perronIntegrand`, and the order of arguments. Do not weaken the content:
- K is chosen before f, x, T and α;
- the sum runs over 1 ≤ n ≤ x, including n = x when x is an integer;
- both error terms appear as in the book.

Record the mapping to the book's statement in the notes.

**The route, following the book's proof:**
1. **Absolute convergence and the interchange.** On Re s = α, the series converges absolutely, since α > θ + 1. So the truncated integral equals Σ_n f(n)·`perronMean` (x/n) α T, with `perronMean` read with y = n/x. Justify the interchange of the sum with the finite integral explicitly, by dominated convergence or summability of the norms. Do not assert it.
2. **(7.2):** apply `perron_lemma` termwise for n ≠ x, and `perronMean_one_sub_half_eq` at n = x.
3. **The bound on R,** split into ranges as WS0 item 1 records: n ≤ x/2 or n ≥ 2x, where |log(x/n)| ≥ log 2; and x/2 < n < 2x, where |log(x/n)| ≍ |n − x|/x. Use the arithmetic of α ≥ θ + 1 + 1/log x to get x^α Σ_n |f(n)|n^{−α} ≪ x^α (log x)^{A+1}. Factor the elementary sum estimates into separate lemmas, for example:
   - Σ_n n^{−1−δ}(1 + log n)^A ≪_A δ^{−A−1} for 0 < δ ≤ 1;
   - the near-diagonal sum.
4. **The half term** f(x)/2 at integer x is absorbed into x^{α−1}(log x)^A, since θ ≤ α − 1.

**Fallback:** if the uniform-in-α statement resists, prove it with α = θ + 1 + 1/log x exactly, the only case the programme uses. State this plainly in the notes and the report.

## WS3. Residues on rectangles (own commits)

New file `lean/PsiQ2/Analytic/RectangleResidue.lean`. Use the boundary convention of `integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.

1. **The simple pole.** For a rectangle with corners z and w, z.re < w.re and z.im < w.im, and p strictly inside, the boundary integral of s ↦ (s − p)⁻¹ is 2πi. Generalise `perron_boundary_inv` by translation, or prove it afresh by the same arctan computation.
2. **Higher-order poles.** For j ≥ 2 and p strictly inside, the boundary integral of (s − p)^{−j} is 0. Use the explicit primitive on each side; the four evaluations telescope.
3. **The residue lemma.** Take:
   - a finite set of poles inside the open rectangle;
   - for each pole p, finitely many coefficients c_{p,1}, …, c_{p,m};
   - g : ℂ → ℂ.

   Suppose h := g − Σ_p Σ_j c_{p,j}(s − p)^{−j} is continuous on the closed rectangle and complex-differentiable on the open rectangle off a countable set. Then the boundary integral of g is 2πi·Σ_p c_{p,1}. Choose a representation of the principal parts that later briefs can use: `Finset` of poles with a coefficient function, or a list. Justify it in the notes against WS0 item 2.
4. **The shift form.** A corollary expressing the vertical integral at Re s = β₂ as the vertical integral at Re s = β₁ < β₂, plus the two horizontal integrals, plus 2πi Σ residues. This is the form the explicit formula will use. State it with the same normalisation as `perronMean`, (2π)⁻¹ ∫ dt, so that it composes with WS2 without rescaling.
5. **A sanity corollary:** `perron_boundary_inv` recovered as an instance of item 1.

## WS4. Stretch: Perron for ψ(x, χ) (own commit, only if WS2 and WS3 are frozen)

From WS2 with f = χ·Λ, θ = 0, A = 1 and C = 1 (|χ(n)Λ(n)| ≤ log n ≤ 1 + log n), with α = 1 + 1/log x, and with mathlib's `LSeries_twist_vonMangoldt_eq` on Re s > 1. For every modulus q, every χ mod q, and x, T ≥ 2, show that:

ψ(x, χ) := Σ_{n≤x} χ(n)Λ(n)

equals (2π)⁻¹ ∫_{−T}^{T} (−L′/L)(α + it, χ) x^{α+it}/(α + it) dt, up to an absolute O(x log²x / T + log x).

Here L′/L is `deriv (LFunction χ) / LFunction χ`, or the `L ↗χ` form of the mathlib lemma; say which, and prove the identification on Re s > 1 that the statement needs. The constant must be absolute: it may not depend on q or χ.

## WS5. Audit, records and freeze

**Audit.**
- Add the headlines:
  - `perronDirichlet`;
  - the simple-pole and higher-order-pole lemmas;
  - the residue lemma and the shift form;
  - WS4's theorem, if built.
- All have no premises.
- Regenerate the baseline deliberately. No existing line changes; `siegelWalfisz_obligation` stays `status=open`.
- The records check and the endpoint map (Brief 83) must still pass. Add a new endpoint row only if `tools/gen_endpoints.py`'s curated list is meant to cover analytic lemmas; otherwise leave it, and say which you did.

**Records.**
- §41 of the notes.
- `docs/STATUS.md`: an honest status line; no obligation status changes.
- `docs/siegel_walfisz_plan.md` (WS1).
- The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- One README sentence: the proof of the Siegel–Walfisz theorem has begun; Perron's formula for Dirichlet series and the residue lemma on rectangles are machine-checked, unconditionally; the obligation remains open.

**Freeze.**
- `FINGERPRINT_brief84.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.** The records check requires the README line and the fingerprint file to agree, so commit them together, as in Brief 83.
- The local tag `brief-84`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0 and WS1 are required before the freeze, even if the Lean stalls.** The blueprint is a main deliverable of this brief.
- **If WS0 shows that the book's proof of Theorem 7.2 needs a hypothesis the statement above omits,** stop WS2. Record the exact statement the book proves, and report. Do not weaken the headline silently.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-84-stall.md` with the verbatim goal.
- **Partial delivery.** If WS2 or WS3 is unfinished, freeze with what compiles, and say which. WS4 is optional.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages.
- **External formalisations** (PrimeNumberTheoremAnd's `ResidueCalcOnRectangles.lean` and `PerronFormula.lean`) may be studied. Anything adapted is adapted with attribution under Apache 2.0, recorded in the file header and the notes. It is not a dependency; do not bump mathlib.
- Nothing is called new, novel or a discovery. No posting.

## Out of scope

- Bounds for L(s, χ), zeros, the zero-free region, Siegel's theorem (SW2 onward).
- The full explicit formula (Theorem 11.3): WS4 is only its first line.
- Any change to `siegelWalfisz_obligation`.
- The paper (the reviewer updates it).

## Report

- WS0:
  - the statements recorded;
  - whether any pole of order two or more occurs in the book's contour shifts;
  - the resolution of the Gamma-factor question;
  - what Goldfeld's argument needs and what mathlib offers for it.
- WS1: a summary of the blueprint, the reduction to the registration, and the revised brief sequence with sizes.
- WS2: the statement of `perronDirichlet` as built, and whether the fallback was used.
- WS3: the statement of the residue lemma as built, and the representation of principal parts.
- WS4: built or not, and its constant.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
