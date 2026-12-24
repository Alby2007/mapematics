# Math Atlas: Brief 89

Siegel–Walfisz, part 6 (Stage S): Siegel's theorem by Goldfeld's argument

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 88 built Theorem 12.4 (`theorem12_4`, `theorem12_4_logPower`): ψ(x; q, a) up to the exceptional term χ₁(a)x^{β₁}/(β₁φ(q)) and an error K·x·e^{−c√log x}. The exceptional zero is the only obstacle left between the project and Siegel–Walfisz. The plan (`docs/siegel_walfisz_plan.md`, Stage A) fixes this brief's target:

> ∀ ε > 0, ∃ c > 0, ∀ q ≥ 1, ∀ e ∈ exData q, e.β ≤ 1 − c·q^{−ε}.

This brief proves it, as a consequence of **Siegel's theorem** (GSM 203 Theorems 12.9–12.10, pp. 125–127): for every ε > 0 there is c(ε) > 0 such that L(σ, χ) ≠ 0 for σ > 1 − c(ε)q^{−ε}, for every real non-principal χ mod q. The proof is Goldfeld's, as on p. 126.

As a stretch goal, the brief combines this with Theorem 12.4 to give the Siegel–Walfisz estimate **for ψ**. The passage to π and li and the registration (Stage A) come in Brief 90.

**The honesty frame:**
- **The constant c(ε) is ineffective.** The records must say so wherever the theorem is named, and so must the README sentence.
- No obligation changes status in this brief.
- These are classical theorems; nothing is called new.

## Read first

- `AGENTS.md`.
- GSM 203 pp. 124–127 at the page: (12.11), Theorem 12.8 and its proof, Theorem 12.9 and its proof, and Theorem 12.10. Also §41.1 item 5 of the notes (what Goldfeld's argument needs).
- `docs/siegel_walfisz_plan.md`, Stage S (S1–S3) and Stage A. The plan replaces the book's smooth weight φ by a Riesz weight. **This brief changes the order of that weight; see WS3.**
- The frozen files:
  - `LFunctionBounds.lean`: `Lps`, `LFunction_eq_Lps`, `charSum_norm_le`, `LFunction_norm_le_nonprincipal`, `sub_one_mul_riemannZeta_norm_le`;
  - `RectangleResidue.lean`: `rectBoundary_residue`, `rectBoundary_shift`;
  - `PerronShift.lean`: `exData`, `exBeta`, `exChar`, `theorem12_4_logPower`;
  - `ZeroFreeRegion.lean` (Z1 and Landau, for orientation).
- In the pinned mathlib:
  - `ArithmeticFunction.IsMultiplicative` and Dirichlet convolution;
  - `LSeries_convolution` (`NumberTheory/LSeries/Convolution.lean`);
  - `LFunction_changeLevel`, `primitiveCharacter`, `changeLevel_primitiveCharacter`, `primitiveCharacter_isPrimitive`;
  - `DirichletCharacter.LFunction_apply_one_ne_zero`;
  - `Mathlib/Analysis/MellinInversion.lean`, which may help with WS3 item 1.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-88` tag** (at `d5af52d`), and verify `master` and the tags `brief-65` to `brief-88` with `git ls-remote`. Create `brief-89` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-89.md`;
- `review/independent_scoring/brief-88-scoring-results.md`.

## WS0. The route, on paper (own commit, before any Lean)

In a new §46.0 of the notes, write out the version of Goldfeld's argument this brief formalises. It differs from p. 126 in four places, each of which needs a sentence of justification.

1. **The weight is (1 − n/x)₊^k with k = 5,** not the book's smooth φ, and not the plan's k = 1. Its Mellin transform is Φ_k(s) = k!/(s(s + 1)⋯(s + k)), which decays like |t|^{−k−1}. On Re s = −1/2, F(s + β₁) is bounded by Brief 85's polynomial bounds, which grow like |t|⁴ (four L-factors of degree 1 each). So k + 1 > 5 is needed for the integral to converge. The plan's k = 1 does not converge there; record this correction in the plan.
2. **The shift stops at Re s = −1/2,** not the book's −1. That way s + β₁ stays in Re ≥ 1/2 − ε/2 ≥ 1/4, and Brief 85's bounds at σ₀ = 1/4 apply, with no functional equation. The poles of Φ_k at −1, …, −k lie to the left and are not crossed. The pole at 0 is cancelled by F(β₁) = 0.
3. **Theorem 12.8 is not needed.** Goldfeld uses it only to know that 1 − β₁ > 0, and that follows from non-vanishing on Re s ≥ 1. Pólya–Vinogradov is not needed either. Check both claims against the book's proof.
4. **Crude bounds are enough,** except at two places, which need log-sized bounds:
   - L(1, ψ) ≪ log q for non-principal ψ (used for χχ₁);
   - |L′(σ, χ)| ≪ log² q for 1 − 1/log q ≤ σ ≤ 1 (the (12.11) step, used for χ at the end).

   Every other bound may be polynomial in q, because χ₁ and q₁ depend on ε only.

Then write the full chain of inequalities, with every constant named:
- the lower bound S ≥ (1 − 1/x)^k;
- the main term x^{1−β₁}·L(1, χ₁)L(1, χ)L(1, χχ₁)·Φ_k(1 − β₁);
- the remaining integral I ≪ q^{O(1)}x^{−1/2};
- the choice x = C·q^{O(1)};
- the bounds L(1, χ₁) ≤ (1 − β₁)·K(q₁) and Φ_k(1 − β₁) ≤ 1/(1 − β₁);
- the result, L(1, χ) ≥ c(ε)q^{−O(ε)};
- the conversion to a zero-free interval;
- the rescaling of ε.

**Stop rule:** if the paper chain does not close, stop before WS3 and report the step.

## WS1. Positivity (own commit)

New file `lean/PsiQ2/Analytic/Siegel.lean`.

For real characters χ and χ₁, write f := 1 ∗ χ ∗ χ₁ ∗ (χχ₁) as an arithmetic function, where χχ₁ is the pointwise product n ↦ χ(n)χ₁(n), possibly with different moduli. Prove:
1. f is multiplicative.
2. **f(n) ≥ 0 for all n.** At a prime power, f(p^m) is the coefficient of X^m in 1/((1 − X)(1 − aX)(1 − bX)(1 − abX)) with a = χ(p) and b = χ₁(p) in {−1, 0, 1}. In each of the cases (a, b) ∈ {(±1, ±1), (0, ·), (·, 0)}, the product is one of:
   - (1 − X)^{−4};
   - (1 − X²)^{−2};
   - (1 − X)^{−2};
   - (1 − X²)^{−1};
   - (1 − X)^{−1}.

   All of these have nonnegative coefficients.
3. f(1) = 1.
4. **The Dirichlet series:** for Re s > 1, LSeries f s = ζ(s)·L(s, χ)·L(s, χ₁)·L(s, χχ₁), via `LSeries_convolution`. Here χχ₁ is the character mod q·q₁ (or lcm) given by the product of the `changeLevel` lifts, and its L-function is the one used in WS2–WS3.

## WS2. The bounds that need care (own commit)

1. **The value at 1:** ‖LFunction ψ 1‖ ≤ K·log(q + 1) for non-principal ψ mod q, with K absolute. Use partial summation through `Lps`: sum to n ≤ q, then bound the tail with ‖S_ψ‖ ≤ q.
2. **The derivative near 1:** ‖deriv (LFunction ψ) σ‖ ≤ K·log²(q + 1) for non-principal ψ mod q and 1 − 1/log(q + 1) ≤ σ ≤ 1. This needs the derivative of `Lps`: differentiate termwise (a locally uniform limit, so the derivatives converge), then split at n ≤ q.
3. **The real-zero conversion,** the (12.11) step: if ψ is real and non-principal, β ∈ [1 − 1/log(q + 1), 1), and L(β, ψ) = 0, then ‖L(1, ψ)‖ ≤ (1 − β)·K·log²(q + 1). This follows by the mean value theorem from item 2.
4. **The bound on Re s = β₁ − 1/2 + it.** For real non-principal χ mod q and χ₁ mod q₁, with χχ₁ non-principal, and for 1/2 ≤ β₁ < 1:

   ‖F(β₁ − 1/2 + it)‖ ≤ K·(q·q₁)^{O(1)}·(|t| + 3)⁴.

   It comes from Brief 85's three bounds at σ₀ = 1/4, plus ‖ζ(s)‖ ≤ K(|s| + 2)²/‖s − 1‖ with ‖s − 1‖ ≥ 1/2. State the exponents you get.
5. **Realness:** L(σ, ψ) ∈ ℝ for real ψ and real σ > 0. Prove it from `Lps`, or by the conjugation symmetry from Brief 87 if it is available there.

## WS3. Goldfeld's inequality (own commits)

1. **The Riesz–Mellin identity.** For y > 0, k = 5 and c > 0:

   (1/2π)∫_{−∞}^{∞} y^{c+it}·Φ_k(c + it) dt = (1 − 1/y)^k for y ≥ 1, and 0 for y < 1.

   Use the project's normalisation, (2π)⁻¹∫dt, and the convention y = x/n. Routes:
   - mathlib's Mellin inversion, applied to u ↦ (1 − u)^k on [0, 1], whose Mellin transform is B(s, k + 1) = Φ_k(s);
   - or the residue lemma on large rectangles: closing left for y ≥ 1 picks up the k + 1 simple poles, whose residues sum to (1 − 1/y)^k by the binomial theorem; closing right for y < 1 gives 0.

   Say which you used. The integral converges absolutely, since |Φ_k| ≪ |t|^{−6}.
2. **The sum as an integral.** With c = 2 and β₁ ≥ 1/2, so that c + β₁ > 1:

   Σ_n f(n)n^{−β₁}(1 − n/x)₊^k = (1/2π)∫ F(β₁ + c + it)·x^{c+it}·Φ_k(c + it) dt.

   The sum and integral interchange by absolute convergence. Prove it; do not assert it.
3. **The shift to Re s = −1/2,** by the residue lemma on rectangles of growing height. The horizontal sides go to 0, using WS2 item 4 and the decay of Φ_k; Brief 85's bounds cover the right part. The only pole crossed is s = 1 − β₁, from ζ(s + β₁), with residue

   L(1, χ)L(1, χ₁)L(1, χχ₁)·x^{1−β₁}·Φ_k(1 − β₁).

   At s = 0, F(β₁) = 0 cancels Φ_k's pole. This must be proved: a removable singularity, filled as in Brief 88.
4. **Goldfeld's inequality, the headline of WS3.** There is K such that for:
   - χ₁ mod q₁ and χ mod q, real, primitive and non-principal;
   - χ ≠ χ₁, as characters with different moduli or as different characters of the same modulus; state this honestly, as in Brief 87's Page theorem;
   - q₁ ≤ q;
   - β₁ ∈ [1/2, 1) with L(β₁, χ₁) = 0;
   - and x ≥ 2;

   we have (1 − 1/x)^k ≤ x^{1−β₁}·‖L(1, χ)L(1, χ₁)L(1, χχ₁)‖·Φ_k(1 − β₁) + K·(q·q₁)^{O(1)}·x^{−1/2}.

## WS4. Siegel's theorem (own commits)

1. **The primitive case (Theorem 12.9) in the form used:** for every ε ∈ (0, 1/2] there is c(ε) > 0 such that every real primitive non-principal χ mod q has L(σ, χ) ≠ 0 for σ > 1 − c(ε)q^{−ε}. The route is p. 126 with WS0's changes.
   - If no real primitive non-principal character has a zero in [1 − ε/2, 1), take c = ε/2.
   - Otherwise, let χ₁ have the least conductor q₁ among those that do, and let β₁ be its rightmost such zero. It exists, because the zeros of a non-zero analytic function are isolated and [1 − ε/2, 1) stays away from 1; prove this.
   - For χ ≠ χ₁ with q ≥ q₁, apply WS3 item 4 at x = C·q^{O(1)}, then WS2 items 1 and 3.
   - For q < q₁, use minimality.
   - For χ = χ₁ itself, use its finitely many zeros in [1 − ε/2, 1), whose maximum is below 1. The constant is then shrunk to cover χ₁. **This is the ineffective step; mark it in the code comment and the notes.**
2. **All real non-principal characters (Theorem 12.10):** the same for every real non-principal χ mod q, via `primitiveCharacter`.
   - The primitive character has conductor ≤ q, so q*^{−ε} ≥ q^{−ε}.
   - L(σ, χ) and L(σ, χ*) differ by Euler factors 1 − χ*(p)p^{−σ}, which are non-zero for real σ > 0. Use `LFunction_changeLevel`.
3. **The plan's target, the headline used by Stage A:**

   ∀ ε > 0, ∃ c > 0, ∀ q ≥ 1, ∀ e ∈ exData q, e.β ≤ 1 − c·q^{−ε}.

   It follows from item 2, since e.χ is real and non-principal. Note that it holds for every ε > 0, not just ε ≤ 1/2; reduce to that case.

## WS5. Stretch: Siegel–Walfisz for ψ (own commit, only if WS4 is frozen)

For every A > 0 there are K > 0, c > 0 and an explicit threshold (depending on A) such that, for q ≤ (log x)^A and (a, q) = 1 above the threshold:

|ψ(x; q, a) − x/φ(q)| ≤ K·x·exp(−c√log x).

Combine `theorem12_4_logPower` with WS4 item 3 at ε = 1/(4A): the exceptional term is at most 2x·x^{β₁−1}/φ(q) ≤ 2x·exp(−c(ε)(log x)^{3/4}). This is the plan's A1. K and c depend on A and are ineffective; say so.

## WS6. Audit, records and freeze

**Audit.**
- Add the headlines:
  - WS1: positivity, the Dirichlet series;
  - WS2: the four bounds and realness;
  - WS3: the Riesz–Mellin identity, Goldfeld's inequality;
  - WS4: Theorems 12.9 and 12.10 and the exData target;
  - WS5, if built.
- All have no premises.
- Regenerate the baseline deliberately. No existing line changes; `siegelWalfisz_obligation` stays `status=open`.
- The records check and the endpoint check must pass.

**Records.**
- §46 of the notes, including §46.0.
- `docs/siegel_walfisz_plan.md`: mark S1–S3 built (S1, Theorem 12.8, is "not needed", if WS0 confirms it); correct the weight to k = 5; mark A1 built if WS5 is done.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- The README's latest-frozen-brief line, plus one sentence: Siegel's theorem (ineffective) is machine-checked; `siegelWalfisz_obligation` will be closed in Brief 90.

**Freeze.**
- `FINGERPRINT_brief89.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.** Commit the README line and the fingerprint file together.
- The local tag `brief-89`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **Never conclude anything from `LFunction 1 1`;** guard s = 1 for ζ.
- **Never pass an unfilled function** to the residue lemma.
- **Never state Siegel's theorem as effective,** or with a computable constant.
- **Order of work:** WS0 → WS1 → WS2 → WS3 → WS4 → WS5. If WS3 runs long, freeze with WS1, WS2 and what of WS3 compiles, and leave WS4 for Brief 90; say so.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-89-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages. WS0's changes to the book's route are derivations, and the records must say so.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- The passage ψ → θ → π and li, and the closure of `siegelWalfisz_obligation` (Brief 90).
- Effective versions, Theorem 12.8 (unless WS0 finds it needed), Pólya–Vinogradov.
- The paper (the reviewer updates it, at Brief 90).

## Report

- WS0: the four changes, confirmed or revised; the paper chain; whether Theorem 12.8 and Pólya–Vinogradov are needed.
- WS1: positivity and the Dirichlet series as built; how χχ₁'s modulus was chosen.
- WS2: the bounds as built, with exponents.
- WS3: the Mellin route; Goldfeld's inequality as built; the treatment of the pole at 0.
- WS4: Theorems 12.9 and 12.10 and the exData target, as built; where the ineffectivity enters.
- WS5: built or not.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
