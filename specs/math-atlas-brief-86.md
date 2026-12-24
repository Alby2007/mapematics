# Math Atlas: Brief 86

Siegel–Walfisz, part 3 (Stage B, second half): Landau's lemma, zeros near Re s = 1, and Lemma 12.2

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 85 built B1 and B2 of the blueprint (`docs/siegel_walfisz_plan.md`):
- polynomial bounds for L(s, χ) and (s − 1)L(s, χ₀) on Re s ≥ σ₀, uniform in q;
- |L(s, χ)| ≥ (σ − 1)/σ on Re s > 1;
- the log-derivative facts on Re s > 1.

This brief builds B3–B5:
- **B3:** the zero count near 1 + it;
- **B4:** the partial-fraction formula for L′/L there (GSM 203 Lemma 8.6(a), Landau);
- **B5:** Lemma 12.2, the one-sided inequality that the zero-free region (Stage Z, Brief 87) is built on.

It also makes B4 strong enough for Stage E. The Brief 85 scoring found that the derivation of E3 (§42.4) applies B4 in a disc that is too small when L = log(q(T + 2)) is small. **This brief fixes that by putting the centre of the disc at a fixed distance η from the line Re s = 1, with η a parameter.** The value η = 1/10 serves every later use. With it, the disc of radius 1/5 covers 9/10 ≤ σ ≤ 13/10 at every height, with an error K·log(q(|t| + 2)) that is absolute.

**The honesty frame:**
- No obligation changes status.
- These are classical facts about L-functions; nothing about primes follows from them on their own.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `docs/siegel_walfisz_plan.md`, Stage B (B3–B5) and §7 (the risk named for B4).
- §41.1 of `docs/sg_character_large_sieve.md`: Lemmas 8.5 and 8.6 (pp. 89–90), Lemma 11.4 (p. 114), Lemma 12.2 (p. 119).
- §42.4 (the E3 derivation) and the Brief 85 scoring, `review/independent_scoring/brief-85-scoring-results.md`, points 1 and 2.
- The Brief 85 files `Analytic/LFunctionBounds.lean` and `Analytic/LFunctionRightHalf.lean`, which are frozen. In particular:
  - `LFunction_norm_le_nonprincipal`;
  - `sub_one_mul_LFunction_one_norm_le`;
  - `LFunction_norm_ge_right`.
- In the pinned mathlib:
  - `Complex.borelCaratheodory` (`Analysis/Complex/BorelCaratheodory.lean`; it bounds ‖f z‖, not f′);
  - `AnalyticOnNhd.sum_divisor_le` and `MeromorphicOn.divisor` (`Analysis/Complex/JensenFormula.lean`);
  - `DifferentiableOn.isExactOn_ball` (`Analysis/Complex/HasPrimitives.lean`): primitives on discs, hence a holomorphic logarithm of a non-vanishing function on a disc;
  - `Analysis/Complex/CanonicalDecomposition.lean` (`MeromorphicOn.exists_canonicalDecomp`, `divisor_canonicalFactor`): dividing out zeros according to the divisor;
  - Cauchy's estimate for derivatives (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` or the like);
  - `LFunctionTrivChar₁` (`NumberTheory/LSeries/DirichletContinuation.lean`), the entire function (s − 1)L(s, χ₀) used in Brief 85;
  - `DirichletCharacter.LFunction_ne_zero_of_one_le_re`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-85` tag** (at `0d76455`), and verify `master` and the tags `brief-65` to `brief-85` with `git ls-remote`. Create `brief-86` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-86.md`;
- `review/independent_scoring/brief-85-scoring-results.md`.

## WS0. Notes fix (own commit)

In §42.4 of the notes, which are living notes, correct the bound in Step 5:
- when σ₁ = b, 1 − σ₁ = c₁/(3L), so 1/|s − 1| ≤ 3L/c₁, not 2L/c₁;
- mark the correction with a one-line note citing the Brief 85 scoring.

Then rewrite the statement of (B4′) in §42.4 to the form this brief proves: centre 1 + η + it with η = 1/10 and radius 1/5. Add a sentence showing that the rectangle [1 − c₁/(2L), 1 + 1/log x] × [−T, T] lies inside the union of those discs once log x ≥ 5. Note that no lower bound on L is then needed: the error is K·log(q(|t| + 2)) ≤ K·L.

## WS1. Landau's lemma in the abstract (own commits)

New file `lean/PsiQ2/Analytic/LandauLemma.lean`. This is pure complex analysis, with nothing about L-functions.

1. **The derivative form of Borel–Carathéodory (Lemma 8.5, second part).** Let f be analytic on a neighbourhood of closedBall c R with Re f ≤ M on the ball and f(c) = 0. Then ‖f′(z)‖ ≤ K₀·M/R for ‖z − c‖ ≤ R/2, with an explicit absolute K₀; the book's 8k!M/(ε^{k+1}R^k) at k = 1, ε = 1/2 gives 32. Either:
   - derive it from mathlib's `Complex.borelCaratheodory` (a bound on ‖f‖ on a smaller disc) plus Cauchy's estimate on an intermediate circle; or
   - prove the book's coefficient argument directly.

   Say which you used.
2. **Dividing out the zeros.** Let g be analytic on a neighbourhood of closedBall c (4R), with g(c) ≠ 0. Write G for g divided by ∏ (z − ρ)^{m(ρ)} over the zeros in closedBall c (2R), with the multiplicities m from `MeromorphicOn.divisor g (closedBall c (2R))`. Show:
   - G is analytic on a neighbourhood of closedBall c (4R), with removable singularities filled in;
   - G is non-vanishing on closedBall c (2R);
   - ‖G(z)/G(c)‖ ≤ e^M on ‖z − c‖ = 4R whenever ‖g(z)‖ ≤ e^M‖g(c)‖ there.

   The last point holds because ‖z − ρ‖ ≥ 2R ≥ ‖c − ρ‖ on that circle, after the maximum principle passes the bound to the inside where needed. Mathlib's canonical decomposition may do most of this; use it if it fits.
3. **The headline: Landau's lemma (Lemma 8.6(a)).** Let g be analytic on a neighbourhood of closedBall c (4R), with g(c) ≠ 0 and ‖g(z)‖ ≤ e^M‖g(c)‖ on sphere c (4R). Then for every z with ‖z − c‖ ≤ R and g(z) ≠ 0:

   ‖deriv g z / g z − Σᶠ ρ, (divisor g (closedBall c (2R)) ρ) / (z − ρ)‖ ≤ K₁·M/R,

   with K₁ absolute and explicit (the book has 16). The route:
   - G′/G = g′/g − Σ m(ρ)/(z − ρ);
   - log(G/G(c)) exists on the ball of radius 2R, by a primitive of G′/G (`isExactOn_ball`);
   - on the sphere of radius 4R, ‖G(z)/G(c)‖ ≤ e^M (item 2), so by the maximum principle Re log(G/G(c)) ≤ M on the ball of radius 2R;
   - item 1 at radius 2R, with the bound on ‖z − c‖ ≤ R, then gives the result (the book's constant: 16M/R).
4. **The zero count (Lemma 8.6(b)), in the form used here.** Under the bound ‖g‖ ≤ e^M‖g(c)‖ on sphere c (4R), the number of zeros with multiplicity in closedBall c (2R) is at most M/log 2. This is a direct instance of `AnalyticOnNhd.sum_divisor_le`. State it in the project's notation so that later briefs can cite it.

## WS2. B3 and B4 for L(s, χ) (own commits)

New file `lean/PsiQ2/Analytic/LFunctionZeros.lean`.

Fix 0 < η ≤ 1/10. For every q ≥ 1 and χ mod q, and every real t, put w₀ := 1 + η + it, and let g be:
- `LFunction χ` if χ ≠ 1, which is entire;
- `LFunctionTrivChar₁ q`, the entire function (s − 1)L(s, χ₀), if χ = 1.

Apply WS1 with c = w₀ and R = 1/5:
- The disc of radius 4/5 lies in Re s ≥ 1/5 + η, where Brief 85's bounds at σ₀ = 1/5 give ‖g‖ ≤ K·q·(|t| + 4)².
- At the centre, ‖g(w₀)‖ ≥ η/(1 + η) times a harmless factor in the principal case, by `LFunction_norm_ge_right`.
- So M ≤ K(log(q(|t| + 2)) + log(1/η)), with K absolute.

1. **B3, the zero count.** There is an absolute K such that for all q, χ, t and η ∈ (0, 1/10], the zeros of L(·, χ) in closedBall w₀ (2/5), counted with multiplicity, number at most K(log(q(|t| + 2)) + log(1/η)). In the principal case, note that LFunctionTrivChar₁ q is non-zero at s = 1, so its zeros in the ball are exactly those of L(·, χ₀). Prove this; do not assume it.
2. **B4, the partial-fraction formula.** There is an absolute K such that for all q, χ, t, η ∈ (0, 1/10] and s with ‖s − w₀‖ ≤ 1/5, s ≠ 1 and `LFunction χ s ≠ 0`:

   ‖deriv (LFunction χ) s / LFunction χ s + 1_{χ=1}/(s − 1) − Σᶠ ρ, m_χ(ρ)/(s − ρ)‖ ≤ K(log(q(|t| + 2)) + log(1/η)).

   Here m_χ is the divisor of g on closedBall w₀ (2/5). In the principal case, the 1/(s − 1) comes from g′/g = L′/L + 1/(s − 1).
3. **The specialisation used downstream.** B4 at η = 1/10, stated with error K·log(q(|t| + 2)), and the fact that {s : 9/10 ≤ Re s ≤ 13/10, Im s = t} lies within 1/5 of 11/10 + it.

**Imprimitive characters need no primitive reduction here.** Brief 85's B1 and B2 hold for every χ, and the disc stays in Re s > 1/5, where the extra Euler factors of an imprimitive χ do not vanish. Say so in the notes. If any step does need the primitive character, record why.

## WS3. B5: Lemma 12.2 (own commit)

In the same file, or a new one. There is an absolute K such that for all q, χ mod q, s = σ + it with 1 < σ ≤ 6/5, and every finite multiplicity function m′ with 0 ≤ m′ ≤ m_χ on the zeros in closedBall (11/10 + it) (2/5):

−Re(L′/L(s, χ)) ≤ Re(1_{χ=1}/(s − 1)) − Σᶠ ρ, m′(ρ)·Re(1/(s − ρ)) + K·log(q(|t| + 2)).

The route:
- take B4 at η = 1/10;
- every zero ρ in the disc has Re ρ < 1 < σ, by `LFunction_ne_zero_of_one_le_re`, so Re(1/(s − ρ)) ≥ 0, and dropping zeros only weakens the right-hand side.

Record in the notes how this matches the book's Lemma 12.2:
- the book uses the zeros with |γ − t| ≤ 1, and these are the zeros in a disc;
- the book has σ ∈ [1, 2], and this brief has σ ∈ (1, 6/5].

Explain why the disc version and the range (1, 6/5] are enough for Theorem 12.3, whose σ is 1 + 1/(M log q).

## WS4. Audit, records and freeze

**Audit.**
- Add the headlines:
  - WS1: the derivative Borel–Carathéodory, Landau's lemma, the zero count;
  - WS2: B3, B4, and the η = 1/10 specialisation;
  - WS3: B5.
- All have no premises.
- Regenerate the baseline deliberately. No existing line changes; `siegelWalfisz_obligation` stays `status=open`.
- The records check and the endpoint check must pass.

**Records.**
- §43 of the notes.
- `docs/siegel_walfisz_plan.md`: mark B3–B5 built, with the declaration names and the final form (centre offset η, radius 1/5). Update Stage E's (B4′) to cite the η = 1/10 specialisation.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`, and the README's latest-frozen-brief line.

**Freeze.**
- `FINGERPRINT_brief86.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.** Commit the README line and the fingerprint file together.
- The local tag `brief-86`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS1 is the risk.** If the holomorphic logarithm or the dividing-out step resists, split it:
  - commit the derivative Borel–Carathéodory and the zero count first;
  - then dividing out;
  - then Landau's lemma.

  Freeze with what compiles. WS2 and WS3 depend on WS1 item 3, and may not be stated with Landau's lemma as a hypothesis.
- **Never state a result on Re s ≤ 1 with `LSeries`.** Use `LFunction` (or `LFunctionTrivChar₁`).
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-86-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`. §42.4 of the notes is living, not frozen.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages.
- External formalisations (PrimeNumberTheoremAnd's Borel–Carathéodory and Blaschke-product lemmas) may be studied. Anything adapted is adapted with attribution under Apache 2.0. It is not a dependency; do not bump mathlib.
- Nothing is called new, novel or a discovery. No posting.

## Out of scope

- The zero-free region, Landau's Theorem 12.5, Page (Stage Z, Brief 87).
- The contour shift (Stage E).
- The functional equation, the Gamma factor, and anything on Re s ≤ 1/5.
- Any change to `siegelWalfisz_obligation`.
- The paper (the reviewer updates it).

## Report

- WS0: the corrections made to §42.4.
- WS1: the statements of the derivative Borel–Carathéodory and Landau's lemma as built, their constants, and the route taken for the logarithm and dividing out.
- WS2: B3 and B4 as built, their constants, and how the principal case was handled.
- WS3: B5 as built, and the comparison with the book's Lemma 12.2.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
