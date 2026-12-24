# Math Atlas: Brief 88

Siegel–Walfisz, part 5 (Stage E): the contour shift, ψ(x, χ), and Theorem 12.4

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Every assumption of the paper derivation of E3 in §42.4 of the notes is now a theorem:
- **(Z1):** `theorem12_3`, `exceptionalZero_option`, and the core forms `zf_core_shape` and `zf_core_unique` (Brief 87);
- **the inputs to (B4′):** `lzero_count` and `lzero_logDeriv_tenth` (Brief 86);
- **Perron and the residues:** `perronPsiChi`, `rectBoundary_residue` and `rectBoundary_shift` (Brief 84).

This brief formalises that derivation. It builds:
- **(B4′):** the bound for L′/L on the rectangle;
- **E3:** the estimate for ψ(x, χ), first for general T, then at T = e^{√log x};
- **E4:** Theorem 12.4 for ψ(x; q, a), with the possible exceptional zero as an explicit term.

After this brief, the only analytic gap between the project and `siegelWalfisz_obligation` is Siegel's theorem (Stage S), plus the assembly (Stage A).

**The honesty frame:**
- No obligation changes status. E4 still carries the exceptional term, and Siegel's theorem is not used.
- These are classical results formalised along a derived route: no opened source proves E3 this way (§42.4). They are not new.

## Read first

- `AGENTS.md`.
- §42.4 of `docs/sg_character_large_sieve.md` in full (Steps 1–6), as corrected in Brief 86. This is the blueprint for WS2–WS3.
- `docs/siegel_walfisz_plan.md`, Stage E (E2–E4).
- The scorings for Briefs 85 and 87, `review/independent_scoring/`:
  - Brief 85, point 3: removable singularities, and the `LSeries` to `LFunction` transfer;
  - Brief 87, note 3.
- The frozen files:
  - `PerronPsiChi.lean`;
  - `RectangleResidue.lean`: `principalPart`, `rectBoundary_residue`, `rectBoundary_shift`;
  - `LFunctionZeros.lean`: `lzeroFn`, `lzero_count`, `lzero_logDeriv_tenth`, `strip_mem_tenth_disc`;
  - `ZeroFreeRegion.lean`: `zfC1`, `zf_core_shape`, `zf_core_unique`, `theorem12_3`, `ExceptionalData`, `exceptionalZero_option`.
- GSM 203 p. 121 (the statement of Theorem 12.4) and p. 122 (its use of orthogonality), and Davenport ch. 20 (pp. 121–123) for the form of the exceptional term.
- In the pinned mathlib:
  - `LFunction_eq_LSeries`;
  - orthogonality of characters (`DirichletCharacter.sum_char_inv_mul_char_eq` or the project's Brief 61 version);
  - the removable-singularity API (`Complex.differentiableOn_update_limUnder_of_bddAbove`, `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`, or similar).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-87` tag** (at `2c1c9f3`), and verify `master` and the tags `brief-65` to `brief-87` with `git ls-remote`. Create `brief-88` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-88.md`;
- `review/independent_scoring/brief-87-scoring-results.md`.

## WS0. The form of the exceptional term (own commit, before WS4; records only)

GSM 203 Theorem 12.4 (p. 121) prints the main term as (x − χ₁(a)x^{β₁})/φ(q). The explicit-formula route, and the residue in §42.4 Step 3, produce x^{β₁}/β₁. Davenport ch. 20 prints x^{β₁}/β₁.

**The reviewer's concern.** The difference between the two forms is x^{β₁}(1/β₁ − 1)/φ(q). For an exceptional zero with 1 − β₁ near 1/log x, it would be about x/(e·φ(q)·log x). Nothing proved so far excludes such a zero: Theorem 12.3 allows it whenever log q ≤ c₁ log x, and Theorem 12.8's lower bound on 1 − β₁ does not exclude it either. If so, the printed form does not follow uniformly in q from what the derivation gives. It would need an extra input.

**What to do:**
1. **Check the concern independently;** do not take it from this brief. Write the derivation in a new §45.0 of the notes. Say whether the printed form follows, does not follow without an extra input (name the input), or is false. If it does not follow, add source note S7 to the consolidated section of `docs/corrections.md`: GSM 203 Theorem 12.4, the exceptional term, with the page and the reason.
2. **Use the x^{β₁}/β₁ form** in E3 and E4 either way. It is the one the residue gives.

## WS1. Transfers (own commits)

New file `lean/PsiQ2/Analytic/PerronShift.lean`.

1. **Perron in the `LFunction` form.** Restate `perronPsiChi` with `deriv (LFunction χ) / LFunction χ` on Re s = α = 1 + 1/log x. On Re s > 1:
   - `LFunction χ = LSeries ↗χ` there, by `LFunction_eq_LSeries`;
   - the equality holds on an open set, so the derivatives agree too.
2. **The exceptional data for every q ≥ 1.** Produce one object usable for all moduli:
   - for q ≥ 3, the `Option (ExceptionalData zfC1 q)` from `exceptionalZero_option`;
   - for q ∈ {1, 2}, `none`, since every character mod 1 or 2 is principal.

   Prove the property E3 needs: every zero ρ ≠ 1 of every L(·, χ) mod q with |Im ρ| ≤ T + 1 is either the recorded (χ₁, β₁) or has Re ρ < 1 − zfC1/L, where L = log(q(T + 2)).
   - For q ≥ 3 this is the one-line implication already written in §42.4.
   - For q ≤ 2, use the core form or the principal region.

   Use the same constant zfC1 throughout. If `exceptionalZero_option`'s existential constant is not definitionally zfC1, restate it with zfC1 from its proof.
3. **The ψ notation.** Define ψ(x, χ) := Σ_{n ∈ Icc 1 ⌊x⌋₊} χ(n)Λ(n), and ψ(x; q, a) := Σ_{n ≤ x, n ≡ a (mod q)} Λ(n). Prove orthogonality for (a, q) = 1:

   ψ(x; q, a) = φ(q)⁻¹ Σ_χ χ(a)⁻¹·ψ(x, χ).

   If the project already has a von Mangoldt progression sum (Brief 67's `MoebiusProgressions.lean` has `thetaAP`), relate the two or reuse it, and say which.

## WS2. (B4′) on the rectangle (own commits)

Write L := log(q(T + 2)), α := 1 + 1/log x, and let δ_χ and ε_χ be as in §42.4, with ε_χ and β₁ from WS1 item 2.

**The headline.** There is an absolute K such that for all q ≥ 1, χ mod q, x with log x ≥ 5, T ≥ 2, and s = σ + it with 1 − zfC1/(2L) ≤ σ ≤ α and |t| ≤ T:
1. `LFunction χ s ≠ 0`, unless χ = χ₁ and s = β₁, and s ≠ 1 when χ is principal;
2. at every such s other than 1 and β₁:

   ‖deriv (LFunction χ) s / LFunction χ s + δ_χ/(s − 1) − ε_χ/(s − β₁)‖ ≤ K·L².

   Check the signs against §42.4's (B4′), which is written for −L′/L, and state the Lean form consistently.

**The route:**
- σ ∈ [9/10, 13/10], since zfC1 ≤ 1/200 and log x ≥ 5. So s lies within 1/5 of 11/10 + it (`strip_mem_tenth_disc`), and `lzero_logDeriv_tenth` applies.
- In its sum over zeros in closedBall (11/10 + it) (2/5), every zero has |Im ρ| ≤ T + 1.
- **Each zero other than β₁** has Re ρ < 1 − zfC1/L, by WS1 item 2. So ‖s − ρ‖ ≥ zfC1/(2L), and the term is at most 2L/zfC1.
- **The number of zeros** is at most K·log(q(|t| + 2)) ≤ K·L, by `lzero_count`.
- **β₁, if it is in the disc,** is simple (divisor 1), so its term is exactly ε_χ/(s − β₁).
- **β₁, if it is not in the disc,** satisfies ‖s − β₁‖ ≥ 1/5, so ε_χ/(s − β₁) is bounded by 5.
- **The divisor of `lzeroFn`** agrees with the zeros of `LFunction χ` away from 1, by the Brief 86 bridge.

## WS3. E3 (own commits)

**The general form, headline 1.** There is an absolute K such that for all q ≥ 1, χ mod q, x with log x ≥ 5, and 2 ≤ T ≤ x, with σ₁ chosen as in §42.4 Step 2:

|ψ(x, χ) − δ_χ·x + ε_χ·x^{β₁}/β₁| ≤ K·(L²·x/T + x·log²x/T + x^{σ₁}·L²·log T + log x).

Here σ₁ is a = 1 − zfC1/(2L) or b = 1 − zfC1/(3L), by the two-edge rule. If it is simpler, state the bound with x^b in place of x^{σ₁}, since x^{max(a, b)} = x^b; say which you used.

**The route (§42.4 Steps 3–6):**
1. **The function.** F(s) := −(L′/L)(s, χ)·x^s/s, built from `LFunction` (WS1 item 1).
2. **The removable singularities.** Define h as F minus the principal parts at 1 (coefficient x, if χ is principal) and at β₁ (coefficient −x^{β₁}/β₁, if χ = χ₁ and β₁ > σ₁). Fill in h at those points by its limit, using mathlib's removable-singularity API. Prove that h is continuous on the closed rectangle and differentiable on the open one. **Do not** pass F minus the principal parts, unfilled, to `rectBoundary_residue`.
   - At s = 1: F has a simple pole with residue x, because −L′/L(s, χ₀) has residue 1 there. Prove this from `LFunctionTrivChar₁` (an entire, non-zero function at 1).
   - At β₁: the pole is simple with residue −x^{β₁}/β₁, from simplicity.
3. **The shift.** Apply `rectBoundary_shift`.
4. **The bounds.** Bound the horizontal sides (Step 4) and the left side (Step 5) with WS2, using ∫_{−T}^{T} dt/|σ₁ + it| ≤ 2 + 2 log T.
5. **The two edges.** Treat β₁ ≤ σ₁ by absorbing x^{β₁}/β₁ ≤ 2x^{σ₁} (Step 6). Treat β₁ > σ₁ by the residue.
6. **Assembly.** Combine with WS1 item 1, the Perron error K(x log²x/T + log x).

**The specialisation, headline 2.** There are absolute K > 0 and c₃ > 0 such that for all x with log x ≥ 5, q ≤ exp(√log x), and χ mod q:

|ψ(x, χ) − δ_χ·x + ε_χ·x^{β₁}/β₁| ≤ K·x·exp(−c₃√log x).

Take T = exp(√log x), as in Step 6. §42.4 gives c₃ = zfC1/18; any absolute c₃ > 0 is acceptable. If log x ≥ 5 is not enough for some step (for example T ≤ x, or L ≤ 3√log x), raise the threshold to an explicit x₀ and record it.

## WS4. E4: Theorem 12.4 (own commit)

**The headline.** There are absolute K > 0 and c₂ > 0 such that for all x with log x ≥ 5 (or x ≥ x₀, explicit), all q with 1 ≤ q ≤ exp(√log x), and all a with (a, q) = 1:

|ψ(x; q, a) − x/φ(q) + ε(a)·x^{β₁}/(β₁·φ(q))| ≤ K·x·exp(−c₂√log x).

Here ε(a) = χ₁(a) if the exceptional data mod q is `some`, and 0 otherwise. χ₁ is real, so χ₁(a)⁻¹ = χ₁(a); prove it.

**The route:**
- orthogonality (WS1 item 3);
- E3 at T = e^{√log x}, applied to each of the φ(q) characters, divided by φ(q). The sum of φ(q) errors over φ(q) is at most the maximum.

**The range q > e^{√log x}** (the book's full range x ≥ q ≥ 3) is optional. It needs the trivial bound and a lower bound for φ(q); include it only if it is short. Siegel–Walfisz needs only q ≤ (log x)^A, which lies inside q ≤ e^{√log x} for x large. Record that inclusion as a lemma with its explicit threshold, since Stage A will use it.

## WS5. Audit, records and freeze

**Audit.**
- Add the headlines:
  - WS1: the transfer, the exceptional data for all q, orthogonality;
  - WS2: (B4′);
  - WS3: E3 general and specialised;
  - WS4: E4, and the threshold lemma for q ≤ (log x)^A.
- All have no premises.
- Regenerate the baseline deliberately. No existing line changes; `siegelWalfisz_obligation` stays `status=open`.
- The records check and the endpoint check must pass.

**Records.**
- §45 of the notes, including §45.0 (WS0).
- `docs/corrections.md`: S7, if WS0 finds that the printed form does not follow.
- `docs/siegel_walfisz_plan.md`:
  - mark E2–E4 built, with the declaration names;
  - remove E1, which is unneeded on this route, as §42.4 already says;
  - update Stage A. With E4 built, Siegel–Walfisz needs one more input: x^{β₁} ≤ x·exp(−c(A)√log x) for q ≤ (log x)^A. Siegel gives 1 − β₁ ≥ c(ε)q^{−ε}, and with q ≤ (log x)^A and ε = 1/(4A) that yields x^{β₁ − 1} ≤ exp(−c(ε)(log x)^{3/4}). Write that step in the plan, so Brief 89's target is exact.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`, and the README's latest-frozen-brief line.

**Freeze.**
- `FINGERPRINT_brief88.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.** Commit the README line and the fingerprint file together.
- The local tag `brief-88`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **Never assume Siegel's theorem** or the absence of the exceptional zero. E3 and E4 carry ε explicitly.
- **Never pass an unfilled h** to the residue lemma (WS3 item 2).
- **Never conclude anything from `LFunction 1 1`.**
- **Order of work:** WS0 → WS1 → WS2 → WS3 (general form, then specialised) → WS4. If WS3 runs long, freeze with E3 general and leave the specialisation and E4 for Brief 89; say so.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-88-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages. The route here is the §42.4 derivation, not a citation, and the records must say so.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- Siegel's theorem, Theorem 12.8, and positivity of 1 ∗ χ ∗ χ₁ ∗ χχ₁ (Stage S).
- The passage ψ → θ → π and li, and the registration (Stage A).
- Any change to `siegelWalfisz_obligation`.
- The paper (the reviewer updates it).

## Report

- WS0: the verdict on the printed form of Theorem 12.4, with the derivation summarised; S7 added or not.
- WS1: the transfer; the exceptional data for all q and its property; orthogonality, and whether `thetaAP` was reused.
- WS2: (B4′) as built, with its sign convention.
- WS3: E3 general, with how σ₁ is handled; how the removable singularities were filled; E3 specialised, with c₃ and the threshold.
- WS4: E4 as built, with c₂ and the threshold; the q ≤ (log x)^A inclusion lemma; whether the full range was done.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
