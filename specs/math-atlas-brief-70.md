# Math Atlas: Brief 70

Theorem 13.2, part 2: the κ = −1 case from Siegel–Walfisz, leaving Bombieri–Vinogradov conditional on Siegel–Walfisz alone

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

**Where this sits.** Brief 69 proved the κ = 0 case of `theorem13_2_obligation` unconditionally (`theorem13_2_kappa_zero`), through Exercise 14.8 with its constant linear in M (`exercise14_8_linear`, for k = 1 and k = 2). It also proved `theorem13_2_obligation_iff : theorem13_2_obligation ↔ theorem13_2_case 0 ∧ theorem13_2_case (-1)`.

This brief proves the κ = −1 case from `siegelWalfisz_obligation`, through three steps:

1. The Prime Number Theorem with log-power error, as the case q = 1 of Siegel–Walfisz. Brief 67's `theta_bound` already gives the θ-form.
2. The Möbius sum Σ_{n≤x} μ(n) ≪ x/(log x)^A from it, by the elementary induction of Brief 69's appendix A2. **No zero-free region and no Perron formula are formalised.**
3. Exercise 14.9: f = μ ∗ g with g = f ∗ 1, then Brief 69's Exercise 14.8 at k = 2 for g.

Then `theorem13_2_obligation` follows from `siegelWalfisz_obligation`. Composing with Brief 67 gives **the Bombieri–Vinogradov theorem for Λ conditional on Siegel–Walfisz alone**.

**The honesty frame, stated in full for this brief:**

- The final result is still **conditional**, now on one named input: `siegelWalfisz_obligation` (Koukoulopoulos' Theorem 12.1, in a form his printed statement implies). It is not proved here. Its proof in the literature rests on Siegel's theorem, so **no constant downstream of it is effective**.
- `theorem13_2_obligation` becomes **reduced** (implied by Siegel–Walfisz), not proved. The same holds for `corollary13_4_obligation` and `smallConductorInput_obligation`. All stay registered and frozen.
- The Möbius bound and the κ = −1 case are proved from a hypothesis about primes (the Prime Number Theorem with error term). They are not unconditional.
- This is not the Sophie Germain conjecture and not evidence for it. It does not discharge `wellFactorableBV_obligation`, `typeI_obligation` or any Chen-chain input; the Bombieri–Vinogradov theorem for Λ is not the weighted, well-factorable input a Chen-type theorem for 2p + 1 needs.
- Nothing is called new. The deduction "Prime Number Theorem with error x/(log x)^A ⇒ Möbius sum with the same saving" is a standard kind of elementary argument, written out from the reviewer's sketch. Exercise 14.9 is a textbook exercise.

## Read first

- `AGENTS.md`, including the obligation-baseline rule.
- Brief 69's spec, **appendix A2** (the Möbius induction and the κ = −1 assembly).
- `MeanValueElementary.lean` (Brief 69): `exercise14_8_linear`, `tauK`, `theorem13_2_case`, `theorem13_2_obligation_iff`.
- `MoebiusProgressions.lean` (Brief 67): `theta_bound`, `thetaAP`, `primeCharSum_bound`.
- §26 of `docs/sg_character_large_sieve.md`, and `docs/theorem13_2_plan.md`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`: only the T0 files may be uncommitted. Push `master` (never force). **Push the `brief-69` tag** (at `a170ad8`), and verify `master` and the tags `brief-65` to `brief-69` with `git ls-remote`. Create this brief's tag `brief-70` locally at the end and do not push it. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-70.md`;
- `review/independent_scoring/brief-69-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (version 31: Theorem 31).

## WS0. Extraction (own commit, before any Lean)

Into a new §27.1 of the large-sieve notes:
- Exercise 14.9 (book p. 155) verbatim, with its hint;
- the definition of τ_κ at κ = −1 (that τ_{−1} = μ);
- any statement in the book relating Σμ(n) to the Prime Number Theorem with an error term (Exercise 3.15 is the o(x) form; record whether anything gives a saving).

These are for the record only. The route is the reviewer's (appendix A2 of Brief 69, restated below), and it must not be presented as a citation.

## WS1. The Prime Number Theorem with log-power error from Siegel–Walfisz (own commit)

New file `lean/PsiQ2/SophieGermain/LowerBound/MoebiusPNT.lean`. Wire it into the library root, the axiom audit and `check.sh`. All earlier files are frozen.

1. Define a named `Prop` (no `_obligation` suffix): `pntLogPowerError`. It says that for every A > 0 there is C with |ψ(y) − y| ≤ C·y/(log y)^A for every real y ≥ 2. Use mathlib's or the library's ψ, whichever the existing lemmas use, and say which.
   - **For all y ≥ 2**, not eventually. The induction in WS2 needs that.
   - Below Siegel–Walfisz's threshold, use the trivial bound |ψ(y) − y| ≤ c·y with the constant absorbed through (log y₀)^A.
2. Prove `pntLogPowerError_of_siegelWalfisz : siegelWalfisz_obligation → pntLogPowerError`. Use `theta_bound` (or `thetaAP` at q = 1, a = 0 or 1) for θ, then ψ − θ ≪ √y·(log y)² (elementary; it may already exist in the library or mathlib).

## WS2. The Möbius sum (own commits)

```
theorem moebius_sum_le_of_pnt (h : pntLogPowerError) :
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ B * x / Real.log x ^ A
```

Follow appendix A2. Write M(x) = Σ_{n≤x} μ(n) and R(y) = ψ(y) − ⌊y⌋ = Σ_{b≤y}(Λ(b) − 1).

1. **The identity.** μ·log = −μ ∗ Λ (from Λ = μ ∗ log and the derivation property of log on Dirichlet convolution; mathlib has `log_mul_moebius_eq_vonMangoldt` and relatives). Hence μ·log = −μ ∗ (Λ − 1) − δ.
2. **The split** at b ≤ x^ε:

   Σ_{n≤x} μ(n) log n = M(x) − Σ_{2≤b≤x^ε} (Λ(b) − 1) M(x/b) − Σ_{a<x^{1−ε}} μ(a)[R(x/a) − R(x^ε)] − 1.

   The b = 1 term contributes +M(x).
3. **The log weight.** M(x) log x = Σ μ(n) log n + Σ μ(n) log(x/n), and the second sum equals ∫_1^x M(t)/t dt (or its discrete form, as in Brief 69).
4. **The bounds:**
   - the R-sum is ≪ C_A ε^{−A} x (log x)^{1−A};
   - the b-sum, under the inductive hypothesis, is at most (2ε log x + 3)(1 − ε)^{−A}·B x/(log x)^A, using Σ_{b≤y}(Λ(b) + 1)/b ≤ 2 log y + 3 (reuse Brief 69's Mertens-type bound);
   - the integral is O(B x/(log x)^A).
5. **The induction.** Divide by log x − 1 (x ≥ e²). Choose ε = ε(A) with 2ε(1 − ε)^{−A} ≤ 1/4 and x₀ = x₀(A). Close by strong induction on x, as in Brief 69's WS2.

Reuse Brief 69's induction scaffolding wherever it fits. If a general lemma ("an inequality of this shape for all smaller arguments implies the bound") is cleaner, prove it once and use it for both.

## WS3. The κ = −1 case and the discharge (own commits)

1. **g = f ∗ 1.** For multiplicative f with |f| ≤ 1, g is multiplicative, |g| ≤ τ₂ (|g(n)| ≤ d(n) directly), and g(p) = f(p) + 1. Hence

   Σ_{p≤x} g(p) log p = Σ_{p≤x} f(p) log p + θ(x).

2. **The prime-sum hypothesis for g, for all x ≥ 2.** Assume f satisfies the κ = −1 form of (13.1) with function C, for x ≥ Q.
   - For x ≥ Q, |Σ g(p) log p| ≤ (C(A) + C_θ(A)) x/(log x)^A, from (13.1) and `pntLogPowerError` (its θ-form).
   - For 2 ≤ x < Q, the trivial bound 2θ(x) ≤ 2(log 4)x ≤ 2(log 4)·x·(log Q)^A/(log x)^A.
   - So M_g = C(A) + C_θ(A) + 2(log 4)(log Q)^A works.
3. **Partial sums of g.** Apply `exercise14_8_linear` with k = 2: |Σ_{n≤y} g(n)| ≤ (c₁M_g + c₂) y/(log y)^{A−1} for y ≥ 2.
4. **The hyperbola.** Σ_{n≤x} f(n) = Σ_{ab≤x} g(a)μ(b). Split at √x:
   - the a-range uses `moebius_sum_le_of_pnt`;
   - the b-range uses step 3;
   - the cross term uses both.

   The total is ≪ (B_μ + c₁M_g + c₂)·x/(log x)^{A−2}, with an absolute power of 2 from log(x/a) ≥ ½ log x.
5. **Trading (log Q)^A for log x.** The range x ≥ exp((log Q)^{1+ε}) gives log Q ≤ (log x)^{1/(1+ε)}. Taking A ≥ J + 4 + 3/ε (or what your bookkeeping needs), (log Q)^A/(log x)^{A−2} ≤ (log Q)^{J+1}/(log x)^{J+2}. The constant part is absorbed with (log Q)^{J+1} ≥ (log 2)^{J+1}. The result is the obligation's κ = −1 conclusion, K x (log Q)^{J+1}/(log x)^{J+2}, with K depending only on ε, J and C, uniformly in f and Q.
6. **Endpoints:**

   ```
   theorem theorem13_2_case_neg_one_of_pnt (h : pntLogPowerError) : theorem13_2_case (-1)
   theorem theorem13_2_obligation_of_siegelWalfisz (h : siegelWalfisz_obligation) :
       theorem13_2_obligation          -- via theorem13_2_obligation_iff, theorem13_2_case_zero
   theorem corollary13_4_of_siegelWalfisz (h : siegelWalfisz_obligation) :
       corollary13_4_obligation
   theorem bombieriVinogradov_of_siegelWalfisz (h : siegelWalfisz_obligation) :
       ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
         ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
           ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
             K * x / (Real.log x) ^ A
   ```

   The last two are compositions with Brief 67. Docstrings state the honesty frame.

## WS4. Audit, closure, records (own commits)

- **The obligation audit.** Add the new headlines, extending the audit's lists the way Brief 69 did. Regenerate the baseline deliberately and record why. Expected machine statuses after this brief:
  - `theorem13_2_obligation`: **reduced**;
  - `pntLogPowerError`: reduced;
  - `siegelWalfisz_obligation`: open;
  - the final Bombieri–Vinogradov endpoint's premises are exactly `[siegelWalfisz_obligation]`.

  If the audit says anything else, report it.
- **Closure check.** The final endpoints' dependency closures contain no named hypothesis other than `siegelWalfisz_obligation` as a premise. `theorem13_2_obligation`, `corollary13_4_obligation`, `smallConductorInput_obligation`, `primeInputForThm13_2` and `pntLogPowerError` appear only as proved statements.
- **Records.**
  - The §27 register.
  - `docs/STATUS.md`: the Bombieri–Vinogradov theorem for Λ now assumes Siegel–Walfisz alone.
  - `docs/theorem13_2_plan.md`, marked complete, with D/E not needed.
  - The notebook Brief-70 section, the route note, `docs/INDEX.md` and `ARCHITECTURE.md`.
  - One README sentence: the Bombieri–Vinogradov theorem for Λ is machine-checked **conditional on the Siegel–Walfisz theorem alone**, which is not proved here and is ineffective.

## WS5. Freeze (own commits)

`FINGERPRINT_brief70.txt` wired into `check.sh`. Extend the axiom audit to every new declaration; expected only the standard three. No apostrophe-suffixed names. Then `bash PsiQ2/check.sh`, requiring `CHECK_EXIT:0`. Create the local tag `brief-70` (not pushed), push `master`, and confirm with `ls-remote`.

## Stop rules

- **Partial delivery.** Each of WS1, WS2 and WS3 is a complete result by itself. If a later one stalls, freeze what compiles with every intermediate statement documented, and finish WS4 and WS5 honestly. For example, if WS3 stalls, the deliverable is the Möbius bound from Siegel–Walfisz.
- **No new obligations.** This brief registers nothing with an `_obligation` suffix. `pntLogPowerError` is a named Prop that is proved from Siegel–Walfisz in this brief. If WS1 cannot prove it, stop and report rather than leave it as a free hypothesis on the final endpoints.
- **Never** add a hypothesis to a final endpoint, and never edit a frozen statement.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-70-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources. The Möbius route is the reviewer's derivation, not a citation.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- Proving Siegel–Walfisz, or any zero-free region.
- Theorem 13.2 in general.
- The paper (the reviewer updates it at review).

## Report

- WS0 extraction with page references.
- The statements of `pntLogPowerError`, `moebius_sum_le_of_pnt`, `theorem13_2_case_neg_one_of_pnt` and the final endpoints.
- The obligation-baseline diff, the machine statuses, and the closure check.
- Line count against the estimate: 1500–3000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
