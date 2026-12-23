# Math Atlas: Brief 79

The linear sieve, part 3: 𝔽 and 𝕗 as series, the integral system, the limits, and 𝕗(2) = 0

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 78 machine-checked the functions f_n, with their support (f_n(s) = 0 for s ≥ n + 2), the recursion, and the decay f_n ≤ 2e²κ^{n−1}h with κ = 0.9607. Its sanity script found the series below equal to the registered closed forms to within 2.1·10⁻⁶.

This brief is **Stage C, nodes C1–C4** of the blueprint (§34.2):

- **C1.** 𝔽(s) = 1 + Σ_{n odd} f_n(s) on [1, ∞), and 𝕗(s) = 1 − Σ_{n even} f_n(s) on [2, ∞), with 𝕗 = 0 on (0, 2). Both are continuous.
- **C2.** The system in integral form:
  - s𝔽(s) = A on [1, 3], with A = 3 + 3·Σ_{n odd ≥ 3} f_n(3);
  - s𝔽(s) = A + ∫₃^s 𝕗(t − 1) dt for s ≥ 3;
  - s𝕗(s) = 2𝕗(2) + ∫₂^s 𝔽(t − 1) dt for s ≥ 2.

  (The blueprint's "3A/3" in C2 is a typo for A; correct it in §34.2.)
- **C3.** The limits: |𝔽(s) − 1| and |𝕗(s) − 1| tend to 0 faster than s^{−2}.
- **C4.** 𝕗(2) = 0.

Brief 80 then proves A = 2e^γ (C5) and matches 𝔽 and 𝕗 to the registered closed forms (C6).

**The reviewer's check of the C4 derivation** (on paper, against §34.2):
1. With Q = 𝔽 − 𝕗, C2 gives (sQ(s))′ = −Q(s − 1) for s > 2. For 2 < s ≤ 3 this uses s𝔽 = A, so (s𝔽)′ = 0 = 𝕗(s − 1), because s − 1 ∈ (1, 2] and 𝕗 = 0 below 2. At the single point s = 3 any convention is harmless in integral form.
2. Λ(s) = s(s − 1)Q(s) − ∫_{s−1}^s tQ(t) dt has Λ′ = (2s − 1)Q + s(s − 1)Q′ − sQ(s) + (s − 1)Q(s − 1). Substituting sQ′ = −Q(s − 1) − Q gives Λ′ = 0.
3. By C3, s²Q(s) → 0 and ∫_{s−1}^s tQ → 0, so Λ ≡ 0 on (2, ∞).
4. As s → 2⁺: Q(s) → A/2 − 𝕗(2), and ∫₁² t·(A/t) dt = A. So 0 = 2(A/2 − 𝕗(2)) − A = −2𝕗(2).

It closes. In Lean it is cleaner to avoid derivatives where integral identities suffice. For example, prove Λ constant by writing Λ(s) − Λ(s′) as an integral of zero, from C2's integral forms; or use FTC once. Your choice.

**The honesty frame:**
- Unconditional statements about explicit functions; no obligation changes status.
- The C4 argument is the builder's own derivation (Brief 77), not a citation. Lean checks it.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- §34.2 (Stage C) and §35 of `docs/sg_character_large_sieve.md`, and `docs/linear_sieve_plan.md`.
- `LinearSieveFn.lean`: `fn`, `cLow`, `fn_eq_zero`, `fn_recursion`, `fn_nonneg`, the continuity and monotonicity lemmas, `fn_le_of_odd`, `fn_le_of_even`, `fn_summable_and_tsum_le`, `fn_odd_summable_and_tsum_le`, `hfn`.
- mathlib for series of functions: `continuous_tsum`, `tendstoUniformly_tsum`, `intervalIntegral.hasSum_integral_of_dominated_convergence` or `integral_tsum`, and `Summable.of_nonneg_of_le`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-78` tag** (at `4722e9c`), and verify `master` and the tags `brief-65` to `brief-78` with `git ls-remote`. Create `brief-79` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-79.md`;
- `review/independent_scoring/brief-78-scoring-results.md`;
- the paper `.md` and `.docx` (version 41: the f_n paragraph and reference [15]).

## WS0. Sanity and plan (own commit, before any Lean)

In §36.1 of the notes:
1. Correct the C2 typo in §34.2.
2. **Sanity computation** (extend `scripts/linear_sieve_fn_check.py`; evidence only):
   - A = 3 + 3Σ_{n odd ≥ 3} f_n(3), against 2e^γ = 3.5621448;
   - 𝕗(2), which should be 0;
   - the C2 identities at a few points (s = 2.5, 3.5, 4.5, 6);
   - the decay of 𝔽 − 1 and 𝕗 − 1 at s = 4, 6, 8, 10.
3. Write the C4 proof in the notes in the form you will formalise, integral-identity or FTC.

**Stop rule:** if A, 𝕗(2) or the C2 identities disagree beyond truncation error, stop after WS0 and report.

## WS1. 𝔽 and 𝕗 (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveFF.lean`. Earlier files are frozen.

1. **Definitions (C1),** with `tsum`. Choose a convention off the ranges (𝕗 = 0 on (0, 2), as in the blueprint) and keep it consistent.
2. **Summability and domination,** uniformly on the rays [1, ∞) and [2, ∞), from B6: f_n ≤ 2e²κ^{n−1}h with h bounded on the ray.
3. **Continuity:** 𝔽 on [1, ∞) and 𝕗 on [2, ∞), from uniform convergence of continuous functions.
4. **Bounds:** 𝔽 ≥ 1 and 𝕗 ≤ 1 (from f_n ≥ 0), and explicit bounds |𝔽 − 1|, |𝕗 − 1| ≤ 2e²h(s)/(1 − κ).

## WS2. The integral system (C2) (own commits)

1. **s𝔽(s) = A on [1, 3]** with A = 3 + 3Σ_{n odd ≥ 3} f_n(3). This is exact. For odd n ≥ 3 and s ≤ 3, s·f_n(s) = ∫₃^∞ f_{n−1}(t − 1) dt does not depend on s, and s(1 + f₁(s)) = 3.
2. **s𝔽(s) = A + ∫₃^s 𝕗(t − 1) dt for s ≥ 3,** and **s𝕗(s) = 2𝕗(2) + ∫₂^s 𝔽(t − 1) dt for s ≥ 2,** by termwise integration of the series using `fn_recursion`, with dominated convergence. Here t − 1 ≥ 1 or ≥ 2, inside the domination region.
3. **Derivative forms** where convenient: HasDerivAt (s ↦ s𝔽(s)) (𝕗(s − 1)) s for s > 3 with s − 1 ≠ 2, and HasDerivAt (s ↦ s𝕗(s)) (𝔽(s − 1)) s for s > 2. Only if WS3 uses them.

## WS3. Limits and 𝕗(2) = 0 (C3, C4) (own commits)

1. **C3.** For s ≥ 3, f_n(s) = 0 when n + 2 ≤ s. So |𝔽(s) − 1| and |𝕗(s) − 1| ≤ Σ_{n > s−2} 2e²κ^{n−1}h(s) ≤ C·κ^{s}·h(s). Conclude s²·|𝔽 − 1| → 0 and s²·|𝕗 − 1| → 0, so s²·Q(s) → 0 for Q = 𝔽 − 𝕗. Prove the explicit bound and the limit statements.
2. **C4.** 𝕗(2) = 0, by the argument above, in the form fixed in WS0. Prove also its two corollaries:
   - 𝕗 is continuous on (0, ∞), since 𝕗 = 0 on (0, 2) and 𝕗(2) = 0;
   - s𝕗(s) = ∫₂^s 𝔽(t − 1) dt for s ≥ 2.

## WS4. Audit, records and freeze

**Audit.** Add the headlines (the definitions' summability and continuity, the three C2 identities, C3, C4), all with no premises. Regenerate the baseline deliberately; no existing line changes.

**Records.**
- §36 of the notes, and the corrected §34.2.
- `docs/linear_sieve_plan.md`: mark 79 done.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- **The README "latest frozen brief" line,** refreshed to Brief 79. It still said Brief 77 after Brief 78.

**Freeze.**
- `FINGERPRINT_brief79.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-79`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0's stop rule** is a hard stop.
- **Critical path:** WS1 → WS2 → WS3.
  - If termwise integration (WS2.2) stalls, freeze with WS1 and WS2.1, and record the remaining goal.
  - If C4 stalls, freeze with C1–C3. C4 is then the first item of Brief 80.
- **Never introduce a hypothesis** into a headline to make it close.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-79-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.
- Scripts are evidence only.

## Out of scope

- A = 2e^γ and the matching with `sieveF0` and `sieveSmallF0` (Brief 80).
- The main terms (Brief 81).
- The paper.

## Report

- WS0: the sanity numbers (A, 𝕗(2), the C2 residuals, the decay).
- The statements of C1–C4 as proved, with any convention choices.
- The obligation-baseline diff.
- Line count against the estimate: 1500–2500.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
