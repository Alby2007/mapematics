# Math Atlas: Brief 73

The Chen margin, rigorously: a machine-checked positive lower bound for Chen's constant comparison at a fixed ε

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 72 crossed from analytic estimates to a positive count of primes, with Ω(2p + 1) ≤ 7. Getting to P₂ (Chen's theorem for 2p + 1) needs three more things (`docs/chen_positivity_plan.md`):
1. the **margin**: Chen's weighted sum is positive because one explicit combination of sieve-function values is positive;
2. the linear sieve;
3. the switched sums.

In `ChenSieveOutputInput` the margin is currently the bare hypothesis `margin_pos : 0 < 2c₁ − c₂ − c₃ − 2c₄`, on packaging constants. This brief turns it into a **theorem about explicit functions**.

**The quantity** ([MS2017] Appendix A, p. 33, extracted in §28.2 of `docs/sg_character_large_sieve.md`). Write F₀ = F/(2e^γ) and f₀ = f/(2e^γ) for the normalised linear-sieve functions. On the ranges used, they have the closed forms derived in §28.2 from the delay-differential system:

- F₀(s) = 1/s for 1 ≤ s ≤ 3;
- F₀(s) = (1 + I(s))/s for 3 ≤ s ≤ 5, where I(s) = ∫_2^{s−1} log(u − 1)/u du;
- f₀(s) = log(s − 1)/s for 2 ≤ s ≤ 4;
- f₀(s) = (log(s − 1) + ∫_3^{s−1} I(t)/t dt)/s for 4 ≤ s ≤ 6.

The densities (6.3) of [MS2017] are

- δ₁(ε) = ∫_{1/10}^{1/3−ε} ∫_{1/3−ε}^{(1−α₁)/2} dα₂ dα₁ / (α₁α₂(1 − α₁ − α₂)),
- δ₂(ε) = ∫_{1/3−ε}^{1/3} ∫_{α₁}^{(1−α₁)/2} dα₂ dα₁ / (α₁α₂(1 − α₁ − α₂)).

The margin at ε is

M(ε) = f₀(5 − 10ε) − ½ ∫_{1/10}^{1/3−ε} F₀(5 − 10ε − 10t) dt/t − (3/5)·F₀(3 − 6ε)·(½δ₁(ε) + δ₂(ε)).

The weights follow S = S₁ − ½S₂ − ½T₁ − T₂ (p. 31), and V(x^{1/6})/V(x^{1/10}) → 3/5 (p. 33). The coefficient 1 on δ₂ is the conservative reading. If WS0 finds the printed coefficient is ½, the theorem with 1 implies it, since δ₂ ≥ 0.

**The reviewer's independent computation** (mpmath, 25 digits; not rigorous):

| ε | f₀(5−10ε) | ∫F₀ dt/t | δ₁ | δ₂ | M(ε) | 2e^γ·M(ε) |
|---|---|---|---|---|---|---|
| 0 | 0.280236 | 0.427797 | 0.490995 | 0 | 0.017238 | 0.061404 |
| **1/1000** | **0.280223** | **0.427258** | **0.498770** | **0.0000205** | **0.016613** | 0.059177 |
| 1/100 | 0.280087 | 0.422339 | 0.566002 | 0.002026 | 0.010749 | 0.038288 |

The ε = 0 row agrees with Brief 71's 0.0614040.

**Target:** M(1/1000) ≥ 1/100. That leaves about 0.0066 of slack for the enclosure errors, and an explicit positive margin for the later assembly to absorb its O(ε) and o(1) losses.

**The honesty frame:**
- This is **unconditional**: a numerical inequality about explicit real functions.
- **By itself it does not make Chen's weighted sum positive.** That still needs the linear sieve, which gives the sieve-output estimates with these constants, and the switched-sums distribution.
- It identifies f₀ and F₀ with the book's sieve functions only through the closed forms. WS3 checks the closed forms against the delay-differential system.
- Nothing is called new. The positivity of Chen's constant is classical; [MS2017] cites Halberstam–Richert ch. 11 for it.

## Read first

- `AGENTS.md`.
- §28.2 of `docs/sg_character_large_sieve.md` (the sieve functions, the assembly table, the margin), and `docs/chen_positivity_plan.md` ("Brief 74" there is this brief).
- `ChenSieveOutputChain.lean` (`margin_pos`), and the project's earlier rational bounds for log 2 (Corollary 12's 0.6931471803 < log 2 < 0.6931471808) and any log 3 or log 5 bounds in the library.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-72` tag** (at `85f7850`), and verify `master` and the tags `brief-65` to `brief-72` with `git ls-remote`. Create this brief's tag `brief-73` locally at the end and do not push it. Push `master` at the end.

## T0. Housekeeping (two commits)

1. **Records fix (its own commit).** The working tree has your post-freeze edit to `README.md`: "Current status" says Brief 72, and the fingerprint range reads 60–72. Commit it as a records fix, with a message saying so.
2. **Reviewer files (one commit, unchanged):**
   - `specs/math-atlas-brief-73.md`;
   - `review/independent_scoring/brief-72-scoring-results.md`;
   - the paper `.md` and `.docx` (version 34: Theorems 34 and 35).

## WS0. Extraction check (own commit, before any Lean)

Into a new §30.1 of the notes, verbatim from [MS2017] pp. 30–33 (arXiv v2):
- the weighted sum S = S₁ − ½S₂ − ½T₁ − T₂;
- the final inequality on p. 33 at ε > 0, **including the exact coefficient on the T₂ (δ(B₂)) term**;
- the ratio 3/5;
- the densities (6.3) (p. 16).

Confirm that M(ε) above is the paper's quantity, or a conservative strengthening of it. If the paper's expression differs in any other way (a term, a range, a normalisation), **stop and report before WS1**.

## WS1. Definitions and closed-form facts (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/ChenMargin.lean`. Wire it into the library root, the axiom audit and `check.sh`. All earlier files are frozen.

1. Define `sieveF0`, `sieveSmallF0` and `chenDelta1`/`chenDelta2` exactly as above, on the stated ranges, with `intervalIntegral`. Define `chenMargin ε`.
2. **Reduce the double integrals to single ones where possible**, with machine-checked equalities. The inner integral of δ₁ is (1/c)·log(α₂/(c − α₂)) evaluated between the limits, where c = 1 − α₁. So

   δ₁(ε) = ∫_{1/10}^{1/3−ε} −log((1/3 − ε)/(2/3 + ε − α₁)) / (α₁(1 − α₁)) dα₁,

   and the same for δ₂.
3. **Split the S₂ integral** at t = 1/5. On [1/5, 1/3 − ε], s = 5 − 10ε − 10t ≤ 3, so F₀ = 1/s and the integral has a closed form in logarithms. On [1/10, 1/5], F₀ involves I(s), with s ∈ [3, 4] and s − 1 ≤ 3.
4. **Monotonicity facts** for the enclosures, each its own lemma:
   - log(u − 1)/u is increasing on [2, 4];
   - I is increasing;
   - each integrand used is monotone on its interval, or split into monotone pieces.

## WS2. Rigorous enclosures (own commits)

Prove explicit rational bounds:

- f₀(5 − 1/100) ≥ a lower bound L₁;
- ∫_{1/10}^{1/3−1/1000} F₀(4.99 − 10t) dt/t ≤ an upper bound U₂;
- F₀(3 − 6/1000) = 1/2.994 exactly;
- δ₁(1/1000) ≤ U₃;
- δ₂(1/1000) ≤ U₄. A crude bound suffices: δ₂ < 0.001 contributes under 0.0004.

The targets above leave room. As a guide, L₁ ≥ 0.2795, U₂ ≤ 0.4285, U₃ ≤ 0.505 and U₄ ≤ 0.001 give M ≥ 0.2795 − 0.21425 − 0.2004·(0.2525 + 0.001) > 0.0144 > 1/100.

Use monotone Riemann sums (upper and lower step functions, via `intervalIntegral.integral_mono_on`) on enough subintervals, with rational bounds for log at the step points. Log bounds may come from series with explicit remainders, or from `Real.log_le_sub_one_of_pos` and `Real.add_one_le_exp` style inequalities. Reuse the library's log 2 bounds. Keep every numerical constant rational and every inequality a `norm_num` or `linarith` goal over ℚ-valued expressions. No `native_decide`, which is forbidden; `decide` on small goals is fine.

## WS3. Consistency with the sieve-function system (own commit)

The closed forms are derivations, not printed text. On the ranges used, prove that the defined functions satisfy the system of §28.2 item 1:
- sF₀(s) = 1 on [1, 3];
- sf₀(s) = 0 on [1, 2];
- (sF₀(s))′ = f₀(s − 1) on (3, 5);
- (sf₀(s))′ = F₀(s − 1) on (2, 6);
- continuity at the joins s = 3 and s = 4.

Use FTC (`intervalIntegral.integral_hasDerivAt_right`) and the closed forms. This is what later lets a registered linear-sieve statement quote F and f by these closed forms faithfully. If one derivative identity resists, record it and continue; it is not on the critical path for M ≥ 1/100.

## WS4. The margin theorem (own commit)

```
theorem chenMargin_ge : (1 : ℝ) / 100 ≤ chenMargin (1 / 1000)
theorem chenMargin_pos : 0 < chenMargin (1 / 1000)
```

Also prove the un-normalised form with 2e^γ factored out (`Real.eulerMascheroniConstant`), as `0 < 2 * exp γ * chenMargin (1/1000)`. It is trivial, but it records that γ plays no role in the sign.

## WS5. Audit, records and freeze (own commits)

- **Audit.** Add the headlines (`chenMargin_ge` and the WS3 identities) and regenerate the baseline deliberately. They have no premises. No status of any obligation changes.
- **Records.**
  - The §30 register.
  - `docs/STATUS.md`: an unconditional numerical result, with a note that it does not alone prove positivity.
  - `docs/chen_positivity_plan.md`: mark this brief done, and record the explicit margin available for the assembly brief.
  - The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
  - One README sentence: Chen's constant comparison is machine-checked as M(1/1000) ≥ 1/100. It is unconditional, but by itself it does not prove the weighted sum positive; the linear sieve and the switched sums are still needed.
- **Freeze.** `FINGERPRINT_brief73.txt` wired into `check.sh`; the axiom audit extended (standard three only); no apostrophe-suffixed names; `bash PsiQ2/check.sh` with `CHECK_EXIT:0`; the local tag `brief-73` (not pushed); push `master`; confirm with `ls-remote`. **Commit every records edit before the freeze**, including the README.

## Stop rules

- **The expression.** If WS0 finds the paper's margin differs from M(ε) other than conservatively, stop before WS1.
- **The numbers.** If the enclosures cannot reach 1/100 at ε = 1/1000 with a reasonable number of subintervals (say up to 200 per integral), prove the best explicit positive bound you can reach and report it. **Never change ε silently**; if you choose another ε, record why.
- **Partial delivery.** WS1 + WS2 + WS4 are the critical path, and WS3 is not. If WS3 stalls, freeze without it and record what remains.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-73-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; extraction is done at the page.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- The linear sieve and its registration, the assembly into `ChenSieveOutputInput`, and the switched sums (later briefs).
- The paper (the reviewer updates it at review).

## Report

- WS0: the p. 33 expression verbatim, and the coefficient on the δ(B₂) term.
- The definitions, the single-integral reductions, the enclosures with their rational bounds and subinterval counts, and which WS3 identities closed.
- The margin theorem's statement and the bound reached.
- The obligation-baseline diff.
- Line count against the estimate: 1500–3000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
