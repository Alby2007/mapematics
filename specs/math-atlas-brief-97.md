# Math Atlas: Brief 97

Factor size X^{1/8}, part one: the general margin, the constant comparison at α = 1/8 in Lean, and a plan for re-running the pipeline

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 96 showed, by interval computation (not in Lean), that Chen's weights work at sifting level x^{1/8} with the inputs the project already has (level x^{1/2}).
- **The margin at α = 1/8** is at least 0.0121 with β = 7/24 + 10⁻⁴, and at least 0.0038 with β = 1/3.
- **This is the exponent used** by open expositions of Chen's theorem (Tao's 254A notes, Bordignon–Johnston–Starichkova).
- **The gain:** the factor-size exponent rises from 103/1000 to 1/8, with no new analytic input.

**The arc** is expected to take two to four briefs. This brief does the two parts that decide whether the arc is feasible:
1. the constant comparison at α = 1/8, proved in Lean;
2. an exact plan for re-running the rest of the chain at the new parameters.

It does not attempt the endpoint.

**Hard requirements:**
- **Every frozen file is untouched,** and so are `chenCount_lower`, `chenCountExp_lower`, `chenCountExp2_lower` and `chenMargin_ge`. All new Lean goes in new files.
- **Numerical computation may guide; it may not replace a proof.** The margin bound is proved in Lean, from rational enclosures in the style of `ChenMargin.lean`.
- **Nothing about X^{1/8} is claimed** in the records or the report beyond what a Lean theorem states. The margin alone is not the endpoint.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `ChenMargin.lean`, in full: `chenMargin`, `sieveF0`, `sieveSmallF0`, `chenDelta1`, `chenDelta2`, the enclosure lemmas, `chenMargin_ge`, and the WS3 calculus lemmas from Brief 73.
- `SwitchedDistribution.lean` (`zN`, `yN`, `NS`, `NS_lt_zN_mul_yN_cube`), `ChenDyadic.lean`, `ChenWeight.lean`, `ChenCount.lean` and the Brief 94/95 exponent files.
- Notes §§49–51; `tools/chen_exponent/margin_levels.py`, `run_levels.py`, `margin_interval.py`.
- Paper Theorems 36–41 and their parameters.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-96` tag** (at `e4a9862`), and verify `master` and the tags `brief-65` to `brief-96` with `git ls-remote`. Create `brief-97` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-97.md`;
- `review/independent_scoring/brief-96-scoring-results.md`;
- the paper at v53 (md and docx, already modified in the working tree).

v53 adds two sentences to Theorem 41's remark and corrects reference 18 (pp. 147–182). Theorem 41's statement is unchanged, so the fidelity check should pass after T0. If it does not, fix the catalogue, not the paper.

## WS0. The parameter audit (own commit, records only)

Notes §52.0. List every declaration on the chain from `chenCount_lower` back to the definitions that depends on the parameters. For each, record:
- the declaration and its file;
- which parameter it uses: α (z = x^{1/10}), β (y = x^{997/3000}), the ε of the margin, or a derived constant (5 − 10ε, J = 697, the η budget, and so on);
- whether it is **parametric** (holds for general α, β under stated hypotheses) or **hard-coded**;
- for the hard-coded ones, what a parametric version needs. Classify each as a mechanical generalisation, a new numerical inequality, or a real change in the argument.

Also confirm, from the Lean statements, every constraint on (α, β) that the chain imposes:
- the numerology z·y³ > N;
- the switched-sum ranges (Brief 76's window convolution);
- the exception count;
- the ranges of `linearSieve_proved`.

Check that (1/8, β₈) satisfies all of them for the β₈ chosen in WS1.

**Conclusion:** a list of new files and theorems needed to reach `chenCount8_lower` (or its name), with a size estimate for each, split across the next one to three briefs.

## WS1. The general margin, and its reduction (own commit)

In a new file `ChenMarginGeneral.lean`:
1. **Define `chenMarginGen α β ε`**: Chen's margin as a function of the sifting exponent, the switching exponent and the level slack. It must agree with the integral expression that `margin_levels.py` computes at three equal levels 1/2 − ε. Derive the formula from the project's own pieces: S₁ from the lower linear sieve at s = (1/2 − ε)/α, S₂ as the integral over t ∈ [α, β), and the switched T-term with the δ₁ and δ₂ integrals.
2. **Prove the reduction:** `chenMarginGen (1/10) (997/3000) ε = chenMargin ε`, or the exact relation if the two differ by a normalisation, for the ε the project uses. This identity is the fidelity anchor; the arc does not continue without it.
3. **Check in the notes** that `margin_levels.py` with all levels 1/2 − ε computes the same function, so that its interval values are evidence for the Lean definition.

**If the reduction cannot be proved** (for example, `chenMargin` uses a bound that is not an instance of the general formula), record exactly where the two differ and stop WS1 there. The general margin must be the one the pipeline will use.

## WS2. The constant comparison at α = 1/8 (own commit)

In a new file `ChenMargin8.lean`:
- **Choose rational parameters** β₈ and ε₈, guided by `margin_levels.py`. β₈ must satisfy every WS0 constraint with room, including α + 3β > 1 with the slack the numerology lemma needs. Prefer a β₈ that makes the T-term ranges simple. Record the choice and the interval value of the margin there.
- **Prove `chenMargin8_ge : c₈ ≤ chenMarginGen (1/8) β₈ ε₈`** for an explicit rational c₈ > 0. Aim for c₈ ≥ 1/200 if the interval value allows it; a smaller positive c₈ is acceptable, stated plainly.
- **Reuse `ChenMargin.lean`'s enclosure lemmas wherever they apply.** The arguments of F and f change (s = 4 − 8ε at the main term), so new closed forms or new enclosures will be needed on some ranges. Note that `sieveSmallF0` on [2, 4] is log(s − 1)/s, and that s = 4 − 8ε lies just inside that range. Check which branch every argument falls in.
- **Report the line count.** The reference is `ChenMargin.lean`, at about 2400 lines.

## WS3. The plan (own commit, records only)

Notes §52.3. From WS0, write the plan for the remaining briefs:
- the files to create;
- the theorems in order;
- what is reused unchanged;
- which hard-coded declarations need parametric copies;
- the expected constant K₈ at the end, as evidence, compared with Theorem 41's K.

Name the decision points: places where an inequality might fail at α = 1/8 and the fallback if it does, for example a different β₈, or α slightly below 1/8.

## WS4. Records and freeze

- Notes §52, with a one-paragraph conclusion at the top: whether WS1's reduction and WS2's margin are proved, c₈, the line count, and the number of briefs the plan needs.
- `STATUS`, `README` (one sentence at most), and `ARCHITECTURE.md` for the new files; `docs/corrections.md` if anything corrects an earlier record.
- Audit headlines for the new files, and baseline additions only. These are new HEADLINE lines, with `premises=[]` for the unconditional margin theorems.
- `CHECK_EXIT:0`, including the fidelity check. The new declarations are not in the paper; map them as *supporting*, if the fidelity tooling requires a role.
- **Commit every records edit before the freeze.** Check that the freeze commit's message describes the freeze.
- The local tag `brief-97`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **Never edit a frozen file** or any existing theorem.
- **Never claim X^{1/8}** without the endpoint theorem.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-97-stall.md` with the verbatim goal. WS0 and WS3 still run.
- **Scope guard.** If WS2 is heading well past the size of `ChenMargin.lean` (above about 3500 lines), stop at a compiling state. Record what is proved and what is left as the first item of the next brief.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS0: the parameter audit, summarised, with the counts of parametric and hard-coded declarations, and the constraints at (1/8, β₈).
- WS1: the definition of the general margin, and whether the reduction to `chenMargin` is proved.
- WS2: β₈, ε₈, c₈, the interval value for comparison, and the line count.
- WS3: the plan, brief by brief, and the decision points.
- Freeze results, axioms of the new theorems, commit hashes, and the local tag.
