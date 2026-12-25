# Math Atlas: Brief 101

The exponent frontier: how far past X^{1/8} the current method goes, at what cost to K, and whether any other weight beats 0.15 at level ½. Also the fidelity regeneration for paper v54.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Briefs 97–100 proved `chenCount8_lower`: factors at least X^{1/8}, with the same K as Theorem 41. They built the sieve and switched estimates **for general (α, β)**, so a further exponent needs only new numerics: the margin, the grid tables and the assembly instance.

Before spending Lean briefs, this brief maps the frontier. What is known so far:
- **The exact margin with the best β** (Brief 94, by interval computation): 0.0121 at α = 1/8, 0.0086 at 2/15, 0.0055 at 7/50, 0.0004 at 3/20, and negative at 4/25.
- **The grid overshoot at 1/8** (Briefs 98–99) cost about 0.005 at resolution 1/400 with per-column T₂ rows. The reviewer's rough extrapolation is that the full 1/200 budget, and so the same K, survives only to about 2/15, and that 0.14 is positive only with a much smaller K. **This extrapolation is to be tested, not assumed.**
- **The structural ceiling at level ½** is α < 1/4 (s > 2). Between 0.15 and 1/4 the margin fails because the switched term grows like 6α. Whether another weight gets past 0.15 is open.

**This brief is records only, apart from the fidelity regeneration. No new Lean theorems.**

**Hard requirements:**
- **No Lean changes** except what WS0's fidelity regeneration requires. Every frozen file and every theorem of Briefs 93–100 untouched.
- **Rigour labels:** "rigorous by interval computation" only if every step is bounded; floating point is "evidence". Nothing outside Lean is called a Lean result.
- **No exponent claimed** beyond 1/8.
- **Literature claims need opened sources and pages.** The builder's own reasoning is labelled "our analysis, not from a source".
- Nothing is called new.

## Read first

- `AGENTS.md`; notes §§49–55.
- `tools/chen_exponent/`: `margin_interval.py`, `margin_levels.py`, `run_levels.py`, `grid8_evidence.py`, `param_scan.py`.
- `ChenMarginGeneral.lean`, `ChenMargin8.lean`, `SwitchedGrid8.lean` (the grids, `chenMarginD8_ge`), `SwitchedMassGen.lean` (`switchedWGen_le_gridCol`), `ChenWeight.lean` (`chenWeight2_pos_isAlmostPrime`, the combinatorial core), and `ChenCount8.lean`.
- Paper v54, Theorem 41 and its remark.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Leave `tmp/fresh-100` alone; deleting it is Alby's call. Verify `git status`. **Push the `brief-100` tag** (at `72e7167`), and verify `master` and the tags `brief-65` to `brief-100` with `git ls-remote`. Create `brief-101` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-101.md`;
- `review/independent_scoring/brief-100-scoring-results.md`;
- the paper at v54 (md and docx, already modified in the working tree).

**v54 changes Theorem 41's printed statement** to X<sup>1/8</sup>. `FIDELITY_STATEMENTS.md` becomes stale, and the fidelity check fails after T0. WS0 fixes it.

## WS0. Fidelity after T0 (own commit)

- **In `fidelity_map.tsv`:**
  - give `chenCount8_lower` and `chenCount8_lower_omega` the role *statement* under Theorem 41;
  - give `chenCount_lower`, `chenCount_lower_plain` and `chenCountUpTo_lower` the role that matches v54: they are now the X<sup>1/10</sup> count, which v54's proof sketch and remark name as implied;
  - give `chenCount8_chain` *supporting*.
- **Regenerate `FIDELITY_STATEMENTS.md`** with `tools/gen_fidelity.py`.
- **Re-check the Theorem 41 verdict** in `docs/fidelity_audit.md`. It is expected to be exact: X<sup>1/8</sup>, the same K and X₀ not effective, matching the Lean statement. Record the result.
- **Read v54's proof sketch and remark against the Lean.** Check the claims that the general estimates exist, that the margin budget is the same, and that the X<sup>1/8</sup> count implies the X<sup>1/10</sup> one with the same K. Report any wording that overstates, for the reviewer to fix. Do not edit the paper.

## WS1. The frontier with the current weight (own commit)

Generalise `grid8_evidence.py` into `frontier.py`, for general (α, β).
- **Grids:** per-column rows on **both** the T₁ and T₂ grids. Use uniform resolutions 1/400, 1/800 and 1/1600, and at least one non-uniform grid, finer where the density integrand is largest.
- **Regression:** reproduce the proved (1/8, 3/10) values exactly (D₀⁸ ≈ 0.578442, D₁⁸ ≈ 0.027763, grid margin ≈ 0.00645).

For α ∈ {2/15, 1/7, 0.145, 3/20}, each with the best admissible β (searched over the constraints of §52.0: α + 3β ≥ 201/200, α + β ≥ 2/5, β ≤ θ − α, θ ≤ 6α):
1. **The exact margin** `chenMarginGen α β (1/1000)`, rigorous by interval computation.
2. **The grid margin** at each resolution, as evidence. Also give a rigorous upper bound on the grid sums where cheap.
3. **The budget it supports.** The full 1/200 budget keeps K. A smaller budget c gives K_α = K·(c/(1/200)) under the Brief 100 η split. Check that proportionality against `dyadicWeighted8_ge_quant`'s budget arithmetic before using it.
4. **Lean cost.** The number of grid columns and rows, so the number of `norm_num` table lemmas, against `SwitchedGrid8.lean`'s 593 lines at 1/400. Whether the margin proof stays on the simple branches (f₀ on [2, 4] and F₀ = 1/u) at that α. Estimated briefs to a `chenCountα_lower`.

**Conclusion:**
- the largest α (rational, denominator ≤ 100) that keeps the full 1/200 budget, so the same K, at a grid resolution feasible in Lean;
- the largest α with any positive budget, and its K_α;
- the cost of each.

## WS2. Other weights at level ½ (own commit)

The question is whether any weight gets the margin positive beyond α = 0.15 at level x^{1/2}. Test it in the same interval framework.

1. **Chen's weight with free coefficients:** w = 1 − λ·Σ_{z≤q<y} 1 − μ·(triple terms). First derive, from `ChenWeight.lean`'s combinatorial argument, the range of (λ, μ) for which positive weight still forces Ω(2p + 1) ≤ 2 with all factors ≥ z. That is the constraint the Lean combinatorial core imposes; state it exactly, as our analysis. Then optimise the margin over (λ, μ, β) within that range at α ∈ {0.15, 0.17, 0.2}.
2. **Weights from opened sources.** Look for weighted-sieve constructions for Chen-type problems with an explicit factor-size conclusion above x^{1/8} at level ½, for example later papers on Chen's theorem with additional switched terms. For each one opened, record its weight, level and conclusion, with pages, and test it in the framework if it fits. Record every source tried.
3. **A theoretical bound, if derivable:** an argument (our analysis) for why weights of Chen's shape cannot pass some α* < 1/4 at level ½, or a statement that none was found.

**Conclusion:** the best α found at level ½ by any tested weight, with its rigour label, or "no tested weight passes 0.15".

## WS3. Recommendation (own commit)

Notes §56. Rank the options by gain against cost:
- **(a)** the current weight at WS1's largest full-budget α;
- **(b)** the current weight at the largest positive-budget α, with K_α;
- **(c)** a new weight from WS2, if any passes 0.15, with an estimate of the Lean cost: a new combinatorial core and a new margin;
- **(d)** the level-above-½ route to 3/11 (Brief 96), unchanged, needing *Opera de Cribro* §25.6 and a BFI-type theorem for the class −2̄ mod d.

The decision is Alby's.

## WS4. Records and freeze

- Notes §56, with a one-paragraph conclusion at the top.
- `STATUS`, `README` (one sentence at most); `docs/corrections.md` if anything corrects an earlier record.
- `CHECK_EXIT:0`, **including the fidelity check after WS0**. The baseline is unchanged unless WS0 needs an entry.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-101`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No new Lean theorems.** No claim of any exponent above 1/8.
- **Never label an inequality "rigorous"** unless every step is bounded.
- **Do not reconstruct a source's argument from memory** and attribute it to the source.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS0: the fidelity map changes, the regenerated catalogue, the Theorem 41 verdict, and any v54 wording to fix.
- WS1: the table (α, best β, exact margin, grid margin by resolution, supported budget, K_α/K, Lean cost), and the two conclusions.
- WS2: the (λ, μ) constraint and its optimum; the sources tried; the best α at level ½.
- WS3: the ranked recommendation.
- Freeze results, commit hashes, and the local tag.
