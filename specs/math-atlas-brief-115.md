# Math Atlas: Brief 115

A computation and scoping brief, no Lean: how far can the **unconditional** exponent (now X^{13/96}, Theorem 41) be pushed at level ½ by trading the constant K for exponent? Brief 114 showed that, at level 4/7, finer grids and exact densities reach exponents the formal grid cannot. The same lever may work at level ½, where nothing is conditional.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

What is already known at level ½ (notes §56):
- **Theorem 41** keeps the full budget (constant K) at 13/96 ≈ 0.1354, the largest exponent that does so at grid resolution 1/400 (§56.1).
- **The exact-density margin** of Chen's weight is positive at 3/20 (≥ 0.000265, rigorous by interval computation). No admissible weight has a positive margin at any α ≥ 0.158 (§56.2). So the positive-margin threshold lies in (0.150, 0.158).
- With fine grids, the full budget reaches about 0.139 (§56.1). Option (b) of §56.3 ("trade the constant for a little exponent") was never carried out.

**The question.** What is the largest exponent the library could actually prove unconditionally, at a positive margin with a smaller constant, and what would it cost in Lean? Two routes:
- **(G)** finer per-column grids and a cover threshold closer to 1, with the existing lemmas;
- **(I)** a new lemma comparing the grid sum with the exact switched-density integral, with an explicit error, so the margin can use the exact densities.

**Hard requirements:**
- **No Lean.** Python only, scripts under the gitignored `tmp/b115/`, results in the notes. No `.lean`, fingerprint or baseline change.
- **Rigour labels.** A margin at a reported point must be interval-rigorous. Searches may be floating point and must say so. Every number is "our analysis, not in Lean".
- **Brief 114's lesson.** Every exact-density value must be shown converged: report the enclosure at n and at 4n, and use only bounds that have stabilised. A coarse enclosure inside a search produced wrong rows in Brief 113.
- Nothing is called new. Any smaller constant must be stated as smaller, with its value.

## Read first

- `AGENTS.md`; notes §§55–57 (the level-½ frontier, the weight family, option (b)), §69 (Brief 114's method, lever 5, and the corrections entry).
- `tools/chen_exponent/frontier.py`, `margin_interval.py` and `tmp/b114/margin.py`: reuse them. The model must be exactly what `chenMarginGen` and Theorem 41's assembly (`ChenCount1396.lean`, `SwitchedGrid1396.lean`, `ChenChain1396.lean`) consume. That includes β > α, the upper-sieve S₂ term, the D₀ and D₁ grid sums and the cover threshold `four_mul_add_three_lt_of`.
- How the count's constant depends on the margin c: Theorem 41's K comes from budget c = 1/100 in doubled units, and the notes record K_c = (c/(1/100))·K. Confirm this from the Lean statement of the assembly (read it; do not change it).

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop and report; delete nothing. Verify `git status`. **Push the `brief-114` tag** (at `b7d7f38`), and verify `master` and the tags `brief-65` to `brief-114` with `git ls-remote`. Create `brief-115` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-115.md`;
- `review/independent_scoring/brief-114-scoring-results.md`;
- the paper at v61 (md and docx, already modified in the working tree).

v61 corrects the 4/7 sentence and the least-level sentence of the remark after Theorem 42, and sets §10's tag to brief-114. Run `check.sh` after T0; regenerate the fidelity catalogue if it is only out of date.

## WS1. Reproduce (notes §70.1)

Reproduce, with the scripts reused:
- Theorem 41's point (α = 13/96, its β, its grid) and its proved margin;
- the exact-density margin at 3/20 (≥ 0.000265) and the upper bound −0.0000466 at 0.158 for Chen's coefficients;
- the full-budget value about 0.139 with fine grids.

If any value does not reproduce, **stop and report**.

## WS2. The exact-density frontier at level ½ (notes §70.2)

With the best β (searched, floating point; then a rigorous margin at the reported β):
- the largest α with a **positive** margin, to 4 decimals, with the margin converged (n and 4n);
- for budgets c = 1/200, 1/400, 1/1000, 1/4000 and 1/10000 (in `chenMarginGen` units), the largest α keeping margin ≥ c, and the resulting constant as a multiple of K.

A table: budget, largest α, constant/K.

## WS3. Route (G): what grids can reach (notes §70.3)

For grid resolutions 1/400, 1/800, 1/1600, 1/3200 and 1/6400, each with the cover threshold 201/200 and with 1 + 10⁻³, 1 + 10⁻⁴ and 1 + 10⁻⁵, give:
- the number of columns and cells (the Lean cost driver; Theorem 41's grid has 25 columns and 494 cells at 13/96);
- the largest α with a positive rigorous margin, and with margins 1/1000 and 1/4000;
- for each, the simplest fraction at or just below that α (small denominator) and its rigorous margin.

Then the **practical frontier**: the best exponent reachable with at most about 2,000 cells and at most about 10,000 cells. Base the cost estimate on how Briefs 102 and 110 handled 494 cells: how the cells are enumerated and checked in Lean, and the build time. Report the build-time assumption.

## WS4. Route (I): the integral-comparison lemma, scoped (notes §70.4)

Describe, without writing Lean, the lemma that would replace a grid by the exact integral:
- its statement: the grid sum at resolution 1/R is at most the exact integral plus an explicit C/R, uniformly in the parameters the assembly uses;
- the analytic facts it needs (monotonicity of the integrand in each variable on the relevant region, which the scripts already use for the interval enclosures; integrability; the boundary at the cover);
- what mathlib provides (Riemann sums and monotone functions, `intervalIntegral`, `MonotoneOn.integral_le_sum` and relatives, at the pinned version). Name the lemmas you find; do not guess names;
- a size estimate in briefs with a band.

Then the exponent route (I) reaches: the WS2 frontier at the chosen budget, less what C/R costs at a feasible R.

## WS5. Conclusion (notes §70, a paragraph at the top)

A table of options, each with:
- the exponent;
- the constant as a multiple of K;
- the route (G or I) and its Lean cost in briefs;
- rigorous or floating point.

Include at least:
- the best clean exponent by route (G) within about 2,000 cells;
- the best within about 10,000 cells;
- the best by route (I).

State plainly how much each gains over 13/96 and what it costs in the constant. **The decision to formalise is Alby's.**

## WS6. Records and freeze

- Notes §70, with the conclusion at the top.
- `STATUS` and `README`: one sentence, with Theorem 41 unchanged.
- No change to the baseline, fingerprints or Lean. `CHECK_EXIT:0`.
- Commit every records edit before the freeze. The local tag `brief-115`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- If WS1 does not reproduce, stop and report.
- **Never claim** that a computation proves an exponent, or present a smaller constant as the same K.
- No Lean changes of any kind.

## Constraints

- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib.

## Report

- T0 and the fidelity check against v61.
- WS1: the reproduction table.
- WS2: the frontier and the budget table, with convergence shown.
- WS3: the grid table and the practical frontier.
- WS4: the lemma, the mathlib lemmas found, and the size estimate.
- WS5: the options table.
- Freeze results, commit hashes, and the local tag.
