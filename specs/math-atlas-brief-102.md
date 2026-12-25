# Math Atlas: Brief 102

The last two steps at level ½: the count at X^{13/96} with the same K, and the count at X^{1/8} with a larger K, built on an assembly theorem with the margin budget as a parameter

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 101 mapped the frontier at level ½ (rigorous by interval computation, `frontier.py`):
- **The exponent.** α = 13/96 ≈ 0.135, β = 29/100, grid resolution 1/400, with a new cover threshold 2001/2000 (one new lemma of about 20 lines). This keeps the full 1/200 budget (grid margin ≥ 0.005074), so the same K. It is the largest exponent at that resolution, with a grid the size `SwitchedGrid8.lean` already handles.
- **The constant.** Re-instantiating α = 1/8 at β = 147/500 instead of 3/10 gives a larger grid margin, about 1.5 times the budget, so K₈ ≈ 1.5 K.

Alby has asked for both. Done naively, each would repeat Brief 100's assembly with a different budget. So this brief first proves the assembly **once, with the budget as a parameter**, and then instantiates it twice.

After this brief, work at level ½ stops. Brief 101 showed no weight in the family the Lean core supports passes 0.158. The next arc is the 3/11 route.

**Hard requirements:**
- **Every frozen file and every theorem of Briefs 93–101 is untouched,** including `chenCount8_lower`. All new Lean goes in new files.
- **Each final count states its factor-size condition explicitly** in the statement, as `chenCount8_lower` does. Write out the filter with `(X : ℝ) ^ ((13 : ℝ) / 96) ≤ r` (respectively `(1 : ℝ) / 8`), and give each constant as an explicit expression. Each count also gets an Ω-unfolded companion.
- **Numerics are proved in Lean** from rational tables; the Python scripts guide.
- **No exponent above 13/96 is claimed.** Nothing is called new.

## Read first

- `AGENTS.md`; notes §§52–56.
- `ChenDyadic8.lean` (`dyadicWeighted8_ge`, `dyadicWeighted8_ge_quant` and its budget docstring), `ChenException8.lean`, `ChenCount8.lean`.
- `SwitchedGrid8.lean` (the grids, `cover8_zero`, `cover8_one`, `chenMarginD8_ge`), `SwitchedMassGen.lean` (`switchedWGen_le_gridCol`, `four_mul_add_three_lt_of` and its threshold 201/200), `SwitchedSieveGen.lean`.
- `ChenMarginGeneral.lean`, `ChenMargin8.lean`, `ChenSmallTermGen.lean` (`bracket8_ge`).
- `tools/chen_exponent/frontier.py` and its output for 13/96 and for (1/8, 147/500).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Leave `tmp/fresh-100` alone. Verify `git status`. **Push the `brief-101` tag** (at `c2b0d0f`), and verify `master` and the tags `brief-65` to `brief-101` with `git ls-remote`. Create `brief-102` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-102.md`;
- `review/independent_scoring/brief-101-scoring-results.md`;
- the paper at v55 (md and docx, already modified in the working tree).

v55 changes wording only. Theorem 41's statement is unchanged, so the fidelity check should pass after T0.

## WS1. The assembly with the budget as a parameter (own commit)

New file `ChenAssemblyGen.lean`. Generalise Brief 100's chain from `dyadicWeighted8_ge` to `chenCount8_lower`, for admissible (α, β), with the budget c > 0 as a parameter. Its hypotheses are:
- the sieve-side combined bound (as `chenMainSmallGen_combined`);
- the switched bound with densities D₀ and D₁ (as `switched_upper_normalisedGen`, with the grid mass bounds);
- the margin inequality c + 2·(switched part with D₀, D₁) ≤ bracket(α, β);
- the numerology and exceptional-set facts at (α, β).

Its conclusion, `chenCountGen_lower_of`, is: eventually, (c/(1/100))·vConst·2e^γ/1600·X/(log X)² is at most the count of p ∈ (X, 2X] with p prime, Ω(2p + 1) ≤ 2, and every prime factor of 2p + 1 at least X^α. The proportionality K_α = (c/(1/100))·K in Brief 100's doubled units is Brief 101's, checked against the budget arithmetic; prove it and adjust the statement if the exact form differs.

**Generalise the exceptional set** (`card_dyadicExcGen_le`, `excGen_small`) and V₁ (`V1_zChenGen_ge` is already general).

**Consistency:** derive `chenCount8_lower`'s statement from `chenCountGen_lower_of` at (1/8, 3/10, c = 1/100) with the Brief 99/100 inputs, as a theorem (`chenCount8_lower_of_gen`). This is the check that the general assembly is the one Brief 100 proved.

## WS2. The exponent 13/96, with the same K (own commit)

1. **The cover lemma at threshold 2001/2000,** generalising `four_mul_add_three_lt_of` (Brief 101 estimated about 20 lines). Check, from its statement, the condition (α, β) must meet: α + 3β ≥ 2001/2000 with the ε-slack. For (13/96, 29/100), α + 3β = 13/96 + 87/100 ≈ 1.0054.
2. **The margin** `chenMargin1396_ge : c ≤ chenMarginGen (13/96) (29/100) (1/1000)`, from rational bounds as in `ChenMargin8.lean`. Record which branches apply: s = 0.499·96/13 ≈ 3.685, on f₀'s [2, 4] branch, and the F₀ arguments in [1.54, 2.69], where F₀ = 1/u.
3. **The grids** at resolution 1/400, per-column T₂ rows (and per-column T₁ rows if `frontier.py` used them), with coverings proved using the new cover lemma, and the grid sums D₀ and D₁ as rationals.
4. **The grid margin** `chenMarginD1396_ge`: at least 1/200 (that is, 1/100 in doubled units), against the evidence value ≥ 0.005074.
5. **The instances:** the sieve side and the switched side at (13/96, 29/100). Check every side condition of the general theorems: θ ≤ 6α, α + β ≥ 2/5, 1/10 ≤ α ≤ 1/6, and a + b ≤ 7/10 on every box.
6. **The count `chenCount1396_lower`** with no premises, in the explicit form, with K = vConst·2e^γ/1600, plus `chenCount1396_lower_omega` and `chenCount1396_eq`.

**Decision point.** If the grid margin falls below 1/200, prove the largest rational budget it supports and state the smaller constant explicitly. Do not change α.

## WS3. The constant at 1/8: β = 147/500 (own commit)

1. **Evidence first:** run `frontier.py` at (1/8, 147/500) and record the exact margin, the grid margin at 1/400 and the supported budget c₈′. Check the side conditions: α + 3β = 1/8 + 441/500 = 1.007 ≥ 201/200, so the existing cover lemma applies; α + β = 0.419 ≥ 2/5.
2. **The margin, grids and grid margin** at (1/8, 147/500), as in WS2. Prove a rational budget c₈′ as large as the tables allow, expected about 3/400.
3. **The count `chenCount8b_lower`** with no premises: the same explicit counted set as `chenCount8_lower`, with constant (c₈′/(1/100))·vConst·2e^γ/1600 written out. Also `_omega`, and a corollary stating the ratio to K as a rational.

## WS4. Consistency (own commit)

- `chenCount1396_le_chenCount8 : chenCount1396 X ≤ chenCount8 X` for X ≥ 1, and the full chain down to `chenCount`.
- From `chenCount8b_lower`: `chenCount8_lower`'s statement with the larger constant, as a corollary. `chenCount8_lower` itself stays as it is.
- The Brief 90 endpoint re-derived from `chenCount1396_lower`.

## WS5. Records and freeze

- Notes §57, with a one-paragraph conclusion at the top: the general assembly; 13/96 with its K; 1/8 with its K₈′; and the statement that level-½ work ends here, citing Brief 101's 0.158 ceiling for the supported weight family.
- Sanity anchors in `SanityChen1396.lean`.
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`, the endpoint map, and audit headlines. **Baseline: additions only.** The conditional forms list their obligations; the headlines have `premises=[]`.
- **Fidelity:** the paper does not yet state these counts. Map them under Theorem 41 as *supporting*, and regenerate.
- `CHECK_EXIT:0`, including the fidelity check. Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-102`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.** In the report, propose the Theorem 41 revision for the reviewer: which count to state (13/96 with K, or 1/8 with K₈′, or both).

## Stop rules

- **Never edit a frozen file** or any existing theorem.
- **No hidden condition** in any final count statement.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-102-stall.md` with the verbatim goal.
- **Scope guard.** The estimate is about 3,000 lines (WS1 about 500, WS2 about 1,500, WS3 about 900). If it is heading above about 4,500, stop at a compiling state after WS2 and leave WS3 to the next brief.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS1: `chenCountGen_lower_of` as stated, the proportionality, and the consistency theorem.
- WS2: the cover lemma; the margin and grid margin at 13/96; `chenCount1396_lower` verbatim.
- WS3: the evidence; the proved c₈′; `chenCount8b_lower` verbatim, and the ratio to K.
- WS4: the chain and the corollaries.
- Line counts; freeze results; the axioms of both headlines; commit hashes; the local tag; and the proposed paper text.
