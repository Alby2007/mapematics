# Math Atlas: Brief 99

Factor size X^{1/8}, part three: the switched side for general (α, β), with per-column density grids, at (1/8, 3/10)

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Briefs 97 and 98 proved:
- the general margin and its value at α = 1/8 (`chenMargin8_ge`, ≥ 1/200);
- the sieve side for general (α, β), with instances at (1/8, 3/10) (`chenMainSmall8_combined_proved`, `bracket8_ge`).

What remains before assembly (Brief 100) is the **switched side**:
- the switched triples;
- their distribution (Brief 76's window convolution);
- the switched upper sieve and the ratio V(x^{1/6})/V(x^α) → 6α;
- the density bounds that replace δ₁ and δ₂ in the margin.

**The one real risk is the density grids.** Brief 98's evidence (`grid8_evidence.py`, re-run by the reviewer) shows:
- **The frozen grid scheme fails at 1/8:** margin −0.00004 at resolution 1/200. Its shared T₂ rows count pairs in both orders, which nearly doubles δ₂.
- **Per-column rows,** where each column's rows start at its own a_i, give margin 0.00645 at resolution 1/400. That is above the 1/200 budget, so the final constant can match Theorem 41's.

**This brief does the risky part first.**

**Hard requirements:**
- **Every frozen file is untouched,** and every existing theorem, including `switchedW_le_grid` and the Brief 97/98 results. All new Lean goes in new files.
- **No count at X^{1/8} is claimed.**
- **Conditional theorems take the obligations as explicit premises.** Unconditional `_proved` instances are added for the headline forms.
- **Numerical bounds** are proved in Lean from rational tables. The Python script guides; it does not prove.
- Nothing is called new.

## Read first

- `AGENTS.md`; notes §§52–53.
- `SwitchedDistribution.lean` (212 lines: `switchedTriples`, `switchedA`, `switchedW`, `switchedRemSum`, `switchedDistribution_obligation`).
- `SwitchedMass.lean` (1,172 lines: `tripleSet`, `piece`, `switchedW_le_boxes`, `fiber_le_box`, `gridSum`, `switchedW_le_grid`, `four_mul_add_three_lt_of`, the grids `grid0a`, `grid0b`, `grid0K`, `grid1a` and their column tables).
- `SwitchedBV.lean` (1,315 lines: `pairOK`, `switchedAlpha`, `switchedBeta`, `rpow_two_fifths_le_zN_mul_yN`, `zN_facts`, `switchedDistribution_of_siegelWalfisz`).
- `SwitchedSieve.lean` (904 lines: `ySw`, `switched_upper`, `switched_upper_normalised`, `V1_ratio_tendsto_chen`).
- `ChenParamsGen.lean`, `ChenSmallTermGen.lean` (`bracket8_ge`), `ChenMarginGeneral.lean`, and `tools/chen_exponent/grid8_evidence.py`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-98` tag** (at `06f0d1e`), and verify `master` and the tags `brief-65` to `brief-98` with `git ls-remote`. Create `brief-99` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-99.md`;
- `review/independent_scoring/brief-98-scoring-results.md`.

No paper.

## WS1. General switched definitions (own commit)

New file `SwitchedDistributionGen.lean`:
- **General definitions:** `switchedTriplesGen α β j x m`, `switchedAGen`, `switchedWGen`, `switchedRemSumGen` and `switchedDistributionGen_obligation α β`. They are the frozen ones with `zN` and `yN` replaced by `zGen α` and `yGen β`.
- **Anchors** at (1/10, 997/3000), by `rfl` or a short proof: each general definition equals the frozen one.

## WS2. The density grids: the risk first (own commit)

New file `SwitchedMassGen.lean`:
1. **The general triple set and boxes:** `tripleSetGen` and the box lemmas (`switchedW_le_boxes`, `fiber_le_box`) for general (α, β).
2. **The per-column grid lemma `switchedWGen_le_gridCol`.** It is `switchedW_le_grid` with the row sequence indexed by column (b : ℕ → ℕ → ℝ, rows b i k for column i), and `gridSumCol` in place of `gridSum`. The hypotheses become per-column:
   - b i increasing on range (K i);
   - a (i + 1) + b i (k + 1) ≤ 7/10;
   - the covering, with t.2.1 ∈ piece (b i) x k.
   **Consistency:** derive `switchedW_le_grid`'s statement at the frozen parameters as the special case b i = b, as a theorem.
3. **The tables at (1/8, 3/10), resolution 1/400:**
   - the T₁ grid (j = 0) over p₁ ∈ [x^{1/8}, x^{3/10}), giving D₀⁸ ≥ δ₁(1/8, 3/10);
   - the T₂ grid (j = 1) with **per-column (triangular) rows starting at each column's a_i**, giving D₁⁸ ≥ δ₂(3/10).
   State the coverings and prove them, using `four_mul_add_three_lt_of` or its generalisation for the numerology α + 3β ≥ 201/200. State D₀⁸ and D₁⁸ as rationals. Check them against `grid8_evidence.py`, which gives evidence values D₀ ≈ 0.578 and D₁ ≈ 0.0278 at 1/400 with triangular rows.
4. **The margin with grid densities: `chenMarginD8_ge`.** The bracket at (1/8, 3/10) exceeds twice the switched part computed with D₀⁸ and D₁⁸ in place of δ₁ and δ₂, by at least 1/100 in `bracket8_ge`'s doubled units (that is, 1/200 in margin units). Evidence gives 0.00645, against the 0.005 needed.

**Decision point after WS2.** If `chenMarginD8_ge` holds at 1/200, continue. If it does not:
- try resolution 1/800 for the T₂ grid only;
- or prove the largest rational budget c with c ≤ the grid margin (at least 1/400 is expected from the evidence), and record that Brief 100's constant K₈ shrinks in proportion.

Report which branch was taken. **Do not continue to WS3 without a proved positive grid margin.**

## WS3. The switched distribution (own commit)

New file `SwitchedBVGen.lean`:
- **`switchedDistributionGen_of_siegelWalfisz`** for (α, β) with 1/10 ≤ α ≤ β ≤ 1/3 and 2/5 ≤ α + β. α ≥ 1/10 is what `zN_facts` needs; state it explicitly. Generalise `pairOK`, `switchedAlpha`, `switchedBeta`, `rpow_two_fifths_le_zN_mul_yN` and `switchedRemSum_le`; the window convolution is unchanged.
- **The instance at (1/8, 3/10)** and its unconditional form.
- **Consistency:** the frozen `switchedDistribution_of_siegelWalfisz` statement at (1/10, 997/3000).

## WS4. The switched upper sieve (own commit)

New file `SwitchedSieveGen.lean`:
- **`switched_upper_normalisedGen`:** the switched sieve at sifting level ySw = x^{1/6} and u = 6θ = 2.994, which is unchanged, for the general triples.
- **The ratio:** `V1_ratio_tendsto_gen`, V(x^{1/6})/V(x^α) → 6α, generalising `V1_ratio_tendsto_chen` (3/5 at α = 1/10, 3/4 at 1/8).
- **The instance at (1/8, 3/10):** the switched sums T₀ and T₁ bounded in the units of `chenMainSmall8_combined_proved`, using D₀⁸ and D₁⁸ from WS2.
- **Consistency at 1/10,** if it comes cheaply. It is not required.

## WS5. Records and freeze

- Notes §54, with a one-paragraph conclusion at the top: the grid branch taken, the proved grid margin, the switched side at (1/8, 3/10), and what Brief 100 needs. Brief 100 is `ChenDyadic8` and `chenCount8_lower`, with K₈ stated.
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`; audit headlines for the new files.
- **Baseline: additions only.** Conditional forms list their obligations. Unconditional instances have `premises=[]`.
- `CHECK_EXIT:0`, including the fidelity check. Map new declarations as *supporting* if the tooling requires a role.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-99`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **Never edit a frozen file** or any existing theorem.
- **Never claim X^{1/8}.**
- **WS2 decides.** No WS3 or WS4 without a proved positive grid margin (see the decision point).
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-99-stall.md` with the verbatim goal.
- **Scope guard.** The plan's estimate is about 2,700 lines. If the work is heading above about 4,000 lines, stop at a compiling state after WS2 or WS3. Record what is proved and what is left, and leave the rest to Brief 100. **WS2 complete matters more than WS3 and WS4 begun.**

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS1: the general definitions and anchors.
- WS2: the per-column grid lemma and its consistency theorem; the tables (number of columns, resolution); D₀⁸ and D₁⁸ as proved; the grid margin proved, and the branch taken.
- WS3: the general distribution theorem, its hypotheses, the instance, and the consistency theorem.
- WS4: the switched sieve, the ratio, and the instance.
- Line counts against the estimate of about 2,700.
- Freeze results, axioms of the new unconditional theorems, commit hashes, and the local tag.
