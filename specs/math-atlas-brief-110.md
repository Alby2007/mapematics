# Math Atlas: Brief 110

The 3/11 route, Job 1, part five (last): the j = 1 density grid at (3/11, 3/11), the margin at level 579/1000, and the count with every prime factor at least X^{3/11}, conditional on H

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 109 proved `chenCount311_lower_of_margin`. From H = `wellFactorableLevel_obligation (29/50)` and two numerical premises, it gives the count of p ∈ (X, 2X] with Ω(2p + 1) ≤ 2 and every prime factor of 2p + 1 at least X^{3/11}, with constant (c/(1/100))·vConst·2e^γ/1600. The two premises are:
1. **The mass bound:** for some D₁ ≥ 0, ∀η > 0, eventually switchedWGen (3/11) (3/11) 1 x ≤ (D₁ + η)·2x/log x.
2. **The margin:** c ≤ chenMarginDiagL (3/11) (579/1000) D₁ = 2·sieveSmallF0(6369/3000) − 2·(6·(3/11)·sieveF0(2994/1000)·D₁).

**This brief discharges both,** with c = 1/100 (so the constant is Theorem 41's K), and states the final count. That completes Job 1: **the count at X^{3/11} for 2p + 1, conditional on one explicit open hypothesis H about the distribution of {2p + 1} at level x^{29/50}.**

**The reviewer's numbers** (mpmath; guidance, not proof):
- s = 6369/3000 = 2.123, so sieveSmallF0(s) = log(s − 1)/s, on the [2, 4] branch;
- 2·sieveSmallF0(s) = 0.109283;
- the switched coefficient is 2·6α·F₀(2.994) = 2·(18/11)·(1/2.994) ≈ 1.093111;
- the exact density is δ₂(3/11) = 0.076201;
- **for c = 1/100 the grid sum must satisfy D₁ ≤ 0.090827**, about 19% above δ₂.

Brief 104's evidence (`frontier.py`) has a j = 1 grid at resolution 1/400, with per-column rows, of about 25 columns and 494 cells, well inside this.

**Hard requirements:**
- **Every frozen file and every existing theorem is untouched.** All new Lean goes in new files.
- **H appears only as an explicit premise** of the final count, in the statement and in the baseline. It stays **open**. Every record that mentions the count says it is **conditional on H**, and that H is not known for the residue class of 2p + 1.
- **The final statement writes out the counted set explicitly,** with `(X : ℝ) ^ ((3 : ℝ) / 11) ≤ r` and the constant as an explicit expression, as `chenCount8_lower` does. It also has an Ω-unfolded companion.
- **Numerics are proved in Lean** from rational tables; the Python scripts guide.
- Nothing is called new. The literature attributes 3/11 to Friedlander–Iwaniec. This is a conditional formal derivation along our own route, and says nothing about their method.

## Read first

- `AGENTS.md`; notes §§59.1, 63, 64 (Brief 104's level computation and Brief 109's conclusion).
- `ChenAssemblyL.lean` (`chenCount311_lower_of_margin`, `chenCountDiagL_lower_of`), `ChenMarginLevel.lean` (`chenMarginDiagL`), `ChenDiagonal.lean`.
- `SwitchedMassGen.lean` (`switchedWGen_le_gridCol`, `gridSumCol`, and the cover lemmas `four_mul_add_three_lt_of` and `four_mul_add_three_lt_of_tc`) and the existing grid files `SwitchedGrid8.lean`, `SwitchedGrid1396.lean`, `SwitchedGrid8b.lean` (the table style, and the `cover8_one`-type covering proofs for j = 1 with per-column rows).
- `ChenMargin8.lean` and the 13/96 margin file, for rigorous rational bounds on logarithms.
- `tools/chen_exponent/frontier.py` and `run_levels104.py`, for the 3/11 grid and its evidence values.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-109` tag** (at `ae75e33`), and verify `master` and the tags `brief-65` to `brief-109` with `git ls-remote`. Create `brief-110` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-110.md`;
- `review/independent_scoring/brief-109-scoring-results.md`.

No paper.

## WS1. The j = 1 grid at (3/11, 3/11) (own commit)

New file `SwitchedGrid311.lean`:
- **The table, from `frontier.py`:** columns a_i covering p₁ ∈ [x^{3/11}, x^{1/3}], with rows for p₂ starting at each column's own a_i (per-column rows), capped by the cover threshold. Use the threshold `frontier.py` used for Brief 104's 3/11 numbers (201/200 or 2001/2000; record which), and the matching cover lemma. Resolution 1/400 unless the evidence says otherwise.
- **The covering:** every switched triple counted by switchedWGen (3/11) (3/11) 1 lands in a cell of its own column. Prove it, as `cover8_one` does. Check the box condition a + b ≤ 7/10 for every cell (§59.2).
- **The grid sum** D₁³¹¹ as a rational upper bound, proved by one `norm_num` lemma per column. **Regression:** `frontier.py` must reproduce the table's value exactly before the Lean is written. Record both.

## WS2. The mass bound (own commit)

In `SwitchedGrid311.lean`:
- **`switchedMass311_le`:** ∀η > 0, eventually switchedWGen (3/11) (3/11) 1 x ≤ (D₁³¹¹ + η)·2x/log x. Derive it from `switchedWGen_le_gridCol` with the WS1 table, conditional on Siegel–Walfisz, then discharge with `siegelWalfisz_proved`. State the `_proved` form with no premises.
- **Check the side conditions** of `switchedWGen_le_gridCol` at (3/11, 3/11) explicitly.

## WS3. The margin (own commit)

New file `ChenMargin311.lean`:
- **A rigorous lower bound** for sieveSmallF0(6369/3000) = log(3369/3000)/(6369/3000), from rational bounds on log, in the style of `ChenMargin8.lean`. Check the branch: s ∈ [2, 4].
- **An upper bound** for sieveF0(2994/1000) = 1000/2994 (the s ≤ 3 branch).
- **`chenMargin311_ge`:** 1/100 ≤ chenMarginDiagL (3/11) (579/1000) D₁³¹¹, with no premises. Record the rational slack.
- **Decision point.** If the margin with D₁³¹¹ falls below 1/100, prove the largest rational c it supports, and state the count with the smaller constant (c/(1/100))·K, explicitly. Do not change α = 3/11, θ = 29/50 or θ₁ = 579/1000 to force c = 1/100.

## WS4. The count (own commit)

New file `ChenCount311.lean`:
- **The headline:**

  ```
  theorem chenCount311_lower_of (hH : wellFactorableLevel_obligation (29 / 50)) :
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
          (((Finset.Ioc X (2 * X)).filter fun p =>
              p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
              ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card : ℝ)
  ```

  with the constant adjusted if WS3's decision point applies. Prove it from `chenCount311_lower_of_margin`, `switchedMass311_le_proved` and `chenMargin311_ge`.
- **`chenCount311_lower_of_omega`:** the same with `IsAlmostPrime` unfolded to `primeFactorsList.length ≤ 2`.
- **`chenCount311` with `chenCount311_eq`** by `rfl`, if a named count is convenient.
- **`chenCount311_le_chenCount1396`** for X ≥ 1 (monotonicity in the exponent, 13/96 < 3/11), and the chain down to `chenCount`. These are unconditional.
- **A sanity anchor** in `SanityChen311.lean`: the explicit filter at a small X, evaluated.

## WS5. Records and freeze

- **Notes §65,** with a one-paragraph conclusion at the top:
  - the count at X^{3/11} with its constant, **conditional on H** (`wellFactorableLevel_obligation (29/50)`, open);
  - what H says, and that no proof is known to us for the class −2̄ mod q;
  - the minimal level 289/500 (Brief 104) against the 29/50 used;
  - the five Job 1 briefs (105–110 less the 106 survey) with their line counts;
  - and that **Job 2, proving H, is costed at about 35–80 briefs (§59.5) and not started.**
- **`STATUS` and `README`:** one sentence each, saying plainly that the 3/11 count is conditional on an open distribution hypothesis.
- `ARCHITECTURE.md`, the endpoint map (a new endpoint `chenCount311_lower_of`, marked conditional), and the audit headlines.
- **Baseline: additions only.** `chenCount311_lower_of` and `_omega` list `wellFactorableLevel_obligation` in `premises`. The grid, mass and margin theorems have `premises=[]`. H stays open.
- **Fidelity:** the paper does not yet state this. Map the new declarations under Theorem 41 as *supporting*, and regenerate.
- **`CHECK_EXIT:0`,** including the fidelity check. Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-110`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.** In the report, propose the paper text for the reviewer: a new conditional statement after Theorem 41, and the remark updates.

## Stop rules

- **Never edit a frozen file** or any existing definition or theorem.
- **Never state or imply** that the 3/11 count holds unconditionally, or that H is proved or known for our class.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-110-stall.md` with the verbatim goal.
- **Scope guard.** The estimate is 800–1,800 lines (the grid file is the bulk). If it is heading above about 3,000, stop at a compiling state after WS2 and report.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS1: the grid (columns, rows, cells, cover threshold), D₁³¹¹ as proved, and the evidence regression.
- WS2: `switchedMass311_le_proved` verbatim.
- WS3: the log bounds, `chenMargin311_ge`, the slack, and whether the decision point applied.
- WS4: `chenCount311_lower_of` and `_omega` verbatim, the chain, and the sanity value.
- WS5: the records wording on the conditional status, and the proposed paper text.
- Line counts; freeze results; the axioms of the headlines; the baseline premises; commit hashes; and the local tag.
