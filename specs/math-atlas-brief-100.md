# Math Atlas: Brief 100

Factor size X^{1/8}, part four: assembly, the exceptional set, and the quantitative count with the factor-size condition explicit in the statement

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Briefs 97–99 proved every piece of Chen's argument at (α, β) = (1/8, 3/10), at level x^{499/1000}, with no premises in the `_proved` forms:
- **the margin with grid densities:** `chenMarginD8_ge`, 1/100 in doubled units;
- **the sieve side:** `chenMainSmall8_combined_proved`, for 2·S1Gen − S2Gen;
- **the switched side:** `switchedSum8_upper_proved`, for ½T₀ + T₁, with the same `switchedDensity8` constants as the margin.

All three are in the units X₁·V₁(x^{1/8})·2e^γ.

**This brief is narrow.** It assembles those pieces into the weighted-sum positivity, proves the exceptional-set estimate as its own theorem, and derives the quantitative count with an explicit constant. Nothing else.

**Hard requirements:**
- **Preserve every frozen statement and fingerprint,** including every theorem of Briefs 93–99. All new Lean goes in new files.
- **The final theorem states the factor-size condition explicitly.** The counted set is written out in the statement: p ∈ (X, 2X], p prime, 2p + 1 with at most two prime factors counted with multiplicity, and every prime factor r of 2p + 1 satisfying X^{1/8} ≤ r. It must not hide behind a definition whose meaning the reader has to look up. A named definition may exist as well, tied to the explicit form by a proved equation.
- **The constant is explicit.** K₈ is stated as a closed expression in `vConst` and e^γ. Its approximate value goes in the docstring. Do not assume K₈ equals Theorem 41's K; prove what holds.
- **The obligations stay as explicit premises** in the conditional forms, and the headline is the unconditional instance. Nothing is called new.

## Read first

- `AGENTS.md`; notes §§52–54.
- `ChenDyadic.lean`:
  - `dyadicSupport`, `dyadicWeighted`, `dyadicWeighted_ge`;
  - `dyadicExc`, `card_dyadicExc_le`, `exc_small`;
  - `V1_zChen_ge`, `dyadic_positive`, `NS_lt_zN_mul_yN_cube`, `chenMarginD_ge`.
- `ChenCount.lean`: `dyadicWeighted_ge_quant`, `dyadicWeighted_split`, `goodPos_subset`, `dyadicWeighted_sub_exc_le`, `headline_const_eq`, `chenCount_lower`.
- `ChenExceptionBound.lean` (`chenExceptions_card_le`); `ChenWeight.lean` (`chenWeight2_pos_isAlmostPrime`); `AlmostPrime.lean` (`IsAlmostPrime k n := n ≠ 0 ∧ n.primeFactorsList.length ≤ k`).
- The Brief 93–99 files: `ChenCountExponent`, `ChenCountExponent2`, `ChenParamsGen`, `ChenMainTermsGen`, `ChenSmallTermGen`, `SwitchedDistributionGen`, `SwitchedMassGen`, `SwitchedGrid8`, `SwitchedBVGen`, `SwitchedSieveGen`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-99` tag** (at `e0b0f30`), and verify `master` and the tags `brief-65` to `brief-99` with `git ls-remote`. Create `brief-100` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-100.md`;
- `review/independent_scoring/brief-99-scoring-results.md`.

No paper.

## WS1. The dyadic assembly: `ChenDyadic8.lean` (own commit)

Build these from the already-proved general results, following `ChenDyadic.lean` and `ChenCount.lean`:
- **The support and weighted sum:** `dyadicSupport8` and `dyadicWeighted8`, the sum of Chen's weight `chenWeight2 (zGen (1/8) x) (yGen (3/10) x) (NS x)` over the support. Prove `dyadicWeighted8_ge`, which bounds the weighted sum below by S₁, S₂ and the switched sums, as in `dyadicWeighted_ge`.
- **The numerology:** `NS_lt_zGen_mul_yGen_cube8`, NS x < zGen (1/8) x · yGen (3/10) x ^ 3 eventually, from α + 3β = 41/40 ≥ 201/200.
- **The lower bound for V₁:** `V1_zChenGen_ge`, vConst/log x ≤ V₁(x^{1/8}) for x ≥ 2. Generalise `V1_zChen_ge`. The reviewer expects it to need only x^α ≤ x, but check.
- **`dyadicWeighted8_ge_quant`,** conditional on the obligations, with the `_proved` form. Eventually, dyadicWeighted8 x is at least an explicit constant times X₁·V₁(x^{1/8}), from:
  - `chenMainSmall8_combined_proved`;
  - `switchedSum8_upper_proved`;
  - `chenMarginD8_ge`;
  - an η budget stated as in `dyadicWeighted_ge_quant`.
  **Record the budget arithmetic** in the docstring, as Brief 93 did: E/100 minus the η terms.

## WS2. The exceptional set, as its own theorem (own commit)

New file `ChenException8.lean`, or in `ChenDyadic8.lean` as a separate section:
- **The set:** `dyadicExc8 x`, the support primes p for which q² | 2p + 1 for some prime q ∈ [zGen (1/8) x, yGen (3/10) x).
- **`card_dyadicExc8_le`:** for x ≥ 2, #dyadicExc8 x ≤ (4x + 1)/(zGen (1/8) x − 1). Prove it from `chenExceptions_card_le`, or directly. It is a theorem in its own right, with no sieve input.
- **`exc8_small`:** for every K > 0, eventually #dyadicExc8 x ≤ K·x/(log x)². This is the x^{7/8} against x/(log x)² comparison.
- **Note in the docstring** that this estimate uses only z = x^{1/8}, and say which step of the count it feeds.

## WS3. The count, with the condition in the statement (own commit)

New file `ChenCount8.lean`:
- **The headline, `chenCount8_lower`:**

  ```
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    K₈ * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ)
  ```

  with K₈ written as an explicit expression, not a name, in the statement. If the statement is easier to prove through a definition `chenCount8`, prove the definition's lemma first. Then state `chenCount8_lower` in the explicit form above, and add `chenCount8_eq : chenCount8 X = (the explicit filter).card` by `rfl`.
- **`chenCount8_lower_omega`:** the same statement with `IsAlmostPrime 2 (2 * p + 1)` unfolded to `2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2`. This makes multiplicity visible in the statement itself.
- **The conditional form** `chenCount8_lower_of`, taking the obligations as premises. The headline is its instance.
- **K₈:** state its closed form in the docstring with its approximate value, and its ratio to Theorem 41's K = vConst·2e^γ/1600. If K₈ = K, say so. If not, explain where the difference comes from: the η budget, the weights ≤ 2, or `exc8_small`'s share.

## WS4. Consistency with the earlier counts (own commit)

In `ChenCount8.lean`, or a new `ChenCountCompare.lean`:
- **The chain of inclusions,** for X ≥ 1:

  chenCount8 X ≤ chenCountExp2 X ≤ chenCountExp X ≤ chenCountRough X ≤ chenCount X

  (factor sizes X^{1/8} ≥ X^{103/1000} ≥ X^{51/500} ≥ X^{1/10}, and no size condition). Prove each step by monotonicity of rpow, as `chenCountExp2_le_chenCountExp` does.
- **What follows:** derive from `chenCount8_lower` and the chain a lower bound for each earlier count with constant K₈, as theorems (`chenCount_lower_of_8`, and so on). If K₈ ≥ K, note that this re-derives `chenCount_lower`'s statement; do not replace it.
- **The endpoint:** re-derive the Brief 90 endpoint `exists_prime_almostPrime_two_mul_add_one` from `chenCount8_lower`, as a check (`..._of_chenCount8`).
- **The anchor at 1/10.** Where a general construction specialises to the frozen one (`S1Gen`, `S2Gen`, the switched definitions), the earlier briefs already proved the anchors; cite them in the notes. **Do not try to re-derive `chenCount_lower` from the general chain at 1/10.** The 1/10 grids are the frozen ones and are not rebuilt here.

## WS5. Records, fresh-clone build, freeze

- **Notes §55,** with a one-paragraph conclusion at the top:
  - the headline as stated;
  - K₈ and its ratio to K;
  - the exceptional-set estimate;
  - the consistency chain;
  - that X^{1/8} is the sifting level of the textbook expositions, so nothing here is new.
- **Sanity anchors** in `SanityChen8.lean`: the explicit filter at a small X, evaluated, as `SanityChen.lean` does for `chenCount`.
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`, the endpoint map (a new endpoint, `chenCount8_lower`), and audit headlines. **Baseline: additions only.** The conditional forms list their obligations, and the headline and the other `_proved` forms have `premises=[]`.
- **Fidelity:** the paper does not yet state the X^{1/8} count. Map the new declarations under Theorem 41 with the role *supporting*, and regenerate the catalogue.
- **Fresh-clone build.** After the freeze commit is pushed, clone `origin/master` into `tmp/fresh-100` (gitignored). Fetch the mathlib cache with `lake exe cache get`; never build mathlib from source. Then run `lake build` and `bash PsiQ2/check.sh` there, and report both exit codes. **If less than 10 GB is free before cloning,** skip this step, say so, and leave the fresh clone to the reviewer. Do not delete the clone; the decision is Alby's.
- **`CHECK_EXIT:0`** in the working tree, including the fidelity check. Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-100`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.** In the report, propose the revised Theorem 41 statement and remark for the reviewer.

## Stop rules

- **Never edit a frozen file** or any existing theorem.
- **No hidden condition.** If the explicit-form headline cannot be stated as WS3 requires, stop and report. Do not substitute a definition-only statement.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-100-stall.md` with the verbatim goal.
- **Scope guard.** The plan's estimate is about 800 lines. If it is heading above about 2,000, stop at a compiling state after WS2 and report.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS1: the weighted-sum bound, the η budget arithmetic, and the V₁ lower bound.
- WS2: the exceptional-set theorem as stated.
- WS3: `chenCount8_lower` verbatim; K₈ in closed form, its value, and its ratio to K.
- WS4: the consistency chain and the derived bounds.
- WS5: the fresh-clone result; the proposed paper text.
- Line counts; freeze results; the axioms of the headline; commit hashes; and the local tag.
