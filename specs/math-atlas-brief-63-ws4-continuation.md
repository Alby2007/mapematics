# Brief 63, WS4: continuation (you are looping; stop and read this)

WS0–WS3 are done and committed at `bae9f83`. The probe `tmp/probe_ws4h.lean` already has the decomposition inside the maximum (`maxTruncated_decomposition_le`). The loop is on the per-block arithmetic, specifically the product of square roots involving the natural division x / 2^(j−1). **Do not use geometric series, and do not split the square roots.** The plan below needs neither. Follow it literally.

## The plan

Write J = Nat.log 2 x + 1, and N_j = x / 2^(j−1) (natural division).

**Step 1. Commit what you have.** Move `twistedSum_eq_sum_conv` and `maxTruncated_decomposition_le` from the probe into `Vaughan.lean` and commit. They compile.

**Step 2. Vanishing blocks**, as two helper lemmas.

- `vaughanAlpha_eq_zero_of_pow_le (h : (2:ℝ)^j ≤ U) : vaughanAlpha U r j k = 0`. If k ≤ 2^j ≤ U, every divisor of k is at most U, so `oneConvTruncMangoldtAbove U k = 0` (WS3 item 2). Otherwise the block indicator is 0.
- `vaughanBeta_eq_zero_of_le (h : ((x / 2^(j−1) : ℕ) : ℝ) ≤ V) : vaughanBeta V r x j ℓ = 0`. If ℓ ≤ N_j ≤ V, then `truncMoebiusAbove V ℓ = 0`. Otherwise the cut-off indicator is 0.
- Hence, in either case, `dirichletConvC (vaughanAlpha …) (vaughanBeta …) = 0` and the block's `maxTruncatedCharSum` is 0.

So only blocks with U < 2^j and V < N_j contribute. For those blocks, 2^j < 2x/V and N_j < 2x/U, because N_j ≤ x/2^(j−1) = 2x/2^j.

**Step 3. One block, one bound.** For 1 ≤ j ≤ J with U < 2^j and V < N_j, apply `typeIICharacterSumCorrected_holds`, or `typeIICharacterSum_holds_QsqrtM` directly, with C = 150, M = 2^j and N = N_j. The hypotheses are:

- 1 ≤ N_j, since 2^(j−1) ≤ x when j ≤ J;
- the supports, from WS3.

Then bound each factor of the right-hand side **separately and crudely**:

| Factor | Bound | Why |
|---|---|---|
| √(Σ‖α‖²)·√(Σ‖β‖²) | ≤ j·log 2·√x ≤ 2·log x·√x | Use `Real.sqrt_mul` the other way: combine to √(2^(j−1)·(j log 2)²·N_j). Then (2^(j−1) · N_j : ℕ) ≤ x by **`Nat.div_mul_le_self`** (cast with `Nat.cast_le`), so the product is ≤ √((j log 2)²·x) = j log 2·√x. Finally j·log 2 ≤ (log₂x + 1)·log 2 ≤ log x + log 2 ≤ 2 log x for x ≥ 2 |
| √(M·N) | ≤ √(2x) | 2^j·N_j = 2·(2^(j−1)·N_j) ≤ 2x, by the same `Nat.div_mul_le_self` |
| Q·√M | ≤ Q·√(2x/V) | 2^j < 2x/V on contributing blocks |
| Q·√N | ≤ Q·√(2x/U) | N_j < 2x/U on contributing blocks |
| Q² | Q² | — |

Multiplying through gives the per-block bound

**block ≤ 600·(x + Q·x/√V + Q·x/√U + Q²·√x)·(log x)²**,

using √2 ≤ 2 and absorbing the constants generously. Prove it as one lemma, `corollary26_7_block_le`. Use separate helper lemmas for the norm product and for each bracket term, so that no single goal mixes square roots, natural division and logs.

**Step 4. Sum over blocks with no geometric series.** The number of blocks is at most J = Nat.log 2 x + 1 ≤ 3·log x for x ≥ 2: `Nat.log 2 x ≤ log x / log 2`, and 1 ≤ log x / log 2. Each block is at most the per-block bound, and vanishing blocks are at most 0, which is also at most the bound. So the total is

**≤ 1800·(x + Q·x/√U + Q·x/√V + Q²·√x)·(log x)³**.

That is the book's shape with an explicit constant. The book gets the middle terms with one fewer log through geometric sums; the crude count matches the stated (log x)³ for every term, which is all the corollary claims.

**Step 5. State `corollary26_7_holds`** in the book's shape, for x ≥ 2, Q ≥ 2, U, V ∈ [1, x] and r ∈ ℕ:

Σ_{q≤Q} (q/φ(q)) Σ_{χ primitive} S ≤ C·(x + Qx/√U + Qx/√V + Q²√x)·(log x)³.

Prove it with S = `maxTruncatedCharSum q x (fun n => lambdaFlat U V n * coprimeInd r n) χ`, which is the maximum over all y ≤ x. Then add `corollary26_7_holds_windowed`, with S = `windowedMaxRestricted q x (lambdaFlat U V) χ r` (the book's S_r, the maximum over √x ≤ y ≤ x), deduced by `windowed ≤ full max`. The coprimality restriction inside `restrictedTwistedSum` matches `coprimeInd`; check that with a one-line lemma. If the windowed comparison needs more than about 40 lines, commit the full-max version alone and record the windowed version as remaining.

## Rules (unchanged)

- **Anti-loop.** After three failed compiles on one goal, split it into a helper. After three more, **stop**: commit what compiles, push `master` (no tag), and write `review/brief-63-stall.md` with the verbatim goal. Do not think in circles. If a goal mixes `Real.sqrt`, ℕ division and `Real.log`, it is too big; split it.
- After WS4 (or the stall), carry on with WS5 exactly as in the brief: fingerprint, audit, docs, `check.sh`, local tag `brief-63` (not pushed), then push `master` and confirm with `git ls-remote`.
- Zero `sorry`, LF line endings, nothing outside the repository, no edits to frozen material.
