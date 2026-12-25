# Math Atlas: Brief 98

Factor size X^{1/8}, part two: the sieve side for general (α, β), at (1/8, 3/10)

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 97 proved the constant comparison at α = 1/8 (`chenMargin8_ge : 1/200 ≤ chenMarginGen (1/8) (3/10) (1/1000)`). It also showed that `chenMarginGen` reduces exactly to Brief 73's margin. Its plan (notes §52.3) splits the rest of the arc into three briefs:
- **98, this brief:** the sieve side;
- **99:** the switched side;
- **100:** assembly.

This brief builds the **sieve side**: the main term S₁ (lower linear sieve) and the small-prime term S₂ (upper sieve on pieces), and their combination. Following Brief 97's recommendation, it builds them **for general (α, β)** under explicit hypotheses, so that a later exponent needs only new numerics. It then instantiates them at (1/8, 3/10), and at the frozen parameters as a fidelity check.

**Hard requirements:**
- **Every frozen file is untouched,** and so are `chenCount_lower`, `chenCountExp_lower`, `chenCountExp2_lower`, `chenMargin_ge`, `chenMargin8_ge` and `chenMarginGen_tenth`. All new Lean goes in new files.
- **No count at X^{1/8} is claimed.** The sieve side is not the endpoint.
- **Every new conditional theorem takes the obligations as explicit premises,** as the frozen ones do (`linearSieve_obligation`, `siegelWalfisz_obligation`). Instances with `linearSieve_proved` and `siegelWalfisz_proved` are added for the headline forms.
- Nothing is called new.

## Read first

- `AGENTS.md`; notes §52 (the audit, §52.0, and the plan, §52.3).
- `ChenMainTerms.lean` (338 lines: `zChen`, `P1`, `S1`, `linearSieveHyp_S1`, `chenMain_lower`, `size_transfer`, `msLogWeightSum_size`).
- `ChenSmallTerm.lean` (629 lines: the mesh `tJ`, `Fu`, `riemann_upper`, `Rp`, `uJ`, `seqB`, `S2`, `linearSieveHyp_piece`, `S2_le_sum_pieces`, `chenSmall_upper`, `chenMainSmall_combined`).
- `SwitchedDistribution.lean` (`zN`, `yN`, `NS`); `ChenMarginGeneral.lean`, `ChenMargin8.lean`; `LinearSieve*.lean` (the ranges in `LinearSieveConcl`).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-97` tag** (at `4a457a7`), and verify `master` and the tags `brief-65` to `brief-97` with `git ls-remote`. Create `brief-98` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-98.md`;
- `review/independent_scoring/brief-97-scoring-results.md`.

The paper is unchanged since v53; there is no paper in T0.

## WS1. Parameters (own commit)

New file `ChenParamsGen.lean`:
- **Definitions:** `zGen α x = ⌈x^α⌉₊` and `yGen β x = ⌈x^β⌉₊`, with the ceiling lemmas of `SwitchedDistribution` (`le_zGen_iff`, `lt_yGen_iff`, `le_yGen_iff`). Also the real sifting level `zChenGen α x = x^α` and `P1Gen α x = oddPrimesBelow (zChenGen α x)`.
- **Anchors at the frozen parameters:** `zGen (1/10) = zN`, `yGen (997/3000) = yN`, `zChenGen (1/10) = zChen` and `P1Gen (1/10) = P1`, by `rfl` or a short proof.
- **A structure, or plain hypotheses, recording the admissible region** as Lean propositions, as read from the frozen statements in §52.0: 0 < α ≤ β ≤ 1/3, 201/200 ≤ α + 3β, 2/5 ≤ α + β, and β ≤ θ − α for the S₂ pieces. State the instance at (1/8, 3/10), with θ = 499/1000.

## WS2. The main term S₁ (own commit)

New file `ChenMainTermsGen.lean`:
- **`S1Gen α x`:** the count of primes p in the range of `primesIn x` with no prime of `P1Gen α x` dividing 2p + 1. Anchor: `S1Gen (1/10) = S1`.
- **`linearSieveHyp_S1Gen`** and **`chenMainGen_lower`**. For α with 2 ≤ θ/α ≤ 6, and every η > 0, eventually
  `msLogWeightSum x · V1 (x^α) · (2e^γ · sieveSmallF0 (θ/α) − η) ≤ S1Gen α x`,
  with θ = 499/1000, conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`. Follow `chenMain_lower`. Generalise `zChen_rpow_main` (x^{α·(θ/α)} = x^θ) and any lemma that uses 1/10 numerically.
- **Instance `chenMain8_lower`** at α = 1/8 (s = 3.992), and the unconditional form `chenMain8_lower_proved`.
- **Consistency:** derive the frozen `chenMain_lower` statement from `chenMainGen_lower` at α = 1/10, as a theorem (`chenMainGen_tenth`). It is a check, not a replacement.

## WS3. The small-prime term S₂ (own commit)

New file `ChenSmallTermGen.lean`:
- **`S2Gen α β x`:** the sum over primes q ∈ [x^α, x^β) of the number of p with no prime of `P1Gen α x` dividing 2p + 1 and q | 2p + 1. Anchor: `S2Gen (1/10) (997/3000) = S2`.
- **The mesh `tJGen α β J i`** on [α, β], with the pieces `RpGen`, levels `uJGen = (θ − t_{i+1})/α`, and the range lemma (1 ≤ u ≤ 5 under the WS1 hypotheses).
- **`chenSmallGen_upper`.** For every η > 0, eventually
  `S2Gen α β x ≤ msLogWeightSum x · V1 (x^α) · (2e^γ · ∫_α^β sieveF0 ((θ − t)/α)/t dt + η)`,
  conditional on the obligations. Follow `chenSmall_upper`. The Riemann-sum argument (`riemann_piece`, `riemann_upper`) generalises with `Fu` replaced by t ↦ sieveF0 ((θ − t)/α). Continuity on [α, β] needs (θ − t)/α to stay away from 0, which β ≤ θ − α gives.
- **Instance `chenSmall8_upper`** at (1/8, 3/10), and the unconditional form.
- **Consistency:** `chenSmallGen_tenth` gives the frozen statement at (1/10, 997/3000).

## WS4. The combination (own commit)

In `ChenSmallTermGen.lean`, or a new file:
- **`chenMainSmallGen_combined`:** eventually
  `msLogWeightSum x · V1 (x^α) · 2e^γ · (2 sieveSmallF0 (θ/α) − ∫_α^β sieveF0 ((θ − t)/α)/t dt − η) ≤ 2 S1Gen α x − S2Gen α β x`.
- **Its link to the general margin:** the bracket equals 2 · (the first two terms of `chenMarginGen α β ε`) at θ = 1/2 − ε. State it as a separate lemma, generalising `two_chenMargin_eq`.
- **The instance at (1/8, 3/10)** and its unconditional form.

## WS5 (optional, records only, Python). An early look at Brief 99's risk

**Only if WS1–WS4 are done.** Brief 97 found that the frozen chain's switched density grids at resolution 1/200 overshoot δ₁ and δ₂ by about 15% at α = 1/10. At 1/8 there is about 31% less room in the margin.

Compute, as **evidence** (floating point), the grid-based bounds D₀⁸ ≥ δ₁(1/8, 3/10) and D₁⁸ ≥ δ₂(3/10) that `SwitchedMass`'s grid scheme would give at resolution 1/200, and at one finer resolution. Then compute the margin with them in place of δ₁ and δ₂. Record the result in notes §53.5 as input for Brief 99's spec. **No Lean.**

## WS6. Records and freeze

- Notes §53, with a one-paragraph conclusion at the top: the sieve side proved for general (α, β), the instances at (1/8, 3/10), the consistency theorems, the line count, and WS5's evidence if run.
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`; audit headlines for the new files.
- **Baseline: additions only.** Conditional forms list their obligations as premises. Unconditional instances have `premises=[]`.
- `CHECK_EXIT:0`, including the fidelity check. Map new declarations as *supporting* if the tooling requires a role.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-98`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **Never edit a frozen file** or any existing theorem.
- **Never claim X^{1/8}.**
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-98-stall.md` with the verbatim goal.
- **Fallback if the general version stalls.** If generalising to arbitrary (α, β) costs more than about one and a half times the specialised version, build the (1/8, 3/10) instance directly. Record why the general form was dropped. The consistency theorems at 1/10 are then not required.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS1: the definitions, the anchors, and the admissible-region hypotheses.
- WS2–WS4: the general theorems as stated, the instances at (1/8, 3/10), and whether the consistency theorems at the frozen parameters are proved.
- WS5: the grid-based densities and margin at 1/8, if run, as evidence.
- Line counts against the estimate of about 1,100.
- Freeze results, axioms of the new unconditional theorems, commit hashes, and the local tag.
