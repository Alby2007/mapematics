# Math Atlas: Brief 109

The 3/11 route, Job 1, part four: the mechanical generalisations, so that the general Chen assembly runs at (α, β) = (3/11, 3/11) with an H-conditional lower sieve at a level parameter

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 108 proved `chenMainGenWF_lower`, the lower bound for S₁ at any level θ′ < θ under H = `wellFactorableLevel_obligation θ`. It has the shape of `chenMainGen_lower`, with 499/1000 replaced by θ′.

**The general assembly cannot use it yet.** `chenCountGen_lower_of` (Brief 102) has these side conditions:
- 1/10 ≤ α < β, α ≤ 1/6, 2/5 ≤ α + β ≤ 499/1000, 499/1000 ≤ 6α, 1/4 ≤ β ≤ 1995/6000 and 201/200 ≤ α + 3β;
- the lower sieve hard-wired at level 499/1000 through `chenMainSmallGen_combined`.

At (3/11, 3/11), Brief 104's audit (notes §59.2) found **four conditions that fail, all removable mechanically**, plus the level:
1. `α ≤ 1/6`, through `V1_ratio_tendsto_gen`. The limit V₁(x^{1/6})/V₁(x^α) → 6α holds for every α ∈ (0, 1) by Mertens.
2. `α < β` strict. At β = α, zGen = yGen, so S2Gen = 0 and T₀ = 0.
3. `α + β ≤ 499/1000` and β ≤ θ − α, for the S₂ pieces. This is vacuous at β = α.
4. `α ≤ 1/5`, in `box_mem_zero_gen`, `box_mem_one_gen` and `switchedWGen_ge_gen` (the lower bound W_j ≥ c·x/log x). At β = α only the j = 1 box matters, and it works for α ≤ 1/3.
5. **The level:** the assembly must take the S₁ lower bound as an **input at a level parameter θ₁**, not derive it at 499/1000.

**This brief makes all of these changes, in new files,** and ends with an assembly theorem that Brief 110 can instantiate at (3/11, 3/11) with θ₁ = 579/1000, using `chenMainGenWF_lower` under H at 29/50. Brief 110 then does the numerics (the margin at those levels and the j = 1 grid) and the final count.

**Hard requirements:**
- **Every frozen file and every existing theorem is untouched,** including `chenCountGen_lower_of` and Briefs 104–108's files. All new Lean goes in new files.
- **Consistency:** the new assembly must rederive an existing instance (WS4).
- **No count at X^{3/11} is claimed,** conditional or not. Brief 110 does that. Nothing is called new.

## Read first

- `AGENTS.md`; notes §59.2 (the side-condition table) and §63.
- `ChenAssemblyGen.lean` (`chenCountGen_lower_of`, `dyadicWeightedGen_ge_quant`), `ChenMainTermsGen.lean`, `ChenSmallTermGen.lean` (`chenMainSmallGen_combined`, `two_chenMarginGen_eq`), `ChenMainTermsWF.lean` (`chenMainGenWF_lower`).
- `SwitchedSieveGen.lean` (`V1_ratio_tendsto_gen`, `switched_upper_normalisedGen`, `switchedSumGen_upper`), `SwitchedMassGen.lean` (`box_mem_zero_gen`, `box_mem_one_gen`, `switchedWGen_ge_gen`), `SwitchedBVGen.lean`, `SwitchedDistributionGen.lean`.
- `ChenDyadic8.lean` and `ChenWeight.lean` (`dyadicWeighted8_ge`, the weight identity 2S₁ − S₂ − T₀ − 2T₁, `chenWeight2_pos_isAlmostPrime`).
- `ChenMarginGeneral.lean` (`chenMarginGen`).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-108` tag** (at `401f272`), and verify `master` and the tags `brief-65` to `brief-108` with `git ls-remote`. Create `brief-109` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-109.md`;
- `review/independent_scoring/brief-108-scoring-results.md`.

No paper.

## WS0. The plan (own commit, records only)

Notes §64.0. For each declaration of the assembly chain that carries one of conditions 1–5, record:
- what replaces it;
- whether a new general version is written, or a β = α special version;
- the consistency check that ties it to the existing one.

Decide the **shape of the new assembly's inputs** (WS4), in particular how the S₁ lower bound enters:
- **(a) recommended:** as an abstract hypothesis of exactly `chenMainGenWF_lower`'s conclusion shape at (α, θ₁), so that it can be discharged by `chenMainGenWF_lower` under H, or by `chenMainGen_lower` at θ₁ = 499/1000;
- **(b):** with H itself as the premise.

Record the choice and why.

## WS1. The switched side for 1/6 < α ≤ 1/3 (own commit)

New file `SwitchedSieveGenL.lean`:
- **`V1_ratio_tendsto_all`:** V₁(x^{1/6})/V₁(x^α) → 6α for every 0 < α < 1. Use Mertens, as `V1_ratio_tendsto_gen` does; only the range hypothesis changes.
- **The j = 1 lower bound for α ≤ 1/3:** `box_mem_one_genL` and `switchedWGen_geL` (W₁ ≥ c·x/log x), restated with α ≤ 1/3. Check against the box [x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000}, x^{2002/6000}) (§59.2), or choose a box that works and record it.
- **`switched_upper_normalisedGenL` and `switchedSumGenL_upper`,** without `α ≤ 1/6`, taking the new ratio and lower bound.
- **Consistency:** at (1/8, 3/10), the new statements imply the existing ones (or coincide), as theorems.

## WS2. The case β = α (own commit)

New file `ChenDiagonal.lean`:
- **`S2Gen_diag`:** S2Gen α α x = 0. **`T0Gen_diag`:** the j = 0 switched sum is 0 at β = α. Prove from the definitions: the range [zGen, yGen) is empty.
- **The weight identity at β = α:** dyadicWeighted ≥ 2S₁ − 2T₁ (as `dyadicWeighted8_ge`, with S₂ = T₀ = 0). Check that `chenWeight2_pos_isAlmostPrime` applies with z = y: the square-free condition on [z, y) is vacuous.
- **The numerology** N < z·y³ at β = α, from 4α ≥ 201/200, eventually (`NS_lt_zGen_mul_yGen_cubeGen` or its analogue).
- **The exceptional set at β = α:** it is empty or trivially bounded, since there are no primes q ∈ [z, y). Say which.

## WS3. The margin at a level parameter (own commit)

New file `ChenMarginLevel.lean`:
- **`chenMarginDiagL α θ₁ D₁`:** the margin at β = α, with the lower sieve at level θ₁ and the switched part with density bound D₁ (the j = 1 grid sum), in the units of `two_chenMarginGen_eq`. It is
  2·f₀(θ₁/α) − 2·(6α·F₀(6(1/2 − ε))·D₁),
  or the exact form the assembly consumes. **Derive the form from the assembly** and record it. Do not guess it.
- **Consistency:** relate it to `chenMarginGen` where both apply. At β = α, δ₁ = 0 and only δ₂ (here D₁) remains, so `chenMarginGen α α ε` with θ₁ = 1/2 − ε should match. Prove the identity, or explain the difference.

## WS4. The assembly at a level parameter (own commit)

New file `ChenAssemblyL.lean`:
- **`chenCountDiagL_lower_of`,** for (α, α) with 1/10 ≤ α ≤ 1/3, 4α ≥ 201/200, and the switched-side conditions that remain. Its inputs:
  - the S₁ lower bound at level θ₁, in the WS0 shape;
  - the switched distribution (`switchedDistributionGen_obligation`, discharged by `switchedDistributionGen_proved` where its hypotheses hold) and Siegel–Walfisz;
  - a density bound D₁ for the j = 1 switched mass;
  - the margin hypothesis c + (switched part with D₁) ≤ the bracket at θ₁.

  Its conclusion: eventually, (c/(1/100))·vConst·2e^γ/1600·X/(log X)² ≤ #{p ∈ (X, 2X] : p prime, Ω(2p + 1) ≤ 2, every prime factor of 2p + 1 ≥ X^α}, in the same explicit form as `chenCountGen_lower_of`.
- **Consistency:** the new assembly cannot be checked against an existing β = α instance, since there is none. So also write **`chenCountGenL_lower_of` for β > α** with the level parameter, and derive from it `chenCount8_lower_of`'s statement (at θ₁ = 499/1000, discharging the S₁ input by `chenMainGen_lower`). If the β > α version is too costly, instead check the diagonal assembly against a **β = α instance at level ½**: for example α = 1/8, β = 1/8, if admissible (4α = 1/2 < 201/200, so not admissible). Record that no level-½ diagonal instance exists, and rely on the β > α consistency.
- **The instance shape for Brief 110:** state, without proving numerics, the corollary that **if** the margin hypothesis holds at (3/11, θ₁ = 579/1000) with some D₁ and c, then H at 29/50 gives the count with factors ≥ X^{3/11}. This is `chenCount311_lower_of_margin`, with the margin as a premise, which Brief 110 discharges.

## WS5. Records and freeze

- Notes §64, with a one-paragraph conclusion at the top:
  - each of conditions 1–5 and how it was removed;
  - the assembly's inputs;
  - the consistency theorems;
  - exactly what Brief 110 must supply (the rigorous f₀(579/1000·11/3) bound, the j = 1 grid sum D₁ at 1/400, and the margin inequality).
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`, and audit headlines. **Baseline: additions only.** Theorems taking H list it as a premise. H stays open.
- `CHECK_EXIT:0`, including the fidelity check.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-109`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **Never edit a frozen file** or any existing definition or theorem.
- **Never claim** H, or a count at X^{3/11}.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-109-stall.md` with the verbatim goal.
- **Scope guard.** The estimate is 1,000–2,500 lines. If it is heading above about 3,500, stop at a compiling state after WS3, and report.
- **If any condition classed as mechanical in §59.2 turns out to be a real limit,** stop that workstream, record exactly where it binds, and report. Do not work around it silently.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS0: the plan and the input shape chosen.
- WS1: the ratio for all α, the j = 1 box, the switched statements without α ≤ 1/6, and the consistency.
- WS2: S₂ = T₀ = 0 at β = α, the weight identity, the numerology, and the exceptional set.
- WS3: the margin at a level parameter, and its relation to `chenMarginGen`.
- WS4: `chenCountDiagL_lower_of` (and `chenCountGenL_lower_of` if written) verbatim, the consistency theorem, and `chenCount311_lower_of_margin`.
- Line counts; freeze results; the axioms of the headlines; the baseline premises; commit hashes; and the local tag.
