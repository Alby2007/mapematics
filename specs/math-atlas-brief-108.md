# Math Atlas: Brief 108

The 3/11 route, Job 1, part three: Iwaniec's sieve applied to {2p + 1}, with small-prime removal, length bookkeeping, and the remainders bounded by H. The deliverable is the lower bound for S₁ at any level below θ, conditional on H.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 107 assembled Iwaniec's Theorem 1 for the {2p + 1} sequence, unconditionally:
- `iwaniecSieve_lower` gives a main term X₁·Vb·(ff(s) − boxMainErr ε ε₁);
- minus at most (⌊ε⁻¹¹⌋ + 2)^⌊ε⁻²⌋ bilinear remainders, with `IwaniecCoeff` coefficients at the lengths `lenM D ε M` and `lenN ε N`.

**Three things stand between that and a usable lower bound for S₁:**
1. **The dimension hypothesis with a small ε₁** (the `hdim` premise) holds for δ(p) = 1/(p − 1) only on the primes **above some w**. Mertens' error is O(1/log u), so it cannot be small near u = 2. The project's own linear-sieve proof handles this:
   - it removes the primes below w = exp(1 + 6C/ε) (`wOf`);
   - it gets the dimension condition from `hdim_of_axiom2` (`LinearSieveProof.lean`, E2);
   - it uses inclusion–exclusion over the removed primes.
   The boxed sieve needs the same.
2. **The lengths must fit inside H's.** H, `wellFactorableLevel_obligation θ`, fixes M = ⌈x^μ⌉ and N = ⌈x^{θ−ε_H−μ}⌉ for a μ that H chooses. The sieve's `lenM` and `lenN` must be no larger.
3. **The remainders must be bounded by H,** and shown smaller than the main term.

**The deliverable** is the H-conditional analogue of `chenMainGen_lower`, with the level as a parameter:

> **`chenMainGenWF_lower (hH : wellFactorableLevel_obligation θ)`:** for every θ′ < θ and α with 2 ≤ θ′/α (and the range the main-term theorems need), for every η > 0, eventually
> X₁·V₁(x^α)·(2e^γ·`sieveSmallF0` (θ′/α) − η) ≤ S1Gen α x.

This is the **same shape** as `chenMainGen_lower`, with 499/1000 replaced by θ′, so Briefs 109–110 can plug it into the existing assembly. At α = 3/11 and θ_H = 29/50, any θ′ ∈ (6/11, 29/50) is usable; Brief 110 will pick it.

**Hard requirements:**
- **Every frozen file and every existing theorem is untouched,** including Briefs 104–107's files. In particular, `WellFactorableHyp.lean` is unchanged. All new Lean goes in new files.
- **H appears only as an explicit premise.** The obligation stays open. Every theorem using it lists it in its statement and in the baseline (`premises=[wellFactorableLevel_obligation]`).
- **No count is claimed.** Nothing is called new.

## Read first

- `AGENTS.md`; notes §§59–62.
- `IwaniecSieve.lean` (`iwaniecSieve_lower` and `_upper`), `IwaniecMain.lean` (`boxLowerMain_ge`, `boxMainErr`, `boxMainError_small`), `IwaniecSplit.lean` (`lenM`, `lenN`, the coefficient construction), `WellFactorableHyp.lean`.
- `LinearSieveProof.lean`: `wOf`, `slack_le`, `hdim_of_axiom2` and the inclusion–exclusion over the removed primes in the proof of `linearSieve_proved`. **This is the template for WS1.**
- `ChenMainTermsGen.lean`: `S1Gen`, `linearSieveHyp_S1Gen`, `chenMainGen_lower` and its proof. **This is the template for WS4.**
- The Mertens and density lemmas the project uses for gInst (δ = 1/(p − 1)).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-107` tag** (at `ec27aaf`), and verify `master` and the tags `brief-65` to `brief-107` with `git ls-remote`. Create `brief-108` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-108.md`;
- `review/independent_scoring/brief-107-scoring-results.md`.

No paper.

## WS0. The plan (own commit, records only)

Notes §63.0. Before writing Lean, decide and record:
1. **Which form of the dimension hypothesis `boxLowerMain_ge` needs.** Its `hdim` quantifies over all 1 < u ≤ v for the whole P. Confirm that it must be restricted to P_large = {p ∈ P : p ≥ w}, and how small ε₁ is then (expected about C/log w, as in `hdim_of_axiom2`).
2. **How the removed primes are handled.** The expected route is to absorb them into the sequence:
   - a′(n) = a(n)·1[(n, P(w)) = 1], which is still nonnegative;
   - the sifted sum is unchanged, S(a, P) = S(a′, P_large);
   - the main term becomes X·∏_{p<w}(1 − δ(p)) times the P_large product;
   - the remainder becomes r′(d) = Σ_{e | P(w)} μ(e)·r(de).
   Each r′ term is a bilinear form with e absorbed into m. So the remainder is at most 2^{π(w)} times as many forms, each with coefficients bounded by 1 and m-length multiplied by at most P(w), a constant. If the project's linear-sieve proof used a different route, follow it instead, and say why.
3. **The order of the constants:** η → ε (from `boxMainError_small`) → w (from ε₁ ≤ e10) → D, M, N, x₀. Record it.

## WS1. Small-prime removal (own commit)

New file `IwaniecInstance.lean`:
- **`presift`:** the pre-sifted sequence a′, and `siftedSum_presift`, the sifted sum unchanged.
- **The main-term identity** for a′ (X′ and the product split).
- **`remainder_presift`:** a′'s remainder as a signed sum, over e | P(w), of the original remainders.
- **`hdim_large`:** the dimension hypothesis on P_large with parameter ε₁(w) → 0 as w → ∞, via `hdim_of_axiom2` or its argument.
- **The boxed sieve for a′:** `iwaniecSieve_lower` applied to (a′, P_large). The remainder is now a sum of at most 2^{π(w)}·(⌊ε⁻¹¹⌋ + 2)^⌊ε⁻²⌋ bilinear forms with `IwaniecCoeff` coefficients, at lengths lenM′ ≤ P(w)·lenM and lenN. **Check `IwaniecCoeff`'s support condition:** the m-variable now carries the factor e | P(w), so its prime factors are odd and below z, and it is squarefree with (e, m) = 1. State the lemma.

## WS2. The lengths against H (own commit)

In `IwaniecInstance.lean`:
- **Given H's ε_H and μ** (from `wellFactorableLevel_obligation θ`), choose the sieve level D and the split M, N as functions of x so that, for all large x:
  - P(w)·lenM D ε M ≤ ⌈x^μ⌉;
  - lenN ε N ≤ ⌈x^{θ−ε_H−μ}⌉;
  - D ≥ x^{θ′};
  - z ≤ x^{(θ−ε_H)/2}, with z = x^α and z² ≤ D.
- **Prove the choice is possible** for every θ′ < θ, by taking ε and ε_H small enough that (1 + ε)(1 + η)·θ′ + (ε-losses) < θ − ε_H. Record the arithmetic exactly.
- **Coefficients on shorter ranges** still satisfy `IwaniecCoeff` at the longer lengths (support m < M). Prove the monotonicity lemma if it is not already present.

## WS3. The remainders bounded by H (own commit)

In `IwaniecInstance.lean`:
- **From H:** each bilinear form is ≤ C·X₁/(log x)^A. The number of forms is bounded by a constant K(ε, w). So the total remainder is ≤ K·C·X₁/(log x)^A.
- **Compare with the main term:** X₁·V₁(x^α) ≥ c·X₁/log x, from the project's lower bound for V₁ (`V1_zChenGen_ge`). With A = 2, the remainder is o(main term). State `remainder_le_eta_main`: for every η₁ > 0, eventually remainder ≤ η₁·X₁·V₁(x^α).

## WS4. The deliverable (own commit)

New file `ChenMainTermsWF.lean`:
- **`chenMainGenWF_lower (hH : wellFactorableLevel_obligation θ)`**, as stated in "Why this brief", with every hypothesis on α and θ′ explicit.
- **Its proof combines:**
  - WS1–WS3;
  - `boxMainError_small`, to make boxMainErr ≤ η/3;
  - the normalisation from Vb over P_large and the w-product to V₁(x^α), exactly as `chenMainGen_lower` does;
  - the identification of S(a′, P_large) with S1Gen α x.
- **The instance at α = 3/11, θ = 29/50:** `chenMain311WF_lower (hH : wellFactorableLevel_obligation (29/50))`, for one fixed θ′ ∈ (6/11, 29/50) chosen so that later numerics have room. Suggested: θ′ = 577/1000, or the largest convenient rational below 29/50 that the WS2 arithmetic allows. Record the choice.
- **Consistency (shape check):** a short lemma or docstring showing that the conclusion of `chenMainGenWF_lower` at θ′ has exactly the form of `chenMainGen_lower`'s conclusion with 499/1000 replaced by θ′.

## WS5. Records and freeze

- Notes §63, with a one-paragraph conclusion at the top:
  - the deliverable as stated;
  - the order of constants;
  - the length arithmetic;
  - how the small primes were handled;
  - what Briefs 109–110 need.
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`, and audit headlines. **Baseline: additions only.** The H-conditional theorems list `wellFactorableLevel_obligation` as a premise. Unconditional lemmas have `premises=[]`. H stays **open**.
- `CHECK_EXIT:0`, including the fidelity check.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-108`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **Never edit a frozen file** or any existing definition or theorem.
- **Never claim** that H holds, or any count at X^{3/11}.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-108-stall.md` with the verbatim goal.
- **Scope guard.** The estimate is 1,200–2,500 lines. If it is heading above about 3,500, stop at a compiling state after WS3 and report; WS4 then opens Brief 109.
- **If `IwaniecCoeff` turns out not to accommodate the e | P(w) factor** (for example its support condition excludes it), do not edit `WellFactorableHyp.lean`. Report the mismatch, and propose either a lemma that splits the form further or a corrected obligation in a new file, recorded in `docs/corrections.md`. Do not weaken H silently.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting. Do not bump mathlib.

## Report

- WS0: the dimension-hypothesis form, the small-prime route, and the order of constants.
- WS1: `presift`, the remainder identity, `hdim_large`, and the coefficient check.
- WS2: the length arithmetic, with exact exponents.
- WS3: `remainder_le_eta_main`.
- WS4: `chenMainGenWF_lower` and `chenMain311WF_lower` verbatim, and the θ′ chosen.
- Line counts; freeze results; the axioms of the headlines; the baseline premises; commit hashes; and the local tag.
