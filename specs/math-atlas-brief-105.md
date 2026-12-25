# Math Atlas: Brief 105

The 3/11 route, Job 1, part one: Iwaniec's interval (boxed) Rosser weights, and Lemma 1, which turns the remainder into at most exp(8ε⁻³) bilinear forms of the shape in `WellFactorableHyp.lean`

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 104 designed the conditional route to 3/11:
- **The hypothesis.** H = `wellFactorableLevel_obligation θ` is a bilinear level-θ bound for the lower sieve on {2p + 1}. It is registered as open. With the switched sums at level ½, the minimal level is θ\* = 289/500.
- **The roadmap** (notes §59.6):
  - **105:** the interval weights and Lemma 1;
  - **106:** the main terms of the boxed weights (Iwaniec §5);
  - **107:** the well-factorable linear sieve and its {2p + 1} instance;
  - **108:** mechanical generalisations of the chain;
  - **109:** the numerics at (3/11, 3/11) and `chenCount311_lower_of (H)`.

**The level chosen for H: θ_H = 29/50 = 0.58.** At θ\* = 289/500 the margin clears the budget by only about 0.0004, and Iwaniec's error E must also fit. At 29/50 the grid margin at α = 3/11 is about 0.0083 against the 0.005 budget, which is comfortable. 29/50 lies between BFI's 4/7 ≈ 0.571 and Maynard II's 7/12 ≈ 0.583, the fixed-class levels. Everything stays parametric in θ, and 289/500 is recorded as the computed minimum. Brief 109 instantiates at 29/50.

**This brief is the combinatorial heart of Iwaniec 1980:** the boxed weights, their sieve inequalities, and the bilinear splitting.

**Hard requirements:**
- **Every frozen file and every existing theorem is untouched,** including `WellFactorableHyp.lean`'s definitions. All new Lean goes in new files. If the definitions in `WellFactorableHyp.lean` turn out to be unusable as stated, do not edit them. Add a corrected version in a new file, record why in `docs/corrections.md`, and register the corrected obligation.
- **Follow Iwaniec 1980,** read from the gitignored copy in `tmp/sources/` (page images; notes §59.0). Where the scan is illegible or the source omits a step, write the step yourself and label it "our completion" in the docstring and the notes.
- **No unconditional or conditional count is claimed** in this brief.
- Nothing is called new.

## Read first

- `AGENTS.md`; notes §59 (especially §59.0, Iwaniec's Theorem 4, Lemma 1 and §§3–4, and the roadmap §59.6).
- `RosserWeights.lean`, `LinearSieve*.lean` (`sum_lam_divSum`, `rosserG_upper_le`, `rosserG_lower_ge`), `FundamentalLemma.lean`.
- `WellFactorableHyp.lean` (`IwaniecCoeff`, `bilinearRemainder`, `splitM`, `splitN`, `wellFactorableLevel_obligation`).
- Iwaniec 1980, pp. 310–316, from `tmp/sources/` (download it from the ICM archive again if it is missing: `https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf`). **Never commit it.**

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Leave `tmp/fresh-100` alone. Verify `git status`. **Push the `brief-104` tag** (at `add00d5`), and verify `master` and the tags `brief-65` to `brief-104` with `git ls-remote`. Create `brief-105` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-105.md`;
- `review/independent_scoring/brief-104-scoring-results.md`.

No paper.

## WS0. Record the level choice (own commit, records only)

In notes §60.0 and in `STATUS`'s entry for `wellFactorableLevel_obligation`:
- the level used downstream is θ_H = 29/50;
- the computed minimum is 289/500 (Brief 104, rigorous at grid 1/400);
- the reason is the slack for Iwaniec's E.

The obligation stays parametric and open.

## WS1. The interval grid and the boxed weights (own commit)

New file `IwaniecWeights.lean`:
- **The grid:** for parameters ε ∈ (0, 1/3) and D ≥ 2, with η = ε⁹, the points D_n = D^{ε²(1+η)^n}. Each prime p ≥ D^{ε²} lies in exactly one interval I_n = [D_n, D_n^{1+η}), and the intervals cover [D^{ε²}, ∞). Prove the covering and disjointness.
- **Admissible sequences.** 𝒟⁺ and 𝒟⁻ are the sequences (D₁, …, D_r) of grid points, decreasing, satisfying Rosser's conditions **on the interval endpoints**:
  - D₁⋯D_{2l}·D_{2l+1}³ < D for the upper weights;
  - D₁⋯D_{2l−1}·D_{2l}³ < D for the lower weights;
  - plus the condition the source uses for the last element (D₁⋯D_{r−1}·D_r² ≤ D; check against p. 312).
  **Prove the count |𝒟^ν| < exp(8ε⁻³)** (p. 311), or a bound of the same shape depending only on ε, stated explicitly.
- **The boxed weights:** λ^ν_d for squarefree d | P(z) whose prime factors above D^{ε²} lie in the intervals of an admissible sequence, one prime per interval, with Möbius sign. State them so that the sieve identity of Lemma 2 holds in boxed form (next item).
- **The sandwich (Iwaniec's Theorem 4, the combinatorial part).** The boxed upper weights give an upper bound for the sifted sum, and the boxed lower weights a lower bound, up to the Rosser-type sums W^±. Prove the inequalities in the form the source uses: S(𝒜, 𝒫, z) is bounded above or below by Σ λ^ν_d |𝒜_d| plus the W-correction terms with the correct sign. **Reuse `RosserWeights.lean`** where the unboxed proof carries over (the positivity of the sign-alternating tails). Record exactly which lemmas were reused.

## WS2. Lemma 1: the bilinear splitting (own commit)

In `IwaniecWeights.lean`, or a new `IwaniecSplit.lean`:
- **Lemma 1 (p. 312):** for MN = D with M, N > 1, every admissible sequence splits into two subsequences, both admissible, with products ≤ M and ≤ N. Prove it by induction on r, as the source does, using D₁⋯D_{r−1}·D_r² ≤ D.
- **The remainder as bilinear forms.** Write Σ_d λ^ν_d r(𝒜, d), the part from primes above D^{ε²}, as a sum over admissible sequences, at most exp(8ε⁻³) of them, of forms Σ_{m<M} Σ_{n<N} a_m b_n r(𝒜, mn) with |a_m|, |b_n| ≤ 1.
  - **Check that the coefficients satisfy `IwaniecCoeff`** exactly: squarefree, odd prime factors below z, support below M (resp. N), and coprimality matching `bilinearRemainder`'s filter. If the boxed construction gives coefficients with a slightly different support, record the mismatch. Prove the reduction to `IwaniecCoeff`, or state the corrected coefficient class in a new definition (see the hard requirements).
  - **The pre-sifting factor:** the fundamental-lemma part at level D^ε (primes below D^{ε²}). It multiplies into one of the two variables. Decide which, following p. 315, and show that the product still satisfies the coefficient class and the length bound. Changing D by a factor D^ε is allowed and must be tracked.
- **The headline of this brief, `boxedRemainder_eq_sum_bilinear`:** the remainder of the boxed sieve equals a sum, over a finite index set of size at most exp(8ε⁻³) (or the WS1 bound), of `bilinearRemainder x M' N' a b` terms with `IwaniecCoeff` coefficients, for an explicit M′N′ ≤ D^{1+O(ε)}. State the lengths exactly.

## WS3 (optional, only if WS1–WS2 are done). The mechanical generalisations

The §59.2 items scheduled for Brief 108 are independent of the sieve. If time allows, do them here in new files:
- V₁(x^{1/6})/V₁(x^α) → 6α for α > 1/6;
- the case β = α (S₂ = 0, T₀ = 0);
- the j = 1 box for α ≤ 1/3;
- the assembly without α < β.

Each comes with a consistency theorem at an existing instance. If done, Brief 108 is dropped from the roadmap.

## WS4. Records and freeze

- Notes §60, with a one-paragraph conclusion at the top:
  - what of Iwaniec's §§2–4 is now in Lean;
  - every "our completion" step;
  - the coefficient-class check against `IwaniecCoeff`;
  - what Brief 106 needs.
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`, and audit headlines. **Baseline: additions only.**
- `CHECK_EXIT:0`, including the fidelity check. New declarations are not in the paper; map them as *supporting* if required.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-105`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **Never edit a frozen file** or any existing definition or theorem.
- **Never claim** H, 3/11, or any count.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-105-stall.md` with the verbatim goal.
- **Scope guard.** The estimate is 1,200–2,000 lines for WS1–WS2. If it is heading above about 3,000, stop at a compiling state after WS1 and report; Lemma 1 then opens Brief 106.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit the Iwaniec PDF.
- No posting. Do not bump mathlib.

## Report

- WS0: the recorded level choice.
- WS1: the grid, the admissible sequences and their count bound, the boxed weights, and the sandwich as stated; the lemmas reused from `RosserWeights.lean`.
- WS2: Lemma 1, `boxedRemainder_eq_sum_bilinear` verbatim, the exact lengths, and the `IwaniecCoeff` check (match, or the corrected class).
- WS3: done or not.
- Every "our completion" step; line counts; freeze results; the axioms of the headline theorems; commit hashes; and the local tag.
