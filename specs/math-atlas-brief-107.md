# Math Atlas: Brief 107

The 3/11 route, Job 1, part two: the main terms of Iwaniec's boxed weights, compared with the Rosser main terms the project already bounds by F(s) and f(s)

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 105 put the combinatorial part of Iwaniec 1980 in Lean, unconditionally:
- **the boxed weights** `boxUpperW` and `boxLowerW`;
- **the sieve inequalities** `siftedSum_le_box` and `siftedSum_ge_box`;
- **the bilinear splitting** of the remainder, `boxedRemainder_eq_sum_bilinear`, with coefficients in H's class `IwaniecCoeff`.

What the sieve inequalities leave is the **main term** X·Σ_S λ^±_box(S)·∏_{p∈S} δ(p). For the boxed sieve to be useful, it must be bounded by the same Jurkat–Richert functions as the unboxed one, up to a small error:
- for the upper sieve, X·V(z)·(F(s) + E);
- for the lower sieve, X·V(z)·(f(s) − E).

This is Iwaniec's §5: Theorem 4, Lemma 4 and (19), with the boundary moduli sorted into classes A–D.

The project already bounds the **unboxed** Rosser main terms: `rosserG_upper_le` gives Vb·(FF(s) + 29600ε) under a dimension hypothesis with ε ≤ 1/150, and `rosserG_lower_ge` is its twin. So this brief is a **comparison**: boxed against unboxed, plus the small-prime factor at level D^ε.

The roadmap (notes §§59.6 and 61) is now:
- **107:** this brief;
- **108:** the well-factorable linear sieve and its {2p + 1} instance, with the length bookkeeping against H;
- **109:** the mechanical generalisations;
- **110:** the numerics at (3/11, 3/11) and `chenCount311_lower_of (H)`, at θ_H = 29/50.

**Hard requirements:**
- **Every frozen file and every existing theorem is untouched,** including Briefs 104–105's files. All new Lean goes in new files.
- **Follow Iwaniec 1980, §5 and the main-term parts of §§3–4,** from the gitignored copy in `tmp/sources/`. Download it again from `https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf` if it is missing, and never commit it. It is a scan: read the page images. Where the scan is illegible or a step is omitted, write it yourself and label it "our completion".
- **The builder's boxed weights differ from the printed ones in one respect:** Brief 105 relaxed the even step by the factor 1 + η. The comparison must absorb that relaxation as well as the boundary classes. Say exactly where it enters the error.
- **No count is claimed.** Nothing is called new.

## Read first

- `AGENTS.md`; notes §§59–61 (especially §60 on the boxed weights, their signatures and Brief 105's "our completion" steps).
- `IwaniecWeights.lean` (`gridPt`, `boxIdx`, `boxLam`, `boxUpperW`, `boxLowerW`, `rosserUpper_le_boxLam`, `boxLam_le_rosserLower`, the sandwiches) and `IwaniecSplit.lean`.
- `LinearSieveMain.lean`: `rosserG`, `rosserG_upper_le`, `rosserG_lower_ge`, `Vb`, `FF`, and the f-function; the dimension hypothesis `hdim`; `sum_Tn_le`; and how the 29600ε error is assembled.
- `FundamentalLemma.lean`: the fundamental lemma at small level, which the boxed weights use for the primes below D^{ε²}.
- Iwaniec 1980, pp. 313–320.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-106` tag** (at `9986c0d`), and verify `master` and the tags `brief-65` to `brief-106` with `git ls-remote`. Create `brief-107` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-107.md`;
- `review/independent_scoring/brief-106-scoring-results.md`.

No paper.

## WS0. The plan of the comparison (own commit, records only)

Notes §62.0. Before writing Lean, set out the argument from the source:
- the decomposition of the boxed main term into the large-prime part (the box signatures) and the small-prime part (Rosser's weights at level D^ε);
- Lemma 4 and (19);
- the four classes A–D of moduli and the bound used for each;
- where η = ε⁹ and the grid enter;
- where Brief 105's (1 + η) relaxation of the even step enters;
- **the final shape of the error E,** in the form the source gives, E ≪ ε + ε⁻⁸·e^{K+L}·(log D)^{−1/3}, and in the form this brief will prove.

**The target form for Lean.** Match `rosserG_upper_le`'s style: under the same dimension hypothesis (with its constant), for 0 < ε ≤ ε₀,
- the boxed upper main term is ≤ Vb·(FF(s) + C₁·ε + C₂(ε)·(log D)^{−c});
- the boxed lower main term is ≥ Vb·(f(s) − C₁·ε − C₂(ε)·(log D)^{−c});

with explicit C₁, an explicit or at least stated dependence C₂(ε), and an explicit c > 0. Record the chosen form. Downstream (Brief 110) only needs: for every η₀ > 0 there are ε and D₀ with E ≤ η₀ for D ≥ D₀. Any form giving that is acceptable, if stated plainly.

## WS1. The small-prime factor (own commit)

New file `IwaniecMain.lean`. The boxed weights are the product of the box coefficient on primes ≥ D^{ε²} and Rosser's weight at level D^ε on primes below D^{ε²} (Brief 105, Iwaniec (17)–(18)).
- **Factor the main term accordingly.** With δ multiplicative on squarefree sets, Σ_S λ_box(S)·∏δ splits as (small part) × (large part).
- **Bound the small part** by the fundamental lemma: it equals V(D^{ε²})·(1 + O(e^{−1/ε}))-type, in the form `FundamentalLemma.lean` gives, under the dimension hypothesis. State the constant.

## WS2. The large part: boxed against unboxed (own commit)

In `IwaniecMain.lean`:
- **Compare the box-signature sum with the Rosser sum** on the primes in [D^{ε²}, z). Iwaniec does this by sorting moduli by how their box decision differs from the decision on the actual primes (classes A–D). For each class:
  - state the set;
  - bound its contribution, using the dimension hypothesis and the grid's ratio (1 + η);
  - prove the bound.
- **Absorb the (1 + η) relaxation** of the even step as an extra boundary class, or a perturbation of the Rosser thresholds, whichever is cleaner. State which.
- **Combine** with `rosserG_upper_le` and `rosserG_lower_ge`, applied to the large primes at level D, and with WS1's small part, to get the WS0 target form.

**Headlines:**
- **`boxUpperMain_le`:** X·Σ_S boxUpperW D ε S·∏_{p∈S} δ(p) ≤ X·Vb P δ z·(FF(s) + E(ε, D)), for 1 ≤ s.
- **`boxLowerMain_ge`:** the lower twin with f(s) − E(ε, D), for 2 ≤ s ≤ the range the source covers.
- **E(ε, D) stated explicitly in the theorem,** with the eventual-smallness lemma `boxMainError_small`: for every η₀ > 0, there exist ε ∈ (0, ε₀] and D₀ with E(ε, D) ≤ η₀ for all D ≥ D₀.

## WS3. The boxed sieve, assembled (own commit)

In `IwaniecMain.lean`, or a new `IwaniecSieve.lean`, combine:
- `siftedSum_le_box` and `siftedSum_ge_box` (Brief 105);
- `boxUpperMain_le` and `boxLowerMain_ge`;
- `boxedRemainder_eq_sum_bilinear` and its lower twin.

**Statements:**
- **`iwaniecSieve_upper`:** for a ≥ 0, S(a, P) ≤ X·Vb·(FF(s) + E) + Σ_{σ ∈ sigSet} bilinearRemainder(…), with at most exp(8ε⁻³) terms, each with `IwaniecCoeff` coefficients at the lengths `lenM` and `lenN`;
- **`iwaniecSieve_lower`:** the lower twin.

This is Iwaniec's Theorem 1, in the range of z the boxed construction covers directly. **The extension of the lower bound to z ≤ D^{1/2} via Buchstab's identity** is part of Brief 108. Note here whether (3/11, θ_H = 29/50) needs it: s = (29/50)/(3/11) ≈ 2.127, and z = x^{3/11} against D^{1/2} = x^{0.29}.

## WS4. Records and freeze

- Notes §62, with a one-paragraph conclusion at the top:
  - the error form proved;
  - every "our completion" step;
  - where the (1 + η) relaxation entered;
  - what Brief 108 needs: the Buchstab extension if required, the length bookkeeping against H, and the {2p + 1} instance.
- `STATUS`, `README` (one sentence at most), `ARCHITECTURE.md`, and audit headlines. **Baseline: additions only.** All headlines unconditional (`premises=[]`), since no analytic hypothesis enters.
- `CHECK_EXIT:0`, including the fidelity check.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-107`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **Never edit a frozen file** or any existing definition or theorem.
- **Never claim** H, 3/11, or any count.
- **Lean.** If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-107-stall.md` with the verbatim goal.
- **Scope guard.** The estimate is 1,500–3,000 lines. If it is heading above about 4,000, stop at a compiling state after WS2 and report; WS3 then opens Brief 108.
- **If the comparison needs an assumption on δ** beyond the project's dimension hypothesis (for example Iwaniec's (2), the condition with L), add it as an explicit premise of the main-term theorems, and record it. Do not hide it. Then check in the notes that the {2p + 1} sequence's δ(p) = 1/(p − 1) satisfies it, and how (Mertens, already in the project).

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit the Iwaniec PDF.
- No posting. Do not bump mathlib.

## Report

- WS0: the plan, and the error form chosen.
- WS1: the small-prime factor and its bound.
- WS2: the classes A–D as formalised, where the (1 + η) relaxation entered, `boxUpperMain_le` and `boxLowerMain_ge` verbatim, and `boxMainError_small`.
- WS3: `iwaniecSieve_upper` and `iwaniecSieve_lower` verbatim, or the reason they were deferred.
- Every "our completion" step; line counts; freeze results; the axioms of the headlines; commit hashes; and the local tag.
