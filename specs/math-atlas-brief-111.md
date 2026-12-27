# Math Atlas: Brief 111

Freeze Job 1, then open the research programme on H. The fidelity row for Theorem 42, an audit of the hypothesis's wording, and a release-candidate refresh; then source-verified answers to two questions: does the fixed-class machinery give the statement H encodes, and can it reach the class −2̄ mod q?

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Job 1 is done. `chenCount311_lower_of` proves the count at X^{3/11} from one open hypothesis:

> H = `wellFactorableLevel_obligation (29/50)`: a bilinear level of distribution for {2p + 1}, with Iwaniec-form coefficients, at x^{29/50}.

**Alby's decision: no more large Lean implementation for now.** The next phase is a **research programme on H**, organised around three questions:
1. **Theorem fidelity.** Does the precise fixed-class machinery (Iwaniec 1980, BFI) imply a statement of the exact form H encodes, for a **fixed** residue class? H has an existential split μ, arbitrary bounded coefficients at that split, the weighted total X and the error (log x)^{−A}. If not, what exactly is the gap?
2. **The residue-class obstruction.** Can the fixed-class estimates be extended to the varying class −2̄ mod q (equivalently, the sequence {2p} in the fixed class −1)? Where exactly does a proof use the fixed class, and does Brief 104's identity S(2̄m, n; q) = (−1)^m·S(m, 2n; 2q) put the resulting sums in a form the Kloosterman-sum bounds accept?
3. **Formalisation feasibility.** What spectral, Kloosterman and bilinear estimates would be needed before H could be proved in Lean?

**This brief answers questions 1 and 2 from opened sources, and only scopes question 3.** No spectral theory is ported. That waits until questions 1 and 2 have source-verified answers.

**The brief also freezes Job 1:**
- the fidelity row for paper v58's new Theorem 42;
- an audit of the paper's wording of Hypothesis (WF_θ) against the Lean;
- a release-candidate refresh.

**Hard requirements:**
- **Records only,** except the fidelity regeneration (WS0). No new Lean theorems. No existing file edited beyond the fidelity map, the generated catalogue and the records.
- **H stays open.** Nothing in this brief may claim H, or any part of it, is proved, or that the class obstruction is resolved. The verdicts are "shown in [source, theorem, page]", "our analysis, not from a source", or "not settled".
- **Opened sources only, with theorem numbers and pages.** Quotations under 15 words. Do not reconstruct a paper's argument from memory and attribute it.
- Nothing is called new.

## Read first

- `AGENTS.md`; notes §§58–65 (especially §58.1, the table of distribution theorems; §59.4, the class analysis; §59.5, the Job 2 costing; §65).
- `WellFactorableHyp.lean` (H's exact form); `IwaniecSplit.lean` and `IwaniecInstance.lean` (how H is consumed: which split, which coefficients, which lengths).
- Paper v58: Hypothesis (WF_θ), Theorem 42, its proof sketch and the remark (in the working tree, committed at T0).
- **Sources** (all opened in Briefs 103–104; re-open them):
  - BFI I (Acta Math. 156; the Tsinghua archive), especially Theorems 8–10, §§3–4 and wherever the Deshouillers–Iwaniec bounds are invoked;
  - Iwaniec 1980 (ICM archive; scan, page images);
  - Maynard I–III (arXiv 2006.06572, 2006.07088, 2006.08250);
  - Lichtman (arXiv 2109.02851, 2211.09641, 2309.08522).
- **Try to open:**
  - Deshouillers and Iwaniec, "Kloosterman sums and Fourier coefficients of cusp forms", Invent. Math. 70 (1982/83) (EuDML or GDZ);
  - any open survey stating their Theorems 9–12 precisely.
  Record every attempt.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-110` tag** (at `978dd8e`), and verify `master` and the tags `brief-65` to `brief-110` with `git ls-remote`. Create `brief-111` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-111.md`;
- `review/independent_scoring/brief-110-scoring-results.md`;
- the paper at v58 (md and docx, already modified in the working tree).

**v58 adds a numbered Theorem 42 and a Hypothesis (WF_θ),** and changes the abstract, the introduction and §10 (tag brief-110). The fidelity check will fail after T0 until WS0.

## WS0. Freeze Job 1: fidelity and wording (own commit)

1. **The fidelity map:**
   - add Theorem 42 with `chenCount311_lower_of` and `chenCount311_lower_of_omega` as *statement*;
   - add Hypothesis (WF_θ) matched to `wellFactorableLevel_obligation`, with a hypothesis row if the tooling has one;
   - list `iwaniecSieve_lower` and `chenMainGenWF_lower` as *supporting*.
   Regenerate `FIDELITY_STATEMENTS.md`.
2. **The Theorem 42 verdict** in `docs/fidelity_audit.md`, clause by clause: the premise (WF_{29/50}), X₀, K, the counted set, the exponent 3/11, and multiplicity. Expected: exact.
3. **The wording of Hypothesis (WF_θ)** against `WellFactorableHyp.lean`, clause by clause:
   - the order of quantifiers (ε, μ, A, x₀);
   - M = ⌈x^μ⌉ and N = ⌈x^{θ−ε−μ}⌉;
   - z ≤ x^{(θ−ε)/2};
   - the coefficient class (squarefree, odd prime factors below z, bounded by 1, support m < M);
   - the coprimality filter;
   - r(d) as `msRemainder`;
   - X as `msLogWeightSum`;
   - C·X/(log x)^A.
   Report every mismatch for the reviewer to fix. **Do not edit the paper.**
4. **The abstract and introduction** (v58) against the Lean: the unconditional X^{13/96} count and the conditional X^{3/11} count. Report any overstatement.

## WS1. The release-candidate refresh (own commit)

Update `docs/RELEASE_CANDIDATE.md` to the state at Brief 110:
- the unconditional headline, Theorem 41 at X^{13/96}, with its declarations;
- the conditional headline, Theorem 42 at X^{3/11}, with its one open premise named;
- the open obligations (`status=open` in the baseline), each with one line on what it is and whether anything depends on it;
- the build and gate commands;
- the tags.

This is the document a reader would use to check the release. It must say plainly which results are conditional.

## WS2. Question 1: theorem fidelity for a fixed class (own commit)

Notes §66.1. Write H_fixed(a): H with the sequence {2p + 1} replaced by the primes p ≤ x in a **fixed** class p ≡ a (mod d), with the same coefficient class, split, lengths and error. Then:
1. **The exact statements** of BFI I Theorems 8, 9 and 10, and of Maynard I and II Theorem 1.1 and Maynard II Theorem 1.2, from the sources, with pages: the weights (well-factorable for **every** split, "triply well-factorable", or bilinear at a **given** split), the level, the class condition and the error.
2. **For each, does it imply H_fixed(a)?** H asks for **one** split μ (chosen by the hypothesis) and **arbitrary** bounded coefficients at that split. A theorem for well-factorable λ (a factorisation available at every split) does not obviously give a bound for an arbitrary single convolution a ∗ b. Decide, for each theorem:
   - it implies H_fixed(a) directly (say at which μ);
   - its **proof** gives H_fixed(a) at some μ, with the step identified and a page cited;
   - or neither.
3. **The smaller differences:** the weighted total X (log-weighted) against x; the error (log x)^{−A} against x/(log x)^A; the coprimality filter (m, n) = 1; squarefreeness; the support below z. For each, say whether it matters.
4. **What a corrected H would look like,** if H as encoded is stronger than what the fixed-class theorems give even for a fixed class (for example, if a "for every split" or well-factorable form is needed). Write the corrected statement in prose and in Lean-ready form in the notes only, labelled "candidate correction, not adopted". Check whether Job 1's consumption of H (`IwaniecInstance.lean`) would still go through with it. **Do not change `WellFactorableHyp.lean`.** Any adoption is a later decision.

**Conclusion:** "H_fixed(a) follows from [source, theorem] at μ = …", or "H as encoded is stronger than the fixed-class results; candidate correction …", or "not settled".

## WS3. Question 2: the class −2̄ mod q (own commit)

Notes §66.2. Build on §59.4 (our analysis) and make it source-verified where possible.
1. **Where the fixed class enters.** In the best WS2 source, at which steps does the class a enter: after completion, the Kloosterman-type sums S(a h̄, …; q) or their Fourier dual; the bilinear and type-I pieces; and the smooth ranges (BFI I §§11–14)? Cite pages.
2. **The Kloosterman-sum bound used there.** State the Deshouillers–Iwaniec theorem (or the variant) as **the source quotes it**: the shape of the sum (smooth weights g(c), the coefficients in m and n, the modulus condition c ≡ 0 (mod r), and the ranges), and how it depends on the class. If DI's paper opens, take the statement from there, with its theorem number; otherwise from BFI I's quotation, with page.
3. **Our class.** Using Brief 104's identity S(2̄m, n; q) = (−1)^m·S(m, 2n; 2q), checked numerically in Brief 104 and by the reviewer, decide for each step of item 1 whether the sum for our class has the shape the quoted bound accepts:
   - the sign (−1)^m as part of the m-coefficients;
   - the modulus 2q in place of q, which adds a level-2 condition;
   - the coefficient 2n.
   Mark each step "fits, by our analysis", "fits, shown in [source]", "does not fit, because …", or "not settled".
4. **The {2p} alternative:** whether the Heath-Brown or Vaughan decomposition of 1_P(n/2) gives bilinear and smooth pieces of the shapes BFI's argument needs. Note Brief 104's open point, the all-smooth special cases.

**Conclusion:**
- the steps that fit;
- the steps that do not or are unsettled;
- and **one of:**
  - "H for our class reduces, by our analysis, to statements of the form …, each covered by [source, theorem]";
  - "the obstruction is at step …";
  - "not settled".

## WS4. Question 3: scoping only (own commit)

Notes §66.3. **No porting.** Update §59.5's dependency tree with the precise statements WS2–WS3 identified: the exact DI theorem, the Weil bound form, Kuznetsov's formula as the DI proof uses it, and the dispersion steps. For each node:
- what mathlib has (re-check at the pinned version; Brief 106's survey for OpenAI's library);
- what is missing;
- a size in briefs with an uncertainty band.

**State the first node one would build if Alby decides to start,** and why. The decision is Alby's.

## WS5. Records and freeze

- **Notes §66,** with a one-paragraph conclusion at the top answering questions 1 and 2 with their verdicts and sources, and question 3's updated costing.
- **`STATUS` and `README`:** one sentence on the research programme. Job 1 is frozen, and the 3/11 count stays conditional on H.
- **`docs/corrections.md`:** add an entry if WS2 finds that H as encoded is stronger than intended. Record it there **as a finding, not a change**.
- `CHECK_EXIT:0`, including the fidelity check after WS0. The baseline is unchanged unless WS0's fidelity row needs a registry entry.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-111`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No new Lean theorems.** No change to `WellFactorableHyp.lean` or any existing definition.
- **Never claim** that H, or any part of it, is proved; that the class obstruction is resolved; or that the 3/11 count is unconditional.
- **Do not attribute** to a source anything it does not say. Label our own analysis.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib.

## Report

- WS0: the fidelity row, the Theorem 42 verdict, and the (WF_θ) wording audit (every mismatch).
- WS1: the release-candidate summary.
- WS2: the table of fixed-class theorems against H_fixed(a), the verdict, and any candidate correction.
- WS3: the step-by-step class analysis, the DI statement as quoted (with its source), and the verdict.
- WS4: the updated dependency tree and the suggested first node.
- Sources opened and not opened; freeze results; commit hashes; and the local tag.
