# Math Atlas: Brief 104

The 3/11 route from first principles, part one (design): choose the distribution hypothesis H, state it in Lean, audit the chain's side conditions at α = 3/11, analyse the residue-class problem, and cost the discharge of H

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

No opened source derives 3/11 for 2p + 1 (Briefs 94–96, 103), and *Opera de Cribro* is not available. Alby has decided to build the route from first principles. **The plan has two separate jobs:**

**Job 1: the 3/11 chain, conditional on one explicit distribution hypothesis H.** This uses the pattern the project used for (LS), (SW) and (SD): state the analytic input as a named hypothesis, prove everything else, and discharge it later. The pieces are:
- a well-factorable linear sieve, from Iwaniec, "A new form of the error term in the linear sieve", Acta Arith. 37 (1980), 307–320. It is **now opened**: Theorem 1 on p. 309 gives the sieve bounds with the remainder as a bilinear form Σ_{m<M} Σ_{n<N} a_m b_n r(A, mn), with D = MN and |a_m|, |b_n| ≤ 1;
- level parameters added to the existing general margin, grids and assembly;
- a conditional count `chenCount311_lower_of (H)`.

**Job 2: proving H.** Every opened proof above level ½ uses the Deshouillers–Iwaniec bounds (spectral theory of automorphic forms) and a fixed residue class. Ours is −2̄ mod q. Job 2 is research-grade, and its formalisation may not be feasible. Whether to start it is Alby's decision, made with this brief's costings.

**This brief is the design for both.** It is records only, except for one Lean file of definitions (WS3).

**Brief 103's numbers that motivate the choice of H**, rigorous by interval computation, for α = 3/11 with levels (lower sieve, upper sieve, switched sums):
- **(4/7, 4/7, 1/2):** the grid margin is negative.
- **(3/5, 3/5, 1/2):** the grid margin is 0.035 at 1/400, far above the 0.005 budget.

So with the switched sums kept at level ½, which Siegel–Walfisz already covers, some sieve level θ* between 4/7 and 3/5 suffices. H then concerns only the sieve remainders for {2p + 1}.

**Hard requirements:**
- **No new Lean theorems.** One new Lean file containing only definitions (WS3) is allowed; it must build. Every frozen file and every existing theorem is untouched.
- **Opened sources only, with pages.** Quotations under 15 words.
- **Our own reasoning is labelled "our analysis, not from a source".** No claim that H holds, that the class reduction works, or that 3/11 is proved.
- **Rigour labels as before.** Nothing is called new.

## Read first

- `AGENTS.md`; notes §§56–58.
- `tools/chen_exponent/frontier.py`, `margin_levels.py`, `run_levels103.py`.
- `LinearSieve*.lean`:
  - what `linearSieve_obligation` and `LinearSieveConcl` state;
  - the form of the remainder they consume (absolute values Σ_{d<D} |r_d|);
  - how the main-term sieve functions are proved.
- The general chain: `ChenParamsGen`, `ChenMainTermsGen`, `ChenSmallTermGen`, `SwitchedDistributionGen`, `SwitchedMassGen`, `SwitchedBVGen`, `SwitchedSieveGen`, `ChenAssemblyGen`, `ChenNumericsGen`, `ChenWeight` (the combinatorial core).
- **Iwaniec 1980,** downloaded from the ICM open archive, `https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf`, into the gitignored `tmp/sources/`. **Never commit it.** It is a scan with no text layer: render the pages as images to read them. Read §1 and Theorem 1 (p. 309) in full, and as much of the proof as you can.
- BFI I (Thm 10, p. 209), Maynard II (arXiv 2006.07088) and Lichtman (arXiv 2109.02851, level 10/17 for modified linear-sieve weights), as recorded in notes §58.1.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Leave `tmp/fresh-100` alone. Verify `git status`. **Push the `brief-103` tag** (at `9b1e689`), and verify `master` and the tags `brief-65` to `brief-103` with `git ls-remote`. Create `brief-104` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-104.md`;
- `review/independent_scoring/brief-103-scoring-results.md`;
- the paper at v57 (md and docx, already modified in the working tree).

v57 changes the remark wording and the §10 tag (brief-90 → brief-102). Theorem 41's statement is unchanged, so the fidelity check should pass after T0.

## WS0. Record Iwaniec 1980 (own commit, records only)

Notes §59.0. Record the full reference with the ICM URL, and Theorem 1 (p. 309) paraphrased:
- the hypotheses (the dimension inequalities (1) and (2), 0 < ε < 1/3, M, N > 1, D = MN);
- the conclusions (7) and (8), with the error E(s, D, K, L);
- the bilinear remainder R^±(A, M, N), with coefficients depending only on M, N, z and ε, and bounded by 1;
- the remark that the conclusion holds if the summation variables are constrained by (mn, P(z)) = 1;
- the proof's structure, as far as read, and which earlier results it uses (Rosser's sieve, Iwaniec's "Rosser's sieve", Acta Arith. 36 (1980), the Jurkat–Richert functions).

State how the project's existing linear sieve relates: what of `LinearSieve*.lean` can be reused, and what a bilinear-remainder version would need.

## WS1. Choosing H: the minimal sieve level θ* (own commit)

Using `frontier.py` with three levels, at α = 3/11 and the best β (Brief 103 found β = α optimal there; re-check):
1. **The common level.** Find the minimal level θ* with the lower and upper sieve both at θ* and the switched sums at 1/2 − ε, such that the grid margin at resolution 1/400 (and 1/800) reaches the **full budget** 0.005. Also find the minimal level giving any positive budget. Give rational endpoints, rigorous by interval computation, and the scan as evidence.
2. **The Pareto frontier** of (θ_lower, θ_upper) with the switched sums at ½, for the full budget. A source may give different levels for the lower and upper sieves: Maynard II's x^{7/12} is for upper linear-sieve weights only, and Lichtman's x^{10/17} is for modified weights.
3. **Robustness.** At θ*, the margin at α = 3/11 − 1/1000, and the largest α reachable at θ* = 10/17 and at θ* = 3/5.

**Conclusion:** the recommended (θ_lower, θ_upper), with the margin and the grid it needs, and how it compares with the levels the sources reach for fixed classes (4/7, 7/12, 10/17, 3/5).

## WS2. The chain's side conditions at α = 3/11 (own commit, records only)

Notes §59.2. For every general theorem in the chain, list each side condition and check it at (α, β) = (3/11, 3/11) with the levels from WS1. At least these appear to fail and must be examined:
- `α ≤ 1/6` (the switched sieve and the switched distribution);
- `α + β ≤ 499/1000` and θ fixed at 499/1000 (the sieve side);
- `β ≤ 1995/6000`, `1/10 ≤ α`, and the grid-box bound a + b ≤ 7/10.

For each failing condition, find where it is used in the proof. Classify it as:
- an artefact of the parameters chosen, removable by a mechanical generalisation;
- a real limit of the argument at that α, for example where the switched sieve's level x^{1/6} or the window convolution's ranges matter;
- a combinatorial limit in `ChenWeight.lean`.

Check also that the combinatorial core still applies: z ≤ y, and N < z·y³ (4·3/11 = 12/11 > 1).

**Conclusion:** the list of generalisations Job 1 needs, with a size for each.

## WS3. H as a Lean statement (own commit; definitions only)

New file `WellFactorableHyp.lean`, with **definitions only, no theorems**:
- **Bilinear sieve weights** of level D = MN, in Iwaniec's form: coefficients a_m (m < M) and b_n (n < N), bounded by 1, supported on squarefree mn with (mn, P(z)) = 1. Follow Theorem 1's statement.
- **`wellFactorableLevel_obligation θ`:** for every ε > 0, A > 0, and all M, N with MN ≤ x^{θ−ε} and such coefficients,
  Σ_{m<M} Σ_{n<N} a_m b_n r(𝒜_x, mn) ≪_{ε,A} X₁(x)/(log x)^A,
  where 𝒜_x is the project's sequence for {2p + 1}, p ∈ (x, 2x], with its weights and density (as in `linearSieveHyp_S1`). Write r so that it matches exactly the remainder the project's sieve statements use. If the lower and upper sieves need different levels (WS1's Pareto frontier), define the hypothesis with a level parameter and use it twice.
- **Docstrings** state what H is, why it is plausible (the fixed-class analogues in BFI I Thm 10, Maynard II and Lichtman), and that **no proof is known to us for the class −2̄ mod q**.
- **The file must build.** Register the obligation the way the existing obligations are registered (STATUS registry, audit), marked **open**.

## WS4. Our analysis of the class −2̄ mod q (own commit, records only)

Notes §59.4, labelled throughout "our analysis, not from a source". Try to reduce H to statements with fixed coefficients:
1. **Make the class explicit.** q | 2p + 1 means p ≡ −2̄ (mod q), with −2̄ = (q − 1)/2 for odd q.
2. **Kloosterman sums.** S(c̄m, n; q) = S(m, c̄n; q) for (c, q) = 1. Write 2̄ = (q + 1)/2 and examine e(2̄·u/q) in terms of e(u/(2q)) and a character mod 2. Determine whether the Kloosterman sums arising in a dispersion argument for our class become Kloosterman sums to modulus 2q with coefficients independent of q, times a fixed character.
3. **Where a BFI-type proof uses the fixed class.** Using BFI I and Maynard II as opened, identify where the class enters: typically after completion, in the Kloosterman-type sums fed to the Deshouillers–Iwaniec bounds. Say whether step 2's reduction, if it holds, puts those sums in the form those bounds accept: fixed coefficients, smooth or bilinear in the right variables, and moduli in the right ranges.
4. **The alternative:** the sequence {2p} in the fixed class −1. Record whether BFI's convolution structure (the Heath-Brown identity for p) survives the dilation by 2, piece by piece (the bilinear and smooth ranges).

**Conclusion:** one of:
- "H reduces, by our analysis, to fixed-coefficient statements of the form …, which BFI-type proofs handle";
- "the reduction fails at step …";
- "not settled".
No claim that H is proved.

## WS5. Costing Job 2 (own commit, records only)

Notes §59.5.
1. **Mathlib's coverage, at the pinned version.** Search mathlib's source for: Kloosterman sums, Gauss sums, the Weil bound (or any Riemann hypothesis for curves over finite fields), Ramanujan sums, modular forms and Hecke operators, Eisenstein series, Maass forms, the hyperbolic Laplacian and its spectral decomposition, Bessel functions (needed for the Kuznetsov formula), and the large sieve. Record what exists, with file names, and what is absent.
2. **The Job 2 dependency tree.** H ← a BFI-type theorem for our class ← {the dispersion method, the Heath-Brown identity, the Weil bound for Kloosterman sums, the Deshouillers–Iwaniec bounds ← the Kuznetsov formula ← the spectral theory of Γ₀(q)\ℍ}. For each node, give what the project or mathlib has, what is missing, and a size in briefs with an uncertainty band.
3. **Partial discharges worth knowing.** For example:
   - a level ½ + δ from Maynard III-type arguments without spectral input, if any opened source gives one;
   - whether Weil alone, without Deshouillers–Iwaniec, gives any level above ½ for well-factorable weights;
   - with either, the α it would reach, from WS1's machinery.

## WS6. Roadmap for Job 1 (own commit, records only)

Notes §59.6. Plan the briefs from Brief 105 to the conditional count `chenCount311_lower_of (H)`:
- **the well-factorable linear sieve in Lean** (Iwaniec 1980, Theorem 1), reusing the project's linear sieve where possible;
- **level parameters** through the margin, grids and assembly (θ is now fixed at 499/1000);
- **the side-condition generalisations** from WS2;
- **the margin and grids** at (3/11, 3/11) at the WS1 levels;
- **the assembly** with H as a premise, and the count with the factor-size condition explicit in the statement.

Give sizes, order, and decision points (for example, if a WS2 condition turns out to be a real limit).

## WS7. Records and freeze

- Notes §59, with a one-paragraph conclusion at the top: θ*, H as stated, the side-condition list, the class analysis verdict, the Job 2 costing, and the Job 1 roadmap.
- `STATUS` (the new open obligation), `README` (one sentence at most), `ARCHITECTURE.md` (the new definitions file); `docs/corrections.md` if anything corrects an earlier record.
- **Baseline:** additions only, if the new obligation needs an entry.
- `CHECK_EXIT:0`, including the fidelity check. Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-104`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No new Lean theorems.** Definitions only, in `WellFactorableHyp.lean`.
- **Never claim** that H holds, that the class reduction works, or anything about 3/11 beyond what is computed and labelled.
- **Do not commit** the Iwaniec PDF or any copy of a paper.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting, no emails to authors. Do not bump mathlib.

## Report

- WS0: Iwaniec 1980 Theorem 1 as recorded, and its relation to the project's sieve.
- WS1: θ*, the Pareto frontier, and the robustness checks.
- WS2: the side-condition table at α = 3/11 and its classification.
- WS3: `wellFactorableLevel_obligation` verbatim and its registration.
- WS4: the class analysis and its verdict.
- WS5: mathlib's coverage, the dependency tree with sizes, and any partial discharges.
- WS6: the Job 1 roadmap.
- Freeze results, commit hashes, and the local tag.
