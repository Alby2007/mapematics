# Brief 63: handover to Claude Code

You are taking over Brief 63 of the Math Atlas project from a Devin agent that kept getting stuck in reasoning loops on one arithmetic step. The repository is `C:\Users\alber\CascadeProjects\maths`, which is github.com/Alby2007/mapematics. You are the **builder**. A separate Claude instance is the independent **reviewer**: it rebuilds every brief from a fresh clone and scores it against private expectations. Do not write review files.

## Read first

1. `AGENTS.md`: the non-negotiable disciplines (no proof artifacts, frozen means frozen, the honesty framing, opened sources only), the build commands, and the git discipline. Everything in it applies to you.
2. `specs/math-atlas-brief-63.md`: the brief.
3. `specs/math-atlas-brief-63-ws4-continuation.md`: the exact plan for WS4, summarised below.
4. `docs/sg_character_large_sieve.md` §19.1: the WS0 extraction of Vaughan's identity and Corollary 26.7, with page references.
5. `lean/PsiQ2/SophieGermain/LowerBound/Vaughan.lean`: the work so far.

Build with `cd lean && lake build`; the full gate is `bash PsiQ2/check.sh` (run from `lean/`, in Git Bash). Lean is v4.36.0 and mathlib is pinned. **Never build mathlib from source.** If the cache is missing, run `lake exe cache get`. For a fast check of one file, use `lake env lean PsiQ2/SophieGermain/LowerBound/Vaughan.lean` from `lean/`.

## State at hand-over (2026-12-22, 23:25)

- `master` = `bae9f83`, **9 commits ahead of origin** (origin is at `2ca5eba` = `brief-62`, and both are pushed).
- Committed and done: T0, WS0 (the extraction), WS1 (`vaughan_identity`, the convolution algebra, `lambdaSharp`), WS2 (`lambdaFlat_mul_coprime_indicator`, `vaughanAlpha` and `vaughanBeta`, `lambdaFlat_dyadic_decomposition`), and WS3 (supports, ‖(1∗Λ_{>U})(k)‖ ≤ log k, and the ℓ² bounds `vaughanAlpha_sum_norm_sq_le` and `vaughanBeta_sum_norm_sq_le`).
- **Uncommitted**: `Vaughan.lean` has 126 added lines of WS4 groundwork, with unknown compile status:
  - `restrictedTwistedSum_eq_plain`, `nnreal_coe_sup'`, `windowedMaxRestricted_le_maxTruncated`;
  - `lambdaFlat_apply_zero`, `dirichletConvC_apply_zero'`;
  - `twistedSum_eq_sum_conv`, `maxTruncated_decomposition_le`.
- Untracked: `specs/math-atlas-brief-63-ws4-continuation.md` (reviewer material; commit it unchanged).
- Scratch probes are in `tmp/` (gitignored); you can ignore them.

## Your task

### Step 1. Secure the uncommitted work

Compile `Vaughan.lean`.

- If it is green, commit it, together with the continuation spec, unchanged.
- If not, fix it. Each broken declaration is small. If one resists for more than a few attempts, move it to `tmp/ws4_salvage.lean`, commit the rest, and rebuild it in Step 2.

### Step 2. WS4: Corollary 26.7

The target is Koukoulopoulos Corollary 26.7, book p. 285, as recorded in §19.1. For x, Q ≥ 2, U, V ∈ [1, x] and r ∈ ℕ:

Σ_{q≤Q} (q/φ(q)) Σ_{χ mod q primitive} S_r(x, χ) ≪ (x + Qx/√U + Qx/√V + Q²√x)(log x)³.

Here S_r(x, χ) = max_{√x≤y≤x} |Σ_{n≤y} Λ♭(n)χ(n)1_{(n,r)=1}|.

The plan, with J = Nat.log 2 x + 1 and N_j = x / 2^(j−1) (natural division):

1. **Decomposition inside the maximum.** This is `maxTruncated_decomposition_le` (already written): the full maximum of Λ♭·1_{(·,r)=1} is at most Σ_{j=1}^{J} of the per-block maxima.
2. **Vanishing blocks.**
   - If 2^j ≤ U, then every `vaughanAlpha U r j k` is 0, since k ≤ 2^j ≤ U makes `oneConvTruncMangoldtAbove U k = 0`.
   - If N_j ≤ V, then every `vaughanBeta V r x j ℓ` is 0, since ℓ ≤ N_j ≤ V makes `truncMoebiusAbove V ℓ = 0`.
   - In either case the convolution is 0 and the block maximum is 0.
   - So only blocks with U < 2^j and V < N_j contribute. There 2^j < 2x/V and N_j < 2x/U, because N_j ≤ 2x/2^j.
3. **One contributing block.** Apply `typeIICharacterSum_holds_QsqrtM` (C = 150) with M = 2^j and N = N_j. The hypothesis 1 ≤ N_j holds because 2^(j−1) ≤ x for j ≤ J. Bound each factor separately:
   - **norm product:** √(Σ‖α_j‖²)·√(Σ‖β_j‖²) ≤ j·log 2·√x ≤ 2·log x·√x. **Combine the roots, do not split them**: √(2^(j−1)(j log 2)²·N_j), and (2^(j−1)·N_j : ℕ) ≤ x by `Nat.div_mul_le_self`, cast with `Nat.cast_le`. Then use j log 2 ≤ log x + log 2 ≤ 2 log x for x ≥ 2. **This is the step Devin looped on.**
   - **√(MN):** at most √(2x), since 2^j·N_j ≤ 2x by the same lemma.
   - **Q√M:** at most Q√(2x/V).
   - **Q√N:** at most Q√(2x/U).

   Result: block ≤ 600·(x + Qx/√V + Qx/√U + Q²√x)(log x)².
4. **Sum with no geometric series.** J ≤ 3 log x for x ≥ 2, so the total is ≤ 1800·(x + Qx/√U + Qx/√V + Q²√x)(log x)³. The book gets one fewer log on the middle terms through geometric sums, but its stated bound has (log x)³ throughout, so the crude count suffices.
5. **The endpoints:**
   - `corollary26_7_holds` with the full maximum `maxTruncatedCharSum q x (fun n => lambdaFlat U V n * coprimeInd r n) χ`;
   - `corollary26_7_holds_windowed` with the book's windowed maximum `windowedMaxRestricted q x (lambdaFlat U V) χ r`, by `windowedMaxRestricted_le_maxTruncated`.

   Use an explicit constant (1800, or whatever you actually prove), stated as ∃ C or as an explicit numeral, in the style of `typeIICharacterSum_holds_QsqrtM`.

**Lean hygiene that avoids the loop:** keep each lemma to one kind of reasoning. Helper lemmas should cover:

- the norm product alone;
- each bracket term alone;
- J ≤ 3 log x alone;
- the vanishing of a block alone.

Any goal that mixes `Real.sqrt`, ℕ division and `Real.log` is too big; split it. If a goal resists after about six attempts, stop. Commit what compiles, write `review/brief-63-stall.md` with the verbatim goal state, and go on to Step 3 without WS4.

### Step 3. WS5: freeze (as in the brief)

1. `lean/PsiQ2/FINGERPRINT_brief63.txt` for exactly the new Brief 63 declarations, wired into `check.sh`, following how `FINGERPRINT_brief62.txt` is wired. Extend `lean/PsiQ2/AxiomAudit.lean` to every new declaration; the expected axioms are only `propext`, `Classical.choice` and `Quot.sound`.
2. Documentation:
   - the notebook Brief-63 section (`docs/sophie_germain_notebook.md`), with the honesty frame: Vaughan's identity is exact algebra, nothing about the distribution of primes follows from it, and Corollary 26.7 is an inequality about Λ♭ that depends only on the general-sequence engine;
   - the obligation register (the successor of §18.6): the Vaughan decomposition and the coprimality factorization are discharged;
   - the next `4.5` route-pointer note in `docs/sg_lower_bound_route.md`;
   - `docs/INDEX.md`, `lean/PsiQ2/ARCHITECTURE.md` (the new module), and one accurate README sentence.
3. Run `bash PsiQ2/check.sh` and require `CHECK_EXIT:0`.
4. Create the tag `brief-63` **locally only** (do not push it). Push `master` normally and confirm with `git ls-remote origin`.

## Rules

- **Never:** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC` in the library. Never edit a fingerprint-pinned statement or a frozen document. **`KFrameInterface.lean` and `TypeII.lean` are not edited.**
- **Git:** never rebase, amend, squash or force-push. Never move a pushed tag. Make small commits, each building green. Keep LF line endings (check with `git diff --ignore-cr-at-eol --stat` against `git diff --stat`). Scan each diff for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_` and `apk_`. Never read or print `.env`.
- **Files and wording:** write nothing outside the repository. Nothing is called new, novel or a discovery. No posting anywhere.
- **Surprises:** if the book's statement (§19.1) and the plan above disagree, the book wins. Record the difference.

## Report at the end

- Commit hashes.
- The exact statements of `corollary26_7_holds` and `corollary26_7_holds_windowed`, with the constant.
- Whether Step 1's salvage was needed.
- The `check.sh` exit code.
- The local tag.
- The final push, confirmed with `ls-remote`.
- Any stall, with its verbatim goal.
