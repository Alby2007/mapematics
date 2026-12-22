# Math Atlas: Brief 63

Vaughan's identity, and the dyadic decomposition of Λ♭ that feeds the type-II engine

This is a **proof brief**, and it is elementary throughout. Brief 62 closed the type-II engine: `typeIICharacterSumCorrected_holds` (Koukoulopoulos Theorem 26.6, the form the book prints). The engine consumes Dirichlet convolutions of general sequences. The prime sequence acquires that structure through Vaughan's identity, which turns Λ into short pieces plus the bilinear piece Λ♭. Corollary 26.7 then cuts Λ♭ dyadically into pieces α_j ∗ β_j to which Theorem 26.6 applies. Brief 60's dependency map (`docs/sg_character_large_sieve.md` §16.2) classifies this as **"elementary formalisation — and required"**: pure finite algebra of arithmetic functions, independent in kind from every analytic input.

The honesty frame is unchanged. Vaughan's identity is an exact algebraic identity, and nothing about the distribution of primes follows from it. The Brun survivor lower bound remains the project's only unconditional lower-bound result.

## Step 0. Push the preceding state

Verify `git status`. Only the reviewer files listed in T0 may be uncommitted. Push `master` (never force); if the push is rejected, stop and report. Then push the `brief-62` tag (at `2ca5eba52a27f7038f2d5bd9bce0c8f03ad4406b`) and verify both with `git ls-remote`. For this brief's own tag `brief-63`: create it locally at the end and **do not push it**. Push `master` at the end, as in Brief 62.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-63.md`;
- `review/independent_scoring/brief-62-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`, which is the reviewer's Brief 62 paper update.

## Workstream 0. Source extraction (own commit, before any Lean)

Open Koukoulopoulos (the preliminary GSM 203 PDF in `tmp/`) and Vaughan's identity at its source in the book. Record verbatim, with book page and PDF page index, in a new §19.1 of `docs/sg_character_large_sieve.md`:

1. **The identity as the book states it.** Give the equation number and its exact truncation conventions: strict or non-strict at U and V, and whether it holds for all n or for n > V, or some other range. Also record the book's names for the pieces, for example whether it writes Λ♯ for the complement of Λ♭.
2. **Corollary 26.7 in full** (book p. 285): its hypotheses, the definitions of α_j and β_j, the range of j, and the displayed bound. The project has the decomposition at §15.5 item (1) (around line 3382), but the full statement and its hypotheses have not been recorded.
3. **Where the non-Λ♭ pieces go in the book's Bombieri–Vinogradov proof** (pp. 284–286, (26.10)–(26.13)). Record one line per piece saying which estimate handles it. Do not formalise this; it scopes the next brief.

If the book's identity differs from the shape in WS1 below (for example a different truncation convention), **the book wins**. Formalise the book's form, and record the difference in the report.

## Workstream 1. Vaughan's identity (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/Vaughan.lean`. It must follow the project conventions:

- plain `ℕ → ℂ` sequences;
- `dirichletConvC` for convolution;
- real-threshold truncations written exactly as `truncMangoldtAbove` and `truncMoebiusAbove` are in `KFrameInterface.lean`.

**`KFrameInterface.lean` is not edited.** Its definitions (`truncMangoldtAbove`, `truncMoebiusAbove`, `oneConvTruncMangoldtAbove`, `lambdaFlat`) are reused as they are.

1. **Companion definitions**, in the same style:
   - `truncMangoldtBelow U n`, which is Λ(n) if n ≤ U and 0 otherwise;
   - `truncMoebiusBelow V n`, the same for μ;
   - `logSeq n`, the sequence log n as a complex number, with value 0 at n = 0;
   - `oneSeq n`, the constant-1 sequence supported on n ≥ 1, if one does not already exist. Check `TypeII.lean` and `KFrameInterface.lean` first and reuse any existing one.
   - The splitting lemmas `truncMangoldtBelow U n + truncMangoldtAbove U n = Λ(n)`, and the same for μ.
2. **Convolution algebra for `dirichletConvC`**, if it is not already in the library. Grep first; at `2ca5eba` only `dirichletConvC_truncAt_of_le` exists. The lemmas are:
   - associativity on n ≥ 1;
   - commutativity;
   - left and right distributivity over `+` and `−`.

   Either prove them directly over `Nat.divisorsAntidiagonal`, or prove one bridge lemma to mathlib's `ArithmeticFunction` convolution for sequences vanishing at 0 and transfer through it. The bridge is likely shorter. Record which route you took.
3. **The two classical inputs, in `dirichletConvC` form:**
   - `mangoldt_conv_one_eq_log`, giving (Λ ∗ 1)(n) = log n for n ≥ 1, from mathlib's `ArithmeticFunction.vonMangoldt_sum`;
   - `moebius_conv_one_eq_delta`, giving (μ ∗ 1)(n) = 1 if n = 1 and 0 otherwise, from `ArithmeticFunction.moebius_mul_coe_zeta` or its sum form.
4. **`vaughan_identity`.** In the expected shape, for every real U and V and every n ≥ 1:

   `Λ(n) = Λ_{≤U}(n) + (μ_{≤V} ∗ log)(n) − (μ_{≤V} ∗ Λ_{≤U} ∗ 1)(n) + lambdaFlat U V n`,

   with `lambdaFlat` exactly as frozen in `KFrameInterface.lean`, that is `(1 ∗ Λ_{>U}) ∗ μ_{>V}`. The expected shape needs **no hypothesis** on U, V or n beyond n ≥ 1. The proof is the four-line expansion of (μ − μ_{≤V}) ∗ (Λ − Λ_{≤U}) ∗ 1 using the two classical inputs. If the WS0 extraction shows a different form, prove that form, and also the expected shape if it follows.
5. **The complement.** Define `lambdaSharp U V n := Λ(n) − lambdaFlat U V n`, using the book's name if WS0 finds one, and prove that it equals the three short pieces. This is the object the next brief's type-I estimates will consume.

## Workstream 2. The coprimality factorization and the dyadic decomposition (own commits)

Corollary 26.7's construction, as exact identities. Write 1_{(n,r)=1} for the coprimality indicator.

1. **`lambdaFlat_mul_coprime_indicator`**: for every n and r, lambdaFlat U V n · 1_{(n,r)=1} = Σ_{k ∣ n} [(1 ∗ Λ_{>U})(k)·1_{(k,r)=1}]·[μ_{>V}(n/k)·1_{(n/k,r)=1}]. This uses `Nat.Coprime.mul` and `Nat.Coprime.coprime_dvd_left`. It is the identity 1_{(kℓ,r)=1} = 1_{(k,r)=1}·1_{(ℓ,r)=1}, which Brief 60's dependency map lists as "not yet machine-checked".
2. **The dyadic pieces**, as definitions matching WS0's verbatim Corollary 26.7. In the expected form:
   - `vaughanAlpha U r j k` = (1 ∗ Λ_{>U})(k)·1_{2^{j−1} < k ≤ 2^j}·1_{(k,r)=1};
   - `vaughanBeta V r x j ℓ` = μ_{>V}(ℓ)·1_{ℓ ≤ x/2^{j−1}}·1_{(ℓ,r)=1}.
3. **`lambdaFlat_dyadic_decomposition`**: for 1 ≤ x and 1 ≤ n ≤ x,

   lambdaFlat U V n · 1_{(n,r)=1} = Σ_{j ∈ [1, J]} dirichletConvC (vaughanAlpha U r j) (vaughanBeta V r x j) n,

   with an explicit J such that 2^J ≥ x, for example J = Nat.log 2 x + 1. The proof is that every divisor k of n lies in exactly one block (2^{j−1}, 2^j], and then ℓ = n/k ≤ x/k < x/2^{j−1}. So the cut-off on ℓ never removes a term: it is automatic, not an approximation. State the theorem so that this is visible.

## Workstream 3. The norm and support facts the engine consumes (own commits)

These are the inputs that Theorem 26.6's hypotheses and right-hand side need, for each piece:

1. `oneConvTruncMangoldtAbove_norm_le_log`: ‖(1 ∗ Λ_{>U})(k)‖ ≤ log k for k ≥ 1. It holds because Λ ≥ 0 and the full divisor sum is log k.
2. `oneConvTruncMangoldtAbove_eq_zero_of_le`: the value is 0 when k ≤ U, since every divisor of k is then at most U.
3. **Supports:** vaughanAlpha vanishes outside [1, 2^j], and vaughanBeta vanishes outside [1, ⌊x/2^{j−1}⌋]. These are the `f m = 0` and `g n = 0` support hypotheses of `typeIICharacterSumCorrected_obligation`, with M = 2^j and N = ⌊x/2^{j−1}⌋.
4. **ℓ² bounds:**
   - Σ_k ‖vaughanAlpha U r j k‖² ≤ 2^{j−1}·(j·log 2)²;
   - Σ_ℓ ‖vaughanBeta V r x j ℓ‖² ≤ x/2^{j−1}.

   State them over the `Finset.Icc 1 M` ranges the engine uses.

## Workstream 4. Corollary 26.7 (conditional on WS0, stop-and-report)

If the WS0 extraction shows that Corollary 26.7 follows from Theorem 26.6 plus WS2–WS3 and elementary summation over j alone (triangle inequality, max of a sum ≤ sum of maxes), prove it as `corollary26_7_holds`, in the book's exact shape, using `typeIICharacterSumCorrected_holds`.

If it needs anything else, stop this workstream and record exactly what is needed. Examples would be the small-conductor input, a restriction to large conductors expressed through objects the project has not typed, or the window maxima of `windowedMaxRestricted` rather than `maxTruncatedCharSum`. Do not add hypotheses to make it go through. WS1–WS3 are the required deliverable; WS4 is a bonus.

## Workstream 5. Freeze (own commits)

1. `FINGERPRINT_brief63.txt` for exactly the new declarations, wired into `check.sh`. The axiom audit must be extended to all of them; the expected axioms are the standard three.
2. A notebook Brief-63 section with the honesty frame. Update the obligation register: the Vaughan decomposition is discharged, and so is the coprimality factorization. Also the route pointer (the next `4.5` note), `docs/INDEX.md`, `lean/PsiQ2/ARCHITECTURE.md` (the new module), and one accurate README sentence.
3. Full `check.sh`; report `CHECK_EXIT`.
4. Local tag `brief-63` (not pushed). Push `master` normally and confirm with `git ls-remote`.

## Constraints

- Zero `sorry`, zero proof artifacts, probe-first: the standing `AGENTS.md` discipline.
- **No edit to any fingerprint-pinned declaration or frozen document.** In particular `KFrameInterface.lean` (`lambdaFlat` and the truncations) is reused, never modified.
- Anti-loop rule: after three failed compiles on one goal, split it into a helper. After three more, stop and report the goal state verbatim.
- If you get stuck: commit everything that compiles, push `master` (no tag), and write `review/brief-63-stall.md` with the verbatim goal and what remains.
- LF line endings. Write nothing outside the repository. Make small green commits. Never rebase, amend or force-push.
- Literature claims need opened sources (`AGENTS.md` rule 5). WS0 is done at the page.

## Out of scope

- Type-I estimates for the short pieces, and the Bombieri–Vinogradov assembly. WS0 item 3 only scopes them.
- Theorem 26.4 and Siegel–Walfisz (the small-conductor limb).
- Any change to the K-frame decision or the Chen assembly.
- The paper (the reviewer updates it at review).

## Report

- WS0 extraction, with page references, and any difference from the expected shapes.
- Every new endpoint with its exact statement.
- The route taken for the convolution algebra (direct, or through the `ArithmeticFunction` bridge).
- WS4 outcome: proved, or stopped with the exact missing piece.
- Line counts against the estimate: WS1–WS3 at 400–800 lines, WS4 at 200–500.
- Freeze results, commit hashes, and the local tag.
