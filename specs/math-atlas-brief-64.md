# Math Atlas: Brief 64

The type-I half: the short pieces of Vaughan's identity in arithmetic progressions

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

This is a **proof brief**, and it is elementary throughout. Brief 63 proved Vaughan's identity and Koukoulopoulos' Corollary 26.7, the type-II (bilinear) half for Λ♭. The rest of Λ is short pieces: Λ_{≤U}, μ_{≤V} ∗ log, and μ_{≤V} ∗ Λ_{≤U} ∗ 1. In the book's Bombieri–Vinogradov proof these are handled with no analytic input at all:

- Λ_{≤U} by the trivial bound (book p. 279);
- the remaining short pieces by the type-I estimate, Theorem 26.2 and Corollary 26.3 (book pp. 280–281), via (26.9).

This brief formalises that half with explicit constants.

The honesty frame is unchanged. These are bounds for the discrepancy of short convolutions in progressions. They hold for any coefficients of the stated size, contain no prime-distribution content, and say nothing about primes in progressions by themselves. The Brun survivor lower bound remains the project's only unconditional lower-bound result.

## Read first

`AGENTS.md` (all of it applies); `docs/sg_character_large_sieve.md` §19 (Brief 63, including §19.1 item 3, which scopes this brief); `lean/PsiQ2/SophieGermain/LowerBound/Vaughan.lean`; `lean/PsiQ2/ARCHITECTURE.md`. Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, run in Git Bash. Never build mathlib from source.

## Step 0. Push the preceding state

Verify `git status`. Only the T0 files below may be uncommitted. Push `master` (never force); if the push is rejected, stop and report. Then push the `brief-63` tag (at `e7c233508d455ae108d42d9f8110824eb9a37283`) and verify both with `git ls-remote`. Create this brief's tag `brief-64` locally at the end and **do not push it**. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-64.md`;
- `review/independent_scoring/brief-63-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`, which is the reviewer's Brief 63 paper update: Lemma 25 and Theorem 26.

## WS0. Source extraction (own commit, before any Lean)

Open Koukoulopoulos (the preliminary GSM 203 PDF in `tmp/`). Record verbatim, with book page and PDF index, in a new §20.1 of `docs/sg_character_large_sieve.md`:

1. **The definition of Δ_f(y; q, a)** used in chapter 26 (around p. 278): which mean is subtracted (coprime mean or 1/q-mean), the condition on a, and real or integer y.
2. **Theorem 26.2 in full**: its hypotheses on the coefficient sequence (support, size, the form a ∗ 1 or a ∗ log), and its bound.
3. **Corollary 26.3 in full**, together with the book's definition of Λ♯. In particular, check whether Λ♯ includes Λ_{≤U}. §19.1 item 3 suggests the book treats Λ_{≤U} separately, so that Λ = Λ_{≤U} + Λ♯ + Λ♭. The project's `lambdaSharp` = Λ − Λ♭ does include Λ_{≤U}. Record the difference and state results for both objects.
4. **The trivial bound for Λ_{≤U}** (p. 279), and the summed forms (26.7) and (26.9), as displayed.

If the book and the plan below disagree, **the book wins**. Formalise the book's statements, and record the difference.

## WS1. The discrepancy and the counting lemmas (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/TypeI.lean`. Use the project conventions: plain `ℕ → ℂ` sequences, `dirichletConvC`, and the Brief 63 definitions from `Vaughan.lean` (`truncMangoldtBelow`, `truncMoebiusBelow`, `logSeq`, `oneSeq`, `mangoldtSeq`, `lambdaSharp`). Reuse them; do not redefine them. `KFrameInterface.lean`, `TypeII.lean` and `Vaughan.lean` are frozen at `brief-63`, so add new declarations in the new file only.

1. **`apDiscrepancy (f : ℕ → ℂ) (y q a : ℕ) : ℂ`**, the book's Δ_f(y; q, a) exactly as WS0 records it. Expected form: Σ_{n≤y, n≡a (q)} f(n) − (1/φ(q)) Σ_{n≤y, (n,q)=1} f(n). Use integer y unless the book's real y matters; if it does, record why.
2. **Class counts.** For q ≥ 1, every residue b and every Y: #{1 ≤ m ≤ Y : m ≡ b (q)} = Y/q + θ with |θ| ≤ 1. Hence, summing over the φ(q) coprime classes, #{m ≤ Y : (m, q) = 1} = φ(q)·Y/q + θ′ with |θ′| ≤ φ(q). **Do not use Möbius inversion for this**: the class-by-class sum is exact and gives the clean error.
3. **The interleaving lemma (the log-weighted count).** For a nonnegative weight w that is nondecreasing on [1, Y], and any two residues b and b′ mod q:

   |Σ_{m≤Y, m≡b} w(m) − Σ_{m≤Y, m≡b′} w(m)| ≤ w(Y).

   The elements of the two classes interleave: pair the i-th element of each class, and the unmatched element (at most one) contributes at most w(Y). Apply it with w = log.

## WS2. The type-I estimate (own commits)

In the expected shape; the book's statement from WS0 governs. Let α be supported on [1, D], and let 1 ≤ q, (a, q) = 1 and y ≤ x. In every bound below the sum Σ|α(d)| runs over d ≤ D.

1. **`apDiscrepancy_conv_one_le`**: |Δ_{α∗1}(y; q, a)| ≤ 2·Σ|α(d)|.

   *Proof.* Σ_{n≤y, n≡a} (α ∗ 1)(n) = Σ_{d≤D} α(d)·#{m ≤ y/d : dm ≡ a (q)}. If (d, q) > 1 the inner count is 0, because (a, q) = 1. If (d, q) = 1 it is (y/d)/q + θ, by WS1.2 applied to the class a·d⁻¹. The coprime mean expands the same way, and only d with (d, q) = 1 contribute, with the count φ(q)(y/d)/q + θ′. The main terms cancel exactly, and the errors are at most 1 + 1 per d.
2. **`apDiscrepancy_conv_log_le`**: |Δ_{α∗log}(y; q, a)| ≤ Σ|α(d)|·log y.

   *Proof.* The same expansion, with the inner sums Σ_{m≤y/d, m≡b} log m. The coprime mean is the average over the φ(q) coprime classes of the same sums, so by WS1.3 each class differs from that average by at most log(y/d) ≤ log y.

## WS3. The short pieces and Corollary 26.3 (own commits)

Let U, V ≥ 1, UV ≤ x, x ≥ 2, 1 ≤ q, (a, q) = 1 and y ≤ x.

1. **Coefficient size facts.**
   - ‖μ_{≤V}(d)‖ ≤ 1, supported on [1, V];
   - β = μ_{≤V} ∗ Λ_{≤U} is supported on [1, UV], with ‖β(d)‖ ≤ log d, since Σ_{e∣d} Λ(e) = log d and |μ| ≤ 1;
   - Σ_{n≤U} Λ(n) ≤ U·log U. This is elementary: there are at most U terms, each at most log U. Use mathlib's Chebyshev bounds only if the book's constant needs them.
2. **The four pieces:**
   - |Δ_{Λ_{≤U}}| ≤ 2U log x, since both sums are at most Σ_{n≤U} Λ;
   - |Δ_{μ_{≤V} ∗ log}| ≤ V log x, by WS2.2;
   - |Δ_{μ_{≤V} ∗ Λ_{≤U} ∗ 1}| ≤ 2UV log x, by WS2.1 with the associativity from `Vaughan.lean`;
   - Δ is linear in f, so the discrepancy of Λ − Λ♭, the project's `lambdaSharp`, is bounded by the sum, ≤ 5UV log x when U, V ≥ 1.
3. **`corollary26_3_holds`**: the book's Corollary 26.3 in the book's shape, for the book's Λ♯ from WS0, with an explicit constant. Also `lambdaSharp_apDiscrepancy_le` for the project's `lambdaSharp`, if the two objects differ.
4. **Summed forms**, each a one-line sum over q ≤ Q:
   - the type-I contribution (26.9): Σ_{q≤Q} max_{y≤x} max_{(a,q)=1} |Δ_{Λ♯}(y; q, a)| ≤ C·Q·UV log x;
   - the trivial contribution (26.7): Σ_{q≤Q} max |Δ_{Λ_{≤U}}| ≤ 2Q·U log x.

   State the maxima with `Finset.sup'` over y ∈ [0, x] and over the a coprime to q, in the style of `maxTruncatedCharSum`.

## WS4. Relation to the registered obligations (documentation, own commit)

The registered `typeI_obligation` (in `AnalyticObligations.lean`, the Matomäki–Shao sieve-output shape at the (log x)⁻¹⁰ scale) is **a different object**: a bilinear remainder sum for the sieve instance, not the K-frame discrepancy of short pieces. Do not claim that it is discharged. In the obligation register (the successor of §18.6), record:

- `corollary26_3_holds` as discharging the K-frame type-I limb;
- `typeI_obligation` as unchanged, with one sentence on why the shapes differ.

## WS5. Freeze (own commits)

1. `FINGERPRINT_brief64.txt` for exactly the new declarations, wired into `check.sh` as `FINGERPRINT_brief63.txt` is. The axiom audit must be extended to all of them; expected only `propext`, `Classical.choice` and `Quot.sound`. **No declaration names ending in an apostrophe**: the audit parser cannot read them (a Brief 61 and Brief 63 lesson).
2. Documentation:
   - the notebook Brief-64 section, with the honesty frame;
   - §20.2 of the large-sieve notes (what is machine-checked, and any difference from the book);
   - the next `4.5` route-pointer note;
   - `docs/INDEX.md`, `lean/PsiQ2/ARCHITECTURE.md` (the new module), and one accurate README sentence.
3. `bash PsiQ2/check.sh`, requiring `CHECK_EXIT:0`.
4. Local tag `brief-64` (not pushed). Push `master` normally and confirm with `git ls-remote origin`.

## Lean hygiene

- One kind of reasoning per lemma. The class-count lemma, the interleaving lemma, the expansion of Σ (α ∗ 1) over a class, and the cancellation of main terms are four separate lemmas.
- If a goal mixes ℕ division, coprimality and real casts, split it.
- If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-64-stall.md` with the verbatim goal state.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit a fingerprint-pinned statement or a frozen document.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources (`AGENTS.md` rule 5); WS0 is done at the page.
- Nothing is called new, novel or a discovery. No posting.

## Out of scope

- The Bombieri–Vinogradov assembly: the character expansion of Δ for Λ♭, the conductor split, and the combination with Corollary 26.7. That is the next brief, conditional on the small-conductor input.
- Theorem 26.4 and Siegel–Walfisz.
- The paper (the reviewer updates it at review).

## Report

- WS0 extraction with page references, and any difference from the expected shapes (especially Δ's definition and Λ♯).
- Every endpoint with its exact statement and constant.
- Line count against the estimate: 400–800 lines in total.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
