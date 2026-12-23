# Math Atlas: Brief 78

The linear sieve, part 2: the functions f_n, their support and their geometric decay

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 77 machine-checked Rosser's weights and the reduction X·G⁻ − R ≤ S ≤ X·G⁺ + R. It also wrote the blueprint for the rest of the linear sieve (§34.2 of `docs/sg_character_large_sieve.md`, and `docs/linear_sieve_plan.md`).

This brief is **Stage B**: the functions f_n whose series give the sieve functions,

𝔽 = 1 + Σ_{n odd} f_n and 𝕗 = 1 − Σ_{n even} f_n,

together with their support, continuity and monotonicity, and the decay bound f_n ≤ 2e²κ^{n−1}h. Everything here is about explicit real functions. It is unconditional, and no obligation changes status.

**The reviewer's numerical checks of the blueprint** (mpmath, 30 digits; not proofs):
- **B5 is very tight.**
  - H(2) = e^{−2} + (e^{−2} − e^{−3}) + 3E₁(3) = 0.26002864, with E₁(3) = ∫₃^∞ e^{−t}/t dt = 0.01304838.
  - κ·2·h(2) = 0.26003321 at κ = 0.9607.
  - So H(2) ≤ κ·2h(2) holds with slack **4.6·10⁻⁶**, and α = e²H(2)/2 = 0.96068311.
  - The rational enclosures of e^{−2}, e^{−3} and E₁(3) must be good to about 10⁻⁷.
- **A defect in the blueprint's convergence claim for Stage D.** §34.2 ("The analytic heart, resolved") says τ_n decays like n·(κ + (4e/3 + κ)ε)^n, so Σ τ_n is bounded uniformly for ε ≤ 1/100. But at ε = 1/100, κ + (4e/3 + κ)ε = **1.0066 > 1**, and the series diverges. The ratio is below 1 only for ε < about 1/115; at ε = 1/150 it is 0.9913. This does not block the programme, since ε can be made arbitrarily small by removing more small primes (Stage E). But the plan must be corrected **before** Stage D is built on it. WS0 below does that.

**The honesty frame:**
- Unconditional statements about explicit functions; no obligation changes status.
- The linear sieve is not yet proved.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- §34 of `docs/sg_character_large_sieve.md` (the sources, the blueprint nodes B1–B6 and the risks) and `docs/linear_sieve_plan.md`.
- The sources as cited there:
  - [BJS] Bordignon–Johnston–Starichkova, arXiv 2207.09452, §2, especially (7), (15)–(17), (26), (31) and Lemmas 8–10;
  - [B20] Bordignon, arXiv 2007.08774.
- `ChenMargin.lean`, for the style of interval-integral and monotonicity lemmas and the rational enclosures already used; and the library's log 2 bounds.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-77` tag** (at `efffaf1`), and verify `master` and the tags `brief-65` to `brief-77` with `git ls-remote`. Create `brief-78` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (two commits)

1. **One commit, unchanged:**
   - `specs/math-atlas-brief-78.md`;
   - `review/independent_scoring/brief-77-scoring-results.md`;
   - the paper `.md` and `.docx` (version 40: the Rosser-weights paragraph).
2. **A records commit.** Add to `docs/corrections.md`, under a "Source notes" heading if none exists, the Kumchev–Tolev (4.11) point Brief 77 found: λ⁻(d) = 0 for d ≥ D fails at single primes, since λ⁻(p) = −1. It is harmless where the source applies the weights (z ≤ D). Skip this if the point is already recorded there, and say so.

## WS0. Blueprint check (own commit, before any Lean)

In a new §35.1 of the notes:

1. **Verify B1–B6 against [BJS], verbatim with page numbers:**
   - the definition of h ((7));
   - the recursion for f_n ((15)–(17)), with the lower limits c_n (3 for odd n, 2 for even n) and the base case f₁(s) = (3 − s)/s on [1, 3];
   - the support claim f_n(t) = 0 for t ≥ n + 2;
   - Lemmas 8–10, and the constants 4e/3, κ = 0.9607 and κ̃ = 0.9214.

   For each, say whether [BJS] proves it or cites Nathanson ch. 9. Where it cites, write the proof out in the notes; it is proved in Lean here in any case.
2. **The Stage-D ratio.** Re-derive from [BJS] (31) and Lemma 11 the recursion for τ_n, and the condition on ε under which Σ τ_n converges. Confirm or correct the reviewer's arithmetic above. Then:
   - correct §34.2 and `docs/linear_sieve_plan.md`, recording the admissible range of ε (for example ε ≤ 1/150) and noting the correction;
   - check that [BJS]'s own hypothesis ε ≤ 1/74 is consistent with their recursion. If it is not (for example, if their recursion is not the one in §34.2), record exactly what their recursion is.

   This is a records correction to an unfrozen plan. Stage E absorbs any fixed small ε.
3. **Sanity computation** (a script in `scripts/`; evidence only). Compute f_n numerically for n ≤ 40 on a fine grid. Check:
   - B3 (the support);
   - B5 at s = 2, 2.5, 3, 4, 6, 10 (record the ratio H(s)/(s·h(s)));
   - B6, as the maximum over the grid of f_n/(2e²κ^{n−1}h).

   Then compute the truncated series 𝔽(s) = 1 + Σ_{n odd ≤ 39} f_n(s) on [1, 5] and 𝕗(s) = 1 − Σ_{n even ≤ 40} f_n(s) on [2, 6], and compare them with 2e^γ·`sieveF0` and 2e^γ·`sieveSmallF0` (2e^γ = 3.5621448). Record the maximum discrepancy. This checks, before Briefs 79–80, that the series route reaches the registered functions. In particular, s·𝔽(s) should be constant and equal to 2e^γ on [1, 3].

**Stop rules:**
- If [BJS]'s definitions differ from B1–B6 in a way that changes the statements to be proved, stop after WS0 and report.
- If the sanity computation shows the series does not converge to the registered closed forms (a discrepancy beyond truncation error), stop after WS0 and report. Do not build Stage B on a wrong normalisation.

## WS1. h and H (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveFn.lean`. Earlier files are frozen.

1. **h**, exactly as [BJS] (7), piecewise on (0, ∞), with continuity on [1, ∞) or wherever [BJS] claims it, and positivity. **H(s)** = ∫_s^∞ h(t − 1) dt for s ≥ 2. The definition is improper only through ∫₃^∞ e^{−t}/t dt; establish integrability and write H as finite integrals plus that tail.
2. **B4:** h(s − 1) ≤ (4e/3)·h(s) for s ≥ 2, case by case on [2, 3], [3, 4] and [4, ∞).
3. **B5:** H(s) ≤ κ·s·h(s) for s ≥ 2, with κ = 9607/10000, and the odd-case companion with κ̃ = 9214/10000 as [BJS] (26) states it.
   - Split the ranges [2, 3], [3, 4] and [4, ∞).
   - Bound the tail E₁(3) ≤ 0.013049, or whatever the slack needs, by integration by parts, with an explicit remainder.
   - Use rational enclosures of e^{−2} and e^{−3} from truncated series with explicit remainders.
   - The slack at s = 2 is 4.6·10⁻⁶ (see above), so plan the precision accordingly.
   - Keep every numerical goal rational, closed by `norm_num` or `linarith`. No `native_decide`.

## WS2. The f_n (own commits)

1. **Definition (B2)** by recursion on n, with `intervalIntegral` and the upper limit n + 2:
   - f₁(s) = (3 − s)/s on [1, 3], and 0 for s > 3;
   - f_n(s) = s⁻¹·∫_{max(s, c_n)}^{n+2} f_{n−1}(t − 1) dt for n ≥ 2.

   Also fix the value on (0, 1), or on (0, 2) for even n, as [BJS] does, or as 0 with a note.
2. **One induction** proving together, for every n:
   - continuity on the relevant ray;
   - nonnegativity;
   - monotonicity (nonincreasing) where [BJS] claims it;
   - **support (B3):** f_n(t) = 0 for t ≥ n + 2.

   Then state the recursion as a theorem, with ∫_{max(s, c_n)}^∞, using the support.
3. **Decay (B6):** f_n(s) ≤ 2e²·κ^{n−1}·h(s), for odd n with s ≥ 1 and even n with s ≥ 2, by induction using B4, B5 and the recursion. Follow [BJS] Lemma 8 as written in WS0.
4. **Corollary:** Σ_n f_n(s) ≤ 2e²·h(s)/(1 − κ), with summability, which Brief 79 needs.

## WS3. Audit, records and freeze

**Audit.** Add the headlines (B4, B5, the support, the decay, and summability), all with no premises. Regenerate the baseline deliberately; no existing line changes.

**Records.**
- §35 of the notes.
- The corrected §34.2 and `docs/linear_sieve_plan.md` (WS0 item 2).
- `docs/STATUS.md`.
- The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- A README update only if the status sentence changes; it should not.

**Freeze.**
- `FINGERPRINT_brief78.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-78`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0's stop rules** are hard stops.
- **Critical path:** WS1 (B5) and WS2 (definition, support, decay). If B5's numerics stall, freeze with WS2's definition and support, and record B5's remaining goal. Never loosen κ silently: κ feeds the Stage-D ratio.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-78-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.
- Scripts are evidence only.

## Out of scope

- 𝔽 and 𝕗 as series, their integral system, the limits, 𝕗(2) = 0 (Brief 79).
- The constant 2e^γ and the matching with the closed forms (Brief 80).
- The main terms (Brief 81).
- The paper.

## Report

- WS0: the verbatim definitions with pages; what [BJS] proves and what it cites; the corrected Stage-D ratio and admissible ε; the sanity numbers (the B5 ratios, the B6 maximum, and the series-against-closed-form discrepancies).
- The statements of B4, B5, the support, B6 and the summability corollary.
- The enclosures used for B5, with their precision.
- The obligation-baseline diff.
- Line count against the estimate: 1500–2500.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
