# Math Atlas: Brief 81

The linear sieve, part 5: the main terms G± against V(z)·(𝔽 + Cε) and V(z)·(𝕗 − Cε)

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

After Briefs 77–80 the linear sieve has two of its three parts:
- **the combinatorics:** Rosser's weights, the sandwich, and X·G⁻ − R ≤ S ≤ X·G⁺ + R (`RosserWeights.lean`);
- **the sieve functions:** f_n, 𝔽 and 𝕗, A = 2e^γ, and 𝔽 = 2e^γ·F₀ on [1, 5], 𝕗 = 2e^γ·f₀ on [2, 6] (`LinearSieveFn`, `LinearSieveFF`, `LinearSieveConst`).

This brief is **Stage D**: the bridge between them. Its target, under a (1 + ε) dimension condition with ε ≤ 1/150:

**G⁺ ≤ V(z)·(𝔽(s) + C·ε) for s ≥ 1, and G⁻ ≥ V(z)·(𝕗(s) − C·ε) for s ≥ 2,**

where:
- G± = `rosserG D k δ P` is the main term of Brief 77;
- V(z) = ∏_{p∈P, p<z}(1 − δ(p));
- s = log D/log z;
- C is an absolute constant.

Brief 82 then assembles everything into `linearSieve_proved`.

**The nodes** (§34.2 of `docs/sg_character_large_sieve.md`):
- **D1.** The main-term identity G⁺ = V + Σ_{n odd} T_n and G⁻ = V − Σ_{n even} T_n, with T_n the sum over the sets whose minimal failing index is n ([L] (4.4)–(4.5); [BJS] Prop. 13). These are finite sums.
- **D2.** The recursion T_n(D, z) = Σ_{p∈P, p<z, [n odd ⇒ p³ < D]} δ(p)·T_{n−1}(D/p, p), and T₁ for 1 ≤ s ≤ 3 (zero for s > 3). Cited to Nathanson (9.13); unopened.
- **D3.** Partial summation: Σ_{w≤p<z} δ(p)V(p)Φ(p) ≤ (K − 1)V(z)Φ(z) − K·V(z)·∫_w^z Φ(u) d(log z/log u), for Φ increasing, under V(u)/V(z) ≤ K·log z/log u. Cited to Nathanson Lemma 9.8; stated without proof in [B20].
- **D4.** The induction: T_n(D, z) ≤ V(z)·(f_n(s) + ε·τ_n·e²·h(s)), for odd n with s ≥ 1 and even n with s ≥ 2 ([BJS] Lemma 11), with the project's single-ratio simplification τ_n = τ_{n−1}·(κ + (4e/3 + κ)ε) + c·κ^{n−2}. This converges for ε ≤ 1/150 (ratio 0.99127, corrected in Brief 78).
- **D5.** The conclusion above, from D1 and D4 term by term.

**Hypotheses in this brief are mathematical hypotheses of theorems, not obligations.** The Stage-D headlines are sieve inequalities for any finite set of primes P and any density δ with 0 ≤ δ < 1 satisfying an explicit (1 + ε) dimension condition. Those hypotheses appear in the statements, as in any textbook lemma. **No registered obligation may appear as a premise.** The obligation audit must show premises=[] for every headline.

**The honesty frame:**
- Unconditional sieve inequalities under explicit hypotheses on δ; no obligation changes status.
- Nothing is called new.
- Steps cited to Nathanson ch. 9 (unopened), and the builder's own simplification of D4, are derived on paper in the notes before they are formalised. Lean then checks them.

## Read first

- `AGENTS.md`.
- §34 (D1–D5, the dimension condition, the risks), §35.1 item 2 (the corrected Stage-D ratio), §36 and §37 of `docs/sg_character_large_sieve.md`, and `docs/linear_sieve_plan.md`.
- The sources: [L] Lichtman, arXiv 2109.02851, (4.4)–(4.5) and Lemma 4.3; [BJS] arXiv 2207.09452v6, (28), Prop. 13 and Lemma 11; [B20] arXiv 2007.08774, p. 9.
- The library:
  - `RosserWeights.lean` (`rosserLam`, `rosserAdm`, `rosserG`, the minimal-failing-index decomposition behind the sandwich);
  - `LinearSieveFn.lean` (`fn`, `hfn`, `fn_recursion`, monotonicity, B4, B5, B6);
  - `LinearSieveFF.lean` and `LinearSieveConst.lean` (`FF`, `ff`, the series bounds);
  - `MertensPowerRange.lean` and the Brief 72 product lemmas, for the style of partial summation.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-80` tag** (at `9bea21f`), and verify `master` and the tags `brief-65` to `brief-80` with `git ls-remote`. Create `brief-81` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-81.md`;
- `review/independent_scoring/brief-80-scoring-results.md`;
- the paper `.md` and `.docx` (version 43).

## WS0. Paper derivations (own commit, before any Lean)

In §38.1 of the notes, write complete paper proofs, in the project's notation, of the following. Mark each as "from source (page)" or "derived here".

1. **D1**, from the minimal-failing-index decomposition. State T_n exactly, as a finite sum over subsets S ⊆ P with product conditions, matching `rosserAdm` and the position convention `pos` of Brief 77. Then show G± = V ± Σ T_n as an exact identity.
2. **D2**, the recursion, by removing the smallest prime of S, and the T₁ formula by telescoping, δ(p)V(p) = V(p) − V(p⁺). Fix the exact convention for V at a prime: whether p < u or p ≤ u. Keep it consistent with V(z) = ∏_{p<z}.
3. **D3**, partial summation, derived in full:
   - Abel summation against the telescoping;
   - the density bound V(u)/V(z) ≤ K·log z/log u, applied to each partial product;
   - the passage from the step function to the Stieltjes integral ∫ Φ d(log z/log u);
   - the exact hypotheses on Φ: increasing; continuous or right-continuous, as needed;
   - the endpoint terms.
4. **D4**, the induction, with the single-ratio simplification, derived in full. State τ₁, the constant c, and the recursion for τ_n. Show:
   - how D2 + D3 + B4, B5 and the recursion for f_n give the inductive step, for odd and even n separately;
   - the range checks (for even n, z ≤ D^{1/2} makes log(D/p)/log p ≥ 1; for odd n, p³ < D makes it ≥ 2);
   - that Φ(p) = f_{n−1}(log(D/p)/log p) + ε·τ_{n−1}·e²·h(·) is increasing in p, using the monotonicity of f_n and h;
   - how ∫ Φ d(log z/log u) becomes s·f_n(s) through the substitution t = log D/log u.

   Then prove the bound Σ τ_n ≤ C_τ for ε ≤ 1/150, with C_τ explicit.
5. **D5**, with the constant C = e²·Σ τ_n·sup h made explicit. Use h ≤ e^{−2} on [1, ∞), so e²h ≤ 1.

**Sanity checks** (scripts in `scripts/`; evidence only):
- **D1 and D2 exactly,** with rational arithmetic. Take P = the primes below z, for z ∈ {30, 50}, δ(p) = 1/p and 1/(p − 1), and D ∈ {100, 1000, 10⁴}. Compute G± from the weights, V and the T_n by their definitions and by the recursion, and check the identities exactly. This catches off-by-one errors in the failing-index and V conventions.
- **D3 numerically,** for a smooth increasing Φ and P a range of primes with δ(p) = 1/p: report both sides.

**Stop rule:** if D1 or D2 fails exactly, or D4's derivation does not close for both parities with the stated ranges, stop after WS0 and report.

## WS1. D1 and D2 (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveMain.lean`. Earlier files are frozen.

1. **Definitions:** V(P, δ, z), and T_n(P, δ, D, z), exactly as in WS0.
2. **D1:** `rosserG D 1 δ P = V + Σ_{n odd} T_n` and `rosserG D 0 δ P = V − Σ_{n even} T_n`, as finite sums. The upper index is bounded by |P|.
3. **D2:** the recursion, and T₁ for 1 ≤ s ≤ 3 together with T₁ = 0 for s > 3.

## WS2. D3, partial summation (own commit)

The partial-summation inequality, with exactly the hypotheses derived in WS0 item 3. The density bound is a hypothesis of the lemma. State the Stieltjes integral in a form Lean handles well, for example as ∫_w^z Φ(u)·(log z)/(u·(log u)²) du, a Lebesgue integral with an explicit density. Record the equivalence in the notes.

## WS3. D4, the induction (own commits)

The induction for both parities, under the (1 + ε) dimension condition with ε ≤ 1/150 as a hypothesis. Include:
- the τ_n recursion and its bound Σ τ_n ≤ C_τ, as a separate lemma about real sequences;
- the range checks as separate lemmas;
- the monotonicity of Φ as a separate lemma.

## WS4. D5 (own commit)

```
theorem rosserG_upper_le : ... → rosserG D 1 δ P ≤ V z * (FF s + C * ε)   -- s ≥ 1
theorem rosserG_lower_ge : ... → V z * (ff s - C * ε) ≤ rosserG D 0 δ P   -- s ≥ 2
```

The hypotheses are exactly those of WS0 item 5: P a finite set of primes below z; 0 ≤ δ < 1; the (1 + ε) dimension condition on P; ε ≤ 1/150; 1 < D; the range of s. **C must be an explicit numeral.**

## WS5. Audit, records and freeze

**Audit.**
- Headlines: D1, D2, D3, the τ bound, D4 for both parities, and D5. Every one has premises=[], meaning only hypotheses inside the statement and no obligation.
- Regenerate the baseline deliberately; no existing line changes.

**Records.**
- §38 of the notes.
- `docs/linear_sieve_plan.md`: mark 81 done, and record the explicit C for Brief 82.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`, and the README's "latest frozen brief" line.

**Freeze.**
- `FINGERPRINT_brief81.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-81`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0's stop rule** is a hard stop.
- **Order:** WS1 → WS2 → WS3 → WS4.
  - If D3 stalls, freeze with D1 and D2.
  - If D4 stalls, freeze with D1–D3 and the τ lemma, and record the remaining goal. Brief 82 then starts with D4.
  - Partial delivery is acceptable. A weakened statement is not.
- **Never loosen ε₀ = 1/150 or κ,** and never add an obligation as a premise.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-81-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.
- Scripts are evidence only.

## Out of scope

- Removing the small primes, the level and the endpoints.
- `linearSieve_proved` (Brief 82).
- The paper.

## Report

- WS0: which steps came from a source and which were derived; the D4 constants (τ₁, c, C_τ, C); the exact D1/D2 sanity results; the D3 numbers.
- The headline statements of D1–D5 verbatim, with their hypotheses.
- The obligation-baseline diff.
- Line count against the estimate: 2000–3000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
