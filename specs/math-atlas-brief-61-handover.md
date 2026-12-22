# Math Atlas: Brief 61 handover (fresh agent)

You are picking up Brief 61 partway through. The previous agent got stuck in a reasoning loop and was stopped. Nothing is lost: everything up to `ff0d531` is committed, and the working tree is clean.

## Read first, in this order

1. `specs/math-atlas-brief-61.md`: the brief itself, with its constraints and the frozen target.
2. `specs/math-atlas-brief-61-continuation.md`: the WS1 completion protocol and the **anti-loop rule**.
3. `docs/sg_character_large_sieve.md` §15.1: Koukoulopoulos' proof of Theorem 26.6, extracted line by line. Step 8, "assembly", is at about line 2837. Follow this arrangement literally.
4. `lean/PsiQ2/SophieGermain/LowerBound/KFrameInterface.lean`, `typeIICharacterSum_obligation`: the frozen target. **Read item 4 under "What remains" before working on it**: the reviewer found that it is very probably false as written, and you will prove a corrected form alongside it instead.
5. `lean/PsiQ2/SophieGermain/LowerBound/TypeII.lean` (1823 lines) and `lean/PsiQ2/Analytic/Perron.lean` (1499 lines): what is done so far.

The repository is `C:\Users\alber\CascadeProjects\maths`, which is github.com/Alby2007/mapematics. The Lean project is `lean/`, Lean v4.36.0, with mathlib pinned.

## State at hand-over

`master` = `ff0d531`, **14 commits ahead of origin** (origin is at `333c8fb`). The tag `brief-60` = `c05f299`. There is no `brief-61` tag.

There is one untracked file: `review/independent_scoring/brief-61-ws1-checkpoint.md`. It is reviewer material. Commit it unchanged as your first action.

### Done and machine-checked (zero `sorry`)

- **WS1: the Perron lemma.** Pushed at `333c8fb` and verified by the reviewer from a fresh clone.
  - `perron_lemma`: for 0 < y, y ≠ 1, 0 < α and 1 ≤ T, ‖perronMean y α T − 1_{y<1}‖ ≤ 2·exp(−α log y)/max(1, T|log y|).
  - `perronMean_one_sub_half` covers y = 1.
- **WS2: truncation and expansion** (`TypeII.lean`, commits `7f3ae94` to `5d5d720`):
  - support reduction (`truncAt`, `maxTruncatedCharSum_truncAt`, `sum_norm_sq_truncAt_le`, `support_truncAt`);
  - the half-integer discretization (`half_int_ne_nat`, `log_separation_half`, `numerator_bound`);
  - the hyperbola rearrangement (`convC_truncated_eq_double_sum`);
  - the twisted sums and factorization (`rectangle_factorization`), and the per-pair error 8e²Y/x² (`per_pair_perron_error`);
  - the Perron expansion, equation 26.12 (`mainTerm_eq_integral`).
- **WS3: the mean-square assembly, as far as batch 6c** (commits `8629fc7` to `ff0d531`):
  - **`maxTruncated_le_uniform`**: for each q and χ, maxTruncatedCharSum q x (f∗g) χ ≤ (e²/2π)·∫_{−x²}^{x²} ‖F_t‖‖G_t‖/max(α, |t|) dt + (8e²(x + ½)/x²)·(Σ‖f‖)(Σ‖g‖), with α = 1/log x;
  - **`twisted_first_moment_le`**: for each t, Σ_{q≤Q} (q/φ(q)) Σ_{primitive χ} ‖F_t‖‖G_t‖ ≤ √((Q² + 2π⌊M/2⌋)·‖f‖₂²)·√((Q² + 2π⌊N/2⌋)·‖g‖₂²). This uses `characterLargeSieve_holds` twice, with the twist absorbed by `twistExp_norm_le_one`;
  - `twisted_integrand_integrable`, together with `sum_norm_icc_le` (ℓ¹ ≤ √M·ℓ²) and the Cauchy–Schwarz helpers.

### In progress: batch 7b, the t-integral

`tmp/probe7b.lean` holds a complete proof of

```
theorem integral_inv_max_le (x : ℕ) (hx : 2 ≤ x) :
    ∫ t in (-((x : ℝ) ^ 2))..((x : ℝ) ^ 2), (max (1 / Real.log (x : ℝ)) |t|)⁻¹
      ≤ 2 + 6 * Real.log (x : ℝ)
```

It has **one** failing step. In `hmid`, after `field_simp`, the goal left is `α * α⁻¹ * 2 = 2` with `hne : α ≠ 0`, and `ring` does not close it, because `α` is a `set` variable. Replace the final `ring` with

```
    rw [mul_inv_cancel₀ hne, one_mul]
```

If `field_simp` leaves a different shape, drop it and use `rw [smul_eq_mul, show α - -α = 2 * α by ring, mul_assoc, mul_inv_cancel₀ hne, mul_one]` instead. This is the goal the previous agent looped on, so do not explore further variations.

## What remains

### WS3/WS4: the assembly (§15.1, step 8)

1. **Batch 7b.** Move `integral_inv_max_le` into `TypeII.lean`, compile and commit.
2. **Sum over the moduli and characters.**
   - Apply `maxTruncated_le_uniform` to the **truncated** sequences `truncAt x f` and `truncAt x g`, with `maxTruncatedCharSum_truncAt` for the equality.
   - Multiply by q/φ(q) and sum over q ≤ Q and primitive χ.
   - Move the finite sum inside the t-integral, using `intervalIntegral.integral_finset_sum` and `twisted_integrand_integrable`.
   - Bound the integrand pointwise by `twisted_first_moment_le`, whose bound does not depend on t, times 1/max(α, |t|).
   - Then apply `integral_inv_max_le`.
3. **The error term.** Sum (8e²(x + ½)/x²)·‖f‖₁‖g‖₁ over q ≤ Q with weight q/φ(q), over primitive χ. There are at most φ(q) of them, using mathlib's count of Dirichlet characters. This gives at most Q²·(8e²(x + ½)/x²)·‖f‖₁‖g‖₁.
   - After truncation the effective lengths are M′ = min(M, x) and N′ = min(N, x). So ‖f‖₁ ≤ √M′·‖f‖₂, and √(M′N′) ≤ x.
   - With (x + ½)/x² ≤ 1/x · (5/4), the error is at most 10e²·Q²·‖f‖₂‖g‖₂, which fits the Q² term of the target.
   - **Do not** bound it by Q²√(MN) without truncating first: that does not fit the target.
4. **STOP here. The frozen target is very probably false as written.** Do not try to prove `typeIICharacterSum_obligation`.

   The frozen bracket is √(MN) + **√(MQ)** + **√(NQ)** + Q². The arrangement in §15.1, and the spec's own WS4 wording ("the expansion √((M+Q²)(N+Q²)) into the four-term bracket"), produces √(MN) + **Q√M** + **Q√N** + Q² instead. Since Q√M ≥ √(MQ) when Q ≥ 1, the frozen form is strictly stronger than what the proof gives.

   The reviewer tested the frozen form numerically, with g = δ₁ (N = 1), M = Q⁴, and f(n) = Σ_{p≤Q prime} Σ_{χ mod p, χ≠χ₀} χ(n). It used only the rigorous lower bound LHS ≥ Σ_p |Σ_{χ≠χ₀} S_χ|.
   - The ratio LHS / (frozen RHS without C) rises with Q: 0.096, 0.104, 0.124 and 0.141 at Q = 20, 40, 60 and 80. This matches the heuristic growth √Q/log Q, so no constant C can work.
   - The same quantity against the Q√M form stays flat, at 0.028, 0.021, 0.020 and 0.019.

   The most likely cause is that the "verbatim" extraction misread Q√M as √(MQ). The script is in `review/independent_scoring/typeII-bracket-test.py`.

   What to do instead:
   - (a) If the source PDF is in `tmp/`, open p. 294 (statement) and pp. 283–284 (proof). Record verbatim what the bracket is, and quote the page in your report.
   - (b) Prove the result in the form the arrangement gives, as a **new declaration**. Do not edit `KFrameInterface.lean`. Name it `typeIICharacterSum_holds_QsqrtM`, with the same binders and hypotheses as the frozen obligation and the bracket √(MN) + Q√M + Q√N + Q², written as `Real.sqrt (M*N) + Q*Real.sqrt M + Q*Real.sqrt N + Q^2`.
     - Expansion: √((Q² + πM)(Q² + πN)) ≤ Q² + √π·Q(√M + √N) + π√(MN). The ⌊M/2⌋ terms from `twisted_first_moment_le` are at most M/2. Use M′ ≤ M and N′ ≤ N after truncation.
     - Give an explicit C: collect e²/(2π), the step 2 + 6 log x ≤ 9 log x (for x ≥ 2), π, and 10e², and use log x ≥ log 2 to absorb constants.
   - (c) Do **not** claim that `typeIICharacterSum_obligation` is discharged, anywhere: not in the notebook, the README, the INDEX or the obligation register.
   - (d) Report at Checkpoint 2. Alby and the reviewer will decide how the obligation and its downstream consumers are corrected. A correction may affect the consumption audit (the "typed junction, no deficit" paper commit), so nothing downstream is touched in this brief.

### WS5: the freeze

As in the spec:

- `FINGERPRINT_brief61.txt` for exactly the new declarations, wired into `check.sh`;
- extend `AxiomAudit.lean` to all new declarations, including the Perron ones;
- the notebook section, with the honesty frame (a general-sequence inequality, not a distribution estimate, with no prime content);
- the route pointer, a README sentence, and an INDEX row;
- the obligation register: **do not** mark `typeIICharacterSum_obligation` as discharged. Record the bracket discrepancy, and `typeIICharacterSum_holds_QsqrtM` as the proved form;
- full `check.sh`, and the local tag `brief-61`. **Do not push the tag.**

## Checkpoints with the reviewer

- **Checkpoint 1, now.** After committing the checkpoint file and batch 7b: run `check.sh`, push `master` (normal push, no force, no tag), confirm with `git ls-remote origin`, and report. Wait for the go-ahead.
- **Checkpoint 2.** After `typeIICharacterSum_holds_QsqrtM` compiles: push `master` (no tag) and report the exact statement, the explicit C with its derivation, and the verbatim bracket from the source page. Wait for the go-ahead before WS5.

## Rules (non-negotiable)

- **Anti-loop.** Write each lemma in full, then compile. After **three** failed compiles on one goal, split it into a standalone helper. After three more, **stop** and report the goal state verbatim. Do not make one-line edits against multi-minute compiles; batch the fixes.
- **Scope.** Zero `sorry` or `admit` in the library. No `native_decide`, `set_option` overrides, new axioms, `implemented_by` or `unsafe`. Probes go in `tmp/` (gitignored).
- **Frozen material.** Do not edit any fingerprint-pinned declaration or any frozen document. Add new declarations alongside the old ones.
- **Git.** Never rebase, squash, amend or force-push. Never move a pushed tag. Make small commits, each building green.
- **Line endings.** Keep all files **LF**. Before each commit, run `git diff --ignore-cr-at-eol --stat` against `git diff --stat`. If they differ, convert the file back to LF first.
- **Files.** Write nothing outside the repository.
- **Secrets.** Scan each diff for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_` and `apk_`.
- **Wording.** Nothing is called new, novel or a discovery. No posting anywhere.

## Report format at each checkpoint

- Commits, with their hashes.
- The exact statements of new endpoints.
- `check.sh` exit code.
- What remains.
- Any stall, with the verbatim goal state.
