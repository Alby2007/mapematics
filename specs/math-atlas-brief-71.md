# Math Atlas: Brief 71

The Chen boundary, part 1: the distribution layer from Siegel–Walfisz, and the exact gap to a positive Chen-weighted count

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

The project has a large, connected formalisation around Chen's theorem for 2p + 1, but it has not yet crossed the boundary that matters: turning analytic estimates into a **positive Chen-weighted count**.

The chain as it stands (`ChenMap.lean`):

```
exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap
    (hdist : ChenDistributionInputs) (hgap : chenL3MissingSpan) (P₀ : ℕ) :
    ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
```

- `ChenDistributionInputs` bundles four obligations: `wellFactorableBV_obligation`, `almostPrimeDistribution_obligation`, `nonConcentration_obligation` and `typeII_obligation`.
- `chenL3MissingSpan` is the linear sieve, plus the constant comparison, that turns them into the four sieve-output estimates and the margin `2c₁ − c₂ − c₃ − 2c₄ > 0` of `ChenSieveOutputInput`.
- From there to positivity, `weightedSum_gt_exceptions_of_sieveOutput`, everything is already machine-checked.

**The reviewer's observation.** Three of the registered distribution obligations are, as stated, consequences of the Bombieri–Vinogradov theorem that the project now has, conditional on `siegelWalfisz_obligation` (Brief 70):
- `wellFactorableBV_obligation`;
- `typeI_obligation`;
- `typeII_obligation`.

All three live at level x^{1/2−ε}. All three weight the **same** remainder, `msRemainder x r`: the count of primes p ∈ (x, 2x] with r | 2p + 1, minus (1/φ(r))·Σ_{x≤n<2x} 1/log(n + 1). All three use coefficients bounded by 1, or by the divisor function τ, on odd squarefree moduli.

At level x^{1/2−ε}, the classical Bombieri–Vinogradov theorem gives Σ_{r≤2x^{1/2−ε}} |msRemainder x r| ≪ x/(log x)^A for every A, and Cauchy–Schwarz against the divisor function absorbs the coefficients. The frozen docstrings call the sum of absolute remainders "incorrect at this level", and the type-I and type-II shapes "strictly harder in kind". At this level both claims are mistaken. The statements themselves are fine; it is the prose that overstated them.

**This brief:**
1. Proves Bombieri–Vinogradov for the Chen sequence in the π/li form from Siegel–Walfisz.
2. Derives the three obligations from it.
3. Re-anchors the Chen chain on Siegel–Walfisz plus the exact remaining gap.
4. Lays the groundwork, with no proofs, for crossing that gap in the next briefs: the linear sieve, the switched sums, non-concentration and the margin.

**The honesty frame:**
- Everything proved here is **conditional on `siegelWalfisz_obligation`**, which is not proved and is ineffective. The three obligations become **reduced**, not proved, and stay frozen.
- The Chen chain stays conditional on `chenL3MissingSpan` (the linear sieve and the constants), `almostPrimeDistribution_obligation` and `nonConcentration_obligation`. **No positive Chen-weighted count is proved in this brief.**
- Chen's theorem is a known theorem; formalising parts of it is not new. Nothing here is evidence about Sophie Germain primes themselves.
- The reviewer's derivation is a standard use of Bombieri–Vinogradov, not a literature citation.

## Read first

- `AGENTS.md`, including the obligation-baseline rule.
- `AnalyticObligations.lean`: `msPrimeAPCount`, `msLogWeightSum`, `msRemainder`, `msWeightedRemSum`, `msBilinearRemSum`, `primeRangeIndicator` and the three obligations.
- `WellFactorable.lean`: `WellFactorable`, `MSWellFactorable`, the support lemma.
- `ChenMap.lean`, `ChenSieveOutputChain.lean`, `ChenDecomposition.lean`, and `docs/sg_chen_bridge.md`.
- `MoebiusPNT.lean`: `bombieriVinogradov_of_siegelWalfisz` and `pntLogPowerError_of_siegelWalfisz`.
- `MoebiusProgressions.lean` (the π ↔ θ partial summation of Brief 67), and `DivisorArithmetic.lean` (`sum_tau_div_totient_le`, `sum_inv_totient_le_exp_mul_one_add_log`).
- `docs/STATUS.md`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`: only the T0 files may be uncommitted. Push `master` (never force). **Push the `brief-70` tag** (at `8315858`), and verify `master` and the tags `brief-65` to `brief-70` with `git ls-remote`. Create this brief's tag `brief-71` locally at the end and do not push it. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-71.md`;
- `review/independent_scoring/brief-70-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (version 32: Theorem 32, and the abstract saying "conditional on the Siegel–Walfisz theorem alone").

## WS0. Extraction and a check of the observation (own commit, before any Lean)

Into a new §28.1 of `docs/sg_chen_bridge.md` (or the notes file that owns the Chen register; record which):

1. **[MS2017] Hypothesis 6.3** (1)–(3) verbatim, with the arXiv version and page. Confirm that the registered instances match, especially the level x^{1/2−ε}, the dyadic range p ∈ (x, 2x], and the main term with 1/log.
2. **Where [MS2017] says the level-1/2 case follows from Bombieri–Vinogradov,** if it does. Many papers remark that well-factorability matters only beyond level 1/2. Record the sentence and page if present; if not, say so.
3. **Check the reviewer's observation against the definitions**, before writing Lean: that the three obligations weight `msRemainder` with coefficients bounded by 1 or by τ, on odd squarefree moduli up to 2x^{1/2−ε}. **If any obligation is stronger than this** (a different remainder, a level above 1/2, an unbounded coefficient), **stop WS2 for that obligation and report.** Do not force it.

## WS1. Bombieri–Vinogradov for the Chen sequence (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/ChenDistribution.lean`. Wire it into the library root, the axiom audit and `check.sh`. All earlier files are frozen.

```
theorem chenRemainder_sum_le_of_siegelWalfisz (h : siegelWalfisz_obligation) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∑ r ∈ (Finset.Icc 1 ⌊2 * (x : ℝ) ^ (1 / 2 - ε)⌋₊).filter (fun r => Odd r),
          |msRemainder x r| ≤ x / Real.log x ^ A
```

The shape is a guide: the level may be any power x^{1/2−ε′} that covers 2x^{1/2−ε}, and squarefreeness may be dropped, since the bound is stronger without it. The route, from Theorem 28 (Δ_Λ form, `bombieriVinogradov_of_siegelWalfisz`) at X = 2x + 1, and `pntLogPowerError`:

1. **From the coprime mean to y/φ(q).** Σ_{n≤t,(n,q)=1} Λ(n) = ψ(t) − Σ_{p|q} Σ_{p^k≤t} log p, so it differs from t by at most C_A t/(log t)^A + (log q)(log t). Use Σ_{q≤Q} 1/φ(q) ≤ e(1 + log Q) (library).
2. **From ψ(t; q, a) to θ(t; q, a).** Prime powers contribute ≤ √t (log t)², times Q ≤ √X terms: X(log X)²/(log X)^B.
3. **From θ to π by partial summation, with the maximum over t ≤ X.** π(y; q, a) − li(y)/φ(q) is E(y)/log y + ∫_2^y E(t)/(t log² t) dt + O(1/φ(q)), with E(t) = θ(t; q, a) − t/φ(q). It is bounded by (1 + 1/log 2)·max_{t≤X} |E(t)| + O(1/φ(q)). Brief 67 did the reverse direction; reuse its Abel-summation lemmas.
4. **The class.** For odd r, r | 2p + 1 if and only if p ≡ a_r (mod r), with a_r = (r − 1)/2, and (a_r, r) = 1. Even r contribute zero counts; the main term carries no parity filter, so record how even r are handled (excluded by the filter, as above).
5. **The main term.** |Σ_{x≤n<2x} 1/log(n + 1) − (li(2x + 1) − li(x + 1))| ≤ 1, so the total change over r is at most Σ_r 1/φ(r) ≪ log x.

Each step is its own lemma with an explicit eventual threshold.

## WS2. The three obligations (own commits)

1. **The divisor-weighted form.** If |c_r| ≤ τ(r) on odd squarefree r ≤ D with D ≤ 2x^{1/2−ε}, then |Σ_r c_r msRemainder x r| ≪ x/(log x)^A.
   - Use Cauchy–Schwarz: Σ τ(r)|R_r| ≤ (Σ τ(r)²|R_r|)^{1/2}(Σ|R_r|)^{1/2}.
   - Use the trivial bound |msRemainder x r| ≤ c·x/φ(r) for r ≤ x (count ≤ 2x/r + 1; main term ≤ 2x/(φ(r) log x)).
   - Use Σ_{r≤D} τ(r)²/φ(r) ≤ (1 + log D)^c from the library (or prove it: τ² ≤ τ₄).
   - Then apply WS1 with A replaced by 2A + 2c + 2.
2. **`wellFactorableBV_of_siegelWalfisz : siegelWalfisz_obligation → wellFactorableBV_obligation`.**
   - Part (1): |λ| ≤ 1 on [1, x^{1/2−ε}], and λ vanishes beyond its level (the support lemma).
   - Part (2): λ = 1_{p∈[P,P′)} ∗ λ′, at level 2x^{1/2−ε}. |λ(r)| ≤ #{p | r : P ≤ p < P′} ≤ τ(r), or ≤ 5 since p ≥ x^{1/10} and r ≤ 2x^{1/2}.
   - The constant x/(log x)^10 must be met for every ε ∈ (0, 1/10) with x₀ depending on ε, as the obligation quantifies.
3. **`typeI_of_siegelWalfisz`** and **`typeII_of_siegelWalfisz`.** The coefficient of msRemainder x (mn) after grouping by d = mn is Σ_{mn=d} α(m)β(n). That is bounded by τ(d) for 1-bounded α and β, and only odd squarefree d ≤ MN ≤ x^{1/2−ε} occur. The edge conditions x^δ ≤ M, N are not needed: the theorem holds without them.
4. **Corrections.** In `docs/corrections.md`, record that the frozen docstrings of `wellFactorableBV_obligation` ("a sum of absolute remainders is … incorrect-at-this-level"), `typeI_obligation`/`typeII_obligation` ("strictly harder in kind", "not a primes-in-progressions statement at all") and the `AnalyticObligations.lean` module header overstate the difficulty at level x^{1/2−ε}. At that level the statements follow from Bombieri–Vinogradov. **Edit no frozen file.**

## WS3. The Chen chain re-anchored (own commit)

```
theorem exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap
    (hSW : siegelWalfisz_obligation)
    (hAP : almostPrimeDistribution_obligation)
    (hNC : nonConcentration_obligation)
    (hgap : chenL3MissingSpan) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
```

Build `ChenDistributionInputs` from `hSW` (two fields), `hAP` and `hNC`, then apply the existing endpoint. The docstring states plainly what is still assumed:
- the linear sieve and the constant comparison (`chenL3MissingSpan`);
- the switched-sums distribution (`almostPrimeDistribution_obligation`);
- non-concentration (`nonConcentration_obligation`);
- Siegel–Walfisz.

## WS4. Groundwork for the positive count (own commits; no proofs)

This decides how the next briefs cross from distribution to positivity. **No Lean proofs toward it here.** Write it into §28.2 and a new `docs/chen_positivity_plan.md`.

1. **The linear sieve, at the page.** Extract the statement [MS2017] uses (Lemma A.1, with its source), and the classical Jurkat–Richert form with remainder Σ_{d<D, d|P(z)} |r_d|, from any opened source: Friedlander–Iwaniec, Halberstam–Richert, Halberstam 1975 [11], or Koukoulopoulos if he treats it. Record whichever you can open, verbatim with pages:
   - the sieve functions f(s) and F(s), their closed forms on 2 ≤ s ≤ 4 and s ≤ 3, and the delay-differential system;
   - the hypotheses (dimension 1, the Ω₁ condition, the level).

   With classical level-1/2 input, the remainder-sum form is enough, and WS2 supplies that remainder bound at that level.
2. **The Chen assembly, at the page.** [MS2017] §A.2–A.4, and Halberstam's proof if opened. For each of the four sieve-output estimates, record:
   - which sieve and which level it uses (main term at x^{1/2−ε}; switched sums at x^{1/6}, as `docs/sg_chen_bridge.md` O3 notes);
   - which distribution input feeds it;
   - the explicit constant: an integral of f or F, the singular series, V(z) normalisation.

   Then record the **numerical margin** computation: the exact integrals and their values, and whether the margin is positive with level-1/2 input alone.
3. **Inventory.** Check mathlib (pinned version) and the library for:
   - Mertens' third theorem with the constant e^{−γ} (mathlib has the Euler–Mascheroni constant);
   - V(z) = Π_{p<z}(1 − ω(p)/p) asymptotics for ω(p) = 1 on odd p;
   - the fundamental lemma of sieve theory;
   - the Selberg upper sieve in general dimension, and Buchstab's identity;
   - rigorous numerical integration support for the margin, interval bounds on ∫ log(s − 1)/s-type integrals;
   - the project's Brun and Selberg machinery and what transfers.
4. **The two remaining distribution obligations.** Assess whether `almostPrimeDistribution_obligation` and `nonConcentration_obligation` follow from Siegel–Walfisz with the project's machinery:
   - the switched sums need Bombieri–Vinogradov for products p₁p₂p₃ in the ranges B₁ and B₂, a bilinear Bombieri–Vinogradov with a Siegel–Walfisz condition on one factor (Koukoulopoulos ch. 26's type-II frame may apply);
   - non-concentration is a Prime Number Theorem-scale asymptotic for the B_j counts.

   Say what each would need. If either registered statement looks stronger than the literature supports, say so with the reason.
5. **The plan.** Write `docs/chen_positivity_plan.md`: the briefs from here to an endpoint "Siegel–Walfisz ⇒ infinitely many p with 2p + 1 a P₂", each with inputs, endpoint, size, risk, and the honesty frame. If the linear sieve is too large to formalise soon, include an option to register the linear sieve theorem as a faithful obligation (fidelity rule of Briefs 66–67), so positivity can be machine-checked modulo one named textbook theorem. Be specific and conservative; the reviewer writes the next brief from it.

## WS5. Audit, records and freeze (own commits)

- **Audit.** Add the new headlines to the audit runner. Regenerate the baseline deliberately and record why. Expected statuses:
  - `wellFactorableBV_obligation`, `typeI_obligation` and `typeII_obligation`: reduced (from `siegelWalfisz_obligation`);
  - the new Chen endpoint's premises: exactly `[siegelWalfisz_obligation, almostPrimeDistribution_obligation, nonConcentration_obligation, chenL3MissingSpan]`.
- **Records.**
  - The §28 register.
  - `docs/STATUS.md`: the Chen chain's current hypotheses; mark the Chen distribution footnote obsolete for the three reduced obligations.
  - The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
  - One README sentence: three of the Chen chain's distribution obligations now follow from Siegel–Walfisz, and the chain still assumes the linear sieve, the switched-sums distribution and non-concentration.
- **Freeze.** `FINGERPRINT_brief71.txt` wired into `check.sh`; the axiom audit extended (standard three only); no apostrophe-suffixed names; `bash PsiQ2/check.sh` with `CHECK_EXIT:0`; the local tag `brief-71` (not pushed); push `master`; confirm with `ls-remote`.

## Stop rules

- **The observation is wrong for an obligation.** If WS0 item 3 finds an obligation stronger than the reviewer described, do not prove it; report the exact difference and continue with the others.
- **Partial delivery.** WS1 is a complete result by itself. If WS2 stalls on one obligation, freeze what closes and record the gap.
- **No new obligations,** and no change to any registered one. WS3's endpoint must have exactly the four hypotheses listed.
- **Scope.** WS4 is extraction and planning only.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-71-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; extraction is done at the page.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- The linear sieve itself, the switched-sums and non-concentration obligations, and the margin numerics (all planned in WS4, built later).
- Siegel–Walfisz.
- The paper (the reviewer updates it at review).

## Report

- WS0: the Hypothesis 6.3 extraction, any remark in [MS2017] about level 1/2, and the result of the observation check.
- The statements of `chenRemainder_sum_le_of_siegelWalfisz`, the three reductions and the re-anchored Chen endpoint.
- The obligation-baseline diff and the machine statuses.
- WS4: the linear sieve statement found (with source and page), the Chen constants and margin as printed, the inventory, the assessment of the two remaining obligations, and the plan's brief-by-brief outline.
- Line count against the estimate: 1500–3000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
