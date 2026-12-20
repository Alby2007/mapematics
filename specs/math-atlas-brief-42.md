# Math Atlas: Brief 42

The denominator without the recursion: strip the powers of 2 and 3 at constant radical cost

## Step 0. Push Brief 41 (do this first, own step, no code changes)

Brief 41 is complete and reviewed, but `master` is 10 commits ahead of `origin` and the tag `brief-41` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the ten Brief 41 commits (`b0964f3` … `eb7d237`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-41` (the tag, pointing at `eb7d237`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-41` that the remote `master` equals your local `master` and that the remote tag resolves (peeling an annotated tag if necessary) to `eb7d237`.
5. Report the two hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-42`: create it locally at the end, **do not push** it until the reviewer asks.

## Framing

Brief 41 left the denominator as the whole game and reported the extension beyond `n ≤ R` as having no proof machinery (it asked for interval lower bounds on the coprime-to-6 chains). **There is a family that needs none.** The reviewer's observation follows.

The exact identity (checked numerically in Brief 41) is `D(R) = Σ_{n : rad(n) ≤ R} sgH(n)`. Write `n = 2^a · 3^b · m` with `gcd(m, 6) = 1`. Then

```text
rad(n) = 2^{[a≥1]} · 3^{[b≥1]} · rad(m)  ≤  2^{[a≥1]} · 3^{[b≥1]} · m,
```

so `rad(n) ≤ R` whenever `m ≤ R / (2^{[a≥1]} 3^{[b≥1]})`, **for every `a, b ≥ 0`, however large**. The limit on `m` depends only on whether `a` and `b` are zero or positive. With `sgH(2^a) = 2^{-a}`, `sgH(3^b) = (2/3)^b`, the sums over `a ≥ 1` and `b ≥ 1` collapse to `1` and `2`, giving

```text
D(R) ≥ C(R) + C(R/2) + 2·C(R/3) + 2·C(R/6),
C(N) = Σ_{m ≤ N, gcd(m,6)=1} sgH(m)   (arguments floored).
```

The total weight is `6`, so the leading coefficient is still `6/18 = 1/3`. But the arguments only shrink by constant factors, so the linear term improves sharply (the sum of the log-shifts is about `6.5`, against about `17.3` in the Brief 39 recursion, which shrinks the argument by `2^a 3^b` at each level).

**Reviewer's numbers.** The following are reviewer-computed, rounded, and from scripts that are not in the repository. The agent must recompute and independently reconstruct them (Step 1).

| k | exact `D` | exact four-term family (`sgH`) | four-term bound with the proved cop6 form | proved form today |
|---:|---:|---:|---:|---:|
| 7 | 20.34 | 17.25 | 13.98 | 9.61 |
| 10 | 34.44 | 29.69 | 24.54 | 17.36 |
| 14 | 58.21 | 51.24 | 43.06 | 32.14 |
| 19 | 96.14 | 86.35 | 73.41 | 57.82 |
| 22 | 123.27 | 111.79 | 95.47 | 77.07 |

"The proved cop6 form" is `cop6TauSum_ge_log_sq_div_eighteen_add_linear` (`DenominatorRefined.lean`, valid for `N ≥ 11`) together with `sum_cop6_tau_div_le_sgHCop6Sum`. Feeding the last-but-one column into the Brief 41 cover optimiser (small range `x/14 + 79/14`, remainder `y·Q₆(log y)`) gives an all-x constant of about **45** at a cutover near `2^33`. **That is an estimate, not a result.**

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way. Nothing is called new, novel or a discovery.

## T0. Housekeeping (own commit)

- Commit `specs/math-atlas-brief-42.md` unchanged.
- Record the baseline in `docs/sg_family_bound.md`: the Brief 41 constants (59 and 60 all-x, 64, 30 at `2^99`, 28 at `2^160`).

## Step 1. Reconstruct the numbers independently (no Lean; own commit)

All scripts and outputs go in the repository (`scripts/`, `data/`, `docs/`). Nothing goes to the system temp folder.

1. **Three distinct quantities, for `k = 2…24`.** Compute and tabulate:
   1. **Exact `D(R)`.**
   2. **Exact four-term family sum** `F_exact(R) = C_exact(R) + C_exact(⌊R/2⌋) + 2·C_exact(⌊R/3⌋) + 2·C_exact(⌊R/6⌋)`, where `C_exact(N) = Σ_{m ≤ N, gcd(m,6)=1} sgH(m)` and `sgH` is the Lean definition (`sgH(n) = ∏_{p^e ∥ n} ν(p)^e`, `ν(2) = 1/2`, `ν(p) = 2/p`).
   3. **Four-term family bound with the proved coprime-to-6 estimate** `F_proved(R) = T(R) + T(⌊R/2⌋) + 2·T(⌊R/3⌋) + 2·T(⌊R/6⌋)`, where `T(N) = (log N)²/18 + t₁·log N + t₀` is the closed form of `cop6TauSum_ge_log_sq_div_eighteen_add_linear` with its `t₁, t₀` evaluated from the Lean statement, and `T(N) := 0` for `N < 11`.
   The difference between (2) and (3) is the approximation loss the Lean theorem will inherit. Report the ratios `F_exact/D`, `F_proved/F_exact`, `F_proved/D`, and the three columns, at `k = 7, 10, 14, 19, 22`.
2. **Independent verification of the family against an exact radical enumeration.** Do not reuse the decomposition above for the check. For `k ≤ 16`, enumerate all `n` up to a safe bound by brute force, compute `rad(n)`, and sum `sgH(n)` over those with `rad(n) ≤ R` and `n = 2^a 3^b m` with `m ≤ R/(2^{[a≥1]}3^{[b≥1]})`. Verify (i) every such `n` has `rad(n) ≤ R`, and (ii) the sum equals `F_exact`. Also verify the identity `D(R) = Σ_{rad(n) ≤ R} sgH(n)` itself (Brief 41 did it; repeat it with your own code). State the exponent cutoff used for the enumeration and how it was shown to be safe.
3. **Closed form and cover.** Derive a closed form `P(k)` (`k = 7…30`, or the range you can justify) with `F_proved(2^k) ≥ P(k) − (exponentially small correction)`. Say explicitly how the floors `⌊R/3⌋ ≥ (R−2)/3` and `⌊R/6⌋ ≥ (R−5)/6` enter (`⌊R/2⌋ = R/2` for `R = 2^k`), and that `T` is increasing so a lower bound on `log N` suffices. Run the Brief 41 cover optimiser (reuse `scripts/brief41_ws1_cover.py`: small range `x/14 + 79/14`, remainder `y·Q₆(log y)`, height term, nine-digit `log 2` bounds) using exactly `P(k)`. Report the all-x constant, the cutover, the cover, the worst piece with its attribution, and the best `x ≥ 2^99` constant.
4. **Independent recomputation.** Recompute the headline cover a second way (a different language, or a brute-force check of the worst pieces from first principles). Agree to three significant figures; report both.
5. **Information only (not to be formalised).** Compute the exact family sum when `5` is also stripped (`n = 2^a 3^b 5^c m`, `gcd(m, 30) = 1`, weights `1, 1, 2, 2` extended with the geometric sum for 5, i.e. `Σ_{c ≥ 1} (2/5)^c = 2/3`). Report the capture and what the cover would give with an exact coprime-to-30 minorant. This is planning information for a possible Brief 43.
6. Commit scripts, raw tables and `docs/sg_family_bound.md`.

**Checkpoint.** All four must hold to proceed to Step 2:

1. the three quantities and the independent radical enumeration agree (the identity checks pass; the family is a valid subset);
2. the all-x constant from the closed form `P(k)` is **at most 50**;
3. the headline numbers survive the independent recomputation;
4. the report lists the exact remaining formalisation obligations (every lemma still to be proved, with its statement).

A cover constant of 49.9 from a bound without a closed-form route fails. If the checkpoint fails, **do not start Step 2**; report the quantities as a finished result.

## Step 2. First formalisation investigation: the finite-cutoff passage (Lean; own commit)

**Do this before attempting the closed form.** The exact denominator's radical expansion is an infinite sum over prime-power exponents, so the family cannot be treated as a finite set and its tails silently discarded. Make the passage from finite subsets to the full coefficients explicit.

1. **A finite-subset lower bound.** For a finite set `S ⊆ ℕ` with `rad(n) ≤ R` for every `n ∈ S` (and `0 ∉ S`), prove

   ```lean
   theorem sum_sgH_finset_le_truncatedSelbergDenominator
       (x z R : ℕ) (hz : R ≤ z) (S : Finset ℕ)
       (hS : ∀ n ∈ S, n ≠ 0 ∧ sgRad n ≤ R) :
       ∑ n ∈ S, sgH n ≤ truncatedSelbergDenominator (sgBoundingSieve x z) R
   ```

   (adjust the hypotheses to what the existing lemmas need). This generalises `sum_sgH_Icc_le_truncatedSelbergDenominator`, which takes `S = {n ≤ R}`. The route is the existing radical grouping: `sgRad`, `sgRadPowerSum` (`DenominatorBound.lean`), power blocks and `selbergTerms_ge_sum_rad`. Choose the power-block exponent `M` large enough for the finite `S` (for example `M` at least the maximal exponent occurring in `S`) and say so. Do **not** assume `S` is an initial segment.
2. **The family for an exponent cutoff `A`.** For `A ≥ 1`, define the finite set

   ```text
   S_A(R) = { 2^a · 3^b · m : 0 ≤ a ≤ A, 0 ≤ b ≤ A, m ∈ sgCop6Upto (⌊R / (2^{[a≥1]} 3^{[b≥1]})⌋) },
   ```

   prove `rad(n) ≤ R` for `n ∈ S_A(R)` (this is the key lemma: `sgRad (2^a 3^b m) ≤ 2^{[a≥1]} 3^{[b≥1]} m`, using `sgRad_le_of_pos`, `sgRad_primeFactors` and coprimality), and that `(a, b, m) ↦ 2^a 3^b m` is injective on the index set (unique factorisation: `m` coprime to 6). Then prove the exact finite value of `Σ_{n ∈ S_A(R)} sgH(n)`, grouped by whether `a` and `b` are zero, in the explicit form `C(R) + (1 − 2^{−A})·C(R/2) + 2(1 − (2/3)^A)·C(R/3) + 2(1 − 2^{−A})(1 − (2/3)^A)·C(R/6)`, using `Σ_{a=1}^A 2^{-a} = 1 − 2^{-A}` and `Σ_{b=1}^A (2/3)^b = 2(1 − (2/3)^A)`. Show the weights from `sgH_prime_pow` and `sgH_isMultiplicative`.
3. **Passage to the full coefficients.** State and prove precisely how the finite bounds give the coefficients `1, 1, 2, 2`. Two acceptable routes, and the report must say which was used and why:
   - **(a) Limit.** `truncatedSelbergDenominator` does not depend on `A`, and the bound holds for every `A`; take the limit `A → ∞` (for example `le_of_tendsto` with explicit tendsto lemmas for `2^{-A}` and `(2/3)^A`), obtaining `D ≥ C(R) + C(R/2) + 2C(R/3) + 2C(R/6)` exactly;
   - **(b) A finite `A` chosen from `k`.** Take `A = A(k)` and carry the explicit correction (for example `(2/3)^{A}·C` terms) into the closed form. Only acceptable if the correction is shown small in the whole cover range (it must be, at `k = 7`, below a stated fraction of the denominator).
   Prefer (a) unless it turns out to be impractical.
4. **Acceptance for this step.** A theorem, with no hypotheses on `S_A`, stating

   ```lean
   theorem truncatedSelbergDenominator_ge_family
       (x z k : ℕ) (hz : 2 ^ k ≤ z) :
       C (2^k) + C (2^k / 2) + 2 * C (2^k / 3) + 2 * C (2^k / 6) ≤
         truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
   ```

   with `C N = ∑ m ∈ sgCop6Upto N, sgH m` (which is `sgHCop6Sum N`). If the finite-to-full passage cannot be closed, stop and report the exact residual goal.

## Step 3. The closed form and the applications (own commit per lemma)

1. **Closed form.** Combine Step 2 with `sum_cop6_tau_div_le_sgHCop6Sum` and `cop6TauSum_ge_log_sq_div_eighteen_add_linear` to get the closed form `P(k) − (correction)` of Step 1, as a new theorem alongside `truncatedSelbergDenominator_ge_refined`, for the stated range of `k` (`k ≥ 7` suffices, since the four arguments are then at least 11). Floors, as in Step 1: use exact `⌊R/2⌋`, and explicit bounds for `⌊R/3⌋`, `⌊R/6⌋`. Every intermediate lemma is a separate theorem with a docstring stating its purpose.
2. **Fixed-interval packaging.** A fixed-interval lemma with the new `D_k`, the rational-bound upper lemma, surrogate instances, in the structure of `RefinedInterval41.lean`.
3. **New all-x endpoint(s), new names,** with the best round numeral the Step 1 cover permits, plus one or two round intermediates. Any `k` used must be in the range of the new bound; the cover must start above the cutover `2^a₀` using `x/14 + 79/14` below it (`piSG_le_of_small_range` in `AllX.lean`).
4. Do not change `piSG_le_59_of_two_le`, `piSG_le_60_of_two_le` or any older endpoint.

## Step 4. The large range (conditional on Step 3; own commit per endpoint)

A better `D` also improves the tails. Re-prove, as **new** theorems, with the new bound:

- the `x ≥ 2^160` tail (currently 28, with `a = 13/40`): if the new closed form has a nonnegative linear term, the quadratic-only coefficient can be taken at the leading `1/3`; state the `a` you can prove, and the total (main + error + height);
- the `x ≥ 2^99` endpoint (currently 30, floored at 29.42 by the old `D`), with the refined pieces on `[2^99, 2^160)` and the new tail.

Do not edit `piSG_le_28_of_two_pow160_le` or `piSG_le_30_of_two_pow99_le`. Report the constants proved and the covers.

## Step 5. Closure, documentation, cleanup, freeze (own commit each)

- **Closure.** Add every new endpoint to `scripts/sg_closure_check.lean`, and extend the `check.sh` assertions so an `OK` line is required for every endpoint in the script's list. The five forbidden names stay absent from every proof-term closure.
- **Axioms.** `#print axioms` for every new declaration, added to `AxiomAudit.lean`.
- **README.** Update the status block (current tag `brief-42`), the headline table, the `check.sh` description (fingerprints for Briefs 21–42), the "current brief" line, and the history heading (`### Briefs 29–38` is stale; make it cover the briefs up to 42).
- **Notebook.** A Brief 42 section: the family identity and why it needs no interval bounds, the Step 1 tables (exact `D`, exact family, family with the proved cop6 form), the finite-cutoff passage, the closed form, the cover, and the new constants. Extend the constants table with every new public `piSG_le_*`, listed by grep and not from memory. Keep tables in the spaced-pipe style (markdownlint MD060).
- **Correction.** `docs/sg_loss_ladder.md` line 39 says the small-range contribution at the `2^32` cutover was 49.2; with the additive constant it is `(32ℓ)²/10 + 6 ≈ 55.2` (still non-binding). Fix it.
- **Fingerprint.** Add `FINGERPRINT_brief42.txt` and wire it into `check.sh`.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-41 stay identical; add brief-42.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statement of any existing declaration.
5. No external code without a recorded licence check.
6. **Do not create files outside the repository, including in the system temp folder.** Write scratch files inside the repository under a gitignored path such as `lean/.lake/scratch`, or not at all.

## Out of scope

- Improving the constants inside the coprime-to-6 sum (`t₁, t₀`), stripping 5 or 7 in Lean, the extension to a general `rad(n) ≤ R` family, or anything needing coprime-to-30 chains. (Step 1 item 5 only measures.)
- The divisor remainder (`S6`, `Q₆`), the small-range moduli (the mod-210 bound is used as it is; the mod-2310 bound stays unformalised), the sieve setup, and the Selberg weights.
- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The papers (`paper/`); any mathlib PR.
- Deleting or editing any earlier theorem or lemma.

## Audit

`#check` and `#print axioms` for every new endpoint; the closure result; fingerprints; the independent reconstruction of Step 1.

## Report

Step 0 with the two hashes. Step 1: the three-quantity table, the independent radical enumeration results, the closed form, the cover, the attribution, the independent recomputation, the information-only 5-stripped numbers, and the checkpoint decision. Step 2: which route (a or b) closed the finite-to-full passage. For each later step, its commit hash and the constants proved. For any stall, the exact remaining goal. The audit. The tag `brief-42` (created locally, not pushed).

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
