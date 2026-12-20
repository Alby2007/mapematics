# Math Atlas: Brief 40

**A sharper divisor-remainder bound, and the refined large-range tail**

## Step 0. Push Brief 39 (do this first, own step, no code changes)

Brief 39 is complete and reviewed, but `master` is 12 commits ahead of `origin` and the tag `brief-39` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the twelve Brief 39 commits (`f30c06c` … `12eebd1`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-39` (the tag, pointing at `12eebd1`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-39` that the remote `master` equals your local `master` and that the remote tag resolves (peeling an annotated tag if necessary) to `12eebd1`.
5. Report the two hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-40`: create it locally at the end, **do not push** it until the reviewer asks.

## Framing

The sieve bound is

```text
π_SG(x) ≤ z + 1 + x / D(z, R) + E(R²)          (R = 2^k ≤ z)
```

where `E(y)` is the divisor-remainder bound. Today
`E(y) = y (log y + 1)^5`, from `sum_squarefree_six_pow_primeFactors_card_le`
(`SharpenedError.lean`), which bounds the squarefree sum

```text
S6(y) = Σ_{d ≤ y, d squarefree} 6^{ω(d)}
```

by passing through `τ₆`. In the cover, the remainder enters a piece `(k; a, b)` as
`E(R²)·(bℓ)²/2^a`, with `R = 2^k`.

**The reviewer's evidence that `E` is very lossy.** The exact `S6(y)` was computed by sieve for `y` up to `2^25`:

| y | crude `y(log y+1)^5` / exact `S6(y)` |
|---:|---:|
| 2^10 | ≈ 510 |
| 2^16 | ≈ 1 285 |
| 2^25 | ≈ 2 755 |

(Reviewer-computed, rounded; the agent must recompute them in Step 1.) The cover window uses `y = R²` from about `2^14` to `2^38`. The loss has two sources: the factor `1/5!` and the Euler product over small primes. The asymptotic is `S6(y) ~ (C/5!) y (log y)^5` with `C = ∏_p (1 − 1/p)^6 (1 + 6/p) ≈ 0.002` (reviewer's estimate, to be checked). **The asymptotic coefficient is a prediction, not a bound.** A usable theorem needs explicit lower-order terms, explicit constants and an explicit range.

Reviewer's cover experiment (the proved refined `D` of Brief 39, divisor-remainder term divided by `F`, small range `x/10 + 6`):

| F | all-x constant |
|---:|---:|
| 1 (today) | ≈ 83 (proved: 84) |
| 10 | ≈ 71 |
| 100 | ≈ 58 |
| 1000 | ≈ 47 |

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way. Nothing is called new, novel or a discovery.

## Definition of F (use exactly this)

For a candidate bound `B(y)` with `S6(y) ≤ B(y)` for the relevant `y`, and `y = R² = 2^{2k}`:

```text
F_B(k) := Ecrude_k / Ecand_k,
Ecrude_k := (2^k)² (2kℓ + 1)^5   = B_crude(2^{2k}),   B_crude(y) = y (log y + 1)^5,
Ecand_k  := B(2^{2k}).
```

The two enter the piece constant of `(k; a, b)` in the same way, as `Ecrude_k·(bℓ)²/2^a` today and `Ecand_k·(bℓ)²/2^a` with the candidate.

- `F_B(k)` is a **local** quantity, per `k`. The optimiser must use `Ecand_k` for each piece. It must **not** use one uniform `F`.
- Report the table of `F_B(k)` for `k = 2…30`, and `min_{7 ≤ k ≤ 30} F_B(k)`, per candidate.
- The Lean implementation must use the same `Ecand_k` as the optimiser. If the Lean statement is `S6(y) ≤ B(y)` for `y ≥ y₀`, then the cover must only use `k` with `2^{2k} ≥ y₀`.
- The `1 +` terms and the height term `(2^k + 1)(bℓ)²/2^a` stay exactly as in Brief 39. Only the divisor-remainder factor changes.

## T0. Housekeeping (own commit)

- Commit `specs/math-atlas-brief-40.md` unchanged.
- Record the baseline: the Brief 39 all-x constant (84), the `x ≥ 2^99` constant (40) and the per-piece breakdown of the cover from `docs/sg_denominator_study.md`.

## Step 1. Numerical and proof-route study (no Lean; own commit)

All scripts and outputs go in the repository (`scripts/`, `data/`, `docs/`). Nothing goes to the system temp folder.

1. **Exact `S6`.** Compute `S6(y)` for `y = 2^j`, `j = 8…` as far as is feasible (a segmented sieve in Rust or C is fine; at least `2^32`, preferably `2^38`). Recompute the table above. The formal proof must not depend on the scan; the scan only tells you what is plausible and where an explicit bound can be tight.
2. **Candidate bounds.** For each candidate, give an explicit inequality `S6(y) ≤ B(y)`, its proof route, and the range of `y` where you claim it:
   - **A (baseline):** `B(y) = y (log y + 1)^5`, the existing bound.
   - **B (restore the `1/5!`):** an explicit finite-range bound of the form `y · P(log y)` where `P` is a degree-5 polynomial with leading coefficient `≈ 1/120` and explicit lower-order coefficients. Derive it by the convolution `τ₆ = 1 * τ₅`, an induction on the number of factors, and an explicit bound on `Σ_{n ≤ y} τ_j(n)/n`. Show the induction explicitly. Say which lower-order coefficients you can prove, not which you hope for.
   - **C (extract the small primes):** write `d = e·d'` with `e | 210` and `gcd(d', 210) = 1`. Then `S6(y) = Σ_{e | 210} 6^{ω(e)} S6'(y/e)` with `S6'` the sum over `d'` coprime to 210. Bound `S6'(u) ≤ u·P'(log u)` by the same convolution induction run over integers coprime to 210, with `φ(210)/210 = 8/35` per factor. The `2, 3` part is already mechanised in Brief 39 (coprime-to-6 chains, `DenominatorRefined.lean`). Extending to 5 and 7 needs residue-class handling mod 210 (or, as a lighter alternative, extract only `2, 3` or `2, 3, 5`). Report which subset you propose.
3. **Status labels.** For every candidate inequality use exactly these words: *numerical* (holds for every tested `y`), *asymptotic* (compatible with the expected growth; state how derived), *proved-route* (defined below), and *proved* (only after Step 2).

   **A candidate is *proved-route* only if the report contains all six of:**
   1. the exact proposed inequality `S6(y) ≤ B(y)`;
   2. explicit constants, each a rational (or otherwise formally representable) number, with no unspecified lower-order terms;
   3. its valid range and cutoff `y₀`;
   4. the mathematical argument establishing it, written out step by step (for an induction: the statement at each stage and how each constant propagates);
   5. every auxiliary lemma still needed, each stated precisely;
   6. the resulting cover, computed using precisely that inequality and nothing else.

   An asymptotic formula plus an assertion that the lower-order terms can be absorbed does **not** qualify, and neither does a numerical result alone: a cover constant of 69.9 from a bound with no proof route fails the checkpoint. Never call a fitted inequality proved. Report the minimum numerical margin `min_y (B(y)/S6(y) − 1)` over the scan, and where it is attained.
4. **Covers.** For each candidate whose status is at least *proved-route*, run the Brief 39 cover optimiser (reuse `scripts/brief39_cover_study.py`; the refined `D` is the proved form of Brief 39: `L²/3 + f1·L + f0 − 4/2^k`, with the real `f1, f0` and `k ≥ 2`) with `Ecand_k` replacing `Ecrude_k`. Report the best all-x constant, the cutover and the cover; the best `x ≥ 2^99` constant; the table of `F_B(k)`; and the **constant attribution** of the worst piece (main, divisor remainder, height, small range), as in Brief 39.
5. **Independent recomputation.** Implement the cover optimiser a second way (for example a different language or a brute-force check of the worst piece from first principles) and confirm the headline numbers agree to 3 significant figures. Report both.
6. Commit scripts, raw tables and `docs/sg_remainder_study.md`.

**Checkpoint (workstream 1 only).** All four must hold to proceed to Step 2:

1. at least one candidate has status *proved-route*: an explicit inequality with explicit constants and range, and a written-out proof route;
2. the optimiser, using that bound, gives an all-x constant **at most 70**;
3. the headline numbers survive the independent recomputation in item 5;
4. the report lists the exact remaining formalisation obligations (every lemma still to be proved, with its statement).

Pick the **simplest** candidate that meets 1–3 (fewest special primes, shortest induction); do not pick C over B just because it gives a smaller number. If no candidate qualifies, **do not start Step 2**; report. The checkpoint gates workstream 1 only. The other workstreams proceed regardless of its outcome:

| Workstream | Steps | Depends on the checkpoint? |
|---|---|---|
| 1. New remainder bound and the all-x endpoint(s) | 2 | **Yes, must pass** |
| 2. Refined `2^160` tail and the large-range endpoints that use it | 3 | No, independent |
| 3. Mod-210 small-range bound | 4 | No, independent and optional |
| 4. Closure, documentation, cleanup, freeze | 5 | No (covers whatever was proved) |

If the checkpoint fails, still do Steps 3 and 5 (and 4 if time allows), and report the Step 1 results as a finished negative or partial result.

## Step 2. The sharper remainder bound (Lean; own commit per lemma)

Prove `S6(y) ≤ B(y)` for the chosen candidate as a new theorem alongside `sum_squarefree_six_pow_primeFactors_card_le`, with new names throughout. Then:

1. A truncated-optimal Sophie Germain bound with `B` in place of the crude error, alongside `piSG_le_truncated_optimal_sharpened_error` (via `primorial_truncated_six_pow_sum_le`, which takes `R²`).
2. A fixed-interval lemma, and the constant `fixedDyadicIntervalConstant…` with `Ecand_k`, with the rational-bound upper lemma, in the structure of `RefinedInterval.lean`.
3. New all-x endpoint(s), **new names**, with the constant from Step 1. Use the proved refined `D` for the pieces. Any `k` used must satisfy the range condition of the new bound. Add at least one intermediate round constant if the cover permits.
4. New `x ≥ 2^99` endpoint if the cover lowers it.

Every intermediate lemma is a separate theorem with a docstring stating its purpose. Prefer discrete proofs and no integrals (as in Briefs 36 and 39), unless a cheaper route is clear and you say so.

## Step 3. The refined large-range tail (separate result; own commit)

Brief 38 re-proved the `2^160` instance with the clean `D ≥ L²/4 + …`. The refined bound (leading `1/3`) should give a smaller tail constant. This is a separate endpoint with its own acceptance criteria. Do not let it distract from Step 2.

1. A new theorem for `x ≥ 2^160`, in the structure of `piSG_le_40_of_two_pow160_le` (`L = Nat.log 2 x`, `k = ⌊57L/160⌋`, `R = 2^k`, `z = R`, `piSG_le_of_denominator_bound`), but with the refined denominator `truncatedSelbergDenominator_ge_refined`. Note that `truncatedSelbergDenominator_ge_refined` has a negative linear term and a decaying correction, so its quadratic-only consequence needs a coefficient `a` slightly below `1/3`: derive a clean `a·(log 2^k)² ≤ D` for `k ≥ 57` (state the `a` you can prove).
2. Report the total (main + error + height) and the constant it gives. Heuristically the main coefficient is about `(2.9)²/a ≈ 25.9` and the total about `28`. State the constant you actually prove, with a round numeral, as a **new** name (do not edit `piSG_le_40_of_two_pow160_le`).
3. Then a new `x ≥ 2^99` endpoint built from the refined pieces on `[2^99, 2^160)` and this tail. The refined pieces on `[99, 160)` from Brief 39 give constants below 40; recompute the cover with the new tail and report the best constant.
4. If the refined `2^160` tail turns out to need the Brief 34 fallback, stop and report the exact path. Do not hide it.

Acceptance: the new endpoints' proof-term closures contain none of the five forbidden names (see Step 5), and `#print axioms` is standard.

## Step 4. A stronger small-range count (optional; own commit; separate result)

Keep the existing `x/10 + 6` bound as the baseline. This step is **independent** of Steps 2 and 3, and an endpoint using it is only added if the bound is actually proved.

- Sophie Germain primes `n > 7` lie in the residue classes mod 210 with `n` odd, `n ≢ 0, 1 (mod 3)`, `n ≢ 0, 2 (mod 5)` and `n ≢ 0, 3 (mod 7)`. That is `1·1·3·5 = 15` residues mod 210, density `1/14`.
- **Derive the additive constant yourself** by exact count: `c₀ := max over x of (#{n ≤ x admissible} − x/14)`, plus the finitely many exceptional primes `2, 3, 5, 7`. Do not assume a value because it makes the cover attractive. Report the derivation and the number.
- Prove `piSG_le_fourteenth_add` (statement `piSG x ≤ x/14 + c₀` for every `x`) in the style of `piSG_le_tenth_add` (`interval_cases` on residues; 210 cases is fine).
- Include it in a cover only if it improves the constant. The expected effect, once the remainder bound improves, is small, because the cutover then moves down. Say so with numbers.

## Step 5. Closure, documentation, cleanup, freeze (own commit each)

- **Closure.** Add every new all-range and threshold endpoint to `scripts/sg_closure_check.lean`. In `check.sh`, require an `OK` line for **every** endpoint in the script's list, including the two new Brief 39 endpoints (`piSG_le_84_of_two_le`, `piSG_le_40_of_two_pow99_le`) and the new ones. The five forbidden names must be absent from every proof-term closure.
- **Axioms.** `#print axioms` for every new declaration, added to `AxiomAudit.lean`.
- **README.** Update the status block and headline table. Fix the two stale lines: the `check.sh` description that still says fingerprints "for Briefs 21–36", and the directory-table line that names an old brief spec as "current".
- **Notebook.** A Brief 40 section: the Step 1 tables (`S6`, `F_B(k)`, covers, attribution), the proved remainder bound, and the new constants. Extend the all-range and threshold constants table with every new public `piSG_le_*` declaration. List them with a grep or a Lean command, not from memory.
- **Lint.** `docs/sophie_germain_notebook.md` has markdownlint MD060 table-spacing warnings in two tables (around lines 445 and 460). Reformat those tables so the pipes have the expected spacing. Do not change any content.
- **Fingerprint.** Add `FINGERPRINT_brief40.txt` and wire it into `check.sh`.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-39 stay identical; add brief-40.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statement of any existing declaration.
5. No external code without a recorded licence check (this includes any sieve or Euler-product code you adapt).
6. **Do not create files outside the repository, including in the system temp folder.** Write scratch files inside the repository under a gitignored path such as `lean/.lake/scratch`, or not at all.

## Out of scope

- Improving the denominator `D` further (the closed-form slack, candidates beyond 2 and 3).
- Using sharper sizes of the Selberg weights `λ_d` than `|λ_d| ≤ 1`, or any change to the sieve setup.
- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The papers (`paper/`); any mathlib PR.
- Deleting or editing any earlier theorem or lemma.

## Audit

`#check` and `#print axioms` for every new endpoint; the closure result; fingerprints; the independent recomputation of Step 1.

## Report

Step 0 with the two hashes. Step 1: the `S6` table, the candidate bounds with status labels and minimum margins, the `F_B(k)` table, the covers, the attribution, the independent recomputation and the checkpoint decision. For each later step, its commit hash and the constants proved. For any stall, the exact remaining goal. The audit. The tag `brief-40` (created locally, not pushed).

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
