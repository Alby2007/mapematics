# Math Atlas: Brief 41

The denominator is the whole game: a free win from the small range, then the loss ladder for D

## Step 0. Push Brief 40 (do this first, own step, no code changes)

Brief 40 is complete and reviewed, but `master` is 9 commits ahead of `origin` and the tag `brief-40` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the nine Brief 40 commits (`93557b6` … `cd9a3ce`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-40` (the tag, pointing at `cd9a3ce`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-40` that the remote `master` equals your local `master` and that the remote tag resolves (peeling an annotated tag if necessary) to `cd9a3ce`.
5. Report the two hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-41`: create it locally at the end, **do not push** it until the reviewer asks.

## Framing

Brief 40 brought the all-x constant to 64, and its attribution shows the main term `(bℓ)²/D_k` is now 96% of the worst piece (61.26 of 63.84). The sharper remainder is no longer the constraint. **What binds is `D`, and a free improvement was missed in the small range.**

The reviewer's numbers, from the Brief 40 cover with the proved refined `D` (`L²/3 + f1·L + f0 − 4/2^k`), the Brief 40 remainder `y·Q₆(log y)`, and the exact `D` values of Brief 39 (`data/brief39_denominator_tables.csv`, `k ≤ 22`) where noted. Reviewer-computed and approximate; the agent must recompute them in Step 1.

| denominator used in the cover | small range `x/10 + 6` | small range `x/14 + 79/14` |
| --- | ---: | ---: |
| proved refined form (today) | 63.8 (cutover 2^32) | **58.1 (cutover 2^39)** |
| `sgHsum(R) = Σ_{n ≤ R} sgH(n)` exact | 55.2 (2^32) | 50.1 (2^36) |
| exact `D(R) = Σ_{d ≤ R, sqfree} g(d)` | 34.9 (2^24) | 34.7 (2^27) |

Three observations drive this brief.

1. **The mod-210 count was never given a chance.** Brief 40 proved `piSG_le_fourteenth_add` and judged it useless by comparing at the old `2^32` cutover. A stronger small-range bound lets the cutover move *up*, where the sieve pieces are cheaper (the remainder share shrinks as `a` grows). Re-optimising the cutover gives about 58 with no new mathematics.
2. **The proved `D` form sits below the minorant it comes from.** At `k = 10`: proved form 17.4, `sgHsum` 21.5, exact `D` 34.4. At `k = 14`: 32.1, 39.4, 58.2. At `k = 19`: 57.8, 69.8, 96.1.
3. **The bigger loss is the first step.** `D ≥ Σ_{n ≤ R} sgH(n)` keeps only the `n ≤ R`, but the exact identity is `D = Σ_{n : rad(n) ≤ R} sgH(n)` (every `n` whose radical is at most `R`, including `n > R`). The ratio `D_exact / sgHsum` is 1.60 at `k = 10`, 1.49 at `k = 14`, 1.32 at `k = 19`.

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way. Nothing is called new, novel or a discovery.

## T0. Housekeeping (own commit)

- Commit `specs/math-atlas-brief-41.md` unchanged.
- Record the baseline in `docs/sg_loss_ladder.md`: the Brief 40 constants (64, 70, 80 all-x; 30 at `2^99`; 28 at `2^160`) and the Brief 40 cover.

## Workstream 1. The small-range win (independent, low risk)

Use `piSG_le_fourteenth_add` and re-optimise the cutover.

1. **Numerics first (own commit).** With the Brief 40 cover machinery (reuse `scripts/` from Briefs 39 and 40: the proved refined `D`, `Ecand_k = 2^{2k}·Q₆(2kℓ)`, the height term, the nine-digit rational bounds on `ℓ`), search the cutover `a₀` and the cover for the small range `x/14 + 79/14`. Report the best all-x constant, the cutover, the cover, the worst piece and its attribution, and the best `x ≥ 2^99` constant. Also report, for completeness, what `x/10 + 6` gives at its own best cutover, to show the gain. Check the reviewer's 58.1 at 2^39.
2. **Optional, and strictly secondary: a stronger modulus.** The mod-210 bound is already proved and is the primary deliverable; do not let this item delay or complicate it. Derive, by exact count and not by assumption, the density and additive constant for modulus 2310 (adding `n ≢ 0, 5 (mod 11)`, so 9 classes of 11 on top of the 15 of 210). Say whether it changes the best constant. Prove it only if the numbers show it helps by at least 1.
3. **Lean (own commit per endpoint).** New all-x endpoints, **new names**, using `piSG_le_of_small_range` (`AllX.lean`) with `q = 14`, `c₀ = 79/14` and the Brief 40 fixed refined intervals (`RefinedInterval40.lean`, `AllX40.lean`). Prove the best round numeral the cover permits, plus any useful round intermediates (one or two). Do not change `piSG_le_64_of_two_le` or any older endpoint.

Acceptance: the new endpoints' proof-term closures contain none of the five forbidden names, `#print axioms` is standard, and the constant is the one the numerical cover predicts (the proved surrogate instances are exact rational arithmetic, as in Brief 40).

## Workstream 2. The loss ladder for D (numerics, then a checkpointed formalisation)

### Step 2.1. The ladder (no Lean; own commit)

All scripts and outputs go in the repository (`scripts/`, `data/`, `docs/`). Nothing goes to the system temp folder.

1. **The exact ladder, `k = 2…24`.** Tabulate, from the definitions, each of the quantities below. **Computation must be efficient and reproducible.** Do not iterate naively over every integer up to `M·R` (for `M = 64`, `R = 2^24` that is about `10^9` integers, each needing a radical). Enumerate by squarefree radical `d ≤ R` and prime-power exponents (the terms with `rad(n) = d` are `∏_{p | d} (exponent ≥ 1)`, with weight `∏ ν(p)^{e_p}`), pruning on `n ≤ M·R`, or use an equivalent algorithm, and state the algorithm in the note. Cross-check it against a brute-force computation for `k ≤ 12`. Quantities:
   - `D_exact(R) = Σ_{d ≤ R, sqfree} g(d)`, with `g(2) = 1`, `g(p) = 2/(p − 2)`;
   - `D_rad(R) = Σ_{n : rad(n) ≤ R} sgH(n)` (this should equal `D_exact`; confirm numerically, as a check on your own code);
   - `sgHsum(R) = Σ_{n ≤ R} sgH(n)`;
   - `T(M, R) = Σ_{n : rad(n) ≤ R, n ≤ M·R} sgH(n)` for `M = 1, 2, 4, 8, 16, 64` (so `M = 1` is `sgHsum`, and `M → ∞` is `D_exact`);
   - the proved refined form `L²/3 + f1·L + f0 − 4/2^k` (with the real `f1, f0`);
   - the Brief 39 minorants `HA, HB, HC`.
   For each consecutive pair, report the ratio, so the reader can see which step loses what, at `k = 7, 10, 14, 19, 22`. **Also report the residuals `D_exact(R) − T(M, R)` for each `M`** (absolute and as a share of `D_exact`), so the missing mass is visible directly, and not only the ratios.

   **Running attribution of the total gap.** Define the ratios consistently, as below, and report them at each `k` above:

   | Loss source | Ratio (all ≥ 1) |
   |---|---|
   | exact `D` to the truncation `T(M, R)` (mass above the truncation `n ≤ M·R`) | `D_exact / T(M, R)` |
   | `T(M, R)` to `sgHsum(R)` (the `n > R` with `rad(n) ≤ R`) | `T(M, R) / sgHsum` |
   | `sgHsum(R)` to the Brief 39 minorants (multiplicative comparison) | `sgHsum / HA`, and the same for `HB`, `HC` |
   | minorant to the proved closed form (uniformisation and telescoping) | `HA / proved form` |
   | the product of all of the above | `D_exact / proved form` |

   The ratios are related, not independent, so the report should say in each case which sum is in the numerator and which in the denominator, and that their product telescopes to the last line. This table is the guide to which part of the argument deserves the next effort.
2. **Where `D_exact` exceeds `sgHsum`.** Characterise the missing mass: which `n > R` with `rad(n) ≤ R` carry it. Report the share contributed by `n` divisible by `4`, by `9`, by `25`, and by `n` with `n/rad(n) ≥ m` for `m = 2, 3, 4, 6, 8`. State clearly which structured subset of `{n : rad(n) ≤ R}` captures most of the gap.
3. **Candidate reductions.** For each of the following give an explicit minorant `D ≥ M_c(R)`, a closed form `P_c(k)` aimed at `k = 2…30` (leading coefficient, `c₁`, `c₀`, and any correction term), and a proof route:
   - **R1 (same minorant, sharper analysis).** Keep `D ≥ sgHsum(R)` and recover the in-window slack of Brief 39's closed form (proved 17.4 against `sgHsum` 21.5 at `k = 10`). The loss to recover is the in-window part: the linear term of the proved form is `f1 ≈ −0.215`, while the exact growth of `sgHsum` has a positive linear term. Say what exact structure of the recursion would capture it (for example, tracking the next-order term of the coprime-to-6 sum, or finite checkpoints that are tight).
   - **R2 (extend the set `n ≤ R`).** Use `D ≥ Σ_{n ∈ S} sgH(n)` for a structured set `S ⊋ {n ≤ R}` with `rad(n) ≤ R` for every `n ∈ S`; for example, `S = {n ≤ R} ∪ {n ≤ 2R : n not squarefree}`, or, more generally, `{n : n ≤ R·s(n)}` with `s(n) = n/rad(n)` the squarefull part. The proof obligation is that the extra sum can be bounded below by something of the same discrete type as the Brief 39 chains (for the part with `4 | n` or `9 | n`: `sgH(4m) = sgH(m)/4`-type recursion again, which the strip-2 and strip-3 machinery already handles). Quantify the gain numerically before proposing anything, starting with the simplest structured subsets (for example `S = {n ≤ R} ∪ {n ≤ 2R : n not squarefree}`, where every added `n` has `rad(n) ≤ n/2 ≤ R`) before any general squarefull-part construction.

     **A numerically strong subset is not enough.** A candidate subset is only *proved-route* if it has a decomposition compatible with the existing multiplicative and discrete machinery: the report must show how its contribution is bounded below in a form Lean can prove, built from the Brief 39 chains (strip-2, strip-3 and coprime-to-6 recursions, `sgH_prime_pow`, `sgH_isMultiplicative`, the `rad` lemmas of `DenominatorBound.lean`), and name every new lemma needed. A subset that captures, say, 80% of the missing mass but would need an entirely new proof architecture ranks below a weaker subset with a clear route, and the report must say so.
   - **R3 (finite certificates).** For small `k` only, a proof that `D(z, 2^k) ≥ c_k` for specific `k` by kernel-checkable computation. `native_decide` is forbidden, so this must be `decide` or `norm_num` on an explicit finite sum. A finite computation is not automatically practical: do not assume that a proof over `2^19` or `2^24` terms is feasible merely because it terminates. The feasibility note must separately address (a) the number of mathematical terms (`2^k` for the direct sum, fewer if grouped by radical); (b) the cost of evaluating each term (rational arithmetic with growing denominators); (c) the kernel reduction cost, measured on an actual test (time and memory for a Lean file proving the bound at `k = 6, 8, 10, 12`, reported with the numbers); and (d) whether the resulting proof term and build time are manageable inside the project (`check.sh` must stay usable). Report the largest `k` for which this is realistic, and say plainly if the answer is that it is not realistic beyond very small `k`. A computation that terminates but makes the project unbuildable is not a result. This is a feasibility note, not a deliverable. Any test files go in the gitignored scratch path inside the repository.
4. **Status labels.** For every candidate inequality use exactly the words *numerical*, *asymptotic*, *proved-route*, *proved*. A candidate is *proved-route* only if the report contains **all six** of: (1) the exact inequality; (2) explicit constants, each a rational or otherwise formally representable number, with no unspecified lower-order terms; (3) the valid range and cutoff; (4) the argument written out step by step (for an induction: the statement at each stage and how each constant propagates); (5) every auxiliary lemma still needed, each stated precisely; (6) the resulting cover, computed from precisely that inequality and nothing else. A fitted form, an asymptotic coefficient, or a numerical result alone never qualifies. Report the minimum numerical margin of every candidate closed form over `k = 2…24` and where it is attained.
5. **Covers with the ladder.** For every candidate of status at least *proved-route*, compute the all-x cover using exactly its closed form `P_c(k)` for `D_k`, the Brief 40 remainder, and the best small-range bound proved at that point (`x/14 + 79/14` from Workstream 1). Report the all-x constant, the cutover, the cover, the attribution, and the best `x ≥ 2^99` constant.
6. **Independent recomputation.** Recompute the headline covers a second way (a different language or a brute-force check of the worst pieces from first principles). Agree to 3 significant figures, and report both.
7. Commit the scripts, the raw tables and `docs/sg_loss_ladder.md`.

### Checkpoint (gates Step 2.2 only)

All four must hold:

1. at least one candidate is *proved-route* in the six-item sense above;
2. the covers computed from that candidate (with the Workstream 1 small range) give an all-x constant **at most 50**;
3. the headline numbers survive the independent recomputation;
4. the report lists the exact remaining formalisation obligations (every lemma still to be proved, with its statement).

Pick the **simplest** qualifying candidate (fewest new lemmas, shortest induction, reuse of Brief 39 machinery); do not pick a candidate merely for the smaller number. A cover constant of 49.9 with no proof route fails. If no candidate qualifies, **do not start Step 2.2**; report the ladder as a finished result. Workstreams 1 and 3 do not depend on the checkpoint.

### Step 2.2. Formalise the sharper denominator (Lean; own commit per lemma)

Prove the chosen candidate as a new theorem alongside `truncatedSelbergDenominator_ge_refined` (same shape: `∀ x z k, 2^k ≤ z → closed form ≤ truncatedSelbergDenominator (sgBoundingSieve x z) (2^k)`, with the stated range of `k`), with new names throughout. Every intermediate lemma is a separate theorem with a docstring stating its purpose. Prefer discrete proofs (as in Briefs 36, 39 and 40).

Then, in the structure of `RefinedInterval40.lean`: a fixed-interval lemma with the new `D_k`, the rational-bound upper lemma, the surrogate instances, and new all-x endpoints, **new names**, with the best round constant the cover permits (the constant from Step 2.1 rounded up to a numeral, and a round intermediate or two). Any `k` used must satisfy the range of the new bound.

## Workstream 3. Consequences for the large range (conditional on Step 2.2)

Only if Step 2.2 is completed. A better `D` also improves the `x ≥ 2^160` tail (currently 28, through the coefficient `a = 13/40`) and the `x ≥ 2^99` endpoint (currently 30). Re-prove both with the new bound, as **new** theorems (do not edit `piSG_le_28_of_two_pow160_le` or `piSG_le_30_of_two_pow99_le`). Report the constants proved and the covers. Keep the quadratic-only consequence and its range explicit: if the new bound has a restricted `k`-range, the tail argument must respect it (`k = ⌊57L/160⌋ ≥ 57` there).

## Workstream 4. Closure, documentation, freeze (own commit each)

- **Closure.** Add every new endpoint to `scripts/sg_closure_check.lean`, and extend the `check.sh` assertions so that an `OK` line is required for **every** endpoint in the script's list, including the new ones. The five forbidden names stay absent from every proof-term closure.
- **Axioms.** `#print axioms` for every new declaration, added to `AxiomAudit.lean`.
- **README.** Update the status block (current tag `brief-41`), the headline table, and the `check.sh` description (fingerprints for Briefs 21–41). Keep the "see the current brief" line pointing at Brief 41.
- **Notebook.** A Brief 41 section: the Workstream 1 cover and the cutover finding (with the plain statement that Brief 40's comparison used the old cutover), the loss ladder table, the proved denominator if any, and the new constants. Extend the constants table with every new public `piSG_le_*` declaration, listed by grep and not from memory.
- **Lint.** Keep any tables you add in the spaced-pipe style already used in the notebook (markdownlint MD060).
- **Fingerprint.** Add `FINGERPRINT_brief41.txt` and wire it into `check.sh`.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-40 stay identical; add brief-41.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statement of any existing declaration.
5. No external code without a recorded licence check.
6. **Do not create files outside the repository, including in the system temp folder.** Write scratch files inside the repository under a gitignored path such as `lean/.lake/scratch`, or not at all.

## Out of scope

- The divisor-remainder bound (Brief 40 made it cheap: 4% of the worst piece). Do not touch `S6` or `Q₆`.
- Using sharper sizes of the Selberg weights `λ_d` than `|λ_d| ≤ 1`, or any change to the sieve setup.
- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The papers (`paper/`); any mathlib PR.
- Deleting or editing any earlier theorem or lemma.

## Audit

`#check` and `#print axioms` for every new endpoint; the closure result; fingerprints; the independent recomputation of Step 2.1.

## Report

Step 0 with the two hashes. Workstream 1: the numerical cover and the proved endpoints with their commit hashes. Workstream 2: the ladder, the candidates with status labels and minimum margins, the covers, the independent recomputation and the checkpoint decision; then, if it was passed, the proved bound and endpoints. Workstream 3, if done. For any stall, the exact remaining goal. The audit. The tag `brief-41` (created locally, not pushed).

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
