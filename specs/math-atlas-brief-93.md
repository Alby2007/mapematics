# Math Atlas: Brief 93

The quantitative Chen endpoint: a lower bound of order X/(log X)² for primes p ∈ (X, 2X] with Ω(2p + 1) ≤ 2

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

The headline `exists_prime_almostPrime_two_mul_add_one` (Brief 90) states infinitude only. The machinery behind it is quantitative, and the quantity is thrown away at the last two steps (`SophieGermain/LowerBound/ChenDyadic.lean`, frozen):
- **`dyadic_positive`** concludes only "eventually 2·#(dyadicExc x) < dyadicWeighted x". Its proof establishes more. Its docstring records that the weighted sum is at least X₁·V₁·E/200 ≥ c₀·E·x/(400(log x)²), with E = 2e^γ and c₀ = `vConst`.
- **`exists_prime_almostPrime_two_mul_add_one_of_linearSieve`** then extracts a single p.

The ingredients for a count are already proved:
- `chenWeight2_le_two`: every weight is at most 2;
- `chenWeight2_pos_isAlmostPrime`: positive weight off the exceptions gives a P₂;
- `exc_small`: the exceptions are o(x/(log x)²);
- `mem_dyadicSupport`: the support is the primes in (x, 2x] with 2p + 1 free of odd prime factors below x^{1/10}.

This brief keeps the quantity. The target, with no hypotheses:

> there are c > 0 and X₀ such that for all X ≥ X₀, #{X < p ≤ 2X : p prime, Ω(2p + 1) ≤ 2} ≥ c·X/(log X)².

It also aims for two extras the proof gives at almost no cost:
- every prime factor of 2p + 1 is at least X^{1/10};
- c is an explicit closed-form number, while X₀ stays ineffective.

**The honesty frame.**
- This is a formalisation of a known quantitative theorem: the (2, 1, 1) case of \[3, Theorem 25.11\], as reproduced in \[17, Theorem 6\], with the multiplicity proviso of Brief 92. It is not new.
- **The threshold X₀ is ineffective,** through Siegel–Walfisz. c may be explicit; X₀ is not. The records must keep the two apart.
- **The size condition proved here (X^{1/10}) is weaker than the source's t^{3/11}.** Say so.
- Nothing here bears on 2p + 1 prime. The Sophie Germain conjecture remains open.

## Read first

- `AGENTS.md`.
- `SophieGermain/LowerBound/ChenDyadic.lean` in full: `dyadicSupport`, `dyadicWeighted`, `dyadicExc`, `dyadicWeighted_ge`, `card_dyadicExc_le`, `exc_small`, `V1_zChen_ge`, `dyadic_positive` (its proof and η budget), `NS_lt_zN_mul_yN_cube`, and the endpoint.
- The lemmas `dyadic_positive` uses:
  - `chenMainSmall_combined`;
  - `switched_upper_normalised`;
  - `msLogWeightSum_ge_half`;
  - `chenMarginD_ge`;
  - `vConst` (`MertensTwoSided.lean`);
  - `zN`, `yN`, `NS` (`SwitchedDistribution.lean`), `zChen` and `P1` (`ChenMainTerms.lean`);
  - `chenWeight2_le_two` and `chenWeight2_pos_isAlmostPrime` (`ChenWeight.lean`).
- The proofs of the three obligations now available unconditionally:
  - `linearSieve_proved` (Brief 82);
  - `siegelWalfisz_proved` (Brief 90);
  - `switchedDistribution_of_siegelWalfisz` (Brief 76).
- `docs/fidelity_audit.md` §3.1.1 and `docs/RELEASE_CANDIDATE.md` §5, which this brief changes.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-92` tag** (at `84083fd`), and verify `master` and the tags `brief-65` to `brief-92` with `git ls-remote`. Create `brief-93` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-93.md`;
- `review/independent_scoring/brief-92-scoring-results.md`;
- the paper at v49 (md and regenerated docx, already modified in the working tree).

v49 changes only remarks, not numbered statements, so the fidelity check should still pass. If it does not, regenerate the catalogue in WS4 and say why.

## WS1. The quantitative positivity (own commit)

New file `lean/PsiQ2/SophieGermain/LowerBound/ChenCount.lean`. `ChenDyadic.lean` is frozen; import it, and do not edit it.

1. **`dyadicWeighted_ge_quant`, conditional form.** Under `linearSieve_obligation`, `siegelWalfisz_obligation` and `switchedDistribution_obligation`:

   ∀ᶠ x in atTop, K₁·x/(log x)² ≤ dyadicWeighted x

   with K₁ an explicit closed-form positive real. The docstring of `dyadic_positive` suggests K₁ = vConst·E/400. Re-run its proof with the same filters (`chenMainSmall_combined` at η = 1/400, `switched_upper_normalised` at E/1200 for j = 0, 1, `msLogWeightSum_ge_half`, `V1_zChen_ge`), keeping the lower bound instead of comparing it with the exceptions. If the η budget gives a different constant, use the one the proof gives and state it.
2. **The same, unconditionally,** instantiated with `linearSieve_proved`, `siegelWalfisz_proved` and `switchedDistribution_of_siegelWalfisz siegelWalfisz_proved`.

## WS2. The count (own commits)

1. **Definitions.**

   ```
   def chenCount (X : ℕ) : ℕ :=
     ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)).card

   def chenCountRough (X : ℕ) : ℕ :=
     ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ r).card
   ```

   Use `Finset.Ioc X (2X)`, the plain reading of X < p ≤ 2X, and prove it equals the support's `Ico (X + 1) (2X + 1)` where needed. `chenCountRough ≤ chenCount` is immediate; prove it.
2. **The counting lemma.** For every x ≥ 2 with N < z·y³ (`NS_lt_zN_mul_yN_cube` eventually):

   (dyadicWeighted x − 2·#(dyadicExc x))/2 ≤ chenCountRough x.

   The route:
   - split `dyadicWeighted` over the non-exceptional and exceptional supports, as the endpoint proof does;
   - bound the exceptional part by 2·#exc;
   - bound each non-exceptional weight by 2 times the indicator of positive weight;
   - show that every non-exceptional p of positive weight is counted, via `chenWeight2_pos_isAlmostPrime` and `zN_le_of_dvd_support` for the size condition (x^{1/10} ≤ ⌈x^{1/10}⌉ = zN x ≤ r);
   - the map is injective, since it is the identity on p.
3. **The headline: the quantitative endpoint, no premises.**

   ```
   theorem chenCount_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
       K * (X : ℝ) / (Real.log X) ^ 2 ≤ chenCountRough X
   ```

   K is an explicit closed-form positive real, for example K₁/4. Use `exc_small` at K₁/2, so that 2·#exc < (K₁/2)·X/(log X)², and the count is at least (K₁ − K₁/2)/2 = K₁/4. Write K in the statement as a closed form in terms of `vConst` and `Real.eulerMascheroniConstant`, not as an existential. If making K explicit is not possible without restating lemmas whose constants are existential, give the explicit version for as many factors as possible, and add an `∃ c > 0` form. **Say exactly which part is explicit.**
4. **Corollaries, no premises:**
   - **the same bound for `chenCount`,** from `chenCountRough ≤ chenCount`;
   - **the cumulative form:** ∃ c > 0, ∃ X₀, ∀ X ≥ X₀, c·X/(log X)² ≤ #{p ≤ X : p prime ∧ IsAlmostPrime 2 (2p + 1)}, from the dyadic bound at ⌊X/2⌋;
   - **consistency:** `exists_prime_almostPrime_two_mul_add_one` re-derived from `chenCount_lower`, as a one-line check that the new headline implies the old. Do not replace the old declaration.
5. **A numerical value of K,** as evidence only, in the notes: vConst ≈ exp(−(6/log 2 + 2 − log log 2)), and e^γ. Expect something of order 10⁻⁸. It is tiny; state it plainly. The point is that it is explicit, not that it is good.

## WS3. Sanity anchors (own commit)

In `lean/PsiQ2/Sanity.lean`, or a new `SanityChen.lean` if `Sanity.lean` is pinned, add checks with no `native_decide`:
- `chenCount 10 = 3`. The primes in (10, 20] are 11, 13, 17 and 19, and 2p + 1 is 23, 27 = 3³, 35 and 39. So 13 is excluded and three are counted.
- `chenCountRough 10 = 3`, where 10^{1/10} < 2. If the real-power condition makes this awkward to decide, prove `chenCountRough 10 ≤ chenCount 10` together with an explicit witness set, and say so.

These pin the counting functions' meaning: the strict lower end, the inclusive upper end, and multiplicity.

## WS4. Records and fidelity (own commits)

- **`docs/fidelity_audit.md`:**
  - §3.1.1 now records that the Lean endpoint proves the count of order X/(log X)² in dyadic form, plus the cumulative form, with an explicit K and an ineffective X₀;
  - prime factors ≥ X^{1/10}, weaker than the source's t^{3/11};
  - the earlier "infinitude only" statements are marked superseded by Brief 93.
- **`docs/fidelity_map.tsv`:** add the new declarations to the row for Theorem 41's consequence, as *consequence*. Regenerate `FIDELITY_STATEMENTS.md`.
- **`docs/RELEASE_CANDIDATE.md` §5:** update the limitation "The Lean endpoint states infinitude only" to the new state. Keep it factual.
- **`docs/ENDPOINTS.md`,** via `gen_endpoints.py`: add `chenCount_lower` as a current endpoint with no premises.
- **README, STATUS §1, notes §48, `INDEX.md`, `ARCHITECTURE.md`:** use the honesty frame's wording, including "explicit K, ineffective X₀", and "X^{1/10} rather than the source's t^{3/11}".
- **The paper is the reviewer's.** List the sentences that should change: the Theorem 41 statement and its closing paragraph, the abstract's endpoint sentence, and §10.

## WS5. Audit and freeze

**Audit.**
- Add the headlines:
  - `dyadicWeighted_ge_quant` (the conditional form, with its three obligations as premises, and the unconditional form);
  - the counting lemma;
  - `chenCount_lower`;
  - the corollaries;
  - the sanity anchors.
- The unconditional ones have premises=[], and their closures assumed=[].
- **No existing baseline line changes.**

**Freeze.**
- `FINGERPRINT_brief93.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`, including the fidelity check.
- **Commit every records edit before the freeze.**
- The local tag `brief-93`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules

- **Never edit `ChenDyadic.lean`** or any frozen file. Restate in the new file.
- **If the η budget of `dyadic_positive` does not in fact yield a positive multiple of x/(log x)²** (for example, if a filter hides an x-dependent loss), stop. Write `review/brief-93-finding.md` with the exact step, and report.
- **Never call X₀ effective.** Never call K good. Never claim the t^{3/11} condition.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-93-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- Improving K, or reaching t^{3/11} (that would need the switching ranges re-tuned).
- Effective X₀.
- Anything about 2p + 1 prime.
- The paper (the reviewer updates it).

## Report

- WS1: K₁ as proved, and the η budget as it actually ran.
- WS2: the statements of `chenCount_lower` and the corollaries as built; exactly what is explicit; the numerical value of K.
- WS3: the sanity anchors.
- WS4: the records changed; the paper sentences for the reviewer.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall or finding, with its verbatim goal.
