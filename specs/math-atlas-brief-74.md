# Math Atlas: Brief 74

The linear sieve as one named textbook theorem, and the main and small terms of Chen's sum

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 73 proved Chen's constant comparison: M(1/1000) ≥ 1/100 (`chenMargin_ge`). What turns that number into a positive weighted sum is the **linear sieve**: lower and upper bounds for a sifted count, of the form XV(z)(f(s) − o(1)) and XV(z)(F(s) + o(1)). The sieve is classical. Koukoulopoulos (GSM 203, pp. 200–202) states it without proof and points to Friedlander–Iwaniec ch. 11. The project therefore takes it as **one registered obligation, faithful to the printed statement**, as `docs/chen_positivity_plan.md` recommends ("Brief 75, Option A").

This brief does three things:
1. **Registers `linearSieve_obligation`** faithfully, with F and f given by Brief 73's closed forms.
2. **Applies it to the two terms of Chen's sum that need only level-1/2 prime input**:
   - the main term S₁, a lower bound with f(5 − 10ε);
   - the small-prime correction S₂, an upper bound summed over p ∈ [x^{1/10}, x^{1/3−ε}), which gives the integral of F.

   Both are proved in MS2017's dyadic window and normalised against the same XV(x^{1/10}). The headline is the first half of the margin: 2S₁ − S₂ ≥ XV·2e^γ·(2f₀ − ∫F₀ − η).
3. **Settles by extraction two questions** that decide the next brief: the switched terms T₁, T₂ and the final assembly (WS0 parts c and d).

**What this brief does not do:**
- The switched terms T₁ and T₂: the density (6.3), the switched sieve at x^{1/6}, and the role of the prime 2.
- The dyadic Chen chain and the P₂ endpoint.

Both are Brief 75.

**The honesty frame:**
- Everything is conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`.
- The bounds for S₁ and S₂ are standard steps of the textbook argument. **No positive Chen-weighted count is proved.**
- The linear sieve is not proved here.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `docs/chen_positivity_plan.md` (its "Brief 75, Option A" is this brief plus the next).
- §28.2 of `docs/sg_character_large_sieve.md` (the linear sieve at the page, the assembly table, the inventory) and §30 (Brief 73).
- `AnalyticObligations.lean`: `msRemainder`, `msLogWeightSum`, `msWeightedRemSum`, `wellFactorableBV_obligation`, `almostPrimeDistribution_obligation`, `msSwitchedCount`, `msBTotal`, `msPhiL2`, `msInB1`, `msInB2`.
- The theorems you will reuse:
  - `ChenDistribution.lean`: `chenRemainder_sum_le_of_siegelWalfisz`, `divisorWeighted_remainder_le_of_siegelWalfisz`;
  - `MertensTwoSided.lean`: `sum_primesLE_log_div_ge`, `sum_prime_reciprocal_Ioc_le`, `prod_inv_one_sub_le`, `prod_one_sub_ge`;
  - `ChenPositiveCount.lean` (how the fundamental lemma was instantiated on the dyadic window: `primesIn`, `count_eq`, `gInst`);
  - `ChenMargin.lean` (`sieveF0`, `sieveSmallF0`, `chenMargin`, the WS3 identities).
- The frozen chain, read only: `ChenDecomposition.lean`, `ChenSieveOutputChain.lean`, `ChenMap.lean`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-73` tag** (at `5c1af89`), and verify `master` and the tags `brief-65` to `brief-73` with `git ls-remote`. Create `brief-74` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-74.md`;
- `review/independent_scoring/brief-73-scoring-results.md`;
- the paper `.md` and `.docx` (version 35: Theorem 36).

**`lean/PsiQ2/ARCHITECTURE.md`** still has uncommitted edits that neither you nor the reviewer wrote (the `General/`, `GeneralQ/`, `Parametric/` sections). Alby has not decided on them yet:
- do not commit, revert or reformat those hunks;
- when you add your own paragraph, stage only your hunk, as in Brief 73.

## WS0. Extraction gate (own commit, before any Lean)

Write a new §31.1 of `docs/sg_character_large_sieve.md`. Every claim must come from an opened page, cited by page.

**(a) The linear sieve as printed.** From GSM 203, record verbatim:
- Axioms 1, 2 and 3 (pp. 185–188);
- the beta-sieve statement at κ = 1 (pp. 200–202), including:
  - the exact hypotheses;
  - the range of u for the upper and for the lower bound;
  - what tends to infinity in the o(1);
  - whether that o(1) is uniform in the sequence given the axiom constants;
  - how A in Axiom 3 enters;
  - whether P is the primes below y or up to y.

If Friedlander–Iwaniec ch. 11 (Theorems 11.12–11.13) or Halberstam–Richert ch. 8 is available, open it and record the form there too; if not, say so. Do not cite anything not opened.

**(b) The main and small terms at the instance.** From [MS2017] §A.2 (pp. 30–32), for the instance L₁(n) = n + 1, L₂(n) = 2n + 3, n ∈ [x, 2x), ω ≡ 1, record:
- the sieve sequence, X, g and V for S₁ and for S₂;
- the level for each S₂ piece;
- how Σ_p (g(p)/p) F(s_p) becomes ∫ F(5 − 10ε − 10t) dt/t.

Confirm that S₁ and S₂ contribute exactly the f₀(5 − 10ε) and ½∫F₀ terms of `chenMargin`, with the same normalisation XV₁(x^{1/10}).

**(c) The window.** The frozen chain (`chenSiftedSupport x z`) uses the primes p ≤ x. The registered obligations and Theorem 33 use p ∈ (x, 2x]: n ∈ [x, 2x), with `msInB1` and `msInB2` thresholds relative to x. Record this. Then state the reviewer's recommendation, which you may argue against with reasons: Brief 75 builds a **dyadic Chen chain** on {2p + 1 : p ∈ (x, 2x]} and leaves the p ≤ x chain and `chenL3MissingSpan` as they are. Check that:
- `chenWeight2_pos_isAlmostPrime` is support-agnostic (it is stated for one m);
- the proof of `two_mul_chenWeightedSum_eq` and the exception bound carry over to a dyadic support;
- the numerology holds with N = 4x + 3 and z = x^{1/10}, y = x^{1/3−ε}.

**(d) The prime 2 in the switched sums.** This is a finding for Brief 75, not a stop condition here. The reviewer's paper computation:
- msBTotal ≈ δ(B_j)·2x/log x = 2δ·X₁, since L₂ has slope u₂ = 2;
- the printed margin's ½·(3/5)·F(3)·δ(B₁) therefore needs V₂(x^{1/6}) to carry the local factor (1 − 1/2) at the prime 2: n + 1 must be odd for n + 1 to be prime, and φ_{L₂}(2) = φ(4) = 2;
- sifting n + 1 by 2 needs remainders at even moduli, or the switched sequence restricted to even n (m ≡ 3 mod 4);
- the registered `almostPrimeDistribution_obligation` covers odd r only, with no parity restriction.

At the page, find how [MS2017] §A.3–A.4 handles the prime 2 at this instance. That covers u₂/φ(u₂), the coprimality condition in Hypothesis 6.3(2), any W-trick, and ω. Record whether the registered obligation supplies what the switched sieve needs. If it does not, record exactly what statement would: for example, the switched remainder for n restricted to even n, which is distribution of B_j in classes mod 4r. Do not register anything for it.

**Stop rules for WS0:**
- If (a) shows the printed linear sieve cannot imply a registration of the shape in WS1, stop after WS0 and report.
- If (b) shows the S₁ or S₂ constants differ from `chenMargin`'s terms in any way that is not conservative, stop after WS0 and report.
- (c) and (d) never stop this brief.

## WS1. `linearSieve_obligation` (own commits)

Create a new file, `lean/PsiQ2/SophieGermain/LowerBound/LinearSieve.lean`, marked conditional in its header. Wire it into the root, the axiom audit and `check.sh`. `AnalyticObligations.lean` and every earlier file are frozen.

**The fidelity rule (Briefs 66–67).** The printed theorem must imply the registered Prop:
- You may **add** hypotheses, weaken conclusions, or restrict ranges.
- You must never drop a printed hypothesis, strengthen a conclusion or widen a range.
- Where the print is informal (o(1)), choose the **weakest** reading that still serves the application, and record the reading in §31.2 for the reviewer.

**Recommended shape** (adapt it to what WS0(a) finds; state every deviation):
- A family indexed by x : ℕ of finitely supported weights a_x : ℕ → ℝ, with a_x ≥ 0.
- A sifting range: the primes below z(x), with z(x) : ℝ → ∞, or the printed P.
- A multiplicative density g, with 0 ≤ g(p) < p.
- Mains X(x) and remainders r_x(d) with the exact Axiom 1 identity for squarefree d ∣ P(z).
- A fixed u, with the level D(x) = z(x)^u.
- Axiom 2 at κ = 1, with a constant K independent of x.
- Axiom 3 with m = 1 and the printed A: Σ_{d ∣ P(z), d ≤ D} |r_x(d)| ≤ X/(log X)^A, eventually.
- Any further hypothesis needed for the reading to be true, such as D ≤ X.

Conclusion: for every η > 0, eventually

S(a_x, z) ≥ X·V(z)·(f(u) − η) and S(a_x, z) ≤ X·V(z)·(F(u) + η),

where:
- f = 2e^γ·`sieveSmallF0` for u in the printed lower range intersected with [2, 6];
- F = 2e^γ·`sieveF0` for u in the printed upper range intersected with [1, 5], or [2, 5] if the print starts the upper bound at 2.

This is the family form of "o(1)", with no uniformity across different families. The applications below need only finitely many families.

**Required alongside the Prop:**
1. **Non-vacuity.** Exhibit one family satisfying all the hypotheses, for example the integers in [1, x] sifted by the primes below log x, with u = 2. This shows the hypotheses are consistent. It is a sanity check, not a proof of any case of the obligation.
2. **Identification of F and f** (optional; do it if time allows). Prove that any functions continuous on the ranges used and satisfying the system of §28.2 item 1 there equal the closed forms. Brief 73's WS3 gives existence, and this gives uniqueness, so the registered F and f are the printed ones. If you skip it, record the gap in §31.2.
3. **Registration.** Add a row in the `docs/STATUS.md` registry (status open) and an entry in the obligation audit. Write a docstring with the page reference and the fidelity reading.

## WS2. Constants (own commits)

New file `ChenMainTerms.lean`. Put the Mertens lower half in a separate file if it grows.

1. **The Mertens lower half.** Prove Σ_{Y<p≤N} 1/p ≥ log log N − log log Y − C/log Y with explicit C, by Abel summation from `sum_primesLE_log_div_ge`, mirroring the proof of `sum_prime_reciprocal_Ioc_le`.
2. **Prime sums over power ranges.** For fixed 0 < a < b, Σ_{x^a ≤ q < x^b, q prime} 1/(q − 1) → log(b/a).
3. **The instance V.** Define V₁(z) = ∏_{q odd prime, q < z}(1 − 1/(q − 1)), or the printed P with the printed g, as WS0(b) found. Prove the ratio V₁(x^b)/V₁(x^a) → a/b; in particular V₁(x^{1/6})/V₁(x^{1/10}) → 3/5, which Brief 75 needs. From (2), with the second-order terms Σ 1/q² absorbed.
4. **X.** X₁(x) = `msLogWeightSum x`. You need only what Axiom 1 and Axiom 3 require; no asymptotic for X is needed when every bound is relative to X·V₁.

## WS3. The main term S₁ (own commit)

Define the dyadic sifted count

S₁(x) = #{p ∈ (x, 2x] prime : no odd prime q < x^{1/10} divides 2p + 1},

consistent with WS0(b) and with Brief 72's `primesIn` and `count_eq`. Apply `linearSieve_obligation`:
- to the family p ∈ (x, 2x] ↦ 2p + 1, with X = X₁ and g(d)/d = 1/φ(d) on odd squarefree d;
- with Axiom 1's remainders exactly `msRemainder`;
- Axiom 2 from `prod_inv_one_sub_le`;
- Axiom 3 from `chenRemainder_sum_le_of_siegelWalfisz` at level x^{1/2−ε} with ε = 1/1000;
- z = x^{1/10} and u = 5 − 10ε = 4.99.

```
theorem chenMain_lower (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
  ∀ η > 0, ∀ᶠ x in atTop,
    X₁ x * V₁ (x^(1/10)) * (2 * exp γ * sieveSmallF0 (499/100) - η) ≤ S₁ x
```

The exact form follows your definitions. ε stays 1/1000 throughout, to match `chenMargin (1/1000)`.

## WS4. The small-prime correction S₂ (own commits)

Define S₂(x) = Σ_{q prime, x^{1/10} ≤ q < x^{1/3−ε}} #{p ∈ (x, 2x] : 2p + 1 counted in S₁ and q ∣ 2p + 1}, the dyadic analogue of `chenSmallPrimeCorrection`.

**Recommended route** (it avoids any uniformity across sequences):
1. Partition [1/10, 1/3 − ε] at points t₀ < … < t_J.
2. For each piece, form one weighted sequence on 2p + 1, weighting each value by the number of primes q in the piece that divide it. Its Axiom 1 main is X₁·Σ_q 1/(q − 1), with g as before on d ∣ P(z). This is exact because q ≥ z is coprime to d. Its remainder is the convolution Σ_q r(qd).
3. Sieve each piece at level D_i = x^{1/2−ε−t_{i+1}}. Its Axiom 3 comes from `divisorWeighted_remainder_le_of_siegelWalfisz`, regrouped by n = qd with τ-bounded coefficients.
4. The upper bound gives F(u_i) with u_i = 10(1/2 − ε − t_{i+1}). Take the upper Riemann sum against the measure dt/t, with WS2(2) for Σ 1/(q − 1).
5. Pass to the integral using the monotonicity of F₀ in s, so the Riemann sum converges as the mesh goes to 0.
6. Where u_i < 2 and the printed upper range starts at 2, shrink z for that piece. This is exact, since sF₀(s) is constant on [1, 3] and V scales as 1/log z; record the identity you use.

```
theorem chenSmall_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
  ∀ η > 0, ∀ᶠ x in atTop,
    S₂ x ≤ X₁ x * V₁ (x^(1/10)) *
      (2 * exp γ * ∫ t in (1/10)..(997/3000), sieveF0 (499/100 - 10*t) / t + η)
```

## WS5. The first half of the margin, audit, records and freeze

**Headline (own commit):**

```
theorem chenMainSmall_combined (hLS) (hSW) :
  ∀ η > 0, ∀ᶠ x in atTop,
    X₁ x * V₁ (x^(1/10)) * 2 * exp γ *
      (2 * sieveSmallF0 (499/100) - ∫ t in (1/10)..(997/3000), sieveF0 (499/100 - 10*t) / t - η)
    ≤ 2 * S₁ x - S₂ x
```

Note in the docstring what this is: 2f₀ − ∫F₀ is the part of 2·`chenMargin` not involving the switched terms. Brief 75 supplies the T-terms and the dyadic weighted-sum identity.

**Audit.**
- Add `linearSieve_obligation` as a registered obligation (open).
- Add the headlines, whose premises must be exactly [linearSieve_obligation, siegelWalfisz_obligation], with no other assumption in their closures.
- Add the non-vacuity witness, with no premises.
- Regenerate the baseline deliberately. No existing line may change status.

**Records.**
- §31 of the notes: §31.1 WS0, §31.2 the fidelity reading, §31.3 the register.
- `docs/STATUS.md`: a registry row, and the honest status.
- `docs/chen_positivity_plan.md`: a "Status after Brief 74" section, with the WS0(c) and (d) findings and a revised plan for Brief 75.
- The notebook, the route note, `docs/INDEX.md`, and your own paragraph in `ARCHITECTURE.md`.
- One README sentence: the linear sieve is registered as a single named obligation faithful to GSM 203 p. 202; with it and Siegel–Walfisz, the main and small terms of Chen's sum are bounded with the constants of Brief 73's margin; the switched terms and the assembly remain.

**Freeze.**
- `FINGERPRINT_brief74.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe-suffixed names.
- `bash PsiQ2/check.sh` with `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-74`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0.** As stated there.
- **Critical path:** WS0 → WS1 → WS2 → WS3. If WS4 stalls, freeze with WS3 and record what remains; the combined headline is then not required.
- **Fidelity doubt.** If you cannot make the registration both faithful and usable, stop before WS3: commit WS1 as far as it is faithful, and report the conflict verbatim. Never strengthen the registered Prop to make an application go through.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-74-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- T₁ and T₂, the density (6.3), the switched sieve and the prime-2 question beyond WS0(d).
- The dyadic Chen chain and the P₂ endpoint.
- Proving the linear sieve.
- The paper (the reviewer updates it).

## Report

- WS0 findings (a)–(d), with page references. For (d), what the switched sieve needs, and whether the registered obligation supplies it.
- The registered statement, verbatim, with its fidelity reading and every deviation from the print.
- The non-vacuity witness, and whether the uniqueness of F and f closed.
- The statements of `chenMain_lower`, `chenSmall_upper` and the combined headline, with their premise lists.
- The obligation-baseline diff.
- Line count against the estimate: 2500–4000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
