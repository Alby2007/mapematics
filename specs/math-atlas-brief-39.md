# Math Atlas: Brief 39

**A sharper denominator: use the exact local factors at 2 and 3**

## Step 0. Push Brief 38 (do this first, own step, no code changes)

Brief 38 is complete and reviewed, but `master` is 7 commits ahead of `origin` and the tag `brief-38` exists only locally.

1. Check `git status` is clean, and `git log --oneline origin/master..master` lists exactly the seven Brief 38 commits (`e444c69` … `8705fce`).
2. `git push origin master` (a normal push; never force).
3. `git push origin brief-38` (the tag, pointing at `8705fce`).
4. Verify with `git ls-remote origin refs/heads/master refs/tags/brief-38` that the remote `master` equals your local `master` and that the remote tag resolves (peeling an annotated tag if necessary) to `8705fce`.
5. Report the two hashes. If any push is rejected, stop and report. Do not rebase, amend or force anything.

For this brief's own tag `brief-39`: create it locally at the end, **do not push** it until the reviewer asks.

## Framing

The sieve bound is

```text
π_SG(x) ≤ z + 1 + x / D(z, R) + R²(2 log R + 1)^5      (R = 2^k ≤ z)
```

and every constant so far (Briefs 30–38) is limited by the lower bound for `D`. The best proved lower bound is Brief 36's

```text
D(z, 2^k) ≥ (k ℓ)²/4 + (k ℓ)/2 + 2/5,        ℓ = log 2.
```

**The true D is about twice that in the range that matters.** The reviewer computed it exactly: `D(R) = Σ_{d ≤ R, d squarefree} g(d)` with `g(2) = 1` and `g(p) = 2/(p − 2)` for odd `p`, for `z ≥ R`. The values below are reviewer-computed and rounded (the agent must recompute them in Step 1):

| k | D exact | clean bound | D / (kℓ)² |
|---:|---:|---:|---:|
| 8 | 24.8 | 10.9 | 0.81 |
| 12 | 45.6 | 21.9 | 0.66 |
| 16 | 72.3 | 36.7 | 0.59 |
| 20 | 104.8 | 55.4 | 0.55 |
| 22 | 123.3 | 66.2 | 0.53 |

The asymptotic coefficient, from the singular series, is about `0.4` against the proved `0.25` (reviewer's heuristic, to be checked, not assumed).

Where the loss comes from: the chain bounds `D ≥ Σ_{n ≤ R} sgH(n)` (with `sgH(p^j) = ν(p)^j`, `ν(2) = 1/2`, `ν(p) = 2/p`) and then replaces `sgH(n)` by `τ(n)/n` for odd `n`. That comparison is exact at primes, and lossy at prime powers (`sgH(p^j) = (2/p)^j` against `(j + 1)/p^j`). The local factor at `p = 3` is `Σ (2/3)^j = 3` against `Σ (j + 1)/3^j = 9/4`, a ratio of `4/3`. The factors at `p = 5, 7, …` lose less: `16/15`, `36/35`, …

**This is upper-bound work only.** Nothing here bears on whether there are infinitely many Sophie Germain primes, and nothing is to be described that way. Nothing is called new, novel or a discovery.

## Step 1. Numerical feasibility study (no Lean; own commit)

All scripts and outputs go in the repository (`scripts/`, `docs/`). Nothing goes to the system temp folder.

1. **Exact D.** Recompute the table above for k = 0…24 from the definition (a sieve of smallest prime factors up to `2^24` is enough). Confirm it against Lean's `truncatedSelbergDenominator` on small cases if you can, for example by `#eval`/`norm_num` for `R = 2^k`, `k ≤ 6`, and `x`, `z` large enough.
2. **Candidate lower bounds.** For each of the following multiplicative minorants `h` of `sgH` (all must satisfy `h(n) ≤ sgH(n)` for every `n`, and agree with the stated exact factors):
   - **A:** exact at `p = 2, 3`, and `τ(n)/n`-type `(j + 1)/p^j` for `p ≥ 5`;
   - **B:** exact at `p = 2, 3, 5`;
   - **C:** exact at `p = 2, 3, 5, 7`;
   compute `H_h(R) = Σ_{n ≤ R} h(n)` for `R = 2^k`, and propose a closed form of the shape `c₂ (kℓ)² + c₁ (kℓ) + c₀` aimed at **all** `k ≥ 0` (as in Brief 36). Report `c₂, c₁, c₀` per candidate.

   **A fitted form is not a proved bound.** Label every proposed closed form with its status, using exactly these three words, and never call a form "proved" in Step 1:
   - *numerical*: it holds for every tested `k = 0…24`;
   - *asymptotic*: its leading coefficient is compatible with the expected growth (state the expected coefficient and how you got it);
   - *proved*: an argument covers the whole required range. Nothing is "proved" until Step 2 discharges it.

   For each candidate also report the **minimum numerical margin** `min_{0 ≤ k ≤ 24} (H_h(2^k) − c₂(kℓ)² − c₁ kℓ − c₀)`, and the `k` where it is attained, so the reviewer can see whether the form is comfortably feasible or barely survives the finite scan.
3. **Cover optimiser.** Reuse the Brief 37 interval-cover computation (`fixedDyadicIntervalConstantClean`, with `D_k` replaced by each candidate's closed form). For each candidate, compute:
   - the best all-x constant (small-range counting bound below a cutover, fixed-k pieces, the large range), and the cover achieving it;
   - the best constant for `x ≥ 2^99`;
   - **constant attribution** for the worst piece of the cover: split its value into the main term `(bℓ)²/D_k`, the divisor-remainder term `(2^k)²(2kℓ+1)^5 (bℓ)²/2^a`, the height term `(2^k + 1)(bℓ)²/2^a`, and, for the small-range piece, the counting-bound contribution; also the loss from the rational bounds on `ℓ`. Report each as a number and as a share of the total, for the clean D and for each candidate. If a candidate improves `D` but barely moves the all-x constant, this shows where the remaining loss sits.
   Keep the `x/10 + 6` small-range bound and `log` rounding as in Brief 37. Use the same rational bounds on `ℓ` that Lean uses (`0.6931471803 ≤ ℓ ≤ 0.6931471808`).
4. **Error-term sensitivity (information only).** For the best candidate, also compute what the all-x constant would be if the error term `R²(2 log R + 1)^5` were replaced by `R²(2 log R + 1)^e` for `e = 4, 3, 2`. This is **not** to be formalised in this brief. It is for planning Brief 40.
5. Commit the scripts, the raw tables and a short note (`docs/sg_denominator_study.md`) with the closed forms, their status labels (numerical, asymptotic, proved), the minimum margins, the attribution tables and the covers.

**Checkpoint.** After Step 1, state the decision explicitly in the note and in the report:

- Pick the **simplest** candidate (fewest special primes) whose all-x constant is **at most 85**. Proceed to Step 2 with it. Do not pick a larger candidate merely because it gives a smaller number: the extra formalisation cost of the further special primes counts. The 85 is an engineering criterion, not a mathematical milestone; the deliverable is a sound explicit theorem.
- If no candidate reaches 85, stop after Step 1 and report. Do not start Step 2. The reviewer will decide.

## Step 2. The refined denominator bound (Lean; own commit per lemma)

Goal: a new theorem, alongside Brief 36's, of the form

```lean
theorem truncatedSelbergDenominator_ge_refined
    (x z k : ℕ) (hz : 2 ^ k ≤ z) :
    c₂ * (Real.log (2 ^ k : ℕ)) ^ 2 + c₁ * Real.log (2 ^ k : ℕ) + c₀ ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
```

with the `c_i` the explicit rationals chosen in Step 1. If the chosen shape cannot hold for all `k ≥ 0`, state exactly the restriction (for example `k ≥ k₀`), and make sure the covers in Step 3 only use it where it holds.

Guidance (the reviewer's route; deviate if you find a cleaner one, and say so):

- Start from the existing `sum_sgH_Icc_le_truncatedSelbergDenominator` (`D ≥ Σ_{n ≤ R} sgH(n)`), which is unchanged.
- Write `n = 2^a · 3^b · m` with `gcd(m, 6) = 1` (and `5^c`, `7^d` for the larger candidates). Then `sgH(n) = 2^{−a} (2/3)^b sgH(m)` exactly, by `sgH_isMultiplicative` and `sgH_prime_pow`, and `sgH(m) ≥ τ(m)/m` for `m` coprime to 2 by `card_divisors_div_le_sgH_of_odd`.
- Redo the discrete chain of Brief 36 (`DenominatorBounds.lean`: odd harmonic sum, telescoped weighted sum, odd divisor sum with a linear term, induction for D) for sums over `m` coprime to 6. The even-part induction of Brief 36 handles the factor at 2. The new part is the factor at 3. **Prefer discrete proofs, no integrals.**

  Two proof obligations that must be handled explicitly and not glossed:

  1. **The constrained convolution.** `Σ_{n ≤ R} h(n) = Σ_{a,b ≥ 0} 2^{−a} (2/3)^b · Σ_{m ≤ R/(2^a 3^b), gcd(m,6)=1} h'(m)`. The upper limit on `m` depends on `(a, b)`. Do **not** replace this by a product of unrestricted sums. Whatever argument you use (a weighted telescoping in the log of the remaining room, as in Brief 36, or an induction on the level) must carry the changing limit `R/(2^a 3^b)`. State in the docstring exactly how it does.
  2. **Two residue classes.** The integers coprime to 6 are `m ≡ 1, 5 (mod 6)`: they are not a single progression with constant step 2. Treat the two progressions separately, with a step-6 telescoping argument in each, and handle the endpoints (the largest `m ≡ 1` and `m ≡ 5` below the limit) explicitly. The step of Brief 36's `log_div_ge_telescope_step` (`a ↦ a + 2`, with `δ = log((a+2)/a) ≤ 2/a`) becomes `a ↦ a + 6`, with `δ ≤ 6/a`, and the density of each class is `1/6`, so check that the leading coefficient comes out as the Step 1 asymptotic predicts.
- Do not edit any Brief 34–38 lemma. New declarations only.

Every intermediate lemma should be a separate theorem with a stated purpose in its docstring.

## Step 3. Apply the refined bound (own commit per endpoint)

1. A fixed-interval lemma `piSG_le_of_fixed_dyadic_interval_refined` and constant `fixedDyadicIntervalConstantRefined k a b`, copied from the clean versions with `D_k` replaced by the refined form, and the rational-bound lemma `fixedConstantRefined_le_upper` (same structure as `fixedConstantClean_le_upper`).
2. New all-x endpoints, **new names** (the old ones stay as they are):
   - `piSG_le_C_of_two_le` for the constant `C` from Step 1 (a numeral; prove it with the cover from Step 1, plus the small-range bound);
   - if the cover from Step 1 allows it, one or two intermediate constants (for example the Step 1 constant rounded up to a round number) as separate theorems.
3. A new `x ≥ 2^99` endpoint with the constant from Step 1.
4. The `2^160`-and-above tail does **not** need to be re-proved with the refined D unless Step 1's cover needs it for the all-x constant. If it does, add a refined tail theorem and say so.

Each new declaration goes next to the old ones, with the old ones unchanged.

## Step 4. Closure, documentation, freeze (own commit each)

- **Closure.** Extend `scripts/sg_closure_check.lean` with the new all-x endpoints. The forbidden-name list from Brief 38 must still be absent from their proof-term closures. If any new endpoint touches a Brief 34 fallback name, name the exact path in the report.
- **Axioms.** `#print axioms` for every new declaration, added to `AxiomAudit.lean`.
- **Docs.** README: update the headline table with the new constants. Notebook: Brief 39 section (the Step 1 table, the new bound and where it comes from, the new constants), and extend the Brief 38 constants table with the new rows. Keep the all-range and threshold endpoints separated, as in Brief 38.
- **Fingerprint.** Add `FINGERPRINT_brief39.txt` and wire it into `check.sh`.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-38 stay identical; add brief-39.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a pushed tag. Small commits, each building green.
4. New declarations alongside old ones. Do not change the statement of any existing declaration.
5. No external code without a recorded licence check.
6. **Do not create files outside the repository, including in the system temp folder.** Write scratch files inside the repository under a gitignored path such as `lean/.lake/scratch`, or not at all.

## Out of scope

- Any change to the error term (`R²(2 log R + 1)^5`). Step 1 only measures it.
- Lower bounds of any kind, Bombieri–Vinogradov, Chen's theorem.
- The papers (`paper/`); any mathlib PR.
- Deleting or editing any earlier theorem or lemma.

## Audit

`#check` and `#print axioms` for every new endpoint; the closure result; fingerprints.

## Report

Step 0 with the two hashes. For Step 1: the table, the candidate closed forms, the cover constants and the decision. For each later step, its commit hash. For any stall, the exact remaining goal. The audit. The tag `brief-39` (created locally, not pushed).

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts, emails to authors, or other posting. Alby decides and posts.
