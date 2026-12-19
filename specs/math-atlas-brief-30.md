# Math Atlas: Brief 30

**Finish the sieve: π_SG(x) = O(x/(log x)²) and convergence of Σ 1/p over Sophie Germain primes**

## Objective

Brief 29 proved the explicit finite inequality

π_SG(x) ≤ z + 1 + x/D(z, R) + R⁸  (`piSG_le_truncated_optimal_crude_error`),

where D(z, R) = `truncatedSelbergDenominator (sgBoundingSieve x z) R`
= Σ g(d) over d ∣ primorial z with d ≤ R, and g = `selbergTerms`. Here
g(2) = 1 and g(p) = 2/(p − 2) for odd p. This brief closes the chain:

1. D(z, R) ≥ c·(log R)² for z ≥ R;
2. π_SG(x) ≤ C·x/(log x)² for all large x;
3. Σ 1/p over Sophie Germain primes converges.

All three are classical (Brun, Selberg). The point is a complete, unconditional
formal proof. First, fix the licence issue from Brief 29.

## The mathematics (reviewer's; re-derive, do not cite)

**No Mertens estimate is needed.** Let ν be the sieve density, with ν(2) = 1/2
and ν(p) = 2/p. Let h be multiplicative with h(p^k) = ν(p)^k.

1. **Reduce to squarefree d ≤ R.** If z ≥ R, every squarefree d ≤ R divides
   primorial z, so D(z, R) = Σ_{d ≤ R, d squarefree} g(d).
2. **Expand g.** g(p) = ν(p)/(1 − ν(p)) = Σ_{k≥1} ν(p)^k, so for squarefree d,
   g(d) = Σ_{n : rad n = d} h(n) ≥ Σ_{n ≤ R, rad n = d} h(n). A truncated
   finite geometric sum is enough. Summing over d ≤ R, and using that every
   n ≤ R has rad n ≤ R:
   **D(z, R) ≥ Σ_{n ≤ R} h(n).**
3. **Odd n.** For odd n, h(n) = 2^{Ω(n)}/n ≥ τ(n)/n, where τ is the number of
   divisors (2^{Ω(n)} ≥ τ(n)). Drop the even n.
4. **Divisor-sum trick.** Σ_{odd n ≤ R} τ(n)/n = Σ_{a, b odd, ab ≤ R} 1/(ab)
   ≥ (Σ_{odd a ≤ √R} 1/a)².
5. **Odd harmonic sum.** Σ_{odd a ≤ y} 1/a ≥ ½·Σ_{j ≤ y/2} 1/j ≥ ½·log(y/2).
   Use mathlib's harmonic or log bounds.

So **D(z, R) ≥ ¼·(log(√R/2))²** for z ≥ R ≥ 16, about (log R)²/16. Any
explicit constant is fine.

**Packaging.** Take R = z = ⌊x^{1/9}⌋. Then R⁸ ≤ x^{8/9}, z ≤ x^{1/9}, and
x/D ≤ 16·81·x/(log x)²·(1 + o(1)). So π_SG(x) ≤ C·x/(log x)² for x ≥ x₀, with
explicit C and x₀ (C = 2000 is comfortable; state what you prove).

**Summability.** Use dyadic blocks: the Sophie Germain primes in (2^k, 2^{k+1}]
contribute at most π_SG(2^{k+1})/2^k ≤ 2C/((k + 1)·log 2)², which is summable in
k. Alternatively, partial summation or mathlib's Cauchy condensation. Then
`Summable (fun p : {p // IsSophieGermain p} => (1:ℝ)/p)`.

## Constraints (unchanged, plus one)

1. Fingerprint baselines brief-21 to brief-28 stay identical; add
   `FINGERPRINT_brief29.txt` at tag `brief-29`.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.
5. **New standing rule: no external code without a recorded licence check.** If
   you adapt any code from outside this repository or mathlib, the report must
   name the source (URL and commit), its licence, and how the licence's
   conditions were met. Prefer writing from scratch.

## T0. Housekeeping and licence compliance (own commits)

1. Commit unchanged:
   - `review/independent_scoring/brief-29-scoring-results.md`;
   - `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
   - `specs/math-atlas-brief-30.md`.
2. **Licence.** `SophieGermain/SelbergOptimal.lean` says its finite algebra is
   adapted from an Apache-2.0 file in `Goldbach-Proofs/goldbach-proofs`, while
   this repository is MIT. Do one of:
   - **(a) Comply.** Fetch the upstream repository and confirm its LICENSE (and
     any NOTICE file). Add `LICENSES/Apache-2.0.txt` with the full licence text
     and a `THIRD_PARTY_NOTICES.md` recording: upstream URL, path, the upstream
     commit the code came from, the licence, and any upstream NOTICE content
     verbatim. Put an SPDX line (`-- SPDX-License-Identifier: Apache-2.0`) and a
     short "Modified for PsiQ2 in 2026: <what changed>" note at the top of the
     file. Add one line to the README saying that this file is Apache-2.0 and
     the rest is MIT.
   - **(b) Rewrite.** Rewrite the file's algebra from scratch, from the
     mathematics (reverse-divisor Möbius inversion for Selberg's optimal
     weights), without consulting the upstream file. Keep every public
     statement's name and type identical (the fingerprint must still pass), and
     record in the report that it was rewritten.

   If the upstream licence cannot be confirmed, choose (b). Report which option
   you took.

## T1. The denominator lower bound (`SophieGermain/DenominatorBound.lean`)

- `truncatedSelbergDenominator_eq_sum_squarefree` (step 1, for R ≤ z).
- `selbergTerms_ge_sum_rad` (step 2; finite truncation is fine).
- `sum_h_ge_sum_tau_div_odd` (step 3) and `sum_tau_div_odd_ge_sq` (step 4).
- `sum_inv_odd_ge_half_log` (step 5).
- **`truncatedSelbergDenominator_ge_log_sq`**: for R ≤ z and R ≥ R₀,
  `D(z, R) ≥ (Real.log R)^2 / K` with explicit K and R₀.

## T2. The counting bound (`SophieGermain/UpperBound.lean`)

- **`piSG_le`**: `∃ C x₀, ∀ x ≥ x₀, (piSG x : ℝ) ≤ C * x / (Real.log x)^2`,
  with C and x₀ explicit in the proof.
- `piSG_isBigO : (fun x => (piSG x : ℝ)) =O[atTop] (fun x => x / (Real.log x)^2)`.
- `piSG_isLittleO_primeCounting`, with π(x) from mathlib's Chebyshev lower
  bound: Sophie Germain primes have density zero among the primes.

## T3. Brun-type convergence (`SophieGermain/Reciprocals.lean`)

- **`summable_inv_sophieGermain`**:
  `Summable (fun p : {p // IsSophieGermain p} => (1:ℝ)/p)`.
- Optionally, the same for the companion primes 2p + 1 (immediate).

## T4. Documentation

- Update `docs/sophie_germain_notebook.md`: mark M1 as not needed (the S(D)
  bound avoids Mertens), and mark M5 and M6 as done if they land.
- A short `docs/mathlib_readiness.md` listing which declarations are generic
  sieve infrastructure, with no Sophie Germain or project-specific content, and
  so could later be offered to mathlib, and what clean-up that would need. Do not
  open any PR.

## Audit

`#check` and `#print axioms` for `truncatedSelbergDenominator_ge_log_sq`,
`piSG_le`, `piSG_isBigO`, `piSG_isLittleO_primeCounting`,
`summable_inv_sophieGermain`; fingerprints for all baselines; the licence option
taken, with file paths.

## Out of scope

- Lower bounds for π_SG, Chen-type results, Bombieri–Vinogradov.
- The papers (the reviewer updates them); any mathlib PR.

## Report

T0 to T4 status, the explicit constants (K, R₀, C, x₀), audit output, commit
hashes, tag `brief-30` on the final pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
