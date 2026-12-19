# Math Atlas: Brief 32

**Brun–Titchmarsh from our sieve, and the full population of primes with a companion factor in (x^α, x^β]**

## A correction first (read before anything else)

The proposal behind this brief aimed at

#{n ≤ x : n prime, some prime ℓ ∈ (x^α, x^β] divides 2n + 1} ≪_{α,β} x/(log x)².

**That statement is false.** The proposed route was:

- (Brun–Titchmarsh) π(x; ℓ, a_ℓ) ≤ 2x/((ℓ − 1)·log(x/ℓ));
- (sum over ℓ) N ≪ (x/log x)·Σ_{x^α < ℓ ≤ x^β} 1/ℓ.

That route is correct. But the last sum is a constant, not O(1/log x). By
Mertens, Σ_{x^α < ℓ ≤ x^β} 1/ℓ = log(β/α) + o(1). So the route gives

**N_{α,β}(x) ≪_β (log(β/α) + 1)·x/log x,**

which is the true order. Reviewer data, with α = 1/4 and β = 1/2:

| x | N | N/(x/log x) | N/(x/log²x) |
|---|---|---|---|
| 10⁶ | 35,711 | 0.493 | 6.82 |
| 10⁷ | 310,595 | 0.501 | 8.07 |
| 10⁸ | 2,705,078 | 0.498 | 9.18 |

N/(x/log x) is flat; N/(x/log²x) grows like log x. About half of all primes n
have such a companion factor.

What drops the order to x/(log x)² is the **survivor condition** (2n + 1 also
free of small primes), as in Brief 31's Theorem 8. That is the real structural
point: requiring 2n + 1 to avoid small primes costs exactly one factor of
log x. In the same data, survivors at z = x^{0.1} give
#/(x/log²x) ≈ 3.4, 3.1, 3.5, which is flat.

So this brief proves the corrected full-population bound, and gets a reusable
Brun–Titchmarsh inequality on the way.

## The mathematics (reviewer's; re-derive, do not cite)

### Brun–Titchmarsh for a prime modulus, from our Selberg machinery

Mathlib at our commit has no Brun–Titchmarsh. Our sieve gives it. Fix an odd
prime ℓ and a residue a with ℓ ∤ a. Sieve the set
{n ≤ x : n ≡ a (mod ℓ)} by the primes p ≤ z with p ≠ ℓ. This is a
one-dimensional sieve with ν(p) = 1/p:

- **remainder** |rem d| ≤ 1 (CRT: one residue class modulo dℓ);
- **main term**: mass (x/ℓ + 1) and g(p) = 1/(p − 1). The denominator over
  squarefree d ≤ R with ℓ ∤ d satisfies
  D ≥ Σ_{n ≤ R, ℓ ∤ n} 1/n ≥ (1 − 1/ℓ)·log R − 1. This is the same rad-expansion
  trick as Brief 30's Lemma 5, now with h(p^k) = p^{−k}, so D ≥ Σ_{n ≤ R, ℓ∤n} 1/n;
- **error**: |λ²_d| ≤ 3^{ω(d)} and 3^{ω(d)} ≤ d^{log 3/log 2}, so the error
  sum is ≤ R^{2+2·1.59} ≤ R⁶ (any crude polynomial bound is fine).

Take R = ⌊(x/ℓ)^{1/7}⌋ (or a dyadic version) and z = R. Then:

**Brun–Titchmarsh (crude).** For ℓ an odd prime, ℓ ∤ a, and x/ℓ ≥ y₀:

π(x; ℓ, a) ≤ C·x/((ℓ − 1)·log(x/ℓ)),

with an explicit C (expect C ≈ 8 to 20). The sharp constant 2 is not needed and
not claimed.

### The full-population bound

For n prime with ℓ ∣ 2n + 1, n ≡ a_ℓ := (ℓ − 1)/2 (mod ℓ), and ℓ ∤ a_ℓ. So

N_{α,β}(x) ≤ Σ_{x^α < ℓ ≤ x^β, ℓ prime} π(x; ℓ, a_ℓ)
≤ (C/(1 − β))·(x/log x)·Σ_{x^α<ℓ≤x^β} 1/(ℓ − 1).

Using 1/(ℓ − 1) ≤ 2/ℓ and Brief 31's interval bound
Σ_{a<p≤b} 1/p ≤ 8·log(log b/log a) + 8/log a:

**N_{α,β}(x) ≤ K(β)·(log(β/α) + 1/(α log x))·x/log x**, with K(β) = 16C/(1 − β).

The x/ℓ ≥ y₀ condition holds since ℓ ≤ x^β ≤ x^{1/2}.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-30 stay identical; add brief-31.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.
5. No external code without a recorded licence check.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-31-scoring-results.md`;
- `paper/Sophie Germain primes and the arithmetic input.md` and `.docx`;
- `specs/math-atlas-brief-32.md`.

Freeze `FINGERPRINT_brief31.txt`.

## T1. Brun–Titchmarsh for prime moduli (`SophieGermain/BrunTitchmarsh.lean`)

Keep it generic, with nothing Sophie Germain-specific, so it can later be
offered to mathlib.

- `primesAPBoundingSieve x z ℓ a` (one-dimensional, ν(p) = 1/p for p ≠ ℓ),
  with `rem_abs_le_one`.
- `denominator_ge_log`: D ≥ (1 − 1/ℓ)·log R − 1 (or any explicit form).
- **`primeCounting_AP_le`**: ℓ odd prime, ℓ ∤ a, x/ℓ ≥ y₀ ⟹
  #{p ≤ x prime : p ≡ a (mod ℓ)} ≤ C·x/((ℓ − 1)·log(x/ℓ)), with C and y₀
  explicit.
- Stretch: general modulus q (squarefree or arbitrary) with φ(q). Do this only if
  it is a small extension.

## T2. The full-population bound (`SophieGermain/FullIntervalBound.lean`)

- `sgFactorIntervalCount x α β`: the number of primes n ≤ x such that some prime
  ℓ ∈ (x^α, x^β] divides 2n + 1. There is no survivor condition.
- **`sgFactorIntervalCount_le`**: for 0 < α < β ≤ 1/2 and x ≥ x₀,
  count ≤ K(β)·(log(β/α) + 1/(α·log x))·x/log x, with explicit K and x₀.
- **`sgFactorIntervalCount_isBigO`**: O_{α,β}(x/log x).
- A docstring and a doc note saying plainly that this is the true order. The
  x/(log x)² scale applies only to survivors (Brief 31), and a matching lower
  bound ≫ x/log x would need Bombieri–Vinogradov-type input, which is out of
  scope.

## T3. Comparing the two populations (data, no Lean)

For x = 10⁷, 10⁸, 10⁹ and (α, β) ∈ {(1/4, 1/2), (1/10, 1/2), (1/3, 1/2)}:

- N_{α,β}(x) and N/(x/log x);
- the number of those n that are survivors at z = x^{1/10} and z = x^{1/4};
- the survivor share and that share times log x (should be roughly constant);
- the breakdown by Ω(2n + 1) of all n counted in N (not only survivors).

## T4. Documentation

Update `docs/sophie_germain_notebook.md`:

- record the corrected statement and why the x/(log x)² version fails (the
  Mertens sum is a constant);
- place Brun–Titchmarsh in the "generic, mathlib-ready" list in
  `docs/mathlib_readiness.md`.

## Out of scope

- Lower bounds, Bombieri–Vinogradov, the sharp constant 2 in Brun–Titchmarsh.
- The papers; any mathlib PR.

## Audit

`#check` and `#print axioms` for every new endpoint; `#print sgFactorIntervalCount`;
fingerprints.

## Report

T0 to T4 status, constants (C, y₀, K, x₀), audit, commit hashes, tag `brief-32`.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
