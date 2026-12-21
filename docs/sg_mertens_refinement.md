# Explicit Mertens refinement: design and technical record

**Brief 47. Design before Lean — this document was written before any formalization
(Workstream 1 checkpoint) and becomes the technical record as the brief proceeds.**

## 1. The exact target statement

### 1.1 The consumption site, quoted exactly

`BrunMainTerm.lean` consumes the prime-reciprocal input in exactly one place — the
transported wrapper:

```lean
theorem sum_primesLE_reciprocal_le {z : ℕ} (hz : 3 ≤ z) :
    ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p ≤ 8 * Real.log (Real.log z) + 20
```

which delegates to the existing input:

```lean
theorem primeReciprocalSum_le_eight_log_log_add_twenty {y : ℝ} (hy : 3 ≤ y) :
    primeReciprocalSum y ≤ 8 * log (log y) + 20
```

where `primeReciprocalSum x := ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p`.

The chain onward (verbatim from `neg_log_sgEulerProduct_le`): the per-prime comparison
`−log(1 − sgNu p) ≤ 2/p + 8/p² + log 3·[p = 3]` (input-independent, reusable as-is) sums
to `−log V(z) ≤ 2·Σ 1/p + 8·Σ 1/p² + log 3`, the quadratic tail bounded by
`Σ_{p} 1/p² ≤ 2` (`sum_primesLE_inv_sq_le_two`), and `2·(8·log log z + 20)` supplies the
exponent **16 = 2 × 8**. The dimension-2 coefficient is exactly the `2` in `2·Σ 1/p`;
the exponent in the final endpoint is twice the Mertens-input leading constant.

### 1.2 The target, exactly

A new theorem mirroring the consumption shape with leading constant exactly 1:

```lean
theorem sum_primesLE_reciprocal_le_log_log_add {z : ℕ} (hz : Z₀ ≤ z) :
    ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p ≤ Real.log (Real.log z) + C
```

with `Z₀` and `C` specific explicit numerals delivered by the chain (crude is fine —
the design below delivers `C < 4`, `Z₀` small; no optimization). The integration is a
substitution: `2·(log log z + C)` replaces `2·(8·log log z + 20)` in the new product
bound, giving exponent exactly 2. **The constant on the `log log` term must be exactly
1 — that is the entire point** (spec constraint); the design below achieves it because
the leading `log n` in step B and the telescoping `log log` in step E both enter with
coefficient exactly 1 by exact algebra, never by estimate.

## 2. The derivation chain, in full

All steps over natural numbers; no integrals, no little-o, no filters. The design was
cross-checked against the external reference (§4) and differs from it at exactly one
place, noted there.

**Step A — the exact swap identity.** For `n : ℕ`, `1 ≤ n`:

```
Σ_{k ∈ Icc 1 n} log k = Σ_{d ∈ Icc 1 n} Λ(d)·⌊n/d⌋
```

Proof: `log k = Σ_{d | k} Λ(d)` termwise (mathlib `ArithmeticFunction.vonMangoldt_sum`,
compilation-verified at the pin), sum over `k ≤ n`, swap the double sum over the divisibility
relation; the fiber count is `#{m ∈ Icc 1 n : d ∣ m} = ⌊n/d⌋` exactly (mathlib
`Nat.Ioc_filter_dvd_card_eq_div`, compilation-verified). Finite rearrangement, exact.

**Step B — `Σ (log p)/p ≤ log n + log 4`, leading constant exactly 1.** All terms of the
right-hand side of step A are nonnegative (Λ-values are nonnegative), so dropping all
composite `d` keeps the inequality:

```
Σ_{p ∈ primesLE n} (log p)·⌊n/p⌋ ≤ Σ_{k ∈ Icc 1 n} log k ≤ n·log n
```

(the second inequality is termwise `log k ≤ log n`). For the floor term,
`n/p < ⌊n/p⌋ + 1`, so `(log p)·(n/p) ≤ (log p)·⌊n/p⌋ + log p`; summing:

```
n·Σ_{p ∈ primesLE n} (log p)/p = Σ (log p)·(n/p) ≤ Σ (log p)·⌊n/p⌋ + Σ log p
   ≤ n·log n + θ(n)
```

with `θ(n) = Σ_{p ∈ primesLE n} log p` — exactly mathlib's `Chebyshev.theta` in its
`primesLE` spelling (`theta_eq_sum_primesLE_log`, compilation-verified). Dividing by `n`
and applying mathlib's explicit **`Chebyshev.theta_le_log4_mul_x : θ x ≤ log 4 · x`**
(compilation-verified at the pin):

```
Σ_{p ∈ primesLE n} (log p)/p ≤ log n + log 4         (B)
```

The leading constant is exactly 1 because `Σ log k ≤ n log n` is exact algebra — no
Chebyshev constant enters the leading term; `θ` appears only inside the additive error,
where `log 4` serves (any constant would — this is the spec's sanctioned decomposition,
verified correct on paper: the π-route is never used for the leading term).

**Step C — exact discrete Abel summation.** Write
`S(k) := Σ_{p ∈ primesLE k} (log p)/p` and `T(n) := Σ_{p ∈ primesLE n} 1/p`. For `k ≥ 2`,
`S(k) − S(k−1) = (log k)/k` if `k` is prime and `0` otherwise (the `primesLE` sums differ
exactly at `k`), hence `T(n) = Σ_{k ∈ Icc 2 n} (S(k) − S(k−1))/log k` — both sides pick
out exactly `1/k` at primes. Discrete partial summation (telescoping rearrangement,
mathlib has `Finset.sum_range_by_parts`/`sum_Ioc_by_parts` as a checkable model; the
exact instance may be proved directly):

```
T(n) = S(n)/log n + Σ_{k ∈ Icc 2 (n−1)} S(k)·(1/log k − 1/log(k+1))       (C)
```

valid for `n ≥ 2` (boundary uses `S(1) = 0` — no primes ≤ 1). Every coefficient
`1/log k − 1/log(k+1)` is positive, so step B applies termwise.

**Step D — substitution and exact telescoping of the error.** With `S(k) ≤ log k + log 4`:

```
T(n) ≤ 1 + (log 4)/log n + Σ_{k=2}^{n−1} log k·(1/log k − 1/log(k+1))
        + log 4·Σ_{k=2}^{n−1} (1/log k − 1/log(k+1))
```

The last sum telescopes exactly to `log 4·(1/log 2 − 1/log n)`. Combined with the boundary
term: `(log 4)/log n + log 4·(1/log 2 − 1/log n) = log 4/log 2 = 2` exactly
(`log 4 = 2 log 2`). So the entire error contribution of this step is the constant **2**.

**Step E — the main sum and the exact `log log` telescope.** The main-sum term rewrites
by exact algebra:

```
log k·(1/log k − 1/log(k+1)) = 1 − log k/log(k+1) = log(1 + 1/k)/log(k+1)
```

since `log(k+1) − log k = log(1+1/k)`. Now `log(1+x) ≤ x` (from mathlib
`Real.log_le_sub_one_of_pos` at `1+x`) and `log(k+1) ≥ log k` give
`log(1+1/k)/log(k+1) ≤ 1/(k·log k)`. The load-bearing comparison is fully discrete:

**Lemma E1.** For `k ≥ 3`: `1/(k·log k) ≤ log log k − log log(k−1)`.

Proof (exact algebra, no calculus): `log log k − log log(k−1) = log(log k / log(k−1))`.
The master inequality `log u ≥ 1 − 1/u` (itself `log(1/u) ≤ 1/u − 1` rearranged — from
`Real.log_le_sub_one_of_pos` at `1/u`) with `u = log k/log(k−1) > 1` gives
`log(log k/log(k−1)) ≥ 1 − log(k−1)/log k = log(1 + 1/(k−1))/log k`. The same master
inequality at `v = 1 + 1/(k−1) = k/(k−1)` gives `log(1+1/(k−1)) ≥ 1 − (k−1)/k = 1/k`.
Chain: `≥ (1/k)/log k = 1/(k·log k)`. ∎

Telescoping over `k ∈ Icc 3 (n−1)`:

```
Σ_{k=3}^{n−1} 1/(k·log k) ≤ log log(n−1) − log log 2 ≤ log log n − log log 2
```

(`log log` monotone; note `log log 2 < 0`, so `−log log 2` is a positive constant,
absorbed). The `k = 2` main term is the numeral `log(3/2)/log 3`, absorbed.

**Assembly.**

```
T(n) ≤ [S(n)/log n ≤ 1 + (log 4)/log n boundary, merged into step D's exact 2]
     ≤ log log n + (2 + 1 + log(3/2)/log 3 − log log 2)
```

i.e. `Σ_{p ∈ primesLE n} 1/p ≤ log log n + C` with
`C = 3 + log(3/2)/log 3 − log log 2 < 4` (numerically ≈ 3.74 — crude, unoptimized),
valid for `n ≥ 3` (`Z₀` small; the endpoint consumes it at astronomically large `z`).
**Leading constant exactly 1, by exact algebra at every step.**

## 3. The reuse audit — compilation-verified at the pin

| Need | Status |
|---|---|
| `ArithmeticFunction.vonMangoldt_sum : ∑ i ∈ n.divisors, Λ i = Real.log n` | **mathlib, verified** |
| `vonMangoldt_apply_prime`, nonnegativity, prime-power support | mathlib, in the same file |
| `Nat.Ioc_filter_dvd_card_eq_div : #{x ∈ Ioc 0 n | p ∣ x} = n / p` | **mathlib, verified** |
| `Chebyshev.theta` as `∑ p ∈ primesLE, log p` (`theta_eq_sum_primesLE_log`) | **mathlib, verified** |
| `Chebyshev.theta_le_log4_mul_x : θ x ≤ log 4 * x` | **mathlib, verified** — the project's `π ≤ 8x/log x` is not even needed |
| `Real.log_le_sub_one_of_pos` | **mathlib, verified** — the single master inequality behind every comparison |
| `Finset.sum_range_by_parts`, `sum_Ioc_by_parts` | mathlib present (models; exact instance may be direct) |
| `Nat.primesLE` = `primesBelow (n+1)` with `mem` API | mathlib, already used throughout Brief 45 |
| The divisor-relation fiber swap | not found as a named lemma; elementary fiberwise/sigma rearrangement, est. 40–80 lines |
| The per-prime quadratic comparison `neg_log_one_sub_sgNu_le`, `sum_primesLE_inv_sq_le_two` | **project, input-independent, reused verbatim** (WS3) |

## 4. The reference inspection (WS1 item 4)

The Brief-46 clone (still in gitignored scratch at `tmp/extern-audit/ils-jasondavies`,
at the audited commit — no re-clone needed since nothing about it changed; used
read-only) was inspected as a mathematical reference. What was learned, as mathematical
facts:

1. The external chain proves the von Mangoldt form first:
   `|Σ_{d≤x} Λ(d)/d − log x| ≤ log 4 + 4`, by exactly the swap of step A (their
   `sum_log_eq_sum_mangoldt`) and the floor comparison `x/d ≤ ⌊x/d⌋ + 1`, closing with
   mathlib's `Chebyshev.psi_le_const_mul_self` — confirming both the swap design and the
   explicit-constant availability in mathlib's Chebyshev file independently of this
   design's own verification.
2. They convert the Λ-form to the prime form afterward by bounding the prime-power tail
   `Σ_{p, j≥2} (log p)/p^j` — extra analysis this design **does not need**: dropping
   composite `d` in step B (all terms nonnegative) yields the prime form in one step,
   because only the upper-bound direction is required. This is the one design difference;
   it is a simplification, not a gap — the upper-bound-only requirement is exactly what
   the consumption site needs.
3. Their error constants come from the same Chebyshev-file inputs (`log 4 + 4` scale);
   this design's `log 4` error constant uses the sharpest convenient input
   (`theta_le_log4_mul_x`) and cruder assembly — consistent, unoptimized, sufficient.
4. `EulerMaclaurin`/`Architect` in the vendored closure support their *integral-based*
   partial summation; this design avoids integrals entirely (steps C–E are finite
   algebra), so none of that machinery is needed even as a reference.

Nothing was copied; the dependency is never imported, even experimentally. The
provenance and licensing facts of Brief 46 apply unchanged.

## 5. The fallback, stated in advance

If the explicit elementary chain stalls irrecoverably, the documented fallback is the
qualitative-PNT route (`Nat.isEquivalent_primeCounting` + Abel summation, non-effective
constants, existential-only witnesses) — weaker: it preserves the exponent recovery but
loses explicitness of `C`, `Z₀`. Taking the fallback is a reportable deviation, never
silent. **Status: not taken — the elementary chain as designed has no irrecoverable
step; every ingredient is compilation-verified present at the pin.**

## 6. The propagation plan (WS3/WS4 preview)

- New product bound: `−log V(z) ≤ 2·(log log z + C) + 16 + log 3` — exponent exactly 2 —
  reusing `neg_log_one_sub_sgNu_le` and `sum_primesLE_inv_sq_le_two` verbatim; the only
  changed input is the reciprocal-sum bound.
- Endpoint: the assembly, sieve level `z(x) = ⌊exp(log x/(320·log log x))⌋` and truncation
  structure kept **unchanged** (the new input is strictly stronger — constraints gain
  slack; every constant re-derived, none assumed). New theorem
  `sg_brun_lower_bound_exp_two`; Brief-45 statements untouched.
