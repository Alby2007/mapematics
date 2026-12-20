# Dependency audit: the all-range bound π_SG(x) ≤ 100·x/(log x)²

Reviewer audit, 2026-12-20, at tag `brief-37` (`c1446c7`). It was produced independently from a fresh clone, using a Lean metaprogram that walks the types and proof terms of every declaration reachable from the endpoint.

## Statement

```lean
theorem PsiQ2.piSG_le_100_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (piSG x : ℝ) ≤ 100 * (x : ℝ) / (Real.log x) ^ 2
```

The definitions it rests on are these (from `SophieGermain/Conjecture.lean`; despite the file name, nothing conjectural is used):

```lean
def IsSophieGermain (p : ℕ) : Prop := p.Prime ∧ (2 * p + 1).Prime
def piSG (x : ℕ) : ℕ := ((Finset.Icc 0 x).filter IsSophieGermain).card
```

`SGInfinite` is in the same file but is not in the closure.

## Closure

- **Project declarations:** 421 project declarations, in 15 files, all under `SophieGermain/`.
- **Nothing conditional or unfinished:** there are no declarations from `Conditional*` files, from `Blueprint.lean`, or from the group-theory part of the library.
- **Axioms:** `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
- **External:** 1491 mathlib/core constants, including 24 from `Mathlib.NumberTheory.SelbergSieve`. Mathlib's Selberg sieve framework is the only external sieve input.
- **Licensing:** one file in the closure, `SelbergOptimal.lean` (16 declarations), contains finite algebra adapted from an Apache-2.0 source. It is recorded in `THIRD_PARTY_NOTICES.md`, with an SPDX header.

| File | Declarations | Role |
|---|---:|---|
| DenominatorBounds | 123 | Steps 1–4 of Brief 36: odd harmonic sum, telescoped weighted sum, odd divisor sum with linear term, induction for D. Also Brief 34's fallback chain |
| DenominatorBound | 53 | rad-expansion: D(z, R) ≥ Σ_{n ≤ R} h(n); τ(n)/n ≤ h(n) for odd n |
| ThresholdBounds | 53 | general lemma; fixed-interval lemma; the 48 from 2^99 and 40 from 2^160 instances |
| SmallRange | 44 | residue-class counting bounds |
| SharpenedError | 30 | Σ 6^{ω(d)} ≤ y(log y + 1)⁵ via τ₆; λ² ≤ 3^ω |
| Hyperbola | 24 | Σ_{odd n ≤ R} τ(n)/n as a sum over odd pairs ab ≤ R |
| Sieve | 20 | the sieve setup: support n ≤ x, sifting n(2n + 1), main/error split |
| CRT | 17 | root counts modulo squarefree d via the Chinese remainder theorem |
| SelbergOptimal | 16 | optimal weights; main term = x/D; \|λ_d\| ≤ 1 |
| Remainder | 14 | remainder ≤ 2^{ω(d)} |
| AllX | 7 | the final case split |
| Admissibility | 7 | one bad residue mod 2, two mod each odd prime |
| OptimalBound | 5 | the parametric Λ² inequality (Proposition 4) |
| SharperUpperBound | 4 | Proposition 4 with the sharpened error |
| Conjecture | 4 | definitions only |

## The chain, in layers

1. **Definitions.** `IsSophieGermain`, `piSG`.
2. **Local data.** `Admissibility`, `CRT`, `Remainder`. The number of n ≤ x with d ∣ n(2n + 1) differs from x·ν(d) by at most 2^{ω(d)}, where ν(2) = 1/2 and ν(p) = 2/p.
3. **Selberg sieve.** `Sieve`, `SelbergOptimal`, `OptimalBound`, `SharpenedError`, `SharperUpperBound`. For all x, z and R = 2^k ≤ z: π_SG(x) ≤ z + 1 + x/D(z, R) + R²(2 log R + 1)⁵.
4. **Denominator.** `DenominatorBound`, `Hyperbola`, `DenominatorBounds`. For every k ≥ 0, D(z, 2^k) ≥ (log 2^k)²/4 + (log 2^k)/2 + 2/5 (`truncatedSelbergDenominator_ge_log_sq_div_four`). The proof is elementary: telescoping and an induction on k, with no integrals.
5. **Fixed-interval packaging.** `ThresholdBounds`. For fixed k and 2^a ≤ x < 2^b, π_SG(x)·(log x)²/x is at most the explicit constant (bℓ)²/D_k + ((2^k)²(2kℓ + 1)⁵ + 2^k + 1)(bℓ)²/2^a. Here ℓ = log 2 and D_k is the bound of layer 4. This needs only log x < bℓ and x ≥ 2^a; it uses no monotonicity in x. Each numerical instance is checked in Lean by `norm_num`, with rational bounds 0.6931471803 ≤ log 2 ≤ 0.6931471808 from mathlib's `Real.log_two_gt_d9` and `Real.log_two_lt_d9`.
6. **Large range.** `piSG_le_48_of_two_pow99_le`. It uses fixed intervals up to 2^160, then `piSG_le_40_of_two_pow160_le`. That result (Brief 35) rests on Brief 34's fallback D ≥ (log R)²/4 − log R for k ≥ 32, which is still in the closure. The 2^512 and 2^1024 instances are **not** in the closure.
7. **Small range.** `SmallRange`. π_SG(x) ≤ x/10 + 6 for every x. A Sophie Germain prime n > 5 has n ≡ 11, 23 or 29 (mod 30), since n ≡ 1 (mod 3) forces 3 ∣ 2n + 1, and n ≡ 2 (mod 5) forces 5 ∣ 2n + 1. With (log x)² ≤ x (`log_sq_le_self`), this gives the constant (44ℓ)²/10 + 6 ≈ 99.0 for 2 ≤ x < 2^44.
8. **Assembly.** `AllX`. Below 2^44: layer 7. Between 2^44 and 2^99: five fixed-k pieces, (k; a, b) = (9; 44, 49), (11; 49, 57), (13; 57, 70), (18; 70, 94) and (19; 94, 99), with worst value 96.5. From 2^99: layer 6 (48 ≤ 100).

## Observations

- No computation or data is used anywhere in the closure. The numerical inputs are finitely many rational inequalities checked by `norm_num`.
- Layer 6 still passes through Brief 34's weaker fallback bound, via the 2^160 instance. That brings in Brief 34's odd-sum bound for R ≥ 2^24 (which uses two integral comparisons, `integral_four_log_div_le_tail` and `integral_log_div_self`) and its 2^32 base step `sgHIccSum_two_pow32_base`. This is harmless, since all of it is proved. A clean-up could re-derive the 2^160 instance from the layer-4 bound, leaving one elementary route through the closure.
- The case split in `AllX` is exhaustive: x < 2^44, then the five half-open ranges, then x ≥ 2^99.
