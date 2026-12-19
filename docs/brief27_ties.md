# Tie separation and the explicit extremal form

This note records precisely what Brief 27 proves about ties, and one correction
to the shape in which the faithful prime-prime extremal groups can be written.

## Proved separations

Three independent separation mechanisms are formalised.

1. **Three-adic separation from Sophie Germain pairs.**  If `ℓ ≥ 5` is a
   Sophie Germain prime, then `ℓ ≡ 2 (mod 3)`.  The reduced value of
   `(ℓ, 2ℓ + 1)` has 3-adic valuation exactly `-2`, while every family-A value
   has 3-adic valuation at least `-1`.  Hence
   `familyA_ne_sg_pair`: no family-A value equals a Sophie Germain pair value,
   with no hypothesis linking `ℓ` to `q`.

2. **Separation at prime divisors of `Φ₁₀(q)`.**  Prime divisors of a
   `Φ₆` value are either `3` or congruent to `1 mod 3`.  Therefore a prime
   `P ≡ 2 (mod 3)` dividing `Φ₁₀(q)` cannot occur in any family-B denominator.
   If moreover `P ∤ p - 1`, it survives in the reduced family-A denominator.
   This is `familyA_ne_familyB_of_phi10_prime` and applies to arbitrary
   family-B configurations, not only Sophie Germain pairs.

3. **Monotonicity inside families.**  Family-A values are strictly decreasing
   in their cyclic prime, Sophie Germain pair values are strictly decreasing
   in `ℓ`, and family-B values at fixed `ℓ` are strictly decreasing in their
   cyclic prime.  In particular distinct family-A primes never tie and distinct
   Sophie Germain pairs never tie.

Under `SGConditionStrict`, higher family-B progression indices are dominated by
the least Sophie Germain pair.  Combined with the three-adic separation, this
proves `unique_maximiser_of_sgConditionStrict`: exactly one numerical
configuration attains `c(q)`.

## Route-2 frequency

For the 78,496 primes `5 ≤ q < 1,000,000`, the route-2 condition at the best
family-A prime — a prime `P ≡ 2 (mod 3)` dividing `Φ₁₀(q)` but not dividing
`k(q)` — holds for 71,701 primes (about 91.34%).  It fails for 6,795 primes.
Failure means only that this valuation argument does not apply; it does not
exhibit a tie.  The factor `5` is a witness in 16,344 cases.  The data and
script are in `data/brief27_route2*.csv` and `scripts/brief27_route2.py`.

The fully general statement that no family-A value equals any family-B value
is not proved.  The missing cases are precisely those in which the
`Φ₁₀`-prime valuation criterion is unavailable or inconclusive.

## Correction to the cyclic-factor form

The requested literal form

```
(C_p ⋊ C_ℓ) × C_{q²} × C_m,     (m, p ℓ q) = 1
```

is not the correct general extremal shape.  The `q`-adic exponent of the group
order can exceed two.  For example, with `q = 11`, `ℓ = 23`, and `p = 47`, the
direct product of the faithful `(47, 23)` configuration with `C_{11³}` is in
the general-`q` scope.  In any decomposition containing a separate `C_{11²}`
factor, the remaining cyclic factor still has order divisible by `11`, so it
cannot be coprime to the displayed maximising group.

The proved theorem instead uses the equivalent correct form supplied by the
existing prime-prime classification,

```
(C_p ⋊ C_ℓ) × C_m,     (m, p ℓ) = 1,
```

and strengthens it arithmetically to `q² ∣ m`.  Thus all of the required
`q²`-part is recorded explicitly in the coprime-to-`pℓ` cyclic factor, while
higher powers of `q` are allowed.  This corrected form is what appears in
`IsPrimePrimeQExtremalAt`, `IsGeneralQExplicitExtremal`, and
`generalQ_sharp_explicit`.
