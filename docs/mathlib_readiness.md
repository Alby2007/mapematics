# Sieve infrastructure: possible mathlib preparation notes

This note inventories which parts of the Sophie Germain sieve development are
already formulated generically, and which are intrinsically specific to this
repository.  It is only an assessment.  No mathlib pull request has been opened.

*Era note: written at Brief 43, this inventory covers the upper-bound sieve
infrastructure only. It predates the track-independent analytic development
of Briefs 50 onwards — the additive large sieve, Perron's lemma, Vaughan's
identity and the type-I/type-II estimates in `lean/PsiQ2/Analytic/` and
`SophieGermain/LowerBound/` — much of which is the most generic, least
project-specific material in the repository. Those modules are mapped in
`lean/PsiQ2/ARCHITECTURE.md`.*

## Generic, or nearly generic, material

### Truncated optimal Selberg weights

The following declarations in `SophieGermain/SelbergOptimal.lean` are
formulated over an arbitrary mathlib `BoundingSieve` and have no Sophie
Germain-specific mathematical content:

- `sum_moebius_eq_one`;
- `dvd_iff_div_dvd`;
- `sum_moebius_quotient_of_dvd`;
- `truncatedSelbergCarrier`;
- `truncatedSelbergDenominator_pos`;
- `truncatedSelbergOptimalLambda_eq_zero_of_not_mem`;
- `truncatedSelbergOptimalLambda_support`;
- `truncatedSelbergOptimalX_eq_sum_nu_mul_lambda`;
- `truncatedSelbergOptimalLambda_one`;
- `sum_nu_mul_truncatedSelbergOptimalLambda_eq_optimalX`;
- `mainSum_truncatedSelbergOptimalLambda`;
- `abs_truncatedSelbergOptimalLambda_le_one`.

These implement reverse-divisor Möbius inversion for the standard truncated
Selberg weights and prove normalization, support, the exact diagonalized main
term, and the pointwise coefficient bound.  This is the most plausible reusable
part of the development.

The file is Apache-2.0 because of its recorded upstream derivation, while the
rest of this repository is MIT.  Mathlib is also Apache-2.0, but any future
submission should still preserve the provenance and have the derivation
reviewed rather than silently treating the file as freshly written mathlib
code.

### Prime-modulus Brun--Titchmarsh from the one-dimensional Selberg sieve

`SophieGermain/BrunTitchmarsh.lean` and
`SophieGermain/BrunTitchmarshExplicit.lean` are generic in mathematical
content: they concern one-dimensional sieving of a residue class modulo an odd
prime `ℓ`, not the Sophie Germain companion equation.  Reusable endpoints and
infrastructure include:

- `primesAPBoundingSieve` and its multiplicative density `apNu`;
- `primesAPBoundingSieve_rem_abs_le_one`;
- `primeCountingAP_le_truncated_optimal_parametric`;
- `primesAP_errSum_truncatedOptimal_le_sixth_pow`;
- `truncatedSelbergDenominator_primesAP_ge_log`;
- `primeCountingAP_le` (implemented through the numerically explicit
  `primeCountingAP_le_twentySix`).

The final theorem is an explicit but deliberately crude Brun--Titchmarsh
inequality for prime moduli, with constant `26` once `x/ℓ ≥ 2^256`.  The sharp
constant `2` is not claimed.  A mathlib-quality version should separate the
general sieve API from the numerical packaging, sharpen or clearly label the
crude error exponent, and use mathlib-style modulus/residue-class abstractions.
Within this repository, however, the file has no Sophie Germain-specific input
and is one of the strongest candidates in the generic list.

### Generic finite coefficient and divisor bounds

Some declarations in `SophieGermain/OptimalBound.lean` are independent of the
Sophie Germain congruence data even though they are currently placed in that
file:

- `card_divisors_eq_two_pow_primeFactors_card_of_squarefree`;
- `abs_lambdaSquared_le_card_divisors_sq`;
- `abs_lambdaSquared_le_four_pow_primeFactors_card_of_squarefree`;
- `lambdaSquared_eq_zero_of_sq_lt`;
- `two_pow_primeFactors_card_le_self`;
- `eight_pow_primeFactors_card_le_cube`;
- `sum_eight_pow_primeFactors_card_le_cutoff_pow_eight`.

The Λ² coefficient estimates are reusable upper-sieve bookkeeping.  The final
crude cutoff estimate is intentionally lossy and may be better suited as a
project-level proof step than as mathlib API.

### Elementary divisor-sum and harmonic estimates

`SophieGermain/DenominatorBound.lean` contains several finite estimates whose
statements are not conceptually specific to Sophie Germain primes:

- multiplicativity of finite prime-power geometric sums;
- finite radical/power-block decomposition of initial intervals;
- the divisor-sum identity underlying
  `sum_divisorsAntidiagonal_inv_mul_eq_card_div`;
- comparison of odd divisor sums with squares of odd harmonic sums;
- `harmonic_real_eq_sum_range` and the elementary logarithmic lower bound for
  odd harmonic sums.

At present these declarations use `sg`-prefixed names and in some places are
specialized to the Sophie Germain local density.  A mathlib version should be
reorganized into smaller files and phrased in terms of arithmetic-function or
finite-sum abstractions already present in mathlib.

### Sharpened divisor and hyperbola estimates

`SophieGermain/SharpenedError.lean` now contains generic finite divisor-sum
material, especially the elementary bound

```text
Σ_{d≤y} τ₆(d) ≤ y(1+log y)^5
```

and its consequence for squarefree `6^{ω(d)}` sums.  The finite ordered
factorization bookkeeping is project-shaped at present, but the divisor-sum
estimate itself is generic.

`SophieGermain/Hyperbola.lean` also contains generic finite hyperbola and
harmonic-sum arguments, including the weighted odd divisor identity and the
`(log R)^2/8+O(log R)` lower estimate for odd `τ(n)/n`.  These need
reorganization and de-`sg` naming before they could be considered mathlib API.

### Dyadic denominator recurrence

`SophieGermain/DenominatorBounds.lean` adds generic finite harmonic and
hyperbola bookkeeping behind the sharp odd divisor lower bound

```text
Σ_{odd n≤R} τ(n)/n ≥ (log R)^2/8      for R ≥ 2^24,
```

and a completely multiplicative dyadic recurrence for the even part of the
rad-expansion weight.  Brief 36 strengthens this material in three potentially
reusable ways:

- a uniform odd harmonic lower bound with constant `1-(log 3)/2`, valid for
  every positive cutoff;
- a discrete two-step telescoping estimate for the weighted sum
  `Σ_{odd a≤R} log(R/a)/a`, using `F(a)=¼(max(log(R/a),0))²` rather than a
  sum-integral comparison;
- the exact odd-hyperbola row rearrangement and the resulting bound
  `Σ_{odd n≤R} τ(n)/n ≥ (log R)^2/8+(9/20)log R+7/20`, also valid for every
  positive cutoff.

The recurrence method and these finite-sum comparison arguments are generic,
though the present statements still use project-level `sg` names and explicit
dyadic constants.  The free-exponent error kernel and the clean fixed-interval
packaging in `SophieGermain/ThresholdBounds.lean` are project-specific
numerical packaging rather than mathlib-ready API.

### Refined denominator, remainder, and family material (Briefs 39–42)

`SophieGermain/DenominatorRefined.lean` keeps the exact local factors of the
Selberg weight at the primes 2 and 3 instead of the lossy `τ(n)/n` comparison.
The reusable parts are the finite strip bookkeeping: convolution of a
completely multiplicative weight against an arithmetic-progression sum,
decimal-certified monotonicity of the resulting logarithmic forms, and the
coprime-to-6 divisor lower bound
`cop6TauSum_ge_log_sq_div_eighteen_add_linear` with a positive linear
coefficient.  The constants are project-specific, but the strip decomposition
itself is generic finite arithmetic-function manipulation.

`SophieGermain/SharpenedErrorRefined.lean` contains the discrete
weighted-harmonic telescoping induction behind

```text
Σ_{d ≤ y, squarefree} 6^{ω(d)} ≤ y·Q₆(log y)      for every y ≥ 1,
```

with `Q₆(x) = x⁵/120 + 5x⁴/24 + 5x³/3 + 5x² + 5x + 1`.  The induction on the
number of convolution factors, the transport lemmas
(`transport_two`, `transport_three`, `transport_four`), and the telescoping
estimates `sum_Icc_two_diff_telescope` and `weightedHarmonic_le` are generic
finite-sum arguments with no sieve content; the final squarefree application
is project-shaped only through the local factor `6^{ω(d)}`.  Unlike the crude
`y(1 + log y)⁵` form, the refined bound restores the `1/5!` of the
convolution counting, so even the shape of the statement may be of interest.

`SophieGermain/FamilyBound.lean` records the radical-cost-free stripping
argument: for `n = 2^a 3^b m` with `gcd(m, 6) = 1`,
`rad(n) ≤ 2^[a≥1] 3^[b≥1] m`, so the powers of a fixed finite set of primes
cost nothing in a radical-restricted sum.  The injectivity of the packing
`(a, b, m) ↦ 2^a 3^b m`, the exact factored family sum, and the
monotone-convergence passage from a finite power cutoff to the full geometric
coefficients are generic multiplicative-number-theory bookkeeping.  Nothing
in the argument is specific to the Sophie Germain density; only the weight
`sgH` and the final constants are.

`SophieGermain/FamilyClosedForm.lean`, the `RefinedInterval*`/`RefinedTail*`
packaging, and the `AllX*` endpoint files are project-specific numerical
packaging in the same sense as `ThresholdBounds.lean`: fixed dyadic covers,
decimal-certified constants, and integer endpoint numerals rather than
reusable API.

### Finite inverse-square bounds

`SophieGermain/Reciprocals.lean` proves:

- `sum_inv_succ_sq_le_two_sub_inv`;
- `sum_inv_succ_sq_le_two`.

These are completely generic.  Before offering them anywhere, one should check
whether mathlib's existing `pseries` or harmonic-number API already provides a
sharper or more general finite estimate.  They may be unnecessary as separate
API if the intended summability result can be obtained from existing series
tests.

## Material that is project-specific

The following are important mathematically but are not generic sieve
infrastructure in their current form:

- `sgH`, `sgRadPowerSum`, `sgNu`, `selbergTerms` specializations and the
  Sophie Germain local root counts;
- all CRT and remainder estimates for the congruence `d ∣ n(2n+1)`;
- `sgBoundingSieve` and its instantiated density;
- the explicit constants `64`, `121`, `8000`, `20000`, and the dyadic
  ninth-root cutoff in `UpperBound.lean`;
- the explicit constant `40`, the threshold `2^8192`, and the fixed dyadic
  exponent `48/100` in `SharperUpperBound.lean`;
- `piSG_le`, `piSG_isBigO`, `piSG_isLittleO_primeCounting`, and
  `summable_inv_sophieGermain`.

The last group are legitimate number-theoretic theorems, but a mathlib-quality
version would need a substantially cleaner API and proof presentation than the
explicit project-level constants used here.

## Clean-up required before any mathlib submission

1. Replace the broad `Mathlib.Tactic` import in project files with the exact
   imports needed by each declaration.
2. Split the development into small files: optimal-weight inversion,
   coefficient estimates, radical divisor sums, harmonic estimates, and the
   Sophie Germain application.
3. Remove project-specific `sg` prefixes from declarations generalized over an
   arithmetic function or a `BoundingSieve`.
4. Check for duplication with mathlib's existing radical, squarefree kernel,
   divisor-count, harmonic-number, and `pseries` APIs; reuse those APIs rather
   than introducing parallel definitions.
5. Replace deliberately crude estimates by sharper standard lemmas where those
   already exist, or keep them private as proof-specific comparisons.
6. Add module documentation, precise sectioning, and mathlib-style naming.
7. Re-run the axiom and proof-artifact audit after refactoring.
8. Review the Apache-2.0 provenance of the optimal-weight inversion file and
   preserve all required attribution.

No action beyond recording this assessment has been taken.
