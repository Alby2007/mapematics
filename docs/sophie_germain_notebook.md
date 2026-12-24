# Sophie Germain notebook

This notebook is the reading guide for the Sophie Germain track in
`lean/PsiQ2/SophieGermain/`.  It separates four kinds of statement:

1. **unconditional (Lean)** — proved with no Sophie Germain hypothesis;
2. **conditional (Lean)** — a proved implication whose arithmetic hypothesis is
   named explicitly;
3. **heuristic** — a standard conjectural prediction, not a Lean hypothesis
   unless explicitly named;
4. **computational** — finite data only.

No statement here is evidence for a lower bound on Sophie Germain primes unless
it is explicitly identified as such.

## 1. The basic statements

For a natural number `p`,

```lean
IsSophieGermain p := p.Prime ∧ (2 * p + 1).Prime
```

and

```lean
SGInfinite := {p : ℕ | IsSophieGermain p}.Infinite
piSG x := #{p ≤ x | IsSophieGermain p}
```

`SGInfinite` is open.  It is only a definition in the repository.  Nothing in
the track proves it, assumes it silently, or treats numerical evidence as a
proof.

The elementary unconditional facts are `piSG_mono` and
`exists_sophieGermain_gt_le_of_piSG_lt`: if the counting function increases
strictly between two endpoints, the increase is witnessed by a Sophie Germain
prime in the intervening interval.

## 2. Exact connections with the group-theoretic input

### Conditional Lean statements

The older group-theoretic numerical predicate `NT q` has an interval clause
asking for a Sophie Germain prime in `(q, 2q)`.  The following implications are
proved in Lean:

- `sgInfinite_of_forall_NT`: if `NT q` holds for every prime `q ≥ 5`, then
  `SGInfinite`;
- `sg_interval_of_NT_of_three_dvd_two_mul_add_one`: if `NT q` holds,
  `3 ∣ 2q + 1`, and `4q + 1` is composite, then the interval clause of `NT q`
  must be the surviving alternative;
- `sgInfinite_of_NT_infinitely_often_mod_three_mul`: if `NT` holds infinitely
  often on primes in a residue class modulo `3r` whose representative `a`
  satisfies `3 ∣ 2a + 1` and `r ∣ 4a + 1`, then `SGInfinite`;
- `sgInfinite_of_NT_infinitely_often_mod_fifteen`, the special class
  `q ≡ 1 (mod 15)`;
- `sgInfinite_of_NT_infinitely_often_in_class`, the same weakening stated
  directly using the two killing conditions.

The congruence transport lemmas behind these statements are unconditional Lean
theorems.  The infinitude conclusions are conditional because their input
hypotheses are unproved.

It is important that infinitely many arbitrary instances of `NT` are not enough
for this argument.  If the surviving alternative is always one of the explicit
small-progression clauses, no Sophie Germain prime is produced.  The congruence
conditions are there precisely to kill those alternatives infinitely often.

### The dyadic density hypothesis

`SophieGermain/ConditionalDensity.lean` defines

```lean
SGDyadic : Prop :=
  ∃ c > 0, ∀ᶠ x in atTop,
    c * x / (log x)^2 ≤ piSG (2x) - piSG x
```

with real coercions suppressed in this display.  This is an unproved hypothesis,
not a theorem.  The file proves:

- `eventually_sg_interval_of_sgDyadic`: `SGDyadic` implies that eventually
  every interval `(q, 2q)` contains a Sophie Germain prime;
- `eventually_NT_of_sgDyadic`: consequently `SGDyadic` implies eventual `NT q`.

Thus the interval form of `NT` is pinned between two Sophie Germain statements:
positive dyadic density implies it, while sufficiently frequent surviving `NT`
instances imply infinitude.  The Hardy–Littlewood asymptotic described below
would imply `SGDyadic`, but that asymptotic is not a Lean hypothesis in the
repository.

### Group theory after Brief 28

Since Brief 28, the principal unconditional finite-range and conditional
general sharp theorems use the index condition `IC`, not `NT`.  Therefore the
main group-theoretic theorem no longer depends on Sophie Germain primes.  The
Sophie Germain connection remains relevant to the finer `NT` route and to the
older explicit Sophie Germain cases.

The long-standing Lean endpoints `sophieGermain_sharp` and
`sophieGermain_attained` are conditional in the following precise sense: they
take primality of both `q` and `2q+1` as hypotheses and prove the corresponding
sharp group-theoretic statement for that prime.  They do not assert that such
primes occur infinitely often.

## 3. Local admissibility and the singular series

`SophieGermain/Admissibility.lean` proves, unconditionally:

- modulo `2`, exactly one residue class of `n` makes `n(2n+1)` divisible by the
  modulus;
- modulo an odd prime `r`, exactly two classes do so, represented in `ZMod r`
  by `0` and `-(2 : ZMod r)⁻¹`;
- consequently every prime modulus has an admissible residue class:
  `exists_admissible_residue_mod_prime`;
- the local density is
  `sgLocalDensity 2 = 1/2` and `sgLocalDensity r = 2/r` for an odd prime `r`;
- the correction factors over odd primes are multipliable, and the singular
  product

  \[
  \prod_{r>2}\left(1-\frac1{(r-1)^2}\right)
  \]

  is positive (`sgSingularProduct_pos`).

Numerically the displayed product is approximately `0.6601618158`, so the usual
Sophie Germain constant is

\[
C_{\mathrm{SG}}=2\prod_{r>2}\left(1-\frac1{(r-1)^2}\right)
  \approx 1.3203236317.
\]

The numerical value is documentation only; the Lean theorem is positivity, not
the decimal approximation.

## 4. The completed unconditional sieve track

`SophieGermain/Sieve.lean` instantiates mathlib's Selberg sieve for the
sequence weighted by `1`, sifting the congruences `p ∣ n(2n+1)`.  It records:

- the support cardinality;
- `coprime_primorial_sgMap_of_sophieGermain`: a Sophie Germain prime larger
  than the sieve height survives every prime in the sieve modulus;
- the counting comparison

  ```lean
  piSG x ≤ z + 1 + (sgBoundingSieve x z).siftedSum
  ```

  (`piSG_le_add_one_add_siftedSum`);
- the instantiated Λ² inequality

  ```lean
  piSG x ≤ z + 1 +
    totalMass · mainSum(λ² w) + errSum(λ² w)
  ```

  (`piSG_le_lambdaSquared_main_err`).

`SophieGermain/CRT.lean` proves the squarefree Chinese remainder root count
for `n(2n+1)`: the number of roots modulo a squarefree `d` is the product of
the numbers of roots modulo the prime factors of `d`
(`natCard_sgZModRoots_eq_prod_rootCount_of_squarefree`).  It follows that each
prime modulus has one root at `2` and two at odd primes, and that the product
over the prime factors of `d` is at most `2^ω(d)`.

`SophieGermain/Remainder.lean` turns those local counts into exact congruence
remainder bounds.  Its central pointwise estimate is

```lean
|(sgBoundingSieve x z).rem d| ≤ 2^(d.primeFactors.card)
```

for `d ∣ primorial z`
(`sgBoundingSieve_rem_abs_le_two_pow_primeFactors_card`).  No analytic input is
used: the congruence classes modulo `d` are counted exactly, and each residue
class in an interval differs from its mean density by at most one point.

`SophieGermain/SelbergOptimal.lean` contains the finite reverse-divisor
Möbius-inversion algebra for truncated optimal Selberg weights.  For cutoff
`R`, the resulting weights are normalized, supported on divisors at most `R`,
bounded absolutely by `1`, and satisfy the exact finite main-term identity

```lean
mainSum(Λ² λ_R) = 1 / truncatedSelbergDenominator S R
```

(`mainSum_truncatedSelbergOptimalLambda` and
`abs_truncatedSelbergOptimalLambda_le_one`).

`SophieGermain/OptimalBound.lean` assembles this with the remainder estimate.
The Λ² coefficients are bounded pointwise by `4^ω(d)`, the error sum by the
corresponding finite `8^ω(d)` sum, and that finite sum crudely by `R^8`.  The
assembled unconditional parametric bound is

```lean
piSG x ≤ z + 1 +
  x / truncatedSelbergDenominator (sgBoundingSieve x z) R + R^8
```

(`piSG_le_truncated_optimal_crude_error`).

`SophieGermain/DenominatorBound.lean` supplies the missing lower bound for the
main-term denominator.  The argument is elementary and uses no Mertens
estimate.  For squarefree input the Selberg factor is expanded as a finite
geometric series, radical divisors are discarded, the odd part is bounded by
the divisor function, and the odd divisor sum is bounded below by the square
of an odd harmonic sum.  The endpoint is

```lean
(Real.log R)^2 / 64 ≤
  truncatedSelbergDenominator (sgBoundingSieve x z) R
```

whenever `R ≤ z` and `256 ≤ R`
(`truncatedSelbergDenominator_ge_log_sq`).  The constants are permissive, but
they are explicit and unconditional.

`SophieGermain/UpperBound.lean` chooses a dyadic ninth-root cutoff

```lean
sgNinthDyadic x = 2^(Nat.log 2 x / 9)
```

and takes `R = z = sgNinthDyadic x`.  Then `R^8` and `z` are negligible
compared with `x/(log x)^2` for large `x`; the elementary power comparison is
carried out with completely explicit constants.  The resulting endpoint is

```lean
piSG x ≤ 8000 · x / (log x)^2
```

for every `x ≥ 2^99`
(`piSG_le_8000_of_two_pow99_le`).  The internally assembled numerical total is
slightly smaller and is padded to `8000`.  The requested existential form is
`piSG_le`; the asymptotic form is `piSG_isBigO`.  Using mathlib's Chebyshev
lower bound for the ordinary prime-counting function,
`piSG_isLittleO_primeCounting` proves that Sophie Germain primes have density
zero among the primes.  This ninth-root argument is retained as the first
completed unconditional package; Brief 33's fixed dyadic exponent `48/100`
sharpening is described in Section 8.

`SophieGermain/Reciprocals.lean` first strengthens the explicit estimate to a
uniform but numerically weaker form,

```lean
piSG x ≤ 20000 · x / (log x)^2
```

for `x ≥ 2`.  The extra factor absorbs all small values of `x`; its purpose is
to make every dyadic block uniform.  In the dyadic block
`2^k ≤ p < 2^(k+1)`, each reciprocal is at most `2^(-k)`, while the number of
Sophie Germain primes is controlled by the uniform upper bound at
`2^(k+1)`.  Thus the block contribution is bounded by a constant times
`(k+1)^(-2)`.  Finite inverse-square sums are bounded by `2`, so every finite
sum of Sophie Germain reciprocals is uniformly bounded.  The endpoint is

```lean
summable_inv_sophieGermain :
  Summable (fun p : {p // IsSophieGermain p} => (1 : ℝ) / p)
```

`SophieGermain/Mertens.lean` still contains the exact Abel-summation identity

```lean
primeReciprocalSum x =
  π⌊x⌋/x + ∫₂ˣ π⌊t⌋/t² dt
```

(`primeReciprocalSum_eq_pi_div_add_integral`).  It is unconditional, but it is
not needed for the completed upper-bound chain: the denominator lower bound
uses elementary divisor and harmonic sums instead of Mertens estimates.

Accordingly, of the suggested milestones:

- **M1:** not needed for the completed chain — the exact partial-summation
  identity is present, but Mertens estimates are bypassed;
- **M2:** landed — the polynomial sieve is set up in mathlib's framework, with
  exact CRT root counts and congruence remainder control;
- **M3:** landed — the exact finite optimal-weight main-term identity and the
  truncated-denominator lower bound are proved;
- **M4:** landed — the pointwise remainder, finite error-sum bound, and
  explicit cutoff choice are proved;
- **M5:** landed — `piSG_le`, `piSG_le_8000_of_two_pow99_le`, and
  `piSG_isBigO`;
- **M6:** landed — `summable_inv_sophieGermain`.

## 4A. Structural information about sieve survivors

Brief 31 adds structure beyond the total survivor count.  The progression
sieve in `SophieGermain/SieveAP.lean` counts prime inputs `n` in the residue
class modulo a large prime `ℓ` determined by `ℓ ∣ 2n+1`.  Its principal finite
inequality is

```lean
piSGAP x z ℓ ≤ z + 1 + (x/ℓ + 1)/D(z,R) + R^8
```

for prime `ℓ > z`, with the same Selberg denominator as in the original sieve.
`SophieGermain/MertensUpper.lean` supplies the explicit upper prime-reciprocal
bounds

```lean
Σ_{p≤y} 1/p ≤ 8 log log y + 20        (y ≥ 3)
Σ_{a<p≤b} 1/p ≤ 8 log(log b/log a) + 8/log a     (2 ≤ a ≤ b),
```

both obtained by Abel summation from a Chebyshev upper bound.

The survivor-restricted factor-location count is
`sgSurvivorFactorIntervalCount x z α β`: prime `n ≤ x` surviving the sieve at
height `z` and such that `2n+1` has a prime divisor in `(x^α,x^β]`.  The
explicit survivor hypothesis is essential.  Divisibility of `2n+1` by `ℓ`
forces `n` into one residue class modulo `ℓ`, but an upper sieve then only
controls those integers whose companion has no additional prime factor at most
`z`.  Without that restriction one would instead be estimating all primes in a
positive-density union of arithmetic progressions; sieve heuristics indicate a
larger order, of shape `x/log x` for a fixed logarithmic width.  No such
unrestricted `x/(log x)^2` bound is asserted here.

For the survivor-restricted count, `SophieGermain/SurvivorWidth.lean` packages
the progression sieve and the upper Mertens estimate into an explicit large-`x`
bound.  If `19 ≤ M` and `1/M < α`, then for

```lean
q₀(M)=36((M+2)^4+1)+M,     x₀(M)=2^(M q₀(M)),
```

and `x ≥ x₀(M)`, with `z=R=2^(⌊log₂ x⌋/M)`, the proved bound is

```lean
sgSurvivorFactorIntervalCount x z α β ≤
  (128(M+2)^2(8+8/α)+1)(log(β/α)+1)x/(log x)^2.
```

The numerical constants are intentionally permissive.  The important features
are the logarithmic width factor and the complete unconditional chain.  The
Archimedean existence of an admissible `M` for fixed `0<α<β≤1/2` is also
formalized.

The accompanying raw scan data are

- `data/brief31_survivor_shapes.csv`, the distribution of survivor shapes
  `(Ω(n),Ω(2n+1))` at `x=10^7,10^8,10^9` for `z=⌊x^(1/4)⌋` and
  `z=⌊x^(1/9)⌋`;
- `data/brief31_spf_log_histogram.csv`, the histogram of
  `u=(log p)/(log x)` for the smallest odd prime factor `p` of `2n+1`, with
  prime `2n+1` placed in the overflow bin `u>1`.

These finite computations do not prove any asymptotic statement.

## 4B. The full population, and why it is not on the `x/(log x)^2` scale

Brief 32 corrects the unrestricted version of the factor-location question.
For `0<α<β≤1/2`, let

```lean
sgFactorIntervalCount x α β
```

count prime `n ≤ x` for which some prime `ℓ ∈ (x^α,x^β]` divides `2n+1`.
There is deliberately no survivor condition.  The `x/(log x)^2` scale is the
wrong scale for this full population.  The immediate upper-bound point is that
the Brun--Titchmarsh summation naturally gives `x/log x` times

```text
Σ_{x^α<ℓ≤x^β, ℓ prime} 1/ℓ,
```

and this reciprocal sum does not tend to zero: by Mertens' theorem it is
`log(β/α)+o(1)`.  Thus the proposed route has no extra factor of `1/log x`
available for the full population.  Requiring `2n+1` to survive the
small-prime sieve is what costs approximately one further logarithmic factor
and produces the survivor scale of Brief 31.  This repository does not prove a
lower bound disproving every conceivable `x/(log x)^2` upper estimate; that
would require the level-of-distribution input discussed below.  The correction
recorded here is that the full-population upper-bound scale established and
expected is `x/log x`, while the smaller scale is special to survivors.

The reusable prime-modulus Brun--Titchmarsh input is formalized in
`SophieGermain/BrunTitchmarsh.lean` and
`SophieGermain/BrunTitchmarshExplicit.lean`.  Its explicit endpoint is

```lean
primeCountingAP_le
```

(also recorded under the numerically explicit name
`primeCountingAP_le_twentySix`), namely, for an odd prime `ℓ`, a residue `a` not divisible by `ℓ`, and
`x/ℓ ≥ 2^256`,

```lean
primeCountingAP x ℓ a ≤ 26*x/((ℓ-1)*log(x/ℓ)).
```

The sharp constant `2` is neither needed nor claimed.  The proof uses the
one-dimensional Selberg sieve modulo primes other than `ℓ`, the coprime CRT
remainder bound, and the explicit denominator lower bound.  Here the constants
are `C=26` and `y₀=2^256`.

In `SophieGermain/FullIntervalBound.lean`, the companion congruence is
`n ≡ (ℓ-1)/2 (mod ℓ)`.  For an integer witness `M` with `19 ≤ M` and
`1/M < α`, and for

```lean
x ≥ max sgFactorIntervalX0 (sgWidthX0 M),
```

where `sgFactorIntervalX0 = (2^256)^2 = 2^512`, the proved bound is

```lean
sgFactorIntervalCount x α β ≤
  (416/(1-β))*(x/log x)*(log(β/α) + 1/(α*log x)).
```

The coefficient is the explicit form of `K(β)=16C/(1-β)` for the proved value
`C=26`.  The width-adapted cutoff `sgWidthX0 M` is the one recorded in the
survivor section.  The canonical choice `M=⌈1/α⌉₊+20` is formalized as
`sgAlphaWidthWitness α`; with it,

```lean
sgFactorIntervalCutoff α =
  max sgFactorIntervalX0 (sgWidthX0 (sgAlphaWidthWitness α)),
```

and `sgFactorIntervalCount_le` is the completely explicit cutoff version.
The witness-parameterized form is `sgFactorIntervalCount_le_width_witness`.
The theorem `sgFactorIntervalCount_le_eventually` packages the same estimate
with an existential cutoff for fixed `α,β`, and
`sgFactorIntervalCount_isBigO` records the corresponding
`O_{α,β}(x/log x)` statement.  A matching lower bound of order `x/log x` would
require level-of-distribution input of Bombieri--Vinogradov type and is outside
the scope of this development.

The scan `scripts/brief32_full_interval.rs` compares the full and survivor
populations at `x=10^7,10^8,10^9`.  Its outputs are
`data/brief32_full_interval_summary.csv` and
`data/brief32_full_interval_omega.csv`.  The full-population ratios are flat on
the `x/log x` scale:

| `x` | `(α,β)` | `N` | `N/(x/log x)` |
| ---: | :---: | ---: | ---: |
| `10^7` | `(1/4,1/2)` | 310,595 | 0.500620 |
| `10^7` | `(1/10,1/2)` | 500,018 | 0.805934 |
| `10^7` | `(1/3,1/2)` | 212,775 | 0.342953 |
| `10^8` | `(1/4,1/2)` | 2,705,078 | 0.498294 |
| `10^8` | `(1/10,1/2)` | 4,530,011 | 0.834459 |
| `10^8` | `(1/3,1/2)` | 1,842,718 | 0.339441 |
| `10^9` | `(1/4,1/2)` | 23,834,987 | 0.493939 |
| `10^9` | `(1/10,1/2)` | 39,164,186 | 0.811610 |
| `10^9` | `(1/3,1/2)` | 16,394,598 | 0.339750 |

For survivors at `z=⌊x^(1/10)⌋` among the same full-population inputs, the
share times `log x` is approximately constant:

| `x` | `(α,β)` | survivor share at `z=x^(1/10)` | share times `log x` |
| ---: | :---: | ---: | ---: |
| `10^7` | `(1/4,1/2)` | 0.383029 | 6.173704 |
| `10^8` | `(1/4,1/2)` | 0.382706 | 7.049701 |
| `10^9` | `(1/4,1/2)` | 0.320961 | 6.651353 |
| `10^7` | `(1/10,1/2)` | 0.384220 | 6.192897 |
| `10^8` | `(1/10,1/2)` | 0.381887 | 7.034621 |
| `10^9` | `(1/10,1/2)` | 0.319848 | 6.628305 |
| `10^7` | `(1/3,1/2)` | 0.374579 | 6.037497 |
| `10^8` | `(1/3,1/2)` | 0.374469 | 6.897966 |
| `10^9` | `(1/3,1/2)` | 0.312937 | 6.485071 |

The corresponding survivor shares and multiples at `z=⌊x^(1/4)⌋`, together
with the complete breakdown by `Ω(2n+1)`, are in the two CSV files.  At
`x=10^9` and `(α,β)=(1/4,1/2)`, for example, the leading full-population
companion shapes are `Ω=3` at 28.11%, `Ω=4` at 26.52%, `Ω=5` at 17.45%, and
`Ω=2` at 14.39%.  These are finite observations, not asymptotic theorems.

## 5. Why upper-bound sieves stop there

The Selberg Λ² upper sieve begins with the elementary inequality

\[
\mathbf 1_{(n,P)=1}\leq
  \left(\sum_{d\mid n}\lambda_d\right)^2 .
\]

The right side is nonnegative whether or not `(n,P)=1`.  This is what makes it
an upper-bound sieve automatically.  After expanding the square, one needs only
mean-value information about the sequence in residue classes.  For the Sophie
Germain sequence one controls, at least formally, the number of `n` for which
`d ∣ n(2n+1)` through local root counts.  The result is an upper bound of the
correct order `x/(log x)^2` once the Selberg main term and error term are
estimated.

Nothing in this argument forces the surviving integers to have an odd number of
prime factors.  Indeed, the information entering a small sieve is largely
insensitive to multiplication by the Liouville function.  Selberg's classical
parity examples distinguish the sets

\[
\mathcal A^\pm=\{n\le x:(-1)^{\Omega(n)}=\pm1\},
\]

up to the conventional sign choice.  These sets have essentially the same
small-modulus distribution, but their prime contents are radically different:
an integer with exactly one prime factor lies on only one side of the parity
split.  Consequently, no argument using only the usual sieve axioms and small
remainder sums can infer a positive prime lower bound from those data.  This is
the parity problem or parity barrier.

Weighted sieves can do more, but only by changing the question.  Chen-type
weights compare the contributions of integers with different numbers of prime
factors.  They can show that a thin sequence contains many almost primes, but
they do not distinguish the prime case from the product-of-two-primes case in
the final parity class.  For Sophie Germain primes this yields the classical
Chen-type statement that infinitely many primes `p` have `2p+1` with at most
two prime factors, counted with multiplicity; it does not yield infinitely many
cases in which `2p+1` is prime.

Useful accounts are:

- A. Selberg's sieve method as presented in H. Halberstam and H.-E. Richert,
  *Sieve Methods*, Academic Press, 1974;
- G. Greaves, *Sieves in Number Theory*, Springer, 2001;
- D. R. Heath-Brown, “Lectures on sieves,” arXiv:math/0209360, especially the
  section on the parity phenomenon;
- J. R. Chen, “On the representation of a large even integer as the sum of a
  prime and the product of at most two primes,” *Scientia Sinica* 16 (1973),
  157–176;
- H. Halberstam, “A proof of Chen's theorem,” *Astérisque* 24–25 (1975),
  281–293;
- D. A. Goldston, S. W. Graham, J. Pintz and C. Y. Yıldırım, “Small gaps
  between almost primes, the parity problem, and some conjectures of Erdős on
  consecutive integers,” arXiv:0803.2636, which explicitly recalls the
  Chen-method alternative that `2p+1` is prime or a product of two primes.

## 6. The expected asymptotic and what infinitude would require

The prime-pair heuristics of Hardy and Littlewood, and the general
Bateman–Horn heuristic for admissible linear polynomials, predict

\[
\pi_{\rm SG}(x)\sim C_{\rm SG}\frac{x}{(\log x)^2},
\]

equivalently

\[
\pi_{\rm SG}(x)\sim
  C_{\rm SG}\int_2^x\frac{dt}{(\log t)^2}.
\]

Here the pair of forms is `n` and `2n+1`, and `C_SG` is the constant displayed
above.  This is heuristic, not a Lean hypothesis.  If proved, it would imply
`SGDyadic` and hence, through the conditional Lean chain in this repository,
eventual interval `NT` as well as `SGInfinite`.

A proof of infinitude requires information that the usual upper-sieve input
does not contain.  In one formulation, one would need a positive lower-bound
method for this two-dimensional sieve problem despite the parity examples.
It is important to be precise about the missing distribution input.  A
congruence-level mean-value estimate of the shape

\[
\sum_{d\le x^\theta}\left|
  \#\{n\le x:d\mid n(2n+1)\}-x\nu(d)\right|
  \ll_A \frac{x}{(\log x)^A}
\]

is the sort of input used in the error term of a small sieve.  Even an
unproved version with `θ` close to `1` would not by itself distinguish primes
from products of two primes: the parity examples have essentially the same
residue-class distribution while having different prime content.  Thus “more
level of distribution” in this conventional sense is not the missing ingredient.

The missing input must instead be parity-sensitive, or must come from outside
the small-sieve framework.  One concise sufficient example is a positive
eventual lower bound for the von Mangoldt correlation

\[
\sum_{\substack{p\le x,\ p\ \mathrm{prime}}}\Lambda(2p+1)
\]

of the expected order `x/log x`, together with the elementary proper-prime-power
correction.  Since `(q^k-1)/2` is composite for odd `q>3` and `k≥2`, proper
prime powers contribute negligibly in this particular correlation, so such a
bound would force infinitely many prime values of `2p+1`.  No such estimate is
proved.  Merely tightening the constant in an upper-bound sieve cannot supply
this missing separation.

References for the heuristic:

- G. H. Hardy and J. E. Littlewood, “Some problems of ‘Partitio numerorum’;
  III: On the expression of a number as a sum of primes,” *Acta Mathematica*
  44 (1923), 1–70;
- P. T. Bateman and R. A. Horn, “A heuristic asymptotic formula concerning the
  distribution of prime numbers,” *Mathematics of Computation* 16 (1962),
  363–367.

## 7. Computational status

The Rust program `scripts/brief29_sg_scan.rs` sieves odd integers up to
`2x` and counts primes `p ≤ x` for which `2p+1` is also prime.  It reached
`x = 10^10` in about one minute on the machine used for this brief.  The output
is `data/brief29_sg_scan.csv`.

For powers of ten, the counts are:

| `x` | `piSG(x)` | ratio to `C_SG∫₂ˣ dt/(log t)^2` | largest absolute gap | largest relative gap |
|---:|---:|---:|---:|---:|
| `10` | 3 | 0.620323237368 | 2 | 0.666666666667 |
| `10^2` | 10 | 0.738798654675 | 30 | 1.2 |
| `10^3` | 37 | 0.807939637427 | 102 | 1.2 |
| `10^4` | 190 | 0.886976086582 | 276 | 1.2 |
| `10^5` | 1171 | 0.937718883690 | 798 | 1.2 |
| `10^6` | 7746 | 0.938508052970 | 1068 | 1.2 |
| `10^7` | 56032 | 0.952337887794 | 1782 | 1.2 |
| `10^8` | 423140 | 0.958940977786 | 2760 | 1.2 |
| `10^9` | 3308859 | 0.963456377626 | 4170 | 1.2 |
| `10^10` | 26569515 | 0.966077727119 | 6798 | 1.2 |

The counts agree with the standard tabulated values for the number of Sophie
Germain primes below powers of ten (OEIS A092816).  The largest relative gap in
this range is `6/5 = 1.2`, occurring from `5` to `11`; it is a small-prime
feature.  At `10^10`, the largest absolute gap is `6798`, beginning at the
Sophie Germain prime `8110676663`.

These are finite observations.  They do not prove or disprove any interval,
density, asymptotic or infinitude statement.


## 8. Rough companions and sharpened sieve inputs

Brief 33 separates three questions which have very different logical status.
The first is empirical: for prime `n`, how is `Ω(2n+1)` distributed under the
roughness condition `P⁻(2n+1) > (2x+1)^θ`?  The second is structural: what
upper-sieve bounds follow for rough companions and for companions with exactly
two prime factors?  The third is quantitative: how much of the constant in the
upper bound for `piSG` is lost in the finite Selberg denominator and remainder?

### Rough-companion data

The scan `scripts/brief33_rough.rs` uses `X = 2x+1`, exactly as specified, and
produced `data/brief33_rough_distribution.csv` and
`data/brief33_rough_comparison.csv` for `x = 10^7, 10^8, 10^9`.  The `10^10`
scan was not run.

The heuristic comparisons are the following finite-x corrections of the
Buchstab-type integrals.  For `Ω=2`, the asymptotic ratio to the `Ω=1` count is

\[
\int_\theta^{1/2}\frac{du}{u(1-u)}=\log\frac{1-\theta}{\theta},
\]

which is the exact asymptotic shape when `θ>1/3` and `Ω≤2` is forced.  For
`Ω=3`, the corresponding asymptotic integral is

\[
\iint_{\theta\le u\le v\le(1-u)/2}\frac{du\,dv}{uv(1-u-v)},
\]

and it vanishes for `θ≥1/3`.  The finite-x predictions replace those integrals
by the corresponding prime sums; for example the `Ω=2` prediction is
proportional to `Σ_{X^θ<p≤√X} (1/p)log X/log(X/p)`.  These are heuristic
comparisons only.

At `x=10^9`, the principal ratios are:

| `θ` | rough total | `Ω=1` | `Ω=2` | `Ω=3` | observed `Ω2/Ω1` | asymptotic | finite-x | size-averaged | observed `Ω3/Ω1` | asymptotic | finite-x |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.20 | 8,603,419 | 3,308,853 | 4,238,555 | 1,030,854 | 1.280974 | 1.386294 | 1.350530 | — | 0.311544 | 0.406092 | 0.376458 |
| 0.25 | 6,946,176 | 3,308,849 | 3,315,531 | 321,796 | 1.002019 | 1.098612 | 1.078559 | — | 0.097253 | 0.147221 | 0.138074 |
| 0.30 | 5,836,852 | 3,308,839 | 2,497,128 | 30,885 | 0.754684 | 0.847298 | 0.837368 | — | 0.009334 | 0.022666 | 0.021607 |
| 1/3 | 5,296,431 | 3,308,832 | 1,987,599 | 0 | 0.600695 | 0.693147 | 0.687395 | 0.612726 | 0 | 0 | 0 |
| 0.35 | 5,047,248 | 3,308,824 | 1,738,424 | 0 | 0.525390 | 0.619039 | 0.614134 | 0.536525 | 0 | 0 | 0 |
| 0.40 | 4,335,884 | 3,308,785 | 1,027,099 | 0 | 0.310416 | 0.405465 | 0.404037 | 0.317426 | 0 | 0 | 0 |
| 0.45 | 3,683,226 | 3,308,697 | 374,529 | 0 | 0.113195 | 0.200671 | 0.199969 | 0.117464 | 0 | 0 | 0 |

The fixed-size finite-x prediction is generally closer than the asymptotic
integral, but it still treats every companion `2n+1` as though it had size
`X=2x+1`.  The size-averaged column corrects that approximation.  For each
prime `n≤x`, put `N=2n+1` and use the effective exponent
`t=θ log X/log N` in the same Buchstab shape `log((1-t)/t)` (taking it to be
zero when `t≥1/2`), then average over the prime values `n≤x`.  The computation
is in `scripts/brief33_size_averaged.rs` and `data/brief33_size_averaged.csv`.
At `x=10^9` this gives `0.612726`, `0.536525`, `0.317426` and `0.117464` at
`θ=1/3, 0.35, 0.40, 0.45`, against observed ratios `0.600695`, `0.525390`,
`0.310416` and `0.113195`.  The remaining relative gap is about 2% at the first
three values and about 4% at `θ=0.45`; contrary to the fixed-size comparison,
the largest relative gap occurs at the largest `θ`, not at smaller `θ`.  As a
supplementary sensitivity check, averaging the same shape with an additional
`1/log N` weight gives `0.607516`, `0.531240`, `0.312305` and `0.114117`.
No claim of asymptotic agreement is made from these finite data.

### Formal rough-population upper scale

`SophieGermain/RoughCompanion.lean` defines `minFacAbove`,
`roughCompanionCount`, and `P2CompanionCount`.  The completed density endpoint
is

```lean
omega_lt_of_minFacAboveNat_of_pow_gt
omega_companion_le_of_rough
P2CompanionCount_le_roughCompanionCount
roughCompanionCount_le
P2CompanionCount_le
```

with the explicit constants

```text
M(θ) = ⌈1/θ⌉₊ + 20,
C(θ) = 128(M(θ)+2)^2 + 2,
x₀(θ) = sgWidthX0 M(θ),
```

and bound

```text
roughCompanionCount x θ ≤ C(θ) x/(log x)^2       for x ≥ x₀(θ).
```

The structural `Ω` statement is completely integer-valued.  First,
`omega_lt_of_minFacAboveNat_of_pow_gt` says that if every prime factor of `m`
is at least `y≥2` and `m<y^k`, then `Ω(m)<k`, where `Ω` is represented by
`m.primeFactorsList.length`.  Its companion corollary
`omega_companion_le_of_rough` uses `y=⌊x^θ⌋₊+1` and takes the explicit power
hypothesis

```text
2n+1 < (⌊x^θ⌋₊+1)^k.
```

Thus no asymptotic cutoff or real-power comparison is hidden in the structural
statement.

The density bounds are upper-sieve statements only.  The formal `P₂` upper
bound currently uses inclusion in the total rough population rather than the
sharper intended factor-location argument; since `log(1/(2θ))+1 ≥ 1`, it still
has the requested interval-shaped scale.  No lower bound is claimed for either
population.

### Hyperbola denominator and divisor remainder inputs

Two ingredients of the sharper upper-constant package are now formal:

- `SophieGermain/SharpenedError.lean` proves the squarefree divisor remainder
  bound

  ```text
  Σ_{d≤y, d squarefree} 6^{ω(d)} ≤ y(1+log y)^5;
  ```

- `SophieGermain/Hyperbola.lean` proves the exact weighted odd-hyperbola
  identity and, for `R≥256`,

  ```text
  (log R)^2/8 - 4 log R - 7
    ≤ Σ_{odd n≤R} τ(n)/n
    ≤ truncated Selberg denominator.
  ```

These replace the box-shaped denominator loss and the crude eighth-power
remainder loss.

### The sharper explicit upper constant

`SophieGermain/SharperUpperBound.lean` now completes the packaging at the fixed
dyadic power

```text
R = z = 2^((48 * Nat.log 2 x) / 100),
```

with multiplication and division in the natural numbers; equivalently the
dyadic exponent is `⌊48⌊log₂ x⌋/100⌋`.

The composed finite sieve estimate is

```text
piSG x ≤ (R+1) + x/D + R²(log(R²)+1)^5,
```

where `D` is the truncated Selberg denominator.  At the explicit threshold
`x ≥ 2^8192`:

- `2594 ≤ log R`, so the hyperbola lower-order terms are absorbed as
  `(10/81)(log R)^2 ≤ D`;
- `(19/40)log x ≤ log R`, giving the main-term coefficient
  `12960/361 ≈ 35.9003`;
- the divisor remainder is at most `x/(log x)^2`;
- the additive height `R+1` is at most `2x/(log x)^2`.

The assembled coefficient is therefore `12960/361 + 3 = 14043/361 ≈ 38.9003`,
and the documented endpoint pads it to

```lean
piSG_le_forty_of_sgSharperX0_le :
  piSG x ≤ 40 * x / (log x)^2
```

for

```text
x ≥ sgSharperX0 = 2^8192.
```

The existential form is `piSG_le_forty`.  Thus the constants actually proved
are `C=40` and `x₀=2^8192`; the internal unpadded coefficient before padding
is `14043/361`.

### Brief 34 denominator bounds and threshold refinement

`SophieGermain/DenominatorBounds.lean` strengthens the finite denominator input
in two steps.  First, the sharp odd divisor hyperbola estimate is

```lean
oddTauSum_ge_log_sq_div_eight :
  (log R)^2/8 ≤ Σ_{odd n≤R} τ(n)/n
```

for `R ≥ 2^24`; there is no negative lower-order term.  Second, the complete
rad-expansion weight is split into odd and even parts.  Exact complete
multiplicativity at `2` gives

```text
Σ_{n≤R} h(n) = Σ_{odd m≤R} h(m) + (1/2)Σ_{n≤R/2} h(n),
```

and iterating the dyadic recurrence from level `32` yields

```lean
truncatedSelbergDenominator_ge_log_sq_div_four_sub_log :
  (log(2^k))^2/4 - log(2^k) ≤ D(z,2^k)
```

for `32 ≤ k` and `2^k ≤ z`.  This is the explicit linear-loss form of the
`(log R)^2/4` even-part bound.  The clean `(log R)^2/3` refinement obtained by
treating `p=3` exactly is not yet formalized.

Brief 36 removes the linear loss completely.  The new chain is fully discrete
until the final dyadic induction.  First, for every `N ≥ 1`,

```lean
half_log_succ_add_c_le_sum_inv_odd :
  (1/2)log(N+1) + (1-(1/2)log 3) ≤ Σ_{odd a≤N} 1/a.
```

Second, writing `L=log R`, the two-step telescoping proof with
`F(a)=¼(max(log(R/a),0))²` gives, for every `R ≥ 3`,

```lean
sum_odd_log_div_ge :
  L²/4 + (1-(1/2)log 3)L + (log 3)²/4
    ≤ Σ_{odd a≤R} log(R/a)/a.
```

The hyperbola row rearrangement then upgrades the odd divisor sum for every
`R ≥ 1` to

```lean
oddTauSum_ge_log_sq_div_eight_add_linear :
  (log R)²/8 + (9/20)log R + 7/20
    ≤ Σ_{odd n≤R} τ(n)/n.
```

Finally, induction on the exact even-part recurrence, with no large computed
base case, proves for every `k ≥ 0`

```lean
sgHIccSum_two_pow_ge_quarter_log_sq_add :
  (k log 2)²/4 + (k log 2)/2 + 2/5 ≤ sgHIccSum(2^k)
```

and its truncated-denominator corollary
`truncatedSelbergDenominator_ge_log_sq_div_four`.  Thus the explicit linear-loss
form above has been superseded by a positive-coefficient clean quadratic bound.

`SophieGermain/ThresholdBounds.lean` packages the denominator bound with a
free dyadic exponent.  The central numerical observation is that the sharpened
remainder is governed by a seventh-power/exponential comparison, not by the
very lossy high power of `log x` used in the first `2^8192` proof.  Brief 35
also added an unshifted kernel and a fixed-level interval package; Brief 36
replaces its denominator by the clean positive bound in
`piSG_le_of_fixed_dyadic_interval_clean`.  The proved instances are:

| threshold | method | proved endpoint |
|---:|---|---|
| `x ≥ 2^99` | clean fixed-level intervals | `piSG_le_48_of_two_pow99_le` |
| `x ≥ 2^128` | clean fixed-level intervals | `piSG_le_40_of_two_pow128_le` |
| `x ≥ 2^99` | older linear-loss intervals | `piSG_le_80_of_two_pow99_le` |
| `x ≥ 2^160` | dyadic exponent `57/160` | `piSG_le_40_of_two_pow160_le` |
| `x ≥ 2^256` | dyadic exponent `51/128` | `piSG_le_30_of_two_pow256_le` |
| `x ≥ 2^512` | dyadic exponent `21/50` | `piSG_le_24_of_two_pow512_le` |
| `x ≥ 2^1024` | dyadic exponent `23/50` | `piSG_le_20_of_two_pow1024_le` (supersedes the Brief 33 `2^8192` entry) |

The reviewer's unpadded estimates for the older cheap instances were `73.0` at
`2^99`, `35.6` at `2^160`, and `27.1` at `2^256`; the proved integer constants
in the table are padded values.  The Brief 35 `80` cover uses fixed levels
`k=32` on `[2^99,2^104)`, `k=33` on `[2^104,2^128)`, and `k=40` on
`[2^128,2^160)`.  The sharper Brief 36 cover uses the same endpoint-monotonicity
argument but the clean denominator: `k=30` on `[99,107)`, `k=33` on
`[107,118)`, and `k=36` on `[118,128)` for the coefficient `48`, followed by
`k=42` on `[128,134)`, `k=45` on `[134,143)`, `k=49` on `[143,155)`, and
`k=51` on `[155,160)` for the coefficient `40`.  Above `2^160`, the older
dyadic `40` theorem completes the latter cover.  The exact unpadded worst
pieces are approximately `47.67` for the `48` cover and `38.48` for the `40`
cover; the formal integer constants retain padding.  The old theorem
`piSG_le_8000_of_two_pow99_le` is unchanged and remains alongside them.

The core Part B denominator program is now proved.  The all-range bounds with
constants `200`, `150`, `110` and `100` were formalised in Brief 37 (next
subsection); the older all-range constant `20000` is unchanged alongside them.

### Brief 37: small constants valid for every `x ≥ 2`

Upper-bound work only.  The range `x ≥ 2` is split in three:

1. **Small `x`**, `2 ≤ x < 2^{a₀}`: an elementary counting bound
   `πSG(x) ≤ x/q + c₀`, packaged with `(log x)^2 ≤ x` (proved as
   `log_sq_le_self`) and `log x < a₀ log 2` to give the constant
   `(a₀ log 2)^2/q + c₀`.  The counting bounds (`SophieGermain/SmallRange.lean`)
   are
   * `piSG_le_half_add`: `πSG(x) ≤ x/2 + 2` (a prime is `2` or odd);
   * `piSG_le_sixth_add`: `πSG(x) ≤ x/6 + 3` (a Sophie Germain prime `n > 3`
     has `n ≡ 5 (mod 6)`, since `n ≡ 1 (mod 3)` gives `3 ∣ 2n+1`);
   * `piSG_le_tenth_add`: `πSG(x) ≤ x/10 + 6` (a Sophie Germain prime `n > 5`
     is `11, 23` or `29 (mod 30)`, since `n ≡ 2 (mod 5)` gives `5 ∣ 2n+1`).
   Each rests on the card bound
   `#{n ≤ x : n mod m ∈ S} ≤ (⌊x/m⌋+1)·#S`, proved by the injection
   `n ↦ (⌊n/m⌋, n mod m)`.
2. **Middle range** `[2^{a₀}, 2^99)`: fixed-`k` dyadic intervals through
   `piSG_le_of_fixed_dyadic_interval_clean`, with the constant checked by
   `norm_num` against the nine-digit bounds `0.6931471803 < log 2 <
   0.6931471808` (`piSG_le_of_interval_numeric`).
3. **Large `x ≥ 2^99`**: `piSG_le_48_of_two_pow99_le`.

| endpoint | small `x` | middle ranges (`k` on `[a, b)`, exponents of 2) | reviewer's worst piece |
|---|---|---|---:|
| `piSG_le_200_of_two_le` | `x/2+2` below `2^24` (≈ 140.4) | 3 on [24,30), 5 on [30,41), 8 on [41,62), 14 on [62,99) | 184.3 |
| `piSG_le_150_of_two_le` | `x/2+2` below `2^24` (≈ 140.4) | 3 on [24,27), 4 on [27,32), 5 on [32,38), 7 on [38,49), 11 on [49,69), 15 on [69,99) | 144.4 |
| `piSG_le_110_of_two_le` | `x/6+3` below `2^35` (≈ 101.1) | 6 on [35,38), 7 on [38,42), 8 on [42,48), 10 on [48,58), 14 on [58,76), 18 on [76,99) | 107.8 |
| `piSG_le_100_of_two_le` | `x/10+6` below `2^44` (≈ 99.0) | 9 on [44,49), 11 on [49,57), 13 on [57,70), 18 on [70,94), 19 on [94,99) | 96.5 |

The smallest constant proved for every `x ≥ 2` is therefore `100`.  The
unpadded values above were recomputed independently and agree with the
reviewer's covers.

*Why the floor is about 90.*  The sieve piece peaks between `2^40` and `2^60`,
where the remainder `R` must stay small, while below that range the counting
bounds take over.  Going much below `90` would need a better error term or the
`p = 3` refinement of the denominator, both out of scope here.

The comparison data in `scripts/brief34_denominator.rs` and
`data/brief34_denominator_k27.csv` tabulate dyadic levels through `R=2^27`.
At `R=2^27` the exact squarefree denominator is `175.749968760`, the complete
`h`-sum is `137.319585901`, and the odd `τ(n)/n` sum is `56.188482047`.  The
comparison values are `(log R)^2/8=43.781280893`,
`(log R)^2/4=87.562561787`, `(log R)^2/4-log R=68.847587911`,
`(log R)^2/3=116.750082382`, and `(log R)^2/(2C_SG)=132.638028563`.  The added
normalized linear coefficient `(S_odd-(log R)^2/8)/log R` is `0.662955836`
there.  The generator now also emits the margin of the complete `h`-sum over
the Brief 36 clean bound `(log R)^2/4+(log R)/2+2/5`; at `R=2^27` that margin
is approximately `39.999537177`.  Thus the data exhibit substantial remaining
slack, but that slack is not asserted as a formal theorem beyond the proved
bounds above.

For comparison, the Hardy--Littlewood prediction is
`C_SG x/(log x)^2` with `C_SG≈1.3203236317`.  For the pure two-dimensional
Selberg `Λ²` sieve at level `R=x^{1/2}`, the corresponding asymptotic upper
constant is `8C_SG≈10.5626`.  The denominator calculation is the following.
If `g(p)=ν(p)/(1-ν(p))` is the Selberg local density, then

```text
D ~ (1/2) ∏_p (1+g(p))(1-1/p)^2 · (log R)^2.
```

Here `g(2)=1`, while `g(p)=2/(p-2)` for odd `p`.  The factor at `2` is `1/2`,
and the odd factor is

```text
(1+2/(p-2))(1-1/p)^2 = (p-1)^2/(p(p-2))
  = 1/(1-1/(p-1)^2).
```

Thus the product is `(1/4)Π₂^{-1}=1/(2C_SG)`, so

```text
D ~ (log R)^2/(2C_SG).
```

At `R=x^{1/2}`, this gives `x/D∼8C_SG·x/(log x)^2`.  This is the asymptotic
limit of the pure sieve, not a completely explicit finite-range inequality.
Bombieri--Vinogradov-type distribution input halves the factor in the classical
twin-prime setting, giving the Bombieri--Davenport coefficient `4` relative to
the same Hardy--Littlewood normalisation.

A page-level twin-prime comparison is on page 275 of Y. Cai and M. Lu,
“On the upper bound for `π₂(x)`,” *Acta Arithmetica* 110 (2003), 275–298,
doi:10.4064/aa110-3-6.  That page displays the normalisation

```text
π₂(x) ≤ b C x/log² x,
```

with `C=2∏_{p>2}(1-1/(p-1)^2)`, and states: “In 1949 Selberg [15] proved that
we may take `b=8+o(1)`”; after noting that `b=4+o(1)` holds under GRH, it
states that “in 1966 Bombieri and Davenport [1] obtained this result
unconditionally.”  The page does not itself use the phrase
“Bombieri--Vinogradov”; the identification of the distribution input is part
of the methodological explanation here, not a quotation.  The underlying sieve
method is treated in Halberstam and Richert, *Sieve Methods*, Academic Press,
1974.  The explicit finite-range constants are those in the `(C,x₀)` table
above; the sharpest entries there supersede the original `40` at `2^8192`.
They remain much larger than the classical asymptotic pure-sieve constant and
much larger than the unproved Hardy--Littlewood coefficient; no sharpness
claim is made.

Both the `Ω=1` Sophie Germain population and the Chen-type `Ω≤2` population
are bounded above on the same `x/(log x)^2` scale.  This equality of upper
scales is exactly where the parity problem appears: upper-sieve distribution
input does not by itself separate prime companions from two-prime companions.
No lower bound for either population is proved.

### Brief 38: one elementary route through the all-range closure

Upper-bound work only.  The dependency audit of `piSG_le_100_of_two_le` at
`brief-37` found that its large-range tail still passed through Brief 34's
weaker denominator bound `D ≥ (log R)^2/4 - log R` (valid only for `k ≥ 32`),
via `piSG_le_40_of_two_pow160_le`.  Brief 38 re-proves that instance from the
clean bound

```text
D(z,2^k) ≥ (log 2^k)^2/4 + (log 2^k)/2 + 2/5      (2^k ≤ z, every k ≥ 0)
```

using the same dyadic setup (`L = Nat.log 2 x`, `k = ⌊57L/160⌋`, `R = z = 2^k`),
the unchanged log ratio `log x / log 2^k ≤ 29/10`, and the unchanged error and
height terms.  Only the main-term coefficient changes: with `a = 1/4` in place
of `224/1000` it improves from `(29/10)^2/(224/1000) ≤ 38` to
`(29/10)^2/(1/4) ≤ 34`, and the total `34 + 1 + 1 ≤ 40` keeps the target.
The statements of `piSG_le_40_of_two_pow160_le`, `piSG_le_40_of_two_pow128_le`,
`piSG_le_48_of_two_pow99_le` and the four all-range endpoints are unchanged;
the Brief 34 proof is preserved as `piSG_le_40_of_two_pow160_le_fallback`, and
nothing in the closure of any all-range endpoint references it.

The one-route statement: the proof-term dependency closure of each all-range
endpoint `piSG_le_{200,150,110,100}_of_two_le` now uses only the elementary
discrete route — small-range counting, the sieve layers, and the clean
telescoping denominator induction.  This is verified by the metaprogram in
`scripts/sg_closure_check.lean` (wired into `check.sh`), which walks types and
proof terms breadth-first and prints the shortest dependency path to any
forbidden name.  The names that left the closure of `piSG_le_100_of_two_le`
are the whole Brief 34 fallback chain: `integral_four_log_div_le_tail`,
`integral_log_div_self`, `sgHIccSum_two_pow32_base`,
`truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`,
`sg160_denominator_ge_224_1000_log_sq`, and the supporting odd-sum chain
`sgHIccSum_two_pow_ge_quarter_log_sq_sub_log`, `oddTau_lower_le_sgHOddSum_two_pow`,
`oddTauSum_ge_log_sq_div_eight`,
`oddLogDivSum_le_quarter_log_sq_add_half_log_add_seven`,
`half_log_sq_sub_one_le_logDivSuccSum`.  Names that remain include
`truncatedSelbergDenominator_ge_log_sq_div_four`,
`sgHIccSum_two_pow_ge_quarter_log_sq_add`, the fixed-interval packaging, the
small-range counting bounds, and the sieve layers.  Details and closure sizes
are in `docs/sg_dependency_closure.md`.

### Brief 39: the exact local factors at 2 and 3

Upper-bound work only.  Every constant in Briefs 30–38 is limited by the
denominator lower bound `D(z,2^k) ≥ (log 2^k)^2/4 + (log 2^k)/2 + 2/5`.  The
loss inside that proof is the comparison `τ(n)/n ≤ sgH(n)`: exact at primes,
lossy at prime powers.  The local factor at `p = 3` is `Σ (2/3)^j = 3` for the
exact weight against `Σ (j+1)/3^j = 9/4` for the divisor comparison — a ratio
of exactly `4/3`, the leading-coefficient improvement this brief captures.

The construction (`SophieGermain/DenominatorRefined.lean`) writes
`n = 2^a·3^b·m` with `gcd(m,6) = 1`, so that `sgH(n) = 2^{-a}(2/3)^b sgH(m)`
exactly.  The coprime-to-6 layer treats the two residue classes `1, 5 (mod 6)`
separately, each a step-6 telescoping chain in the log of the remaining room
(the constrained convolution keeps the changing limit `R/(2^a 3^b)`; nothing
is replaced by a product of unrestricted sums).  The exact strip-3 recursion

```text
sgHOddSum N = sgHCop6Sum N + (2/3)·sgHOddSum ⌊N/3⌋
```

is solved by exact-equality matching of the quadratic, linear and constant
coefficients, with floor conversion at the padded shift `s = log(10/3)` and
finite checkpoints `N = 7, …, 20`.  Composing with Brief 36's strip-2
recursion gives the refined dyadic denominator bound: for `2^k ≤ z` and
`k ≥ 2`,

```text
D(z,2^k) ≥ (log 2^k)^2/3 + f1·(log 2^k) + f0 − 4/2^k
```

with explicit constants `f1 ≈ −0.21533`, `f0 ≈ 2.84221` — the leading
coefficient rises from `1/4` to `1/3`, the exact factor at 3.  The proof is
entirely discrete: no integrals anywhere in the new chain.  The coefficient
analysis, exact-`D` tables, and the deviations from the Step 1 numerical
study are documented in `docs/sg_denominator_study.md`.

Applied to the covers of Brief 37 (`SophieGermain/RefinedInterval.lean` and
`AllX.lean`):

| endpoint | constant | range | cover |
|---|---:|---|---|
| `piSG_le_84_of_two_le` | 84 | `x ≥ 2` | counting `x/10+6` below `2^38` + ten refined fixed intervals below `2^99` + `48` above |
| `piSG_le_40_of_two_pow99_le` | 40 | `x ≥ 2^99` | refined pieces `(30;99,106)`, `(33;106,117)`, `(38;117,134)`, `(45;134,160)` + the `2^160` tail |

The worst piece of the all-range cover is `(7; 39, 40)` at `≈ 83.2` with the
tight rational `log 2` bounds.  The Step 1 numerical study (using exact `D`
values) suggested `≈ 78.7`; the gap is the structural loss of the uniform
closed form inside the cover window, documented in the study.  The
engineering criterion of the brief — an all-`x` constant at most 85 — is met
by the proved 84.  All older endpoints are unchanged.

### Brief 40: the sharper divisor remainder and the refined tail

Upper-bound work only.  The sieve error term is bounded through the
squarefree divisor sum `S6(y) = Σ_{d ≤ y, squarefree} 6^{ω(d)}`.  The previous
bound `S6(y) ≤ y(log y + 1)⁵` loses the factor `1/5!` of the convolution
induction together with the small-prime Euler factors: exact sieving (Step 1,
`scripts/brief40_s6_exact.rs`, recomputed to `2^25` and matching the
reviewer's 510/1285/2755 loss factors) shows the crude bound overshoots by a
factor growing past 2700 inside the cover window.

The proved replacement (`SophieGermain/SharpenedErrorRefined.lean`), valid
for **every** `y ≥ 1` — no cutoff, so every dyadic level may be used in a
cover:

```text
S6(y) ≤ y·Q₆(log y),   Q₆(x) = x⁵/120 + 5x⁴/24 + 5x³/3 + 5x² + 5x + 1
```

The proof restores the `1/5!` exactly: a weighted-harmonic telescoping layer
`Σ_{d ≤ y} (1/d)(log(y/d))^j ≤ (log y)^{j+1}/(j+1) + (log y)^j`, then the
convolution induction `τ₆ = 1 * τ₅` run level by level with the coefficients
that make each step close exactly.  Entirely discrete; no integrals.  The
ratio `F_B(k)` of crude to refined error at `y = 2^{2k}` grows from
`30.5` at `k = 7` to `78.3` at `k = 30` (`min_{7 ≤ k ≤ 30} F_B(k) = 30.495`);
the optimiser uses `Ecand_k` per piece, never a uniform `F`.  Step 1 tables:
`docs/sg_remainder_study.md`, `data/brief40_fb.csv`,
`data/brief40_covers.csv`, `data/brief40_attribution.csv`.

Applied to the covers (`SophieGermain/SharperUpperBoundRefined.lean`,
`RefinedInterval40.lean`, `AllX40.lean`, `RefinedTail.lean`):

| endpoint | constant | range | cover |
|---|---:|---|---|
| `piSG_le_64_of_two_le` | 64 | `x ≥ 2` | counting `x/10+6` below `2^32` + thirteen refined fixed intervals below `2^99` + `40` above |
| `piSG_le_70_of_two_le` | 70 | `x ≥ 2` | round intermediate, immediate from the 64 cover |
| `piSG_le_80_of_two_le` | 80 | `x ≥ 2` | round intermediate, immediate from the 64 cover |
| `piSG_le_30_of_two_pow99_le` | 30 | `x ≥ 2^99` | nine refined pieces on `[2^99, 2^160)` + the refined `2^160` tail |
| `piSG_le_28_of_two_pow160_le` | 28 | `x ≥ 2^160` | dyadic exponent `57/160`, refined denominator with `a = 13/40` |

The worst piece of the all-range cover is `(7; 34, 35)` at `≈ 63.84` (main
term `61.26`, divisor remainder `2.59`): the divisor remainder is no longer
the binding constraint — the denominator main term is.  The refined `2^160`
tail uses the quadratic-only consequence of the refined denominator with
`a = 13/40` slightly below `1/3` (the negative linear term is absorbed since
`k log 2 ≥ 57 log 2`); the main coefficient is `(29/10)²/(13/40) ≤ 26` and
the total `26 + 1 + 1 = 28`.  Since `Q₆(u) ≤ (u+1)⁵` termwise for `u ≥ 0`,
the existing crude-error analysis applies to the refined error verbatim.  The
worst `[2^99, 2^160)` piece is `(32; 99, 100)` at `≈ 29.98`, so the `2^99`
endpoint is `30`.  All older endpoints are unchanged.

Brief 40 also proves the optional mod-210 small-range count
`piSG_le_fourteenth_add`: `piSG x ≤ x/14 + 79/14` for every `x`
(`SophieGermain/SmallRange210.lean`).  The additive constant is derived by
exact count: the maximum excess of the admissible-residue count over `x/14`
is `23/14` (tight at `x ≡ 89 (mod 210)`), plus the four exceptional primes
`2, 3, 5, 7`.  It is not used in any cover: at the `2^32` cutover the
small-range part would be `(32 log 2)²/14 + 79/14 ≈ 40.8` against `55.2`
with `x/10 + 6`, but the all-`x` constant is bound by the fixed pieces at
`≈ 63.8`, not by the small range.

### Brief 41: the small-range cutover and the loss ladder for the denominator

Upper-bound work only.  Two independent investigations.

**Workstream 1 — the free win.**  Brief 40 proved the mod-210 counting bound
`piSG x ≤ x/14 + 79/14` but judged it useless by comparing at the old `2^32`
cutover.  Re-optimising the cutover instead: the stronger small-range bound
lets the cutover move *up* to `2^39`, where the sieve pieces are cheaper
(the remainder share shrinks as the interval start grows).  With no new
mathematics beyond what Brief 40 already proved, the all-`x` constant drops
from 64 to 59.  The numerical cover (`scripts/brief41_ws1_cover.py`) reproduces
the reviewer's 58.1 exactly: pieces 58.108 at cutover `2^39`, small range
57.841 — both constraints nearly binding.  The optional mod-2310 analysis
(adding `n ≢ 0, 5 (mod 11)`: density `9/154`, additive constant `1173/154`,
both derived by exact count) would give 55.9 numerically, but the per-residue
kernel computation behind such a proof is measured infeasible — `decide`
times out even on a single worst-case residue — so it is not formalised.

The new endpoints (`SophieGermain/AllX41.lean`, `RefinedInterval41.lean`):

| endpoint | constant | range | cover |
| --- | ---: | --- | --- |
| `piSG_le_59_of_two_le` | 59 | `x ≥ 2` | counting `x/14+79/14` below `2^39` + ten refined fixed intervals below `2^99` + `30` above |
| `piSG_le_60_of_two_le` | 60 | `x ≥ 2` | round intermediate, immediate from the 59 cover |

The worst piece is `(9; 40, 41)` at `≈ 58.11` (main term 96.1%, divisor
remainder 3.9%): the denominator main term is still the whole game.

**Workstream 2 — the loss ladder (numerics, finished result).**  The exact
truncated Selberg denominator `D(R) = Σ_{n : rad(n) ≤ R} sgH(n)` and every
rung of the ladder down to the proved uniform closed form are tabulated for
`k = 2…24` (`data/brief41_ladder.csv`, `docs/sg_loss_ladder.md`):

| k | D_exact | T(2,R) | sgHsum | HA | proved form |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 20.34 | 13.33 | 11.81 | 11.64 | 9.61 |
| 10 | 34.44 | 23.75 | 21.51 | 20.95 | 17.36 |
| 14 | 58.21 | 42.64 | 39.39 | 37.76 | 32.14 |
| 19 | 96.14 | 74.35 | 69.80 | 65.93 | 57.82 |
| 22 | 123.27 | 97.72 | 92.40 | 86.68 | 77.07 |

The losses are now localised precisely.  The multiplicative minorants cost
almost nothing (`sgHsum/HA ≤ 1.07`); the two structural losses are the
uniformisation step (`HA/proved ≈ 1.12–1.21` — the proved closed form captures
only about 81% of the minorant it comes from) and the nonsquarefree mass
beyond `n ≤ R` (`D/sgHsum ≈ 1.3–1.6`, spread over scales: even the truncation
at `n ≤ 64R` misses 7–10% of `D`).  The missing mass is dominated by powers
of 3 and by highly powerful `n` (80–85% of the gap has `n/rad(n) ≥ 8`).

The checkpoint arithmetic is sharp.  Even *perfect* capture of `sgHsum` caps
the all-`x` cover at 50.1 — the extension into nonsquarefree `n ∈ (R, 2R]` is
mathematically necessary, not optional.  Perfect capture of the `T(2,R)` mass
would reach 44.8, but the threshold is unforgiving: passing a cover of 50
requires capturing at least 88% of that mass in a uniform closed form, while
the only proved construction in existence captures 81% of the *base* sum and
the extension machinery (interval lower bounds — absent anywhere in the
project) would compound the same slack.  The quadratic-plus-linear shape is
not the bottleneck: the best uniform form of that shape valid over `k = 7…24`
would capture 99% of the exact mass.  The gap is entirely inside what the
discrete recursion-exact proof technology delivers — the true sum carries a
positive linear term (`c1 ≈ +0.19`) that the proved form (`c1 ≈ −0.215`) does
not, and no discrete proof strategy for it is known.  Kernel-checked finite
certificates are measured infeasible at any `k` (factorization-driven sums do
not reduce in the kernel even at 64 terms).  Per the brief's checkpoint rule,
the sharper-denominator formalisation was not started; the ladder stands as
the finished numerical result, with the exact remaining formalisation
obligations recorded in `docs/sg_loss_ladder.md`.

### Brief 42: the power-of-two-and-three family and the 46 endpoint

Upper-bound work only.  The loss-ladder analysis of Brief 41 showed the
denominator's missing mass is dominated by nonsquarefree `n`, powers of 3
above all.  Brief 42 captures a large part of that mass exactly, with no
interval machinery: the family

```
S(R) = { m, 2^a m, 3^b m, 2^a 3^b m : 1 ≤ a,b ≤ A, m coprime to 6, rad(m) ≤ R }
```

consists of integers whose radical is at most `R` (the powers of 2 and 3 cost
nothing in the radical), so its `sgH`-sum is a lower bound for the truncated
Selberg denominator `D(R)`.  Because `sgH` is completely multiplicative and
`sgH(2^a) = (1/2)^a`, `sgH(3^b) = (2/3)^b` exactly, the family sum factors:

```
Σ S_A(R) = C(R) + (1 − 2^{−A})·C(⌊R/2⌋) + 2(1 − (2/3)^A)·C(⌊R/3⌋)
           + 2(1 − 2^{−A})(1 − (2/3)^A)·C(⌊R/6⌋)
```

where `C(N)` is the coprime-to-6 `sgH` sum.  The four classes are disjoint by
the 2- and 3-adic factorization exponents, and the passage `A → ∞` is a
one-line limit (`tendsto_pow_atTop_nhds_zero_of_lt_one`), giving the full
coefficients `1, 1, 2, 2` — no interval lower bounds anywhere, exactly the
machinery the loss ladder said was missing.

The Step 1 exact tables (`data/brief42_family.csv`): the family at full
coefficients captures about 80–87% of the exact denominator —

| k | exact D | exact family | family with proved cop6 form |
| ---: | ---: | ---: | ---: |
| 7 | 20.34 | 17.25 | 13.98 |
| 10 | 34.44 | 29.69 | 24.54 |
| 14 | 58.21 | 51.24 | 43.06 |
| 19 | 96.14 | 86.35 | 73.41 |
| 22 | 123.27 | 111.79 | 95.47 |

Chaining with the proved coprime-to-6 estimate, the closed form for `k ≥ 7`:

```
D(2^k) ≥ (log 2^k)²/3 + c1·log(2^k) + c0 − 28·2^{−k}·((k log 2)/9 + t1)
```

with `c1 = 6t1 − (log 2 + 2 log 3 + 2 log 6)/9 ≈ 1.1327` — positive, which is
what the family preserves and the strip-2 form of Brief 39 lost — and
`c0 ≈ 0.680`.  The floor correction comes from `log(1 − x) ≥ −x/(1 − x)`
applied to `⌊R/3⌋ ≥ (R − 2)/3` and `⌊R/6⌋ ≥ (R − 5)/6`; the division by two
is exact.

The cover at cutover `2^33` (worst piece `(8; 35, 36)` at ≈ 45.30, small
range `x/14 + 79/14` at ≈ 43.02) gives the new endpoints
(`SophieGermain/AllX42.lean`, `RefinedInterval42.lean`):

| endpoint | constant | range | cover |
| --- | ---: | --- | --- |
| `piSG_le_46_of_two_le` | 46 | `x ≥ 2` | counting `x/14+79/14` below `2^33` + fourteen family-denominator intervals below `2^99` + `28` above |
| `piSG_le_50_of_two_le` | 50 | `x ≥ 2` | round intermediate, immediate from the 46 cover |
| `piSG_le_55_of_two_le` | 55 | `x ≥ 2` | round intermediate, immediate from the 46 cover |

The large range improves too (`SophieGermain/RefinedTail42.lean`).  With the
positive linear term the quadratic-only tail coefficient is exactly `1/3`
(Brief 40 needed `13/40` to absorb its negative linear term); the tail total
stays `26 + 1 + 1 = 28`, and the pieces on `[2^99, 2^160)` drop to ≈ 25.7–26.9,
so the `2^99` endpoint falls from 30 to 28:

| endpoint | constant | range | cover |
| --- | ---: | --- | --- |
| `piSG_le_28_of_two_pow99_le` | 28 | `x ≥ 2^99` | nine family-denominator pieces to `2^160` + the family `2^160` tail |
| `piSG_le_28_of_two_pow160_le_family` | 28 | `x ≥ 2^160` | dyadic exponent `57/160`, family denominator with `a = 1/3` exactly |

### Constants table: every public `piSG_le_*` declaration

Compiled by grepping the `SophieGermain/` sources.  All entries are upper
bounds; nothing here is a lower bound or an infinitude statement.

*All-range endpoints* — valid for every `x ≥ 2`:

| declaration | constant | range | proof route |
|---|---:|---|---|
| `piSG_le_46_of_two_le` | 46 | `x ≥ 2` | counting `x/14+79/14` below `2^33` + fourteen family-denominator intervals + `28` above `2^99` (Brief 42) |
| `piSG_le_50_of_two_le` | 50 | `x ≥ 2` | round intermediate from the 46 cover (Brief 42) |
| `piSG_le_55_of_two_le` | 55 | `x ≥ 2` | round intermediate from the 46 cover (Brief 42) |
| `piSG_le_59_of_two_le` | 59 | `x ≥ 2` | counting `x/14+79/14` below `2^39` + ten fixed refined-remainder intervals + `30` above `2^99` (Brief 41) |
| `piSG_le_60_of_two_le` | 60 | `x ≥ 2` | round intermediate from the 59 cover (Brief 41) |
| `piSG_le_64_of_two_le` | 64 | `x ≥ 2` | counting `x/10+6` below `2^32` + thirteen fixed refined-remainder intervals + `40` above `2^99` (Brief 40) |
| `piSG_le_70_of_two_le` | 70 | `x ≥ 2` | round intermediate from the 64 cover (Brief 40) |
| `piSG_le_80_of_two_le` | 80 | `x ≥ 2` | round intermediate from the 64 cover (Brief 40) |
| `piSG_le_84_of_two_le` | 84 | `x ≥ 2` | counting `x/10+6` below `2^38` + ten fixed refined intervals + `48` above `2^99` (Brief 39) |
| `piSG_le_100_of_two_le` | 100 | `x ≥ 2` | counting `x/10+6` below `2^44` + five fixed clean intervals + `48` above `2^99` |
| `piSG_le_110_of_two_le` | 110 | `x ≥ 2` | counting `x/6+3` below `2^35` + six fixed clean intervals + `48` above `2^99` |
| `piSG_le_150_of_two_le` | 150 | `x ≥ 2` | counting `x/2+2` below `2^24` + six fixed clean intervals + `48` above `2^99` |
| `piSG_le_200_of_two_le` | 200 | `x ≥ 2` | counting `x/2+2` below `2^24` + four fixed clean intervals + `48` above `2^99` |
| `piSG_le_20000_of_two_le` | 20000 | `x ≥ 2` | crude small-`x` counting + `8000` above `2^99` (Brief 30 chain) |

*Threshold endpoints* — valid for `x` above a dyadic or named threshold:

| declaration | constant | range | proof route |
|---|---:|---|---|
| `piSG_le_28_of_two_pow99_le` | 28 | `x ≥ 2^99` | nine family-denominator pieces to `2^160` + the family `2^160` row (Brief 42) |
| `piSG_le_28_of_two_pow160_le_family` | 28 | `x ≥ 2^160` | dyadic exponent `57/160`, family denominator `a = 1/3` exactly (Brief 42) |
| `piSG_le_30_of_two_pow99_le` | 30 | `x ≥ 2^99` | nine refined-remainder pieces to `2^160` + the refined `2^160` row (Brief 40) |
| `piSG_le_28_of_two_pow160_le` | 28 | `x ≥ 2^160` | dyadic exponent `57/160`, refined denominator `a = 13/40` (Brief 40) |
| `piSG_le_40_of_two_pow99_le` | 40 | `x ≥ 2^99` | fixed refined intervals to `2^160` + the `2^160` row (Brief 39) |
| `piSG_le_48_of_two_pow99_le` | 48 | `x ≥ 2^99` | fixed clean intervals to `2^128` + the `2^128` row |
| `piSG_le_40_of_two_pow128_le` | 40 | `x ≥ 2^128` | fixed clean intervals to `2^160` + the `2^160` row |
| `piSG_le_40_of_two_pow160_le` | 40 | `x ≥ 2^160` | dyadic exponent `57/160`, clean denominator (Brief 38) |
| `piSG_le_40_of_two_pow160_le_fallback` | 40 | `x ≥ 2^160` | same setup through the Brief 34 fallback denominator (provenance only) |
| `piSG_le_80_of_two_pow99_le` | 80 | `x ≥ 2^99` | Brief 35 fixed linear-loss intervals + the `2^160` row |
| `piSG_le_30_of_two_pow256_le` | 30 | `x ≥ 2^256` | dyadic exponent `51/128`, linear-loss denominator |
| `piSG_le_24_of_two_pow512_le` | 24 | `x ≥ 2^512` | dyadic exponent `21/50`, linear-loss denominator |
| `piSG_le_20_of_two_pow1024_le` | 20 | `x ≥ 2^1024` | dyadic exponent `23/50`, linear-loss denominator |
| `piSG_le_8000_of_two_pow99_le` | 8000 | `x ≥ 2^99` | Brief 30 original chain |
| `piSG_le_forty_of_sgSharperX0_le` | 40 | `x ≥ sgSharperX0` | Brief 30 original threshold |
| `piSG_le_forty` | 40 | `∃ x₀, ∀ x ≥ x₀` | existential form |

*Elementary and supporting statements* — parametric lemmas and small-range
counting bounds used by the routes above:

| declaration | constant | range | proof route |
|---|---:|---|---|
| `piSG_le_half_add` | `1/2` (+2) | all `x` | primes are `2` or odd |
| `piSG_le_sixth_add` | `1/6` (+3) | all `x` | residues mod 6 |
| `piSG_le_tenth_add` | `1/10` (+6) | all `x` | residues mod 30 |
| `piSG_le_fourteenth_add` | `1/14` (+79/14) | all `x` | residues mod 210, exact-count constant (Brief 40; unused at Brief 40, the small-range input of the Brief 41/42 covers below `2^39`/`2^33`) |
| `piSG_le_add_one` | — | all `x` | trivial counting `piSG x ≤ x + 1` |
| `piSG_le_card_add` | — | all `x` | residue-class card bound packaging |
| `piSG_le_card_add_two_ten` | — | all `x` | the same with the refined mod-210 count, exact complete-period counting; the input behind `piSG_le_fourteenth_add` |
| `piSG_le_of_small_range`(`_half`/`_sixth`/`_tenth`) | — | `2 ≤ x < 2^a` | counting + `(log x)^2 ≤ x` + `log x < a log 2` |
| `piSG_le_of_interval_numeric` | — | `2^a ≤ x < 2^b` | fixed interval with nine-digit `log 2` bounds |
| `piSG_le_of_fixed_dyadic_interval`(`_clean`) | — | `2^a ≤ x < 2^b` | fixed-`k` interval packaging |
| `piSG_le_of_denominator_bound` | — | parametric | unrestricted packaging |
| `piSG_le_const_mono` | — | — | enlarging the constant |
| `piSG_le_lambdaSquared_main_err` | — | parametric | parametric Λ² main/error split |
| `piSG_le_truncated_optimal_parametric` | — | parametric | truncated optimal weights, parametric error |
| `piSG_le_truncated_optimal_crude_error` | — | parametric | crude error form |
| `piSG_le_truncated_optimal_sharpened_error` | — | parametric | sharpened error `R²(2 log R + 1)⁵` |
| `piSG_le_truncated_optimal_refined_error` | — | parametric | refined error `R²·Q₆(log R²)` (Brief 40) |
| `piSG_le_of_denominator_bound_refined` | — | parametric | dyadic-cutoff packaging with refined error |
| `piSG_le_of_fixed_dyadic_interval_40` | — | `2^a ≤ x < 2^b` | fixed-`k` packaging with `Ecand_k` |
| `piSG_le_of_interval_numeric_40` | — | `2^a ≤ x < 2^b` | fixed interval, nine-digit `log 2` bounds |
| `piSG_le_of_fixed_dyadic_interval_refined` | — | `2^a ≤ x < 2^b` | fixed-`k` packaging with the refined denominator bound |
| `piSG_le_of_interval_numeric_refined` | — | `2^a ≤ x < 2^b` | fixed interval, refined constant, nine-digit `log 2` bounds |
| `piSG_le_of_fixed_dyadic_interval_42` | — | `2^a ≤ x < 2^b` | fixed-`k` packaging with the family closed-form denominator, `k ≥ 7` (the Brief 42 cover) |
| `piSG_le_of_interval_numeric_42` | — | `2^a ≤ x < 2^b` | fixed interval, family-denominator constant, nine-digit `log 2` bounds (the Brief 42 cover) |
| `piSG_le_add_one_add_siftedSum` | — | parametric | support split below the sieve height |

### Brief 44: the lower-bound route map (research and architecture, no theorem)

Brief 44 was a research and architecture brief, not a theorem brief.  Its
deliverable is `docs/sg_lower_bound_route.md`: a literature-verified answer to
the question *what is the shortest mathematically credible route from the
existing Sophie Germain infrastructure to a Chen-type almost-prime theorem*.
In one paragraph, its conclusion: the almost-prime target (infinitely many
primes `p` with `2p + 1` a product of at most two primes) is a theorem of the
published literature — the weighted Chen theorem for admissible pairs of
linear forms — so the only question is what machine-checking it costs.  The
finite weighting device and the local arithmetic are cheap; the linear sieve is
a substantial but self-contained formalization; and the single deep analytic
rock is a Bombieri–Vinogradov-type distribution estimate, which no proof
assistant has completed and which is a multi-year, landmark-scale effort.  The
project's explicit upper-bound machinery does not transfer to the asymptotic
problem.  The Sophie Germain conjecture itself (tier 3) remains mathematically
open, blocked by the parity barrier.  **No lower-bound theorem was proved in
this brief**; nothing in the constants tables changes.

The brief did machine-check the finite core of the argument, in
`SophieGermain/LowerBound/` — with no analytic input anywhere:

- `chenWeight2_pos_length_le_two` — the combinatorial heart of Chen's
  weighting device: an integer `m` coprime to the sieve product, with no
  squared prime factor in the weighting range, whose integerised Chen weight
  is positive must have at most two prime factors counted with multiplicity
  (the numerology `N < z·y³` abstracts the literature exponents);
- the two witness constructions behind it, the `w(m) ≤ 1` bound, and the
  restatement `chenWeight2_pos_isAlmostPrime` in the project's existing
  almost-prime language;
- the dimension-1 local facts of the transfer (`card_chenBadClasses_odd_prime`:
  one residue class per odd prime; `two_not_dvd_two_mul_add_one`: the prime 2
  never divides a sifted value) and the admissibility of the shifted pair
  `{n + 1, 2n + 3}` used by the literature application
  (`exists_admissible_residue_shifted_pair`);
- the conditional architecture isolating the analytic boundary:
  `ChenWeightedSieveInput` is a named, unproved hypothesis in the `SGDyadic`
  pattern bundling all deep analytic content, and
  `exists_prime_almostPrime_two_mul_add_one_of_chenInput` chains it to the
  conclusion — infinitely many primes `p` with `2p + 1` a `P₂` — using no
  analytic machinery.  The machine-checked chain is complete except exactly at
  the black box.

### Brief 45: the first positive lower bound — Brun's pure sieve, unconditional

Brief 45 delivers the project's first positive lower-bound result of any kind,
and — per the cross-system audit of Workstream 1, reported factually with no
priority claim — the first lower-bound sieve machine in any proof assistant:
Brun's pure (truncation) sieve in dimension 2, machine-checked end to end in
`SophieGermain/LowerBound/`, with no analytic input anywhere and no black-boxed
hypothesis.  The endpoint, exactly as machine-checked:

```
sg_brun_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (sgSurvivorCount x (sgBrunSieveLevel x) : ℝ) ≥
        c * x * (log (log x))^16 / (log x)^16
```

with the sieve level `sgBrunSieveLevel x = ⌊exp(log x/(320·log log x))⌋` explicit
in the statement and an explicit positive constant `c` in the proof.  What it
states: among `1 ≤ n ≤ x`, the survivors of the Sophie Germain congruence sieve
at level `z(x)` — the `n` with **no prime factor of `n(2n+1)` below `z(x)`** —
number at least a positive constant times `x·(log log x)^16/(log x)^16`, a
quantity tending to infinity.  What it does **not** state: anything about
`piSG`, about actual Sophie Germain pairs, or about bounded almost-primes.
Survivors are sieve candidates, not primes; the two error directions of the
sieve are exactly what the parity barrier protects.  The exponent `16` —
against the literature's classical `2` — is forced by the constant `8` in the
project's explicit prime-reciprocal input, as documented in
`docs/sg_brun_sieve.md` §6 D6; the classical rate would additionally carry the
`(log log)`-loss of the pure sieve that the linear sieve exists to remove.

The corollary the machinery honestly supports
(`sg_brun_omega_unbounded`): unboundedly many `n` have
`Ω(n(2n+1)) ≤ 3840·log log n` — the factor count of the product grows slowly
with `n`.  This is **not** a bounded almost-prime theorem, and nothing in the
project may be cited as one on its basis.

The chain, all unconditional: the alternating binomial identity (already in
mathlib) repackaged into subset language; the per-element truncated Möbius
evaluation; Brun's truncation inequality for the survivor count; the exact
arithmetic-progression distribution law from the existing CRT root-count
machinery; the main-term decomposition against the Euler product with a
Rankin-type tail bound; the product lower bound from the explicit
prime-reciprocal input; and the parameter assembly in which every "for large
`x`" of the literature becomes explicit monotone algebra driven by one
elementary exponential comparison.  The design decisions and the honest cost
retrospective — which confirm the route document's "weeks-scale" prediction
for this tier and its "multi-month expert effort" for the linear sieve — are in
`docs/sg_brun_sieve.md` §§6–8.

## 9. Classification summary

*This section is the Brief-45-era classification, written when Briefs 44–45
were the newest work and preserved unchanged for provenance. It predates the
entire lower-bound and analytic development of Briefs 46 onwards — the
exponent-2 Brun endpoint, the Chen-bridge decomposition, the large sieves,
the Bombieri–Vinogradov chain and the positive count — so its lists are not
the current classification. For the current unconditional/conditional
inventory use `docs/STATUS.md`; the brief-by-brief sections after this one
are the notebook's own record.*

### Unconditional Lean

- `sg_brun_lower_bound` — the Brief 45 endpoint above (survivor counts, not
  `piSG`), and `sg_brun_omega_unbounded`;
- definitions `IsSophieGermain`, `piSG`;
- `piSG_mono`, `exists_sophieGermain_gt_le_of_piSG_lt`;
- all local admissibility, local-density and positive singular-product theorems
  in `Admissibility.lean`;
- the congruence transport lemmas in `NTConnection.lean`;
- the sieve constructions and exact counting identities in `Sieve.lean`;
- the squarefree CRT root counts in `CRT.lean`;
- the exact congruence remainder bounds in `Remainder.lean`;
- the finite truncated optimal Selberg weight identities and coefficient bound
  in `SelbergOptimal.lean`;
- the finite parametric Selberg upper bound in `OptimalBound.lean`;
- the truncated-denominator lower bound in `DenominatorBound.lean`;
- the explicit asymptotic upper bounds, big-O statement and density-zero
  statement in `UpperBound.lean`;
- the uniform dyadic counting bound and reciprocal summability theorem in
  `Reciprocals.lean`;
- the exact Abel-summation identity in `Mertens.lean`;
- the almost-prime survivor structure in `AlmostPrime.lean`, the
  arithmetic-progression sieve in `SieveAP.lean`, the explicit upper Mertens
  estimates in `MertensUpper.lean`, and the factor-location survivor bounds in
  `SurvivorStructure.lean` and `SurvivorWidth.lean`;
- the prime-modulus Brun--Titchmarsh inequality in `BrunTitchmarsh.lean` and
  `BrunTitchmarshExplicit.lean`, and the full-population companion-factor
  interval bounds in `FullIntervalBound.lean`;
- the squarefree divisor-error estimate in `SharpenedError.lean`, the odd
  hyperbola denominator estimate in `Hyperbola.lean`, the integer
  rough-companion `Ω` bound and rough/`P₂` upper-scale bounds in
  `RoughCompanion.lean`, and the fixed-dyadic explicit constant
  `piSG_le_forty_of_sgSharperX0_le` in `SharperUpperBound.lean`.

### Conditional Lean, with named hypotheses

- `sgInfinite_of_forall_NT`, hypothesis: universal `NT`;
- `sgInfinite_of_NT_infinitely_often_mod_three_mul`, hypothesis: infinitely
  much `NT` in a suitable residue class;
- `sgInfinite_of_NT_infinitely_often_mod_fifteen`;
- `sgInfinite_of_NT_infinitely_often_in_class`;
- `sg_interval_of_NT_of_three_dvd_two_mul_add_one`, hypotheses: `NT q`,
  `3 ∣ 2q+1`, and compositeness of `4q+1`;
- `eventually_sg_interval_of_sgDyadic` and `eventually_NT_of_sgDyadic`,
  hypothesis: `SGDyadic`;
- `exists_prime_almostPrime_two_mul_add_one_of_chenInput`, hypothesis:
  `ChenWeightedSieveInput` (Brief 44 — a conditional almost-prime infinitude,
  not a proved lower bound);
- group-theoretic Sophie Germain endpoints such as `sophieGermain_sharp` and
  `sophieGermain_attained`, hypotheses: primality of the particular `q` and
  `2q+1`.

### Open or heuristic, not proved in Lean

- `SGInfinite`;
- `SGDyadic`;
- `ChenWeightedSieveInput` (the black-boxed analytic input of the Chen-type
  route, Brief 44);
- the Hardy–Littlewood/Bateman–Horn asymptotic;
- every lower-bound statement for `piSG`;
- the stronger statement that `2p+1` is prime infinitely often, as opposed to
  the Chen-type almost-prime alternatives.

### Computational only

- the counts, ratios and gaps in `data/brief29_sg_scan.csv`;
- the survivor-shape and smallest-prime-factor tables in
  `data/brief31_survivor_shapes.csv` and `data/brief31_spf_log_histogram.csv`;
- the full-population and survivor-comparison tables in
  `data/brief32_full_interval_summary.csv` and
  `data/brief32_full_interval_omega.csv`;
- the rough-companion distribution and heuristic-comparison tables in
  `data/brief33_rough_distribution.csv` and
  `data/brief33_rough_comparison.csv`;
- agreement with tabulated values in the checked finite range;
- all small-prime gap observations.

## Brief 46 — the external linear-sieve assessment (research brief, no theorems)

Brief 46 audited the external LeanPool linear-sieve formalization
(`docs/sg_extern_linear_sieve.md`): what it contains, whether it can be trusted as
existing mathematics, and what it changes for the tier-2 route. No Lean code was written;
the project library is untouched.

Verdict in two sentences: the formalization is the linear sieve at full strength for
Iwaniec's 1971 machine — faithful against the primary source, kernel-audited in this
project's own environment (3,795 declarations, standard axioms only) — but its remainder
is the classical per-divisor form, not the well-factorable form the Chen application
needs, and nothing in it touches the distribution estimates, which remain the rock of
the tier-2 route. The options document costs five responses (ignore, reference-guided,
port, depend, defer) without ranking them; the decision is the user's.

## Brief 47 — the exponent-2 Brun endpoint: the classical rate, machine-checked

Brief 45's endpoint carried exponent 16 on both logarithmic factors — not because the
sieve machine demands it, but because the project's explicit prime-reciprocal input
`Σ_{p≤z} 1/p ≤ 8·log log z + 20` has leading constant 8, and that constant propagates
to the exponent through the dimension-2 Euler product. Brief 47 replaced the input,
not the machine: a new self-contained proof

```
Σ_{p≤n} 1/p ≤ log log n + C        (leading constant exactly 1, C ≈ 3.74 explicit)
```

built from elementary algebra alone — the `Σ log k = Σ Λ(d)·⌊n/d⌋` swap, the prime
form `Σ_{p≤n} (log p)/p ≤ log n + log 4`, and a discrete Abel decomposition with a
loglog telescoping gap — no integrals, no little-o machinery, explicit constants
throughout (`BrunMertensRefined.lean`). Propagated through the unchanged Euler-product
skeleton this gives `V(z) ≥ c/(log z)²` — exponent exactly 2 — and the unchanged
Brief-45 assembly then delivers the classical Brun endpoint unconditionally:

```
sg_brun_lower_bound_exp_two :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      sgSurvivorCount x (sgBrunSieveLevel x) ≥ c·x·(log log x)²/(log x)²
```

with the sieve level `z(x) = ⌊exp(log x/(320·log log x))⌋` explicit in the statement,
as before. The honesty framing carries over unchanged: this is **not** `piSG`, and the
omega corollary (`Ω(n(2n+1)) ≤ 3840·log log n` for unboundedly many `n`) is **not**
bounded almost-primes — the factor count grows with `n`. The corollary is re-derived
from the exponent-2 endpoint alone (`sg_brun_omega_corollary_exp_two`,
`sg_brun_omega_unbounded_exp_two`); its constant is unchanged because it is sieve-level
geometry, never Mertens-exponent dependent. Brief 45's exponent-16 theorems remain in
place bit-identical — the project now carries both endpoints, documenting exactly
which input drives which rate.

## Brief 48 — the Chen bridge: the monolith decomposed into a machine-checked map

Brief 48 is a bridge brief: it proves no analytic estimate, ports nothing, and claims
no Chen-type theorem. What it does is turn the opaque `ChenWeightedSieveInput` — the
single proposition that bundled the linear sieve, the distribution estimates, the
switching argument, and the exception count into one positivity comparison — into a
transparent machine-checked map of obligations: every obligation named, every provable
connection proved, every gap explicitly visible in the dependency structure.

The honesty frame, stated as strictly as the brief demands:

- **The chain is conditional.** The infinitude conclusion requires exactly two named
  hypotheses, visible in the type signature of
  `exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap`: the distribution inputs
  (`ChenDistributionInputs` — the verbatim obligations of Matomäki–Shao Hypothesis 6.3
  plus the type-II input, unproved) and `chenL3MissingSpan` — the linear sieve machine
  with well-factorable remainder, which does not exist in this project and is a named
  gap, never bypassed.
- **The obligations are unproved.** The seven analytic obligations (large sieve,
  Siegel–Walfisz, type-I, type-II, well-factorable Bombieri–Vinogradov, almost-prime
  distribution, non-concentration) exist as Lean propositions — that is all. No
  analytic estimate was proved in this brief.
- **No Chen-type theorem is claimed.** Nothing here is a result about Sophie Germain
  primes or almost-primes in the unconditional sense.
- **The one unconditional theorem** is the exception bound: the squarefull exceptions
  of the Chen argument, in their precise domain and with their precise exceptional
  set, are at most `(2x+1)/(z−1)` — the literature's `O(x^{0.9})` at `z = x^{1/10}`,
  machine-checked elementarily, strictly sharper than the paper's crude shape because
  exact floor-division counting replaces the `x/q² + 1` slack. This is elementary
  counting — **not a lower-bound sieve result**, and it does not make the chain any
  less conditional.

What the map machine-checks, beyond the catalogue: the exact decomposition
`2·(weighted sum) = 2·S1 − S2 − T1 − 2·T2` with the correction sums in their switched
forms (the count-level shadow of Chen's switching argument — finite algebra, no
analytic content); the well-factorable rearrangement interface, including the fact
that the factorized weighted remainder *is* exactly a bilinear sum (cancellation
preserved — stronger than any triangle expansion); the refinement direction
`ChenSieveOutputInput → ChenWeightedSieveInput` — the transparent hypotheses imply
the old black box, never the reverse; and the consistency audit: the exponent
polytope of the parameter cluster is nonempty *with the literature's own parameters
as witness*, the margin hypothesis is load-bearing rather than decorative, and the
one open compatibility item (`chen_exception_dominance_open_item`) is a named blocker
rather than a silent gap. The stratification test the spec set passes: reading the
dependency structure, distribution estimates cannot be confused with the weighted
Chen inequality — the missing bridge sits between them, typed and named.

The design document with the full literature comparison (verdict: **different** —
neither formulation implies the other; the input is a faithful abstraction of the
proof's internal comparison, not of Theorem 6.4's statement) is
`docs/sg_chen_bridge.md`; the map module is
`lean/PsiQ2/SophieGermain/LowerBound/ChenMap.lean`.

## Brief 49 — the dominance blocker closed, and the L3 transformation specified

Brief 49 does two things, neither of which is a sieve result: it closes the one
outstanding unconditional obligation Brief 48 deferred — the exception-dominance
comparison — and it produces the specification of exactly what theorem would turn
the well-factorable distribution estimates into the four L2 sieve-output
hypotheses. The honesty frame, as strict as the brief demands:

- **The exception dominance is an asymptotic comparison theorem, not a sieve
  result.** `chen_exception_dominance_witnessed` inhabits what was the audit's
  blocker Prop: the literature-scale parameters `z(x) = ⌊x^{1/10}⌋`,
  `y(x) = ⌊x^{19/60}⌋` are exhibited, and the comparison
  `(2x+1)/(z−1) < c·x/(log x)²` is proved for every positive `c` by explicit
  inequality chaining — the power-log bound `log x ≤ 30·x^{1/30}`, thresholds
  `(2700/c+2)^{30}` and `48^{20}` visible in the proof, no asymptotic machinery,
  no nonconstructive compactness. This is real-analytic bookkeeping about
  explicit functions. **It proves nothing about primes, nothing about sieves,
  and nothing about the distribution of either.** Its content is that the
  chain's parameter cluster is non-vacuous and now hypothesis-free.
- **The chain's conditional status has not changed.** What remains conditional
  is exactly the analytic input: the four L2 sieve-output estimates, and the
  L4 distribution obligations upstream of them. The closure sharpens this
  visibly — the parameter cluster (ordering, numerology, growth, exception
  dominance) is now discharged by theorems everywhere it appears — but the
  machine-checked map's conditional content is untouched. The end-to-end
  artifact `chenWeightedSum_gt_exceptions_at_witness` makes the boundary
  exact: hypotheses are the four analytic estimates and the margin; everything
  else is theorem.
- **The L3 document is a specification, not an implementation.**
  `docs/sg_l3_transformation.md` answers what exact theorem — the linear sieve
  with well-factorable error term, instantiated in four distinct chains — would
  fill the named gap `chenL3MissingSpan`, with the formalization costs
  separated: the sieve functions, the rigorous numerics, and the arithmetic
  connection are separately priced, and the document states plainly that
  formalising the first two without the third proves nothing about sieves.
  No part of the machine was implemented; the decision itself is the
  reviewer's and the user's.
- **No Chen-type theorem is claimed, here or anywhere in the project.**

## Brief 50 — the additive large sieve, machine-checked

Brief 50 proves an unconditional inequality about finite exponential sums. The
honesty frame, as strict as the brief demands:

- **The large sieve is an inequality about exponential sums, not a distribution
  estimate.** `large_sieve_inequality` states that for every `a : ℕ → ℂ`
  supported in a window `[M, M + N)`, the sum over all Farey points `h/q`
  (`q ≤ Q`, `(h, q) = 1`) of `‖Σ aₙ e(hn/q)‖²` is at most
  `(Q² + 2π⌊N/2⌋) · Σ‖aₙ‖²`, and `large_sieve_inequality_uniform` gives the
  interface form `(πN + Q²)`. It has **no arithmetic content beyond the
  coprimality of Farey fractions**. It proves nothing about primes in
  arithmetic progressions by itself, and **advances no Chen-type claim**: it
  is infrastructure toward infrastructure.
- **The constant is the relaxed one, not the sharp one.** The classical
  sharp-adjacent constant `N + Q²` (and the Montgomery–Vaughan/Selberg
  `N − 1 + Q²`) is **not** proved. The Gallagher calculus route, taken through
  the integer centering, delivers `πN + Q²`; the audit (`docs/sg_large_sieve.md`
  §2.3) records why that is sufficient for the downstream use and why the sharp
  route is out of scope.
- **The obligation catalogue.** The canonical `largeSieve_obligation` (constant
  `N + Q²`) remains an **unproved** `Prop`, bit-identical. The amended
  obligation `largeSieveUniform_obligation` (constant `πN + Q²`) is a new
  declaration, **proved** as `largeSieveUniform_holds`; the canonical form is
  machine-checked to imply it (`largeSieve_obligation_implies_uniform`); the
  converse does not follow by comparing constants, since `πN > N`. The audit planned an in-place amendment; that would have changed
  a declaration pinned by the frozen Brief-48/49 fingerprints, so the
  amendment is by addition — recorded in the audit, mechanism only.
- **The chain's conditional status has not changed.** Nothing in the Chen chain
  consumed the large sieve as a hypothesis (audit §3). The conditional content
  of the machine-checked map is exactly what it was.
- **The proof, for the record.** Midpoint Sobolev (`midpoint_sobolev`, constants
  exactly `1/δ` and `1/2`) applied to `‖U‖²` on arcs of length `1/Q²` centred at
  the Farey points; the arcs summed over the circle with the wraparound arcs
  handled explicitly (`arc_sum_le_circle`); the cross term separated by integral
  Cauchy–Schwarz and the two Parseval identities (`cross_term_bound`).
- **Downstream.** `docs/sg_large_sieve.md` §6 records what consuming the theorem
  in the character-form large sieve would take, the gaps (primitive characters,
  the `q/φ(q)` weights), and the status of the claim that the relaxed constant
  propagates harmlessly into BV-type arguments — a documented expectation from
  the literature, not a machine-checked consequence.

## Brief 51 — the character large sieve and transfer audit: nothing proved, the reach mapped

**The frame, verbatim because it is the content**: this brief is an **audit**.
No analytic theorem was proved, no proof was attempted, and every new Lean
declaration is a `Prop` obligation — a shape of a statement, not a result.
Nothing in the brief is a distribution estimate or progress on prime
distribution.

- **The transfer route, decided.** The passage from the additive large sieve
  (proved in Brief 50) to the character form is **direct for primitive
  characters** — enlargement plus character orthogonality, both finite exact
  algebra; no duality argument and no Cauchy–Schwarz step anywhere, and the
  constant transfers losslessly. A misdescription in the Brief-50 audit
  ("Cauchy–Schwarz over `h`") was corrected in place.
- **The composite-modulus Gauss-sum norm finding.** `‖τ(χ)‖ = √q` for primitive
  `χ` at composite `q` **does** exist in mathlib at the pin — but its proof
  routes through the functional equation of Dirichlet L-functions. The
  elementary finite Fourier derivation is costed instead (small; every
  ingredient verified present by compilation).
- **The reach audit — the plain answer.** Hypothesis 6.3's level `x^{1/2−ε}`
  and shape lie within class (i): large sieve + Siegel–Walfisz + elementary
  bilinear identities. No spectral or Kloosterman technology, no zero-density
  input, and the dispersion method is not used in the verification chain the
  literature actually runs. **But** Siegel–Walfisz itself is class-(iii)
  mathematics (zero-free regions) and is **ineffective**: any Chen-type
  endpoint built on it would carry a non-effective threshold, ending the
  project's explicit-constants discipline at exactly that wall — the small
  moduli of the Bombieri–Vinogradov assembly. The Brun side is unaffected.
- **The interface.** `PsiQ2/SophieGermain/LowerBound/CharacterObligations.lean`
  registers five obligations: the character large sieve in the audit-fixed
  shape, the additive-to-character transfer as an explicit implication, the
  Gauss-norm interface with both discharge routes documented, the
  conductor-reorganization identity, and the bilinear distribution estimate in
  Harper's verbatim shape. The canonical `largeSieve_obligation` (`N + Q²`)
  is registered as an explicit open item with the Montgomery–Vaughan/Selberg
  route — un-obscured by the proved relaxed form.
- **The decision document.** `docs/sg_character_large_sieve.md` §6 prices the
  options — transfer (small), bilinear/BV machinery (large, class (i)
  throughout), the Siegel–Walfisz wall (dominant cost, kind-changing
  ineffectivity), the sharp sieve (optional), redirecting — and advocates
  none.

## Brief 52 — the character large sieve, proved: exact finite algebra, no arithmetic content

**The frame, verbatim because it is the content**: the character large sieve is
an **unconditional inequality about finite character sums**. Its proof is
exact finite algebra — character orthogonality and Gauss-sum norms — plus one
application of the additive large sieve of Brief 50. It is **not** a
distribution estimate, it proves **nothing** about primes in arithmetic
progressions, and Siegel–Walfisz remains untouched. The constant is the
relaxed one.

- **What is proved.** `characterLargeSieve_holds` in
  `PsiQ2/SophieGermain/LowerBound/CharacterTransfer.lean`: for `1 ≤ N`,
  `1 ≤ Q` and `a : ℕ → ℂ` supported on `[M, M+N)`,

      Σ_{q ≤ Q} (q/φ(q)) · Σ*_{χ mod q} ‖Σ_n aₙ χ(n)‖²  ≤  (πN + Q²) · Σₙ ‖aₙ‖²

  where `Σ*` ranges over primitive characters. The primary-constant form at
  `Q² + 2π⌊N/2⌋` is proved alongside (`characterLargeSieve_primary`) — the
  transfer is lossless, exactly as the Brief-51 audit predicted.
- **How.** Per modulus: the primitive expansion `χ(n)·τ(χ⁻¹) = Σ_h χ⁻¹(h)e(hn/q)`
  (exact, every `n`, coprime or not — non-coprime `n` need no case split because
  the expansion is an identity of finite sums), the Gauss norm `‖τ(χ⁻¹)‖ = √q`
  for primitive `χ` (mathlib's theorem, used as-is — the WS1 measurement found
  the import cost in the noise), character orthogonality over units, and
  enlargement from primitive to all characters (termwise nonnegative). Summed
  over `q ≤ Q` and closed by Brief 50's additive theorem. The edge case
  `q = 1` is silent throughout: the primitive characters mod 1 are exactly the
  trivial character, the machinery needs no special case.
- **The transfer as implication.** `additiveToCharacterTransfer_holds` proves
  the frozen implication-shaped obligation with the additive hypothesis left
  abstract — the transfer does not depend on Brief 50's specific proof, only
  on the additive inequality as an interface.
- **The conductor bookkeeping.** `conductorReorganization_holds`
  (`ConductorReorganization.lean`): the sum over all characters of all moduli
  `q ≤ Q` regroups exactly by conductor — each character is the induction of a
  unique primitive character of a divisor `d ∣ q`. Proved by induction on `Q`
  with mathlib's conductor machinery; consumed by the *next* brief, not by the
  transfer itself. The spec's fracture clause was **not** invoked.
- **What remains open, un-obscured.** The bilinear distribution estimate
  (type-II machinery), the canonical sharp sieve `N + Q²` (Montgomery–Vaughan
  route), Siegel–Walfisz and everything downstream of it. The Brief-51
  obligations that are now theorems: the character large sieve, the transfer,
  the conductor reorganization. Still obligations: the bilinear estimate and
  the Gauss-norm-as-elementary derivation (the interface is discharged by
  mathlib's L-function-route theorem instead — an architectural choice the
  audit documented, logically at standard axioms either way).

## Brief 53 — the coprime reduction (the first slice of the bilinear machinery)

Brief 53 opened the bilinear/Bombieri–Vinogradov machinery (Option B of the
Brief-51 decision document) with the coprime-form large sieve as its target.
The brief's own audit — written before any proof work, against the literature
read at the actual proof — found that the target is three to five brief-scale
workstreams, not one: the coprime variance sieve's proof exists nowhere in the
open literature in the needed form, and its arithmetic inputs (the divisor
sums `Σ r/φ(r)`, `Σ 1/φ(r)`, `Σ τ²`) are genuinely new formalization. The
fracture ladder fixed in advance was invoked: **the coprime reduction is
machine-checked in full; the sieve itself is not.** Nothing here is a
distribution estimate, nothing about primes in arithmetic progressions is
proved, and the type-II estimate is untouched.

- **What is proved** (`PsiQ2/SophieGermain/LowerBound/CoprimeReduction.lean`,
  all at standard axioms, all exact constants).

  *The variance identity, in classical form.*
  `variance_identity_coprime_classes`: for `1 ≤ q`,

      φ(q) · Σ_{(a,q)=1, a<q} ‖Z(q,a) − M_q‖²  =  Σ_{χ mod q, χ≠χ₀} ‖S(χ)‖²

  where `Z(q,a)` is the coefficient sum over `n ≡ a (q)` in the window and
  `M_q = φ(q)⁻¹·Σ_{(n,q)=1} aₙ` is the coprime mean. **Exact — an equality,
  not an inequality** — and in exactly the shape the literature consumes.
  The proof is the dual of Brief-52's Parseval: the primitive expansion at
  units, first orthogonality over points (mathlib's finite-ring character
  sums), then unscaling and the coprime-class reindexing.

  *The imprimitive reduction.* `characterSum_changeLevel_expansion`: for `χ`
  mod `q` induced by `χ₀` mod `d ∣ q`,

      S(χ) = Σ_{e|q} μ(e) χ₀(e) Tₑ(χ₀)

  exact, by the Möbius coprimality expansion `1[(n,q)=1] = Σ_{e|(n,q)} μ(e)`
  and dilation multiplicativity — the precise point where divisor-function
  losses enter the general-sequence theory. And
  `norm_sq_characterSum_changeLevel_le`: `‖S(χ)‖² ≤ τ₀(q)·Σ_{e|q} ‖Tₑ(χ₀)‖²`,
  the triangle inequality plus counting Cauchy–Schwarz.

- **Why this is not the coprime large sieve.** Between the coprime reduction
  and the sieve stands the divisor bookkeeping: the arithmetic inputs
  `Σ_{r≤R} r/φ(r) ≤ eR`, `Σ_{r≤R} 1/φ(r) ≤ e(1+log R)`,
  `Σ_{m≤N} τ(m)² ≤ N(1+log N)⁴` — none at the pin, each hundreds of lines of
  divisor-sum formalization — and the absorption step that consumes them.
  That absorption is exactly what keeps logarithms out of the part-1 bracket,
  so there is no cheaper path through cruder bounds. The audit's pricing
  (1900–3100 lines total) was confirmed by contact: C1+C2 alone cost ~500.
- **The sharp-constant separation, confirmed.** No step of the reduction
  consumes the sharp `N + Q²`; the character sieve enters the (unbuilt)
  assembly only as a black box whose constant passes through verbatim. The
  canonical `largeSieve_obligation` stays an open, separate item.
- **What remains open, un-obscured.** Everything downstream of the arithmetic
  inputs: the coprime sieve parts 1 and 2, the type-II estimate, and the
  frozen `bilinearDistribution_obligation`. The equidistribution hypothesis
  in that obligation is an assumed hypothesis, not a theorem about primes;
  Siegel–Walfisz — its discharge for the primes' own coefficient sequence —
  remains the wall, untouched.

## Brief 54 — the divisor-arithmetic inputs, machine-checked: every row of the consumption table

Brief 54 took up the fracture point of Brief 53: the arithmetic inputs (C3)
that the coprime large sieve consumes. The brief's consumption audit
(`docs/sg_character_large_sieve.md` §10) fixed the exact rows backwards from
the assembly's consumption sites before any proof work; the proofs were then
carried out row by row. **Every row of the consumption table is now a proved
theorem at exactly the strength the audit fixes** — all unconditional,
elementary divisor-sum manipulation, explicit constants, no analytic input.
Nothing here is a distribution estimate; nothing about primes in arithmetic
progressions is proved; the coprime large sieve itself and everything
downstream remain open.

- **What is proved** (`PsiQ2/SophieGermain/LowerBound/DivisorArithmetic.lean`,
  all at standard axioms).

  *L1*: `sum_div_totient_le_exp_mul` — `Σ_{r≤R} r/φ(r) ≤ e·R` with the
  constant exactly Euler's number. *L2*:
  `sum_inv_totient_le_exp_mul_one_add_log` — `Σ_{r≤R} 1/φ(r) ≤ e(1+log R)`.
  Both route through the divisor expansion `r/φ(r) = Σ_{k|r} μ²(k)/φ(k)`
  (machine-checked from the Euler product through the squarefree reindexing),
  the exact divisor-multiple swaps, the Euler-product majorization by
  prime-support injection, and telescoping `Σ_{n≥2} 1/(n(n−1)) = 1` — no
  analytic input anywhere, no use of primality beyond the definition.

  *L3*: `Nat.totient_super_multiplicative` — already in mathlib, inventory
  confirmed. *L7*: `tau_mul_le` — divisor-count submultiplicativity from the
  prime-factorization product formula.

  *L4*: `sum_tau_sq_le` — `Σ_{m≤N} τ(m)² ≤ N(1+log N)⁴`. The audit had
  priced the classical fourfold-divisor comparison `τ² ≤ τ₄`; the actual
  proof found a cheaper route the audit's discipline sanctions — expand one
  copy of `τ` as a divisor sum, swap, apply τ-submultiplicativity (L7), and
  use the τ-harmonic bound `Σ_{t≤Y} τ(t)/t ≤ (1+log Y)²` twice. No `τ₄`
  anywhere.

  *L5*: `dyadic_series_exact` — the exact closed form
  `Σ_{j≤J} (j+2)²/2^j = 22 − (J²+8J+18)/2^J` by induction, hence
  `dyadic_series_le_26`: the dyadic absorption constants are bounded by 22
  (the table allowed any explicit `K ≤ 26`).

  *L6*: `sum_tau_div_totient_le` — `Σ_{m≤X} τ(m)/φ(m) ≤ e(1+log X)³` by the
  audit-sanctioned direct multiplicative route: the divisor expansion of
  `m/φ(m)`, the two-variable swap, τ-submultiplicativity, the τ-harmonic
  bound, the crude `τ(k) ≤ k` absorption, and L2.

- **What this is not.** The coprime large sieve part 1 is **not** proved:
  between the rows and the sieve stands the assembly — the dyadic absorption
  arrangement of audit §10.2, the rearrangement over conductor blocks, the
  absorption of the divisor weights by exactly these rows. The WS3 entry
  condition (every row proved at strength) now holds; the assembly itself —
  costed at 500–900 lines of the most intricate finite bookkeeping the
  project has attempted — was not entered in this brief's session and is the
  immediate next workstream's content. The sharp sieve constant, the
  type-II estimate, and Siegel–Walfisz are all untouched, exactly as before.

## Brief 55 — fracture, honestly recorded: the expansion arrangement is structurally insufficient

Brief 55 was the single-theorem assembly brief: the coprime large sieve part 1
at the exact `C₁·Q(Q+N)·Σ‖aₙ‖²` shape. It ended in the fracture its own spec
contemplated — **nothing is proved, no Lean was written, and the failure is
documented rather than papered over**. The full record is
`docs/sg_character_large_sieve.md` §12.

- **What was established on paper** (§12.1–12.7). The normalization resolves
  favorably: the `φ(q)`-weighted target converts through the machine-checked
  variance identity into the unweighted character sum at zero cost. The chain
  after the variance identity, conductor reorganization, and imprimitive
  expansion is solid bookkeeping. One half of the sieve bracket — the `Q²`
  part — provably closes: the dyadic block sums converge geometrically and
  the mass weight `Σ_{e|n} τ(e)/e² ≤ ζ(2)²` is a clean absolute constant.

- **Why it fractally fails anyway** (§12.8, the bounded-scope attack). The
  `N`-part of the bracket leaks `(1+log Q)²` through the small-dilation
  channels, and the bounded-scope investigation proved this is **intrinsic**:
  the divisor-chain sum `Σ_{k≤Y} τ(ek)` genuinely has size `~τ(e)·Y·log Y`
  (numerically confirmed at ratio 1.0–3.1), so one power of logarithm survives
  *any* refinement of the estimates. Meanwhile the theorem itself is
  numerically confirmed at the exact `Q(Q+N)` shape (ratio stable at
  0.02–0.06 across doubling for every adversarial sequence family tested).
  Conclusion: **no arrangement passing through per-level divisor expansions
  can prove it** — the correct classical arrangement must work differently.
  Two further structural facts were isolated: pointwise induced/primitive
  comparison is false (cancellation-breaking gives ratios up to 170×), but
  character-averaged induced mass is conserved (mean ratio 0.5–1.2); and the
  target admits the exact character-free form
  `Σ_q φ(q)·Σ_{(a,q)=1}|Z(q,a)|² − Σ_q|X_q|²`.

- **The honesty frame, unchanged.** The coprime large sieve part 1 is
  unproved. There is no Bombieri–Vinogradov estimate, no type-II machinery,
  no new lower bound for prime pairs, no infinitude result for Sophie
  Germain primes anywhere in this project. **The Brun survivor lower bound
  remains the project's only unconditional lower-bound result.** The
  machine-checked pieces (variance identity, conductor reorganization,
  imprimitive expansion, divisor arithmetic L1–L7, character sieve at both
  constant forms) remain proved and available; whether the correct
  arrangement consumes them or orphans them is a question the literature
  extraction of the next brief answers with evidence, not sentiment.

## Brief 56 — the classical proof does not exist, because the theorem is elementary: extraction and re-targeting

Brief 56 was the literature-acquisition and audit brief: read the classical
proof of the coprime large sieve part 1 from Montgomery–Vaughan and the
primary literature, extract it faithfully, and re-fix the Lean target. **No
proof of any arrangement step was attempted or produced; nothing
distributional advances.** The full record is `docs/sg_character_large_sieve.md`
§13.

- **The escalation is exhaustive and negative** (§13.4). Montgomery–Vaughan
  Vol. 2, Vaughan's survey and 2025 slides, Koukoulopoulos GSM 203 chapters
  25–26, the BDH literature — all opened and read at the specific statements:
  the additive coprime large sieve and the primitive character sieve are
  proved everywhere; the general-sequence coprime *variance* form is proved
  **nowhere**. Every composite-modulus treatment either restricts to primes
  or relegates the imprimitive bookkeeping to exercises. Harper–Soundararajan
  2016 (arXiv:1602.01984) supplied the structural key — the character-free
  divisor-lattice inversion connecting variance to coprime additive energies
  — and confirms in print that character-based arguments "can only be made to
  work (straightforwardly) when aₙ = Λ(n) or for other sequences without small
  prime factors", exactly the project's Brief-55 finding.

- **Why no classical proof text exists: the statement is elementary** (§13.6,
  §13.9). While re-extracting Harper's exact statement positionally (the
  weight is `q`, read not recalled), the brief discovered — and verified
  algebraically and numerically — that Theorem 7.2 part 1 is provable in five
  lines with constant 1: variance expansion, per-class Cauchy–Schwarz with the
  class count `N/q + 1`, the coprime-class partition, multiplication by `q`,
  finite summation. No sieve, no characters, no coprimality detection, no
  divisor expansions. Four hundred adversarial numerical trials produced no
  violation, and point-mass sequences realize the order, so the trivial bound
  cannot be uniformly improved. The depth of the BDH/Montgomery/Hooley
  literature is entirely about *beating* this trivial scale for specific
  structured sequences — for a general sequence, the trivial bound is the
  correct order. **The genuine sieve content of Harper's Theorem 7.2 lives
  entirely in its part 2**, which is out of scope here.

- **What this means, stated plainly.** The Brief-55 fracture was an artifact
  of the character/dilation proof path, not of the theorem: the intrinsic
  logarithm of the divisor-chain arrangement is real but irrelevant, because
  the correct proof has no divisors in it. The Brief-53/54 machinery —
  variance identity, imprimitive expansion, divisor rows L1–L7 — is exact,
  correct, machine-checked mathematics that no step of the correct
  arrangement of part 1 consumes. It is orphaned for this target; sunk cost
  is not hidden.

- **The re-targeting** (§13.10). The `§10.1` target was mis-fixed with the
  `φ(q)` weight — chosen for compilability, weaker than Harper's `q`-weighted
  statement. The re-fixed target `coprimeVarianceLargeSieve_obligation` is
  now registered in `lean/PsiQ2/SophieGermain/LowerBound/CoprimeVarianceObligation.lean`:
  Harper's verbatim `q`-weighted statement with explicit constant 1 and
  bracket `Q·(Q+N)`, compile-only, **no proof**. The arrangement plan is
  costed honestly at 400–800 lines of finite algebra glue — against the
  1900–3100 lines the character route was costed at, and closing the exact
  literature statement rather than a weakening.

- **The honesty frame, unchanged.** The coprime large sieve part 1 remains
  unproved — the obligation is a `Prop`, nothing more. There is no
  Bombieri–Vinogradov estimate, no type-II machinery, no new lower bound for
  prime pairs, no infinitude result for Sophie Germain primes anywhere in
  this project. **The Brun survivor lower bound remains the project's only
  unconditional lower-bound result.** One literature uncertainty is recorded
  honestly: Vaughan's 1998a/b papers (the canonical general-sequence variance
  references) are paywalled and unread; the elementary proof stands on its
  own correctness regardless of what they contain.

## Brief 57 — the coprime large sieve part 1, machine-checked: an elementary inequality, honestly framed

Brief 57 was the single-theorem proof brief: discharge the frozen
`coprimeVarianceLargeSieve_obligation` by exactly the elementary arrangement
written down in Brief 56 (`docs/sg_character_large_sieve.md` §13.9.2). **It is
now a machine-checked theorem**: `coprimeVarianceLargeSieve_holds` in
`lean/PsiQ2/SophieGermain/LowerBound/CoprimeVarianceProof.lean`.

- **What is proved, precisely.** For arbitrary complex coefficient sequences
  `aₙ` in a window of length `N`, and every `Q ≥ 1`: the `q`-weighted sum
  over moduli `q ≤ Q` of the coprime-class variance of the windowed class
  sums about the coprime mean is at most `Q·(Q+N)` times the total squared
  mass — constant exactly `1`, delivered in the sharper form
  `NQ + Q(Q+1)/2`. The frozen obligation was proved **exactly as written** —
  no restatement, no weakening, no added hypothesis; its support hypothesis
  is part of the frozen shape and is unused, as the audit predicted.

- **What kind of theorem this is — read this before reading anything else
  into it.** The proof is *elementary* in the strict sense: finite
  Cauchy–Schwarz per residue class, the coprime-class partition of the
  window, and finite arithmetic. **No large sieve enters it** — no
  characters, no exponential sums, no coprimality detection, no divisor
  expansions anywhere in the proof. It is not a distribution estimate, not a
  Bombieri–Vinogradov-type result, and it says nothing about primes in
  arithmetic progressions. Its content is exactly as deep as the trivial
  counting bound on residue classes in an interval — which is to say, not
  deep at all; Brief 56 established that this is precisely why no classical
  proof text exists.

- **The construction, for the record.** The count bound is proved in the
  exact nat form `card ≤ N/q + 1` by induction on the number of length-`q`
  blocks — no division algebra anywhere — with the real-cast chain through
  `Nat.cast_div_le` making the final arithmetic exact. The variance expansion
  is exact finite algebra over the coprime-class finset. The per-modulus
  assembly chains them with the class partition; the `q = 1` edge falls out
  uniformly (totient 1, single class, deviation zero — no patching). Total:
  539 lines, inside the 400–800 costing; the friction was exactly where the
  spec predicted (the count bound) and nowhere else.

- **What remains open, un-obscured.** Part 2 of Harper's Theorem 7.2 — the
  equidistribution-conditional improvement, where the genuine sieve content
  lives — the type-II estimate, Vaughan's identity, the Bombieri–Vinogradov
  assembly, Siegel–Walfisz: all exactly as open as before this brief. The
  character machinery of Briefs 51–54 remains proved and now has its first
  prospective consumption site in the part-2 arrangement. **The Brun
  survivor lower bound remains the project's only unconditional lower-bound
  result.** Nothing here is evidence toward the Sophie Germain conjecture.

## Brief 58 — the deep-half extraction: what the literature does not contain

Brief 58 was a pure literature-and-audit brief: extract the classical proofs
of Harper's Theorem 7.2 part 2 (the equidistribution-conditional improvement
of the coprime variance) and Proposition 7.4 (the type-II bilinear estimate),
verify the frozen `bilinearDistribution_obligation` against them, and scope
the proof briefs. **No proof of any step was attempted; nothing is machine-
checked in this brief; nothing distributional advanced.** Everything is in
`docs/sg_character_large_sieve.md` §14.

- **The headline finding, stated plainly.** The classical proof of part 2
  exists in no accessible source — not as a gap in the project's access but
  as a fact about the literature. Harper's notes omit it ("works exactly like
  the various proofs we have already seen, but translating from exponentials
  to Dirichlet characters"); every classical treatment (Koukoulopoulos ch.
  26, Davenport §28, Montgomery–Vaughan ch. 19–20) carries the mechanism only
  inside primes-specific applications, where the small-conductor input is a
  theorem about primes and the induced-character correction collapses onto
  prime divisors. The state-of-the-art general-sequence literature (Vaughan
  1998, Hooley's Criterion U lineage, surveyed in Harper's own 2024 paper)
  proves variance *asymptotics* under infinitary axioms — a different object.
  The theorem as Harper states it — finite window, root-mass-scaled input at
  strength `R⁴`, `log³Q/R` improvement — is his pedagogical abstraction, and
  its proof is written nowhere.

- **What IS extracted, completely.** (i) The additive template — Harper's
  Lemma 6.9/6.10 — line by line: the variance-Parseval identity, the
  lowest-terms regrouping with unchanged primitive objects, the `Q/r`
  multiplicity, the dyadic sieve at large conductors, the geometric
  cancellation engine at small ones. (ii) Proposition 7.4 — line by line:
  worst-class reduction, the convolution decomposition, the
  Cauchy–Schwarz separation, the v-part consumption of part 2 (where the
  `q`-weight is consumed — proof-level corroboration of Brief 56's weight
  decision), the u-part mean via `Σ1/φ(q) ≪ log Q` (the project's
  machine-checked divisor arithmetic), the u-part deviation consuming
  **Theorem 22** — part 1 has its first consumption site. (iii) The
  translation inventory: exactly which pieces of the character mechanism are
  machine-checked (variance identity, conductor reorganization, dilation
  expansion, primitive large sieve, divisor arithmetic — essentially all of
  Briefs 51–54) and exactly which piece exists in no text.

- **The precise gap, named.** One step: the small-conductor dilation
  arrangement — how the Möbius-dilation pieces of induced character sums are
  bounded for a general sequence, whether trivial bookkeeping amortizes into
  the `log³Q` slack. Everywhere else the machinery is machine-checked or
  standard finite algebra. The re-scoping options — reconstruction brief,
  bounded additive-route investigation, further literature escalation,
  advancing independent fronts — are enumerated in §14.11.3 for the reviewer.

- **The frozen-obligation fidelity verdict.** `bilinearDistribution_obligation`
  is faithful to Harper's statement — the strong form. But the strong form is
  not consumable through any proof that exists in writing: Harper's written
  proof delivers only the weaker bound, the strong bound requires the
  internals of the unwritten part-2 proof, and even the weaker form consumes
  part 2 directly — no form of the type-II estimate escapes the missing
  piece. The obligation is not defective; the literature's proof is absent.
  No obligation adjustments were registered: the exact target-shape question
  (literal `log³` vs existential constants) is itself part of the re-scoping,
  and the exponent bookkeeping in Harper's own sketch (`log⁴`/`log⁵` shapes)
  makes literal registration premature.

- **The honesty frame, unchanged.** Nothing in this brief is a theorem.
  Nothing distributional is proved; there is no new lower bound for prime
  pairs or prime tuples; no Sophie Germain infinitude consequence exists or
  is approached by this brief. **The Brun survivor lower bound remains the
  project's only unconditional lower-bound result.**

## Brief 59 — the frame decision: the Koukoulopoulos route, on evidence

Brief 59 was an audit-and-decision brief — **no proof formalized, no Lean
file touched anywhere**. Four candidate frames for the type-II distribution
input were investigated in parallel; the output is a decision with evidence,
not a theorem. Everything is in `docs/sg_character_large_sieve.md` §15.

- **What the extraction found.** Koukoulopoulos' Theorem 26.6 — the
  general-sequence bilinear character-sum estimate — is fully proved in the
  book and consumes *nothing* beyond the primitive-character large sieve,
  which the project already holds machine-checked (Brief 52). No
  Siegel–Walfisz, no equidistribution input, no distribution hypothesis of
  any kind enters it: the answer to the workstream's critical question was
  vacuously yes. The small-conductor limb (Theorem 26.4) is where
  prime-distribution input enters, with the coprimality restriction carried
  inside the input — the exact shape the eventual type-I derivation
  naturally produces.

- **What well-factorability buys.** The decisive structural finding: for
  convolution sequences the coprimality restriction factors into the
  coefficients by exact multiplicativity — `1_{(kl,r)=1} =
  1_{(k,r)=1}·1_{(l,r)=1}` — so the Möbius dilation expansion of Briefs
  55/58 *never appears* in the type-II machinery. The obstruction that
  killed the general-sequence arrangements is defused exactly, and the
  conductor-multiplicity bookkeeping costs convergent or single-logarithm
  series. Separately, the modern Chen literature consumes distribution
  input in well-factorable-weighted form, not max-over-class form — the
  frozen `bilinearDistribution_obligation` is faithful but strictly
  stronger than the consumption requires.

- **What the bounded tests found.** The Harper reconstruction (WS3): the
  `log³Q` budget structure is coherent (one log for τ-multiplicity, one
  dyadic, one for φ-weights — the last being machine-checked arithmetic),
  but the arrangement fails structurally upstream of all bookkeeping — the
  dilation pieces live on multiples of `e`, a population disjoint from
  every coprime class, so Harper's literal input cannot control them. The
  notes' "routine translation" is therefore non-mechanical at best. The
  additive route (WS4): documented kill — the input-transfer obstruction is
  invariant under the change of frame, and the Ramanujan correction's
  propagation remains unmapped.

- **The decision: adopt the K-frame.** Criterion-by-criterion under the
  reviewer's rule (weakest assumptions, exact strength, shortest defensible
  path — never code reuse): the K-frame assumes nothing the Chen input
  does not already need, delivers exactly the consumed strength, and every
  mechanism piece exists in written literature. Consequences registered:
  the input interface re-pinned in restriction-aware well-factorable form;
  no obligations registered or adjusted in this brief.

- **The honesty frame, unchanged.** Nothing in this brief is a theorem;
  nothing distributional is proved; there is no new lower bound for prime
  pairs or prime tuples; no Sophie Germain infinitude consequence exists or
  is approached. **The Brun survivor lower bound remains the project's
  only unconditional lower-bound result.**

## Brief 60 — the K-frame interface, typed and audited (not a proof)

Brief 60 was an interface-and-scope brief: **the only Lean content is the
compile-only contract** `KFrameInterface.lean` — definitions and `Prop`
registrations, no proofs, no proof attempts, no obligation discharged. The
honesty frame is unchanged: nothing distributional is proved, and the Brun
survivor lower bound remains the project's only unconditional lower-bound
result.

- **What the contract types.** The K-frame inputs exactly as Brief 59's
  decision fixed them: the prime-convolved well-factorable class extracted
  as a named definition; `typeIICharacterSum_obligation` — Koukoulopoulos
  Theorem 26.6 verbatim, the formalization target of the large-conductor
  limb, *not* a genuine analytic input (its only non-elementary input is
  the machine-checked character sieve); and
  `smallConductorInput_obligation` — the genuine analytic obligation in
  Theorem 26.4's exact shape: coprimality restriction inside, log-power
  moduli, uniformity in the restriction parameter, the interface the
  eventual type-I/Siegel–Walfisz derivation must supply. Every design
  decision documented in the file header with verbatim source anchors.

- **The dependency map.** Every contract component classified: the
  character sieve input discharged at exact shape (constant-relaxed, the
  relaxation inert); the 26.6 engine elementary-on-discharged-inputs; the
  linear sieve machine elementary formalisation; the small-conductor input
  genuinely analytic and ineffective; and the spec's explicit question
  answered — **yes, the literature-derived proof requires the Vaughan
  decomposition**, at exactly the point where the prime sequence acquires
  convolution structure; it is finite algebra, independent in kind.

- **The assembly audit.** The four instantiation chains thread exactly
  against the typed obligations — level, savings, uniformity all verbatim;
  two mismatches found, both in the safe direction (input stronger than
  consumption). Iwaniec 1980 was read directly this time (it was in scratch
  all along, scanned): the error term is bilinear-factorized in the
  original; the every-split well-factorable packaging is the Opera
  refinement — matching what the project types. The exact list of
  membership/decomposition obligations the consumption requires is recorded
  in §16.3 — internal lemmas of the sieve machine, not analytic inputs.

- **The costing.** The 26.6 core: 1500–3000 lines, the truncated Perron
  estimate the dominant uncertainty (its proof is contour-shifting, not
  contour-free; no Perron formula exists in mathlib; the project's Sobolev
  machinery is not a substitute; dropping the max-over-y does not help —
  all recorded). The first theorem provable without new analytic
  assumptions: **`typeIICharacterSum_obligation` itself**, with its full
  input inventory — the next proof brief's target candidate.

- **The honesty frame, unchanged.** Nothing in this brief is a theorem;
  the typed obligations are registrations, never assumptions in use; no
  distribution estimate is advanced; no Sophie Germain infinitude
  consequence exists or is approached.


## Brief 61 — the type-II character-sum estimate, machine-checked in the form the proof gives

Brief 61 was a proof brief: it machine-checked Koukoulopoulos' Theorem 26.6
proof — the type-II character-sum estimate — following the fixed §15.1
arrangement line by line. The honesty frame is unchanged and bears
repeating in full: **this is a general-sequence inequality, not a
distribution estimate, with no prime content anywhere** — `f` and `g` are
arbitrary finite-support arithmetic functions, nothing in the statement or
the proof mentions primes, and nothing about Sophie Germain pairs is
advanced. The Brun survivor lower bound remains the project's only
unconditional lower-bound result.

- **The proved endpoint**
  (`lean/PsiQ2/SophieGermain/LowerBound/TypeII.lean`):
  `typeIICharacterSum_holds_QsqrtM` — for `1 ≤ M`, `1 ≤ N`, `2 ≤ x`,
  `1 ≤ Q` and `f g : ℕ → ℂ` supported on `[1, M]`, `[1, N]`,

  ```
  Σ_{q≤Q} (q/φ(q)) Σ*_{χ mod q} max_{y≤x} ‖Σ_{n≤y} (f∗g)(n)χ(n)‖
    ≤ 150 · (√(MN) + Q√M + Q√N + Q²) · (log x) · ‖f‖₂ · ‖g‖₂
  ```

  with the constant **150 explicit**: the Perron main term contributes
  `(e²/2π)·9·π = (9/2)e² ≈ 33.25` through the sieve-factor expansion and
  the logarithmic integral `∫_{-x²}^{x²} dt/max{1/log x, |t|} ≤ 2 + 6 log x
  ≤ 9 log x`; the Perron error contributes `10e²/log 2 ≈ 106.59` after the
  truncated lengths are absorbed by `√(M'N') ≤ x`, the factor
  `(x + ½)/x ≤ 5/4`, and the conversion of the error into the `log x`
  shape through `log x ≥ log 2`; the sum `≈ 139.84` is bounded by 150
  (`typeII_constants_le_150`). The sole non-elementary input is the
  machine-checked character large sieve `characterLargeSieve_holds`,
  applied twice per `t` through the twisted second moment
  `twisted_second_moment` — exactly the input inventory the Brief-60
  dependency map predicted.

- **The bracket discrepancy, recorded plainly.** The frozen
  `typeIICharacterSum_obligation` (Brief 60) carries the bracket
  `√(MN) + √(MQ) + √(NQ) + Q²`. What the proof arrangement produces is the
  weaker bracket `√(MN) + Q√M + Q√N + Q²` — the expansion of
  `√((Q²+πM)(Q²+πN))`. The reviewer's numerical test found the frozen form
  very probably false as written (the ratio against it grows like
  `√Q/log Q` on a primitive-character test sequence). The source was
  re-opened for this brief: Theorem 26.6, book page 283 (GSM 203), states
  the bracket with the second and third radicals' vinculums extending over
  `M` and `N` only — the verbatim reading is

  > `(√MN + √M Q + √N Q + Q²)(log x)‖f‖₂‖g‖₂`

  — that is, `Q` *outside* the radical, matching what the proof's own
  expansion produces and what is machine-checked here. The extraction that
  fed the frozen obligation misread the vinculum extents. **`typeIICharacterSum_obligation`
  is not discharged — not here, not anywhere** — and nothing downstream
  was touched; how the frozen obligation and its consumers are corrected
  is the reviewer decision the checkpoint protocol assigned to the next
  brief.

- **What was machine-checked, in arrangement order** (all in
  `TypeII.lean` unless noted): the truncated Perron lemma
  (`perron_lemma`, `perronMean_one_sub_half`, `Analytic/Perron.lean`) —
  contour deformation with the removable singularity peeled off, the
  horizontal/vertical boundary estimates, and the arctan elementary
  calculus, with no contour integration machinery beyond FTC on line
  segments; the support reduction, the half-integer discretization, the
  hyperbola rearrangement, and the rectangle factorization (WS2);
  `mainTerm_eq_integral` (equation 26.12), the per-pair error
  `8e²Y/x²`, `maxTruncated_le_uniform`; the Cauchy–Schwarz first moment,
  the twist absorption `twistExp_norm_le_one`, and the sieve application
  `twisted_second_moment` giving `twisted_first_moment_le`; the
  `t`-integral `integral_inv_max_le` by piecewise FTC; and the final
  assembly — the primitive character count `primitive_char_card_le`
  (at most `φ(q)` per modulus, mathlib's cardinality theory), the error
  sum `typeII_error_sum_le`, the interchange `typeII_main_sum_le` moving
  the finite `(q,χ)`-sum inside the `t`-integral, the relaxation
  `first_moment_factor_relax` opening `√((Q²+πM)(Q²+πN))` into the
  four-term bracket times `π`, and the constant comparison.

- **Costing against the estimates, honestly itemized.** Both
  workstreams ran over their line brackets. The Perron development
  (WS1, `lean/PsiQ2/Analytic/Perron.lean`, a file created in this brief)
  is 1499 lines against its 500–1000 sub-estimate — about half again over
  the top of the bracket; the contour deformation needed the removable
  singularity peeled off as its own construction and the rectangle
  boundary estimates proved segment by segment, each with its
  differentiability side-conditions, where the estimate had priced the
  deformation as lighter machinery. The engine development (WS2–WS4,
  `TypeII.lean`, likewise created in this brief) is 3223 lines against
  the 1500–3000 bracket — about 7% over; the compile friction was
  concentrated where the costing predicted, in the integrability
  bookkeeping of the finite-sum/integral interchange and in
  association-normalization of the constant-collection algebra, and the
  piecewise-FTC `t`-integral carried its own share. The arrangement
  itself was followed literally, with no rearrangement anywhere.

## Brief 62 — the corrected type-II obligation, discharged; the consumption re-audit at the true bracket

Brief 62 was a correction-and-audit brief: it registered the corrected
type-II obligation alongside the frozen one, discharged it, and re-audited
every place where the project's analysis had used the misread bracket. The
honesty frame is unchanged and bears repeating in full: **Theorem 26.6 is
a general-sequence inequality, not a distribution estimate, with no prime
content anywhere** — nothing about Sophie Germain pairs is advanced, and
the Brun survivor lower bound remains the project's only unconditional
lower-bound result.

- **The correction mechanism** — the `largeSieve_obligation` →
  `largeSieveUniform_obligation` precedent exactly
  (`lean/PsiQ2/SophieGermain/LowerBound/TypeIIBridge.lean`):
  `typeIICharacterSumCorrected_obligation` copies the frozen registration
  with the single change that the bracket is the true one,
  `√(MN) + Q√M + Q√N + Q²`, its docstring quoting the source page verbatim
  and classifying the statement honestly — not a genuine analytic input,
  since its only non-elementary input is the machine-checked character
  large sieve. `typeIICharacterSum_obligation_implies_corrected`
  machine-checks the logical relationship at the same constant: the
  frozen form is strictly stronger, since `√(MQ) ≤ Q√M` for `Q ≥ 1`
  (`sqrt_mul_cast_le_cast_mul_sqrt`). `typeIICharacterSumCorrected_holds`
  discharges the corrected obligation — witness `C = 150`, a few lines
  off `typeIICharacterSum_holds_QsqrtM`, no new mathematics.
  `KFrameInterface.lean` untouched; the frozen obligation stays
  bit-identical and is **superseded, not discharged** — very probably
  false as written, on the reviewer's numerical evidence.

- **The WS1 stretch, honestly recorded.** The machine-checked disproof
  `not_typeIICharacterSum_obligation` was assessed and stopped before any
  library line was written: the counterexample mechanism is understood
  completely (the orthogonality-kernel family, diagonal contributions
  adding across primes against the orthogonality-controlled ℓ² norm),
  and mathlib's pinned revision now even carries Chebyshev's θ-bounds —
  but the exact floor-count arithmetic of the off-diagonal inner products
  alone exceeds the 300-line budget, with the aggregate honest estimate
  at 500–900 lines. The obstruction inventory is in
  `docs/sg_character_large_sieve.md` §18.5 so the attempt is not repeated
  blindly.

- **The consumption re-audit** (`docs/sg_character_large_sieve.md` §18):
  every site that used the wrong bracket re-derived at the true one. The
  extraction sites and the substantive §15.5.1 conductor-multiplicity
  argument **survive unchanged** — the corrected middle pieces carry the
  convergent weight `Σ 1/(mφ(m))` and the `Q²`-piece `Σ 1/(m²φ(m))`, so
  only the bracket-independent `√(MN)`-piece picks up the single
  logarithm, exactly as originally concluded. The supply-side question
  answered from the book's pages (284–286): no step of the 26.4+26.6
  deduction depends on the `√(MQ)` shape — Corollary 26.7's per-block
  middle term prints as `2^{j/2}Q` with no radical over the `Q`, the
  book's own application confirming the corrected form at the
  consumption site; the deduction's dyadic mechanism is exponent-identical
  either way and the final large-modulus piece is carried by the
  bracket-independent `Q²`-piece. The supply side is verbatim intact.

- **Costing, honestly itemized.** The bridge file is 187 lines for the
  three core declarations — within expectations for a correction wrapper,
  the compile friction limited to one missing local instance
  (`Classical.propDecidable`, file-local in the imports) and one
  rewrite-shape slip in the pointwise comparison. The disproof stretch
  was stopped on budget as recorded.

## Brief 63 — Vaughan's identity, the dyadic decomposition of `Λ♭`, and Corollary 26.7

Brief 63 was a proof brief, elementary throughout. The honesty frame is
unchanged and bears repeating in full: **Vaughan's identity is exact algebra,
and nothing about the distribution of primes follows from it. Corollary 26.7
is an inequality about the sequence `Λ♭` that depends only on the
general-sequence engine** — it is not a distribution estimate. Nothing about
Sophie Germain pairs is advanced, and the Brun survivor lower bound remains
the project's only unconditional lower-bound result.

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/Vaughan.lean`, namespace `PsiQ2.Vaughan`.

- **Source first.** Lemma 23.1 (book p. 237) and Corollary 26.7 (p. 285) were
  recorded verbatim in `docs/sg_character_large_sieve.md` §19.1 before any
  Lean.
- **Endpoints.** `vaughan_identity` (every real `U`, `V` and `n ≥ 1`),
  `lambdaSharp_eq_short_pieces`, `lambdaFlat_mul_coprime_indicator`,
  `lambdaFlat_dyadic_decomposition`, the support and `ℓ²` facts for
  `vaughanAlpha` and `vaughanBeta`, `corollary26_7_holds` and
  `corollary26_7_holds_windowed`.
- **Corollary 26.7 as proved.** For `x, Q ≥ 2`, `U, V ∈ [1, x]`, `r ∈ ℕ`, the
  primitive-character sum of the maxima is at most
  `1800 · (x + Qx/√U + Qx/√V + Q²√x) · (log x)³`. The engine is applied once
  per block and the blocks are counted, with no geometric series.
- **One difference worth knowing.** The integer window `√x ≤ y ≤ x` omits
  the partial sum at `⌊√x⌋`, which the book's real window contains. The
  full-maximum form `corollary26_7_holds` covers it (§19.2).
- **Costing, honestly itemized.** WS1–WS3 came to about 1180 lines against a
  400–800 estimate, docstrings included; the convolution algebra, the identity
  and the norm facts are each about 200–300 lines. WS4 came to about 480 lines
  against 200–500. The per-block product of square roots over a natural
  division, on which an earlier attempt stalled, goes through by combining the
  roots and using `2^{j−1}·⌊x/2^{j−1}⌋ ≤ x`.
- **What remains.** The type-I estimates for the short pieces, and the
  small-conductor analytic input, which is open and untouched.

## Brief 64 — the type-I half: the short pieces of Vaughan's identity in progressions

Brief 64 was a proof brief, elementary throughout. The honesty frame is
unchanged and bears repeating in full: **these are bounds for the discrepancy
of short convolutions in progressions. They hold for any coefficients of the
stated size, contain no prime-distribution content, and say nothing about
primes in progressions by themselves.** Nothing about Sophie Germain pairs is
advanced, and the Brun survivor lower bound remains the project's only
unconditional lower-bound result.

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/TypeI.lean`, namespace `PsiQ2.TypeI`.

- **Source first.** The definition of `Δ_f`, Theorem 26.2, Corollary 26.3 and
  (26.7)/(26.9) were read at the pages (278–281) and recorded in
  `docs/sg_character_large_sieve.md` §20.1 before any Lean.
- **Endpoints.** `theorem26_2_holds` (any coefficients, any `v ≥ 0`),
  `corollary26_3_holds` (the book's `Λ♯`, `3 UV log x`),
  `lambdaSharp_apDiscrepancy_le` (`Λ − Λ♭`, `5 UV log x`), and the summed
  forms of (26.7) and (26.9).
- **Where the book differed from the plan, and won.** Theorem 26.2 covers every
  real `v ≥ 0`; Corollary 26.3 needs no `UV ≤ x`; the trivial bound is `≪ U`
  through Chebyshev, stated alongside the elementary `U log U` form.
- **One arrangement difference.** The book proves (26.8) for `v > 0` by partial
  summation. Pairing the elements of two residue classes does it in one step
  for any nondecreasing weight, with constant 1.
- **Costing, honestly itemized.** `TypeI.lean` is about 970 lines against a
  400–800 estimate, docstrings included: the counting and estimate parts are
  about 540, the pieces, maxima and summed forms about 430.
- **What remains.** The Bombieri–Vinogradov assembly (character expansion for
  `Λ♭`, conductor split, combination with Corollary 26.7), which needs the
  small-conductor analytic input. That input is open.

## Brief 65 — Bombieri–Vinogradov for `Λ`, conditional on the small-conductor input

**The statement is conditional.** `bombieriVinogradov_of_smallConductorInput`
says: *if* `smallConductorInput_obligation` holds (Koukoulopoulos' Theorem
26.4, a consequence of Siegel–Walfisz, which the project has not proved and
does not claim), then for every `A ≥ 1` there are `K > 0` and `x₀` such that,
for `x ≥ x₀` and `Q ≤ √x/(log x)^{A+3}`,

`Σ_{q≤Q} max_{y≤x} max_{(a,q)=1} |Δ_Λ(y; q, a)| ≤ K·x/(log x)^A`.

The honesty frame, in full:

- It is a distribution statement about primes *given* that hypothesis.
  Without the hypothesis, nothing about primes in progressions is proved.
- It is not the Sophie Germain conjecture and not evidence for it.
- It discharges none of `wellFactorableBV_obligation`, `typeI_obligation` or
  `ChenWeightedSieveInput`. Those concern the Sophie Germain instance
  sequence, with other weights and levels.
- The Brun survivor lower bound remains the project's only unconditional
  lower-bound result.

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/BVAssembly.lean`, namespace
`PsiQ2.BVAssembly`.

- **Source first.** Theorem 18.9, (26.1), (26.5), Lemma 26.1, Theorem 26.4
  and the reduction (26.10)–(26.13) with the parameter choices were read at
  the pages (189, 277–286) and recorded in
  `docs/sg_character_large_sieve.md` §21.1 before any Lean.
- **The form proved.** The Δ_Λ form (26.5), at exponent `A`, with the book's
  `B = A + 3` and the maximum over all `y ≤ x`. The book's π − li/φ form at
  exponent `A + 1` needs the Prime Number Theorem with error term. It is not
  formalised, and no hypothesis for it is added.
- **Endpoints.**
  - `bombieriVinogradov_of_smallConductorInput`, the conditional theorem.
  - `sum_maxDiscrepancy_mangoldtSeq_le`, the explicit, unconditional
    reduction. The small-conductor input enters it only as a hypothesis on a
    number `κ`.
  - `maxDiscrepancy_mangoldtSeq_le`, the bound for one modulus.
  - `small_conductor_sum_le`, `large_conductor_sum_le`, `shell_sum_le`, the
    two conductor ranges.
  - `sum_inv_mul_totient_le`: `Σ 1/(mφ(m)) ≤ 3e`.
- **Closure check.** No obligation `Prop` other than
  `smallConductorInput_obligation` occurs in the proof, and that one only as
  the hypothesis. The axioms are the standard three.
- **Where the parameters differ from the book's.**
  - `C = A + 5` against `A + 4`: one log factor is lost to counting the
    shells crudely, not geometrically.
  - `A' = A + C + 1` against `A + 2C + 1`: the weight `1/φ(d)` absorbs the
    primitive characters.
  - Details in §21.2.
- **Costing.** `BVAssembly.lean` is about 1230 lines against a 1000–2000
  estimate.

## Brief 66 — Theorem 26.4 from Corollary 13.4: the small-conductor input reduced to Möbius sums in progressions

**The statement is conditional.** `bombieriVinogradov_of_corollary13_4`
says: *if* `corollary13_4_obligation` holds, then the Bombieri–Vinogradov
bound of Brief 65 holds, in the same form (`Δ_Λ`, `B = A + 3`).
`corollary13_4_obligation` is Koukoulopoulos' Corollary 13.4 (book page
135): Möbius sums in arithmetic progressions, with a coprimality condition,
at log-power moduli. The book proves it from Theorem 13.2 and the
Siegel–Walfisz theorem; the project has not proved it.

The honesty frame, in full:

- Everything remains conditional. The constants of Corollary 13.4 are not
  effective in the literature, and nothing here asserts an effective
  constant.
- `smallConductorInput_obligation` is reduced, not discharged:
  `smallConductorInput_of_corollary13_4` proves that Corollary 13.4 implies
  it. It stays registered and frozen.
- This is not the Sophie Germain conjecture and not evidence for it. It
  discharges none of `wellFactorableBV_obligation`, `typeI_obligation`,
  `siegelWalfisz_obligation` or the Chen-chain input.
- Writing out a step the textbook leaves as an exercise is not new
  mathematics.

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/SmallConductor.lean`, namespace
`PsiQ2.SmallConductor`.

- **Source first.** These were read at the pages and recorded in
  `docs/sg_character_large_sieve.md` §22.1 before any Lean:
  - Corollary 13.4 (page 135);
  - Theorem 26.4 and its proof sketch (page 281);
  - the second part of the proof of Theorem 24.3 (page 254);
  - Theorems 13.2 (page 134) and 12.1 (page 118).

  Three page citations in earlier material were wrong, and are corrected in
  `docs/corrections.md`.
- **Fidelity.** The registered statement keeps every side condition of the
  printed Corollary 13.4: `A, C ⩾ 1`, `0 < ε ⩽ 1/2`, `q, m ⩾ 1`, and the
  `ω(m)` bound, with no condition on the class `a`. It is weaker only in
  natural `x ⩾ x₀`, natural `a`, and `0 < K`.
- **Route.** The book's sketch: open `Λ♭` with the Möbius variable
  innermost, fix its class mod `q`, apply Corollary 13.4 at the scales
  `⌊y/k⌋` and `⌊V⌋₊` with `ε = 1/2` and `m = r`. The case `r = 0` is
  separate.
- **Closure check.** Both endpoints assume only
  `corollary13_4_obligation`. `smallConductorInput_obligation` appears only
  as a proved statement. The axioms are the standard three.
- **Costing.** `SmallConductor.lean` is about 750 lines against a 500–1200
  estimate.

## Brief 67 — Corollary 13.4 from Theorem 13.2 and Siegel–Walfisz

**The statement is conditional.**
`bombieriVinogradov_of_theorem13_2_and_siegelWalfisz` says: *if*
`theorem13_2_obligation` and `siegelWalfisz_obligation` hold, then the
Bombieri–Vinogradov bound of Brief 65 holds, in the same form (`Δ_Λ`,
`B = A + 3`). `theorem13_2_obligation` is Koukoulopoulos' Theorem 13.2 (book
page 134) at `κ ∈ {0, −1}`, `k = 1`: a mean-value theorem for multiplicative
functions. `siegelWalfisz_obligation` is the Siegel–Walfisz theorem. Neither
is proved here.

The honesty frame, in full:

- Everything remains conditional, now on two named inputs that the project
  has not proved. Siegel–Walfisz rests on Siegel's theorem, so no constant
  is effective, and nothing here asserts an effective constant.
- "Siegel–Walfisz is the only prime input" is a statement about the
  hypotheses. It is not a claim that Theorem 13.2 is elementary or free of
  analytic input: the book's proof of it uses Perron inversion and the
  non-vanishing of `ζ` on `Re s = 1`.
- `corollary13_4_obligation` is reduced, not discharged
  (`corollary13_4_of_theorem13_2`). It stays registered and frozen, as does
  `smallConductorInput_obligation`.
- This is not the Sophie Germain conjecture and not evidence for it. It
  discharges none of `wellFactorableBV_obligation`, `typeI_obligation` or
  the Chen-chain input.
- Formalising a proof printed in a textbook is not new mathematics.

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/MoebiusProgressions.lean`, namespace
`PsiQ2.MoebiusProgressions`.

- **Source first.** Recorded in `docs/sg_character_large_sieve.md` §23.1
  before any Lean: Theorem 13.2's setting (13.1), (13.2), the coefficients
  and the conclusion (pages 130–134); what its proof uses (pages 136–140);
  the proof of Corollary 13.4 step by step (page 135); and Theorem 12.1
  (page 118) against `siegelWalfisz_obligation`, clause by clause. The
  printed Theorem 12.1 implies the registered obligation, so that obligation
  is the prime input and no new one was registered.
- **Fidelity.** `theorem13_2_obligation` is the specialisation `κ ∈ {0, −1}`,
  `k = 1` of the printed theorem. Every main term carries `1/Γ(κ − j) = 0`,
  so only the error term remains. It keeps (13.1), (13.2), the range
  `x ⩾ e^{(log Q)^{1+ε}}` and the dependence of the constant as printed; it
  is weaker only in letting `K` depend on all of the (13.1) constants and on
  `κ`, and in natural `x`.
- **The Möbius side (WS2).** The book's proof: the reduction through
  `d = (a, q)`, the character expansion (13.13), and Theorem 13.2 applied to
  `f = 1_{(n,dm)=1} μ χ`, with (13.1) fed by the named hypothesis
  `primeInputForThm13_2`. Intermediate endpoint:
  `corollary13_4_of_theorem13_2_and_primeInput`.
- **The prime side (WS3).** `primeInputForThm13_2_of_siegelWalfisz`:
  discrete partial summation from `π(N; q, b)` to `θ(N; q, b)`,
  Siegel–Walfisz at a raised exponent on `[√N, N]` and the trivial bound
  below, orthogonality over the classes, and the at most `ω(n₀)` primes
  dividing `n₀`.
- **Closure check.** Both final endpoints assume only
  `theorem13_2_obligation` and `siegelWalfisz_obligation`.
  `corollary13_4_obligation` and `smallConductorInput_obligation` appear only
  as proved statements. The axioms are the standard three.
- **Costing.** `MoebiusProgressions.lean` is about 2040 lines against a
  1500–3000 estimate.

## Brief 69 — Exercise 14.8 and the case `κ = 0` of Theorem 13.2, unconditionally

**What is proved is unconditional and elementary.** `exercise14_8_linear`:
for `f` multiplicative with `|f| ⩽ τ_k` and
`|Σ_{p⩽x} f(p) log p| ⩽ Mx/(log x)^A`, we get
`|Σ_{n⩽x} f(n)| ⩽ (c₁M + c₂)x/(log x)^{A−k+1}` for every natural `x ⩾ 2`.
`c₁` and `c₂` depend only on `k` and `A`. `theorem13_2_kappa_zero` is the
case `κ = 0` of `theorem13_2_obligation`.

The honesty frame, in full:

- Everything in this brief is unconditional and elementary: algebra of
  multiplicative functions, and a mean-value theorem whose hypothesis is that
  the prime sum is small.
- It proves nothing about the distribution of primes by itself.
- `theorem13_2_obligation` stays open and frozen. Only its case `κ = 0` is
  proved, as a separate theorem. The Bombieri–Vinogradov theorem for `Λ`
  remains conditional on `theorem13_2_obligation` and
  `siegelWalfisz_obligation`.
- Exercise 14.8 is a textbook exercise; writing it out is formalisation, not
  new mathematics. This is not evidence toward the Sophie Germain conjecture,
  and the Brun survivor lower bound remains the only unconditional
  lower-bound result.

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/MeanValueElementary.lean`, namespace
`PsiQ2.MeanValueElementary`.

- **Source first.** Book §14.1 (pages 143–145) and Exercise 14.8 (page 155)
  are recorded in `docs/sg_character_large_sieve.md` §26.1–§26.2.
- **§14.1.** `lamF` (`Λ_f`, by recursion from `f log = Λ_f ∗ f`), `tauF`
  (`τ_f`), `tauK` (`τ_k`) and `remF` (`r_f = f ∗ τ_{−f}`), with (14.1),
  `τ_f ∗ τ_{−f} = 1`, `f = τ_f ∗ r_f`, `r_f(p) = 0`, `|τ_f| ⩽ τ_k`,
  `|Λ_{τ_f}| ⩽ kΛ`, and the uniform bound `Σ|r_f(n)|n^{−3/4} ⩽ W(k)`.
- **Exercise 14.8.** Strong induction for `τ_f` (`step_bound`,
  `tau_sum_bound`), then the transfer to `f` through `f = τ_f ∗ r_f`
  (`transfer_bound`). `M` enters only through the range `a > N^ε` of the
  split identity, and it enters linearly. The book allows any `A > 0`; the
  theorem assumes `A ⩾ k`, which costs nothing (§26.2).
- **The case `κ = 0`.** Below `Q` the prime sum is at most `θ(x) ⩽ (log 4)x`.
  So Exercise 14.8 applies with `M = |C(J+1)| + (log 4)(log Q)^{J+1}`, and
  linearity in `M` gives the factor `(log Q)^{J+1}`.
  `theorem13_2_obligation_iff` splits the obligation into its two cases.
- **Audit.** The two endpoints are headline theorems, listed in
  `Audit/ObligationAuditLater.lean` because Brief 68's list is
  fingerprint-pinned. Both have no named premises and only the three standard
  axioms. `theorem13_2_obligation` is still reported open.

## Brief 70 — the case `κ = −1` of Theorem 13.2 from Siegel–Walfisz

**The Bombieri–Vinogradov theorem for `Λ` is now machine-checked conditional
on Siegel–Walfisz alone** (`bombieriVinogradov_of_siegelWalfisz`). The audit
reports its premises as exactly `[siegelWalfisz_obligation]`.

The honesty frame, in full:

- The result is still conditional, on one named input:
  `siegelWalfisz_obligation` (Koukoulopoulos' Theorem 12.1, in a form his
  printed statement implies). It is not proved here. Its proof in the
  literature rests on Siegel's theorem, so no constant downstream of it is
  effective.
- `theorem13_2_obligation` is reduced (implied by Siegel–Walfisz), not
  proved. So are `corollary13_4_obligation` and
  `smallConductorInput_obligation`. All stay registered and frozen.
- The Möbius bound and the case `κ = −1` are proved from a hypothesis about
  primes (the Prime Number Theorem with log-power error). They are not
  unconditional.
- This is not the Sophie Germain conjecture and not evidence for it. It does
  not discharge `wellFactorableBV_obligation`, `typeI_obligation` or any
  Chen-chain input; the Bombieri–Vinogradov theorem for `Λ` is not the
  weighted, well-factorable input a Chen-type theorem for `2p + 1` needs. The
  Brun survivor lower bound remains the only unconditional lower-bound result.
- Nothing is new. The Möbius route is the reviewer's derivation, a standard
  kind of elementary argument; Exercise 14.9 is a textbook exercise.

All declarations are in `lean/PsiQ2/SophieGermain/LowerBound/MoebiusPNT.lean`,
namespace `PsiQ2.MoebiusPNT`.

- **Sources** (for the record, §27.1): Exercise 14.9 (book p. 155), `τ_{−1} = μ`
  ((13.3), p. 131), Exercise 3.15 (p. 43, the `o(x)` form, no saving).
- **`pntLogPowerError`** and `pntLogPowerError_of_siegelWalfisz`:
  `|ψ(y) − y| ⩽ C y/(log y)^A` for every real `y ⩾ 2`, from Siegel–Walfisz at
  `q = 1` (mathlib's `Chebyshev.psi`).
- **`moebius_sum_le_of_pnt`**: `|Σ_{n⩽x} μ(n)| ⩽ B x/(log x)^A` for every
  natural `x ⩾ 2`, by strong induction from `μ log = −Λ ∗ μ`.
- **`theorem13_2_case_neg_one_of_pnt`**: `g = f ∗ 1`, Exercise 14.8 at `k = 2`
  for `g`, the split at `a ⩽ x^{1/4}`, and `A = J + 4 + 3/ε`.
- **Endpoints**: `theorem13_2_obligation_of_siegelWalfisz`,
  `corollary13_4_of_siegelWalfisz`, `bombieriVinogradov_of_siegelWalfisz`.
- **Audit**: the six headlines are listed in `Audit/ObligationAuditRun.lean`.
  `theorem13_2_obligation` moved from open to reduced; `pntLogPowerError` is
  reduced; `siegelWalfisz_obligation` is open.

## Brief 71 — the Chen boundary, part 1: the distribution layer from Siegel–Walfisz

**Three of the Chen chain's distribution obligations now follow from
Siegel–Walfisz, and the chain is re-anchored there**
(`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap`). The
audit reports its premises as exactly `[siegelWalfisz_obligation,
almostPrimeDistribution_obligation, nonConcentration_obligation,
chenL3MissingSpan]`.

The honesty frame, in full:

- Everything proved is conditional on `siegelWalfisz_obligation`, which is
  not proved here and is ineffective.
- `wellFactorableBV_obligation`, `typeI_obligation` and `typeII_obligation`
  become reduced, not proved, and stay frozen.
- The Chen chain stays conditional on `chenL3MissingSpan`,
  `almostPrimeDistribution_obligation` and `nonConcentration_obligation`. No
  positive Chen-weighted count is proved.
- Chen's theorem is known; nothing is new; nothing is evidence about Sophie
  Germain primes. The derivation is a standard use of Bombieri–Vinogradov,
  written out from the reviewer's observation, not a citation. The Brun
  survivor lower bound remains the only unconditional lower-bound result.

All declarations are in
`lean/PsiQ2/SophieGermain/LowerBound/ChenDistribution.lean`, namespace
`PsiQ2.ChenDistribution`.

- **WS0** (§28.1): [MS2017] Hypothesis 6.3 (arXiv:1512.03213v2, p. 15)
  checked against the registered instances; the page-35 use of
  Bombieri–Vinogradov at level `x^{1/2−ε}`; the observation that all three
  obligations weight `msRemainder` with coefficients bounded by 1 or `τ`.
- **`chenRemainder_sum_le_of_siegelWalfisz`**: for odd `r ⩽ x`,
  `r | 2p + 1 ⟺ p ≡ r/2 (mod r)`, so `msRemainder` splits into a prime
  discrepancy in one reduced class and a prime-count error; Abel summation
  bounds both by the `Λ`-discrepancy of `bombieriVinogradov_of_siegelWalfisz`
  and the Prime Number Theorem with log-power error.
- **`divisorWeighted_remainder_le_of_siegelWalfisz`**: Cauchy–Schwarz, the
  trivial bound `|msRemainder| ⩽ 6x/φ(r)` and `Σ τ²/φ ⩽ e(1 + log X)^7`.
- **The three reductions**: `wellFactorableBV_of_siegelWalfisz`,
  `typeI_of_siegelWalfisz`, `typeII_of_siegelWalfisz`. `docs/corrections.md`
  records where the frozen docstrings overstate their difficulty.
- **The Chen endpoint**: `chenDistributionInputs_of_siegelWalfisz` and
  `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap`.
- **WS4** (§28.2, extraction only): the linear sieve at the page ([MS2017]
  Lemma A.1, p. 30; GSM 203 pp. 185–202), the assembly with every input at
  level `x^{1/2−ε}`, the margin `≈ 0.0614` in floating point (not rigorous),
  the inventory, the finding that the registered `nonConcentration_obligation`
  compares two counts that are equal at this instance (paper check, not
  proved), and the plan `docs/chen_positivity_plan.md`.
- **Audit**: the seven headlines are listed in
  `Audit/ObligationAuditBrief71.lean`. `typeI_obligation` moved from open to
  reduced; `siegelWalfisz_obligation` is open.

## Brief 72 — the first positive count: the fundamental lemma, and `Ω(2p + 1) ⩽ 7` conditional on Siegel–Walfisz

**Conditional on `siegelWalfisz_obligation` alone, a positive proportion
`c x/(log x)²` of the primes `p ∈ (x, 2x]` have `2p + 1` free of prime factors
up to `x^{50/399}`, and so infinitely many primes `p` have `Ω(2p + 1) ⩽ 7`**
(`chenType_positiveCount_of_siegelWalfisz`,
`exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz`).

The honesty frame, in full:

- Both results are conditional on `siegelWalfisz_obligation`, which is not
  proved here and is ineffective; the range of `x` is not effective.
- They are of a known type (GSM 203 Corollary 18.13), far weaker than Chen's
  theorem. Nothing is new.
- This is the project's first lower bound for primes `p` rather than for sieve
  survivors. It is not about Sophie Germain primes and is not evidence for the
  Sophie Germain conjecture; the Brun survivor bound remains the only
  unconditional lower-bound result.
- `nonConcentration_obligation` is proved outright because the registered
  instance is degenerate. That is a statement about the registration, not a
  Chen-type advance.

- **WS0** (§29.1): GSM 203 Axioms 1–3 (pp. 185–188), Theorem 18.11 (p. 190),
  Corollary 18.13 (pp. 190–191) and Theorem 19.1 (pp. 195–199) at the page;
  the `2p + 1` instance checked against the axioms (Brief 71's `X`, `ν` and
  remainder serve unchanged).
- **WS1** (`NonConcentration.lean`): `nonConcentration_obligation_holds` and
  the Chen chain with three hypotheses.
- **WS2** (`MertensTwoSided.lean`): two-sided Mertens estimates with explicit
  constants, the dimension condition `prod_inv_one_sub_le` and the lower bound
  `prod_one_sub_ge` for `V`.
- **WS3** (`FundamentalLemma.lean`): `fundamental_lemma_lower`, the lower-bound
  fundamental lemma at `κ = 1`, `J = 0`, `α = 299/500`, constant `1/5`;
  unconditional.
- **WS4** (`ChenPositiveCount.lean`): the instance, the count and the
  `Ω ⩽ 7` corollary.
- **Audit**: six headlines in `Audit/ObligationAuditBrief72.lean`;
  `nonConcentration_obligation` moved from reduced to proved; the two endpoints
  have premises exactly `[siegelWalfisz_obligation]`.

## Brief 73 — the Chen margin, rigorously

**Chen's constant comparison is machine-checked: `M(1/1000) ⩾ 1/100`**
(`chenMargin_ge`), where
`M(ε) = f₀(5 − 10ε) − ½∫_{1/10}^{1/3−ε} F₀(5 − 10ε − 10t) dt/t − (3/5)F₀(3 − 6ε)(½δ₁(ε) + δ₂(ε))`
is the quantity of [MS2017] Appendix A, normalised by `2e^γ`.

The honesty frame, in full:

- The result is unconditional: a numerical inequality about explicit real
  functions.
- By itself it does not make Chen's weighted sum positive. That still needs
  the linear sieve, which gives the sieve-output estimates with these
  constants, and the switched-sums distribution.
- `f₀` and `F₀` are identified with the sieve functions only through the
  closed forms, which WS3 checks against the delay-differential system.
- The positivity of Chen's constant is classical ([MS2017] cites
  Halberstam–Richert ch. 11). Nothing is new, and nothing here is evidence
  about Sophie Germain primes.

All declarations are in `lean/PsiQ2/SophieGermain/LowerBound/ChenMargin.lean`.

- **WS0** (§30.1): [MS2017] pp. 16, 30–33 at the page. The printed final
  inequality is at `ε = 0`; at `ε > 0` the printed bounds give coefficient 1
  on `δ(B₂)`, so `M(ε)` is exactly the paper's quantity.
- **WS1**: the definitions, the piecewise forms, `chenDelta1_eq`,
  `chenDelta2_eq`, and the enclosure tools.
- **WS2**: generated rational enclosures (99 + 100 + 60 steps, one theorem
  each).
- **WS3**: all four system identities and continuity at the joins.
- **WS4**: `chenMargin_ge` (`M(1/1000) ⩾ 0.011846`), `chenMargin_pos`,
  `chenMargin_unnormalised_pos`.
- **Audit**: nine headlines in `Audit/ObligationAuditBrief73.lean`, all with
  no premises; no status changed.

## Brief 74 — the linear sieve as one named textbook theorem, and the main and small terms of Chen's sum

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`, the
main term and the small-prime correction of Chen's sum for `2p + 1` are
bounded with the constants of Brief 73's margin:**

`X₁V₁(x^{1/10})·2e^γ·(2f₀(4.99) − ∫_{1/10}^{997/3000} F₀(4.99 − 10t)/t dt − η) ⩽ 2S₁ − S₂`
eventually (`chenMainSmall_combined`).

The honesty frame, in full:
- Everything is conditional on `linearSieve_obligation` (GSM 203 p. 202, not
  proved here) and `siegelWalfisz_obligation` (not proved here; ineffective).
- The `S₁` and `S₂` bounds are standard textbook steps ([MS2017] p. 31).
- **No positive Chen-weighted count is proved**: the switched terms `S₃`,
  `S₄` and the assembly remain.
- The linear sieve is not proved here. Nothing is new, and nothing here is
  evidence about Sophie Germain primes.
- The Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§31.1): GSM 203 p. 202 and pp. 185–188, [MS2017] pp. 13–16 and
  29–33 at the page. The window `x < p ⩽ 2x` is kept. The prime 2 is sifted
  in the switched sequence, so the registered switched obligation (odd moduli)
  does not suffice; this is recorded for Brief 75, and nothing is registered
  for it.
- **WS1** (`LinearSieve.lean`): `linearSieve_obligation`, with the fidelity
  reading in §31.2, and `linearSieveHyp_nonvacuous`. Uniqueness of `F`, `f`
  is not formalised.
- **WS2** (`MertensPowerRange.lean`, unconditional): the Mertens lower half,
  the power-range sums and `V₁(x^b)/V₁(x^a) → a/b`.
- **WS3** (`ChenMainTerms.lean`): `chenMain_lower` at `u = 4.99`.
- **WS4** (`ChenSmallTerm.lean`): `chenSmall_upper`, with `J` power ranges
  of `q` and the Riemann sum `riemann_upper`.
- **WS5**: `two_chenMargin_eq` and `chenMainSmall_combined`.
- **Audit**: ten headlines in `Audit/ObligationAuditBrief74.lean`.
  - `linearSieve_obligation` is registered, with status open.
  - The three conditional headlines assume exactly the two obligations.
  - No status changed.

## Brief 75 — the switched sums, and the dyadic Chen chain: a `P₂` endpoint for `2p + 1` from named hypotheses

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Conditional on `linearSieve_obligation`, `siegelWalfisz_obligation` and
`switchedDistribution_obligation`, there are infinitely many primes `p` with
`2p + 1` a product of at most two primes**
(`exists_prime_almostPrime_two_mul_add_one_of_linearSieve`).

The honesty frame, in full:
- Everything is conditional on three named hypotheses, none proved here:
  - `linearSieve_obligation` (GSM 203 p. 202);
  - `siegelWalfisz_obligation` (ineffective);
  - `switchedDistribution_obligation` (registered in this brief; Brief 76 is to
    derive it from Siegel–Walfisz).
- The analogue of Chen's theorem for `2p + 1` is known. This is the textbook
  argument ([MS2017] Appendix A) formalised, not new mathematics.
- It is not a statement about Sophie Germain primes (`2p + 1` prime) and not
  evidence for their infinitude.
- The Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§32.1): [MS2017] pp. 15–16, 30–33 at the page. The multiplicity
  (triples against the indicator) differs by `o(x/log x)`, and the
  formalisation uses triples. The switched sieve sifts all primes below
  `x^{1/6}`, 2 included. The normalisation closes.
- **WS1** (`SwitchedDistribution.lean`): `switchedDistribution_obligation`,
  with the fidelity reading against 6.3(2) and a numerical sanity check
  (`scripts/brief75_switched_sanity.py`, evidence only) in §32.2.
- **WS2** (`SwitchedMass.lean`, Siegel–Walfisz only): `switchedMass_le` with
  explicit densities `D₀ = 23/40`, `D₁ = 7/5000`, and the lower bound
  `switchedW_ge`.
- **WS3** (`SwitchedSieve.lean`): `switched_upper`, the upper linear sieve on
  the switched sequence at `s = 2.994`.
- **WS4**: `switched_upper_normalised`, against `X₁V₁(x^{1/10})`.
- **WS5** (`ChenDyadic.lean`): the dyadic decomposition, the margin with `D_j`
  (`chenMarginD_ge ⩾ 1/100`, unconditional), the exceptions,
  `dyadic_positive` and the endpoint. The η-losses total `1/200` (§32.4).
- **Audit**: nine headlines in `Audit/ObligationAuditBrief75.lean`.
  - `switchedDistribution_obligation` is registered, with status open.
  - The endpoint's premises are exactly the three hypotheses.
  - No existing status changed.

## Brief 76 — the switched distribution from Siegel–Walfisz: Chen's argument for `2p + 1` on two named hypotheses

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`, there
are infinitely many primes `p` with `2p + 1` a product of at most two primes**
(`exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`).

The honesty frame, in full:
- Everything is conditional on two classical theorems, neither proved here:
  - `linearSieve_obligation` (the linear sieve, GSM 203 p. 202);
  - `siegelWalfisz_obligation` (ineffective: no threshold is computable).
- `switchedDistribution_obligation` is now derived from Siegel–Walfisz
  (`switchedDistribution_of_siegelWalfisz`); it is reduced, and stays
  registered and frozen.
- The analogue of Chen's theorem for `2p + 1` is known. This is the textbook
  argument formalised, not new mathematics.
- It is not a statement about Sophie Germain primes (`2p + 1` prime) and not
  evidence for their infinitude.
- The Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§33.1): the paper proof, every step closing with the library's
  chapter-26 machinery.
- **WS1** (`ConvolutionBV.lean`, unconditional):
  `sum_norm_apDiscrepancy_windowConv_le`, a Bombieri–Vinogradov bound for window
  convolutions `1_{[Y₁, Y]}·(α ∗ β)`, its small-conductor input an ordinary
  hypothesis on `β`.
- **WS2** (`SwitchedBV.lean`, Siegel–Walfisz only):
  `primeCharSum_small_of_siegelWalfisz`, prime character sums at small
  conductors by orthogonality.
- **WS3** (`SwitchedBV.lean`): the exact factorisation `switchedA_eq_conv`, the
  supports, the expansion `switchedRemSum_le`, the instance bounds, and the two
  endpoints.
- **Audit**: five headlines in `Audit/ObligationAuditBrief76.lean`.
  - `switchedDistribution_obligation`: open → reduced.
  - The endpoint's premises are exactly `[linearSieve_obligation,
    siegelWalfisz_obligation]`.
  - No other status changed.

## Brief 90 — Siegel–Walfisz, part 7: from ψ to π, the obligation proved, and the endpoint for 2p + 1

**Unconditional, with ineffective constants.** Stage A of the blueprint is machine-checked
(`Analytic/SiegelWalfiszPi.lean`, 550 lines):
- `ψ` to `θ`: `0 ⩽ ψ(N; q, a) − θ(N; q, a) ⩽ ψ(N) − θ(N) ⩽ 2√N log N`
  (`psiAP_sub_thetaAP_bounds`, through mathlib's `Chebyshev.psi_sub_theta_le`), the eventual
  inequality `sqrt_mul_log_le_exp` with an explicit threshold, and the Siegel–Walfisz theorem
  for `θ` (`siegelWalfisz_theta`);
- `θ` to `π`: the inverted Abel identity `π(N) = θ(N)/log N + Σ_{2⩽n<N} θ(n)(1/log n −
  1/log(n + 1))` (`primeCountAP_eq_inv_abel`, by induction), the main term against `li` to
  `O(1)` (`liMain_sub_logIntegral_bounds`, `0 ⩽ M(N) − li(N) ⩽ 2/log 2`, by telescoping), and
  the error transform with a per-term bound uniform in `q` (`primeCountAP_sub_li_le`);
- **`siegelWalfisz_proved : siegelWalfisz_obligation`**, the registered statement imported, and
  **`exists_prime_almostPrime_two_mul_add_one`**: for every `P₀` there is a prime `p > P₀`
  with `2p + 1` having at most two prime factors counted with multiplicity, with no premises
  (and its `Set.Infinite` form).

The honesty frame: this is a formalisation of known mathematics, a Chen-type theorem for the
linear form `2p + 1`, not new and not a discovery. It depends on Siegel's theorem, so its
implicit constants are **ineffective**; the endpoint is an existence statement and gives no
explicit `p`. Nothing here proves that infinitely many Sophie Germain primes exist: whether
`2p + 1` is prime is untouched, the Sophie Germain conjecture remains open, and the parity
barrier is untouched. Every `piSG` endpoint is still an upper bound.

Audit: six headlines in `Audit/ObligationAuditBrief90.lean`, all with no premises;
`siegelWalfisz_obligation`'s status changes from open to proved, and no other existing line of
the baseline changes. With this brief the Siegel–Walfisz programme (Briefs 84–90, 9146 lines)
is closed (`docs/siegel_walfisz_plan.md`).

## Brief 89 — Siegel–Walfisz, part 6: Siegel's theorem by Goldfeld's argument

**Unconditional, with an ineffective constant, and `siegelWalfisz_obligation` stays open.**
Stage S of the blueprint and its A1 are machine-checked (`Analytic/Siegel.lean`):
- Goldfeld's coefficients `goldF = ζ ∗ χ ∗ χ₁ ∗ χχ₁` are non-negative for real `χ, χ₁`
  (`goldF_nonneg`), with Dirichlet series `ζ(s)L(s, χ)L(s, χ₁)L(s, χχ₁)` (`LSeries_goldF`),
  `χχ₁` taken mod `q q₁`;
- the bounds `‖L(1, ψ)‖ ⩽ K₀ log(q + 1)`, `‖L′‖ ⩽ 4K₀ log²(q + 1)` near `1`, `‖L(1, ψ)‖` at a
  real zero, the growth of Goldfeld's `F`, and realness;
- the Riesz–Mellin identity for `(1 − u)₊⁵` (`rieszMellin`, from mathlib's Mellin inversion
  and Beta integral) and **Goldfeld's inequality** (`goldfeld_inequality`):
  `(1 − 1/X)⁵ ⩽ X^{1−β} ‖L(1,χ)L(1,χ₁)L(1,χχ₁)‖ ‖Φ₅(1 − β)‖ + K q² q₁² X^{−1/2}` for a zero
  `β ∈ [3/4, 1)` of `L(s, χ₁)`, by the shift to `Re s = −1/2` with the pole at `0` filled;
- **Siegel's theorem** (`siegel_theorem12_10`, `siegel_theorem12_9`, and the exceptional-data
  form `siegel_exData`): for every `ε > 0` there is `c(ε) > 0` with `L(β, χ) ≠ 0` for real
  `β > 1 − c(ε)q^{−ε}`, every real non-principal `χ` mod `q`;
- the Siegel–Walfisz theorem for `ψ` (`siegelWalfisz_psi`):
  `|ψ(x; q, a) − x/φ(q)| ⩽ K x e^{−c√log x}` for `q ⩽ (log x)^A`, `(a, q) = 1`, `x` above an
  explicit threshold.

Theorem 12.8 and the Pólya–Vinogradov inequality are not needed, and no primitive reduction is
made (§46 of `sg_character_large_sieve.md`). The honesty frame: the constant of Siegel's
theorem, and so `c` in `siegelWalfisz_psi`, is **ineffective**: it depends on the least modulus
with a real zero near `1` and on that zero, which the argument does not compute. The registered
`siegelWalfisz_obligation` is the `π(x; q, a)` form and remains open until Brief 90. These are
classical theorems formalised, not new. Nothing here is about Sophie Germain primes, and the
Brun survivor bound remains the only unconditional lower-bound result.

Audit: fourteen headlines in `Audit/ObligationAuditBrief89.lean`, no premises, no existing
baseline line changed.

## Brief 88 — Siegel–Walfisz, part 5: the contour shift, `ψ(x, χ)` and Theorem 12.4

**Unconditional, and `siegelWalfisz_obligation` stays open.** Stage E of the blueprint is
machine-checked (`Analytic/PerronShift.lean`):
- `perronPsiChi_LFunction` (Perron's formula for `ψ(x, χ)` against `−L′/L` with mathlib's
  `LFunction`), `exData` and `exData_spec` (the exceptional data for every modulus), and
  `psiAP_orthogonality`;
- (B4′) `logDeriv_rect_bound`: `‖L′/L + 1_{χ=1}/(s − 1) − ε_χ/(s − β₁)‖ ⩽ K log²(q(T + 2))` on
  the rectangle `[1 − c₁/(2L), 1 + 1/log x] × [−T, T]`;
- E3: `psiChi_estimate` (every `T ⩾ 2`) and `psiChi_estimate_sqrt`
  (`|ψ(x, χ) − δ_χ x + ε_χ x^{β₁}/β₁| ⩽ K x e^{−(c₁/18)√log x}` for `q ⩽ e^{√log x}`), through
  the residue lemma applied to a function whose singularities are filled with `dslope`;
- E4, `theorem12_4`: `|ψ(x; q, a) − x/φ(q) + ε(a) x^{β₁}/(β₁ φ(q))| ⩽ K x e^{−(c₁/18)√log x}`
  for `1 ⩽ q ⩽ e^{√log x}`, `(a, q) = 1`, `log x ⩾ 5`, with `ε(a) = χ₁(a)` or `0`; and the
  inclusion lemma `log_pow_le_exp_sqrt_log` with `theorem12_4_logPower` (`q ⩽ (log x)^A`).

The exceptional term is `ε(a) x^{β₁}/(β₁ φ(q))`, not the printed `χ₁(a)x^{β₁}/φ(q)`: §45.0
of `sg_character_large_sieve.md` shows the printed form needs an extra input on `β₁`, and
`docs/corrections.md` records it as S7. The honesty frame: the exceptional zero is kept, not
excluded, and Siegel's theorem is not used; nothing about primes in progressions with a
uniform error follows until Stage S bounds `β₁`. These are classical theorems formalised, not
new. Nothing here is about Sophie Germain primes, and the Brun survivor bound remains the only
unconditional lower-bound result.

Audit: eleven headlines in `Audit/ObligationAuditBrief88.lean`, no premises, no existing
baseline line changed.

## Brief 87 — Siegel–Walfisz, part 4: the zero-free region, Landau and Page

**Unconditional, and `siegelWalfisz_obligation` stays open.** Stage Z of the blueprint is
machine-checked (`Analytic/ZeroFreeRegion.lean`):
- the positivity inequalities on `Re s > 1` (`three_four_one`, `pair_inequality` and its lift
  and one-character forms), `principal_bound` and `lift_logDeriv_bound`;
- `zeta_zeroFreeRegion` (`ζ ≠ 0` on `σ ⩾ 1 − c/log(|t| + 2)` away from `1`) and
  `principal_zeroFreeRegion`;
- `theorem12_3`: Koukoulopoulos' Theorem 12.3 with both clauses, every zero in the region
  `ℛ_q` (`q ⩾ 3`, `ρ ≠ 1`) is real and simple, of a real non-principal character, and there is
  at most one over all characters mod `q`; `exceptionalZero_option` packages it as an
  `Option (ExceptionalData c₁ q)`;
- `landau_theorem12_5` and `page_corollary12_7`.

The constant `c₁ = 1/(2M²)` is absolute but not an explicit numeral (it uses the radius of a
punctured disc about `1` where `ζ` has no zero). The honesty frame: the exceptional zero is not
excluded, Siegel's theorem is not touched, and nothing about the distribution of primes follows
from these by themselves. They are classical theorems formalised, not new. Nothing here is
about Sophie Germain primes, and the Brun survivor bound remains the only unconditional
lower-bound result.

## Brief 86 — Siegel–Walfisz, part 3: Landau's lemma, zeros near `Re s = 1`, and Lemma 12.2

**Unconditional, and `siegelWalfisz_obligation` stays open.** Stage B of the blueprint is
complete and machine-checked:
- `landau_lemma` and `landau_zero_count` (`Analytic/LandauLemma.lean`): Landau's lemma
  (Koukoulopoulos, Lemma 8.6) with constant 12 and the zero count `M / log 2`, from the
  derivative form of Borel–Carathéodory (`borelCaratheodory_deriv`, constant 24), mathlib's
  `extract_zeros_poles`, the maximum principle and Jensen's inequality; pure complex analysis;
- B3 and B4 (`Analytic/LFunctionZeros.lean`): for every character of every modulus, at most
  `K(log(q(|t| + 2)) + log(1/η))` zeros of `L(s, χ)` in `closedBall (1 + η + it) (2/5)`, and
  `L′/L + 1_{χ=1}/(s − 1)` equal to the sum over them up to the same error on the disc of
  radius `1/5`; at `η = 1/10` the error is `K log(q(|t| + 2))`;
- `lemma12_2`: Lemma 12.2 for `1 < σ ⩽ 6/5`, with no primitive reduction.

Also: §42.4 corrected after the Brief 85 scoring (`3L/c₁`, and (B4′) restated in the form
proved). The honesty frame: these are classical facts of complex analysis and about
`L`-functions, and nothing about the distribution of primes follows from them by themselves.
They are a formalisation, not new. Nothing here is about Sophie Germain primes, and the Brun
survivor bound remains the only unconditional lower-bound result.

## Brief 85 — Siegel–Walfisz, part 2: `L(s, χ)` on `Re s > 0`, uniform bounds, and `Re s > 1`

**Unconditional, and `siegelWalfisz_obligation` stays open.** The first half of Stage B of
the blueprint is machine-checked, without the functional equation:
- `LFunction_eq_Lps` (`Analytic/LFunctionBounds.lean`): for non-principal `χ` mod `q`,
  mathlib's `L(s, χ)` equals the partial-summation continuation on `Re s > 0`;
- the uniform upper bounds on `Re s ⩾ σ₀ > 0`: `‖L(s, χ)‖ ⩽ (1 + 1/σ₀) q (‖s‖ + 2)`, and
  `(2 + 1/σ₀)(‖s‖ + 2)²` for `(s − 1)ζ(s)` (times `q` for the principal character);
- on `Re s > 1` (`Analytic/LFunctionRightHalf.lean`): `‖L(s, χ)‖ ⩾ (σ − 1)/σ`,
  `‖L(s, χ)‖ ⩽ σ/(σ − 1)`, `‖L′/L(s, χ)‖ ⩽ −ζ′(σ)/ζ(σ) ⩽ 1/(σ − 1) + K` on `(1, 2]`.

Also: no opened source proves the Stage E estimate by a shift into the zero-free region, so
§42.4 of `sg_character_large_sieve.md` gives a paper derivation, which Brief 88 will
formalise. The honesty frame: these are classical facts about `L`-functions, and nothing
about the distribution of primes follows from them by themselves. They are a formalisation,
not new. Nothing here is about Sophie Germain primes, and the Brun survivor bound remains the
only unconditional lower-bound result.

## Brief 84 — Siegel–Walfisz, part 1: Perron's formula for Dirichlet series and the residue lemma

**Unconditional, and `siegelWalfisz_obligation` stays open.** The proof of the
Siegel–Walfisz theorem has begun; its first stage is machine-checked:
- `perronDirichlet` (`Analytic/PerronDirichlet.lean`): Koukoulopoulos' Theorem 7.2, Perron's
  formula for a Dirichlet series with coefficients `|f(n)| ⩽ C n^θ (1 + log n)^A`, with the
  explicit constant `C(172·4^A + 48(4(A+1))^A + 3^A)`, uniform in `f`, `x`, `T` and `α`;
- `rectBoundary_residue` and `rectBoundary_shift` (`Analytic/RectangleResidue.lean`): the
  residue lemma for rectangles, principal parts as explicit finite sums;
- `perronPsiChi` (`Analytic/PerronPsiChi.lean`, the stretch): Perron's formula for
  `ψ(x, χ)` against `−L′/L`, every character, absolute constant.

The honesty frame: these are inequalities and identities about general Dirichlet series and
explicit functions, and nothing about the distribution of primes follows from them by
themselves. They formalise textbook material and are not new. The Siegel–Walfisz theorem
is classical and its constant is ineffective; nothing here is about Sophie Germain primes,
and the Brun survivor bound remains the only unconditional lower-bound result.

Also in this brief: the source at the page (§41.1 of `sg_character_large_sieve.md`) and the
blueprint `docs/siegel_walfisz_plan.md` (Briefs 85–90 proposed). Audit: seven headlines in
`Audit/ObligationAuditBrief84.lean`, no premises, no existing baseline line changed.

## Brief 83 — tidy-up after the linear sieve, and a survey for Siegel–Walfisz

**No mathematical claim changes.** One registered obligation is proved outright:
`gaussSumNormPrimitive_proved : gaussSumNormPrimitive_obligation` (`GaussSumNorm.lean`),
from mathlib's Gauss-sum norm. It is unconditional, and nothing about primes follows from
it. Everything else is records:
- `tools/check_records.py` and `tools/gen_endpoints.py` (with `docs/ENDPOINTS.md`), both
  run by `check.sh`;
- the open obligations classified (§3.1 of `docs/STATUS.md`): only
  `siegelWalfisz_obligation` is on the critical path;
- the source notes consolidated in `docs/corrections.md`;
- `docs/siegel_walfisz_survey.md`, the scouting survey, with the plan stub
  `docs/siegel_walfisz_plan.md`.

Chen's argument for `2p + 1` remains machine-checked conditional on the Siegel–Walfisz
theorem alone, which is not proved here and is ineffective. It is a known theorem
formalised, it is not about Sophie Germain primes, and the Brun survivor bound remains
the only unconditional lower-bound result.

## Brief 82 — the linear sieve, part 6: the assembly, `linearSieve_proved`, and Chen's argument for `2p + 1` on Siegel–Walfisz alone

**Unconditional: `linearSieve_proved : linearSieve_obligation`.** **Conditional on
`siegelWalfisz_obligation` alone: `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`,
infinitely many primes `p` with `2p + 1` a `P₂`.**

The honesty frame, in full:
- `linearSieve_obligation` is **proved**, exactly as registered in Brief 74: the
  linear sieve of GSM 203 p. 202, in the family form of §31.2.
- Chen's argument for `2p + 1` is machine-checked conditional on the
  Siegel–Walfisz theorem alone, which is not proved here and is ineffective.
- The result is known: Iwaniec's linear sieve, and Chen's theorem for `2p + 1`.
  This is a formalisation, not a new theorem.
- It is not about Sophie Germain primes, nothing here is evidence toward the
  Sophie Germain conjecture, and the Brun survivor bound remains the only
  unconditional lower-bound result.

Files:
- **WS0** (§39.1): the paper proof E0–E5, with `K₀ = 100000`,
  `ε = min(1/150, η/K₀)`, `w = exp(1 + 6C/ε)`, `M = 4^{⌊w⌋₊}`, `z = 2y`, `D' = y^u/M`, and
  the eventual thresholds.
- **WS1–WS4** (`LinearSieveProof.lean`, 1033 lines): removing the small primes (E1),
  the dimension condition from Axiom 2 (E2), the level and the remainder (E3–E4), the
  four cases (E3–E5), then `linearSieve_proved` and the corollary (§39.2).
- **Audit**: 20 headlines in `Audit/ObligationAuditBrief82.lean`. The only change to an
  existing baseline line is `linearSieve_obligation`: open → proved.

## Brief 81 — the linear sieve, part 5: the main terms `G±` against `V(z)·(𝔽 + Cε)` and `V(z)·(𝕗 − Cε)`

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Unconditional: for a finite set `P` of primes below `z`, a density `0 ⩽ δ < 1` with
the `(1 + ε)` dimension condition and `0 ⩽ ε ⩽ 1/150`,
`G⁺ ⩽ V(z)(𝔽(s) + 29600ε)` for `s ⩾ 1` and `G⁻ ⩾ V(z)(𝕗(s) − 29600ε)` for `s ⩾ 2`**
(`rosserG_upper_le`, `rosserG_lower_ge`, from `rosserG_upper_eq`, `rosserG_lower_eq`,
`Tn_succ`, `Tn_one_eq`, `partial_summation` and `Tn_le`).

The honesty frame, in full:
- No obligation changes status. `linearSieve_obligation` stays open; this is
  the fifth stage (D1–D5) of its proof.
- These are sieve inequalities under explicit hypotheses on `δ` (the dimension
  condition is a hypothesis of each theorem, not an obligation). They say nothing
  yet about sifted sets of integers; the assembly is Brief 82.
- The derivations of D1–D5 are the builder's (§38.1), following [L] (4.3)–(4.4),
  [BJS] (28) and Lemma 11, and [B20] Lemma 7 at the page; Lean checks them.
- The `P₂` endpoint for `2p + 1` is still conditional on
  `linearSieve_obligation` and `siegelWalfisz_obligation`, neither proved here.
- Nothing here is new, nothing here is about Sophie Germain primes, and the
  Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§38.1): the paper derivations of D1–D5; exact rational checks of D1 and D2
  in 12 cases and a numerical check of D3 (`scripts/linear_sieve_main_check.py`,
  evidence only).
- **WS1–WS4** (`LinearSieveMain.lean`, 1542 lines, unconditional): D1 and D2, D3, the
  `τ_n` and D4, D5 (§38.2). The recursion removes the largest prime, and D3 needs
  `Φ(w) ⩾ 0` (§38.3).
- **The constant for Brief 82** is `C = 29600`.
- **Audit**: 21 headlines in `Audit/ObligationAuditBrief81.lean`, grouped by
  deliverable, all with no premises. No status changed.

## Brief 80 — the linear sieve, part 4: the constant `A = 2e^γ`, and the match with the registered closed forms

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Unconditional: `A = 3𝔽(3) = 2e^γ`, and `𝔽 = 2e^γ·F₀` on `[1, 5]` and
`𝕗 = 2e^γ·f₀` on `[2, 6]` for Brief 73's closed forms**
(`Aconst_eq_two_exp_eulerMascheroni`, `FF_eq_sieveF0`, `ff_eq_sieveSmallF0`, with
`qfun_one_eq : q(1) = e^{−γ}`).

The honesty frame, in full:
- No obligation changes status. `linearSieve_obligation` stays open; this is
  the fourth stage (C5–C6) of its proof.
- These are statements about explicit real functions. They say nothing yet
  about sifted sets. The main terms are Brief 81 and the assembly Brief 82.
- The derivation of `A = 2e^γ` is the builder's (Brief 77, node C5), not a
  citation; Lean checks it.
- The `P₂` endpoint for `2p + 1` is still conditional on
  `linearSieve_obligation` and `siegelWalfisz_obligation`, neither proved here.
- Nothing here is new, nothing here is about Sophie Germain primes, and the
  Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§37.1): the proof as fifteen passages J1–J15, each with the analytic
  justification formalised; the sanity script finds `q(1) − e^{−γ} = −1.6·10⁻⁹`
  and `⟨P, q⟩ = 2` to `2·10⁻⁷` at `s = 2, 2.5, 3, 5, 8`.
- **WS1–WS5** (`LinearSieveConst.lean`, 894 lines, unconditional), five
  deliverables: the improper integrals, the boundary terms, Euler's constant,
  `A = 2e^γ`, and the match with the closed forms (§37.2). `s = 3` needs no case
  split (§37.3).
- The identification gap of Brief 74 (uniqueness of `F`, `f`) is closed for the
  registered ranges; recorded only.
- **Audit**: 44 headlines in `Audit/ObligationAuditBrief80.lean`, grouped by
  deliverable, all with no premises. No status changed.

## Brief 79 — the linear sieve, part 3: `𝔽` and `𝕗` as series, the integral system, the limits, and `𝕗(2) = 0`

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Unconditional: the series `𝔽 = 1 + Σ_{n odd} f_n` and `𝕗 = 1 − Σ_{n even} f_n`
converge and are continuous, satisfy the integral system `s𝔽(s) = A` on `[1, 3]`,
`s𝔽(s) = A + ∫_3^s 𝕗(t − 1)`, `s𝕗(s) = 2𝕗(2) + ∫_2^s 𝔽(t − 1)`, tend to `1` faster
than `s^{−2}`, and `𝕗(2) = 0`** (`FF_continuousOn`, `ff_continuousOn`,
`mul_FF_eq_Aconst`, `mul_FF_eq_integral`, `mul_ff_eq_integral`,
`tendsto_sq_mul_FF_sub_one`, `tendsto_sq_mul_ff_sub_one`, `ff_two_eq_zero`).

The honesty frame, in full:
- No obligation changes status. `linearSieve_obligation` stays open; this is
  the third stage (C1–C4) of its proof.
- These are statements about explicit real functions. They say nothing yet
  about sifted sets. The constant `A = 2e^γ` is Brief 80.
- The `P₂` endpoint for `2p + 1` is still conditional on
  `linearSieve_obligation` and `siegelWalfisz_obligation`, neither proved here.
- Nothing here is new, nothing here is about Sophie Germain primes, and the
  Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§36.1): the sanity script finds `A` within `2.1·10⁻⁶` of `2e^γ` and
  `𝕗(2) ≈ 1.3·10⁻⁶`, and the C2 residuals below `1.1·10⁻⁶`; the §34.2 typo
  `3A/3` is corrected; the C4 proof is fixed as the adjoint `Λ` on `[3, ∞)`.
- **WS1–WS3** (`LinearSieveFF.lean`, 631 lines, unconditional): domination by
  `2κⁿ`, continuity by `continuousOn_tsum`, the integral system by termwise
  integration, the limits through `h = 3e^{−s}/s`, and `𝕗(2) = 0` through
  `Λ(3) = −2𝕗(2)` and `Λ(∞) = 0` (§36.2).
- **Audit**: fourteen headlines in `Audit/ObligationAuditBrief79.lean`, all with
  no premises. No status changed.

## Brief 78 — the linear sieve, part 2: the functions `f_n`, their support and their decay

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Unconditional: for `h` and `H` of Bordignon–Johnston–Starichkova,
`H(s) ⩽ 0.9607·s·h(s)` for `s ⩾ 2`, and the functions `f_n` vanish on
`[n + 2, ∞)` and satisfy `f_n ⩽ 2e²·0.9607^{n−1}·h`** (`Hfn_le`, `Hfn_three_le`,
`hfn_sub_one_le`, `fn_eq_zero`, `fn_recursion`, `fn_le_of_odd`,
`fn_le_of_even`, `fn_summable_and_tsum_le`).

The honesty frame, in full:
- No obligation changes status. `linearSieve_obligation` stays open; this is
  the second stage (B1–B6) of its proof.
- These are statements about explicit real functions. They say nothing yet
  about sifted sets. The functions `𝔽` and `𝕗` and the constant `2e^γ` are
  Briefs 79–80.
- The `P₂` endpoint for `2p + 1` is still conditional on
  `linearSieve_obligation` and `siegelWalfisz_obligation`, neither proved here.
- Nothing here is new, nothing here is about Sophie Germain primes, and the
  Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§35.1): B1–B6 checked against [BJS] (7), (15)–(18) and Lemmas 8–10,
  with what [BJS] proves and what it cites, and the cited proofs written out.
  - The single Stage-D ratio `κ + (4e/3 + κ)ε` exceeds `1` at `ε = 1/100`
    (`1.00655`), as the reviewer found. §34.2 and the plan now use
    `ε ⩽ 1/150`.
  - Two source notes on [BJS] Lemmas 9 and 12 are in `docs/corrections.md`.
  - The sanity script `scripts/linear_sieve_fn_check.py` (evidence only) finds
    the series within `2.1·10⁻⁶` of the registered closed forms.
- **WS1–WS2** (`LinearSieveFn.lean`, unconditional): `h`, `H`, `E₁(3)`, B4, B5
  and (26); the `f_n`, one induction for their support, nonnegativity,
  continuity and monotonicity; the recursion; the decay; and the summability.
  - The tight case of B5 is `s = 2`, with slack `4.6·10⁻⁶`. It is closed by a
    degree-8 Taylor bound for `E₁(3)` and a monomial-wise polynomial
    inequality in `e^{−1}` (§35.2).
- **Audit**: eight headlines in `Audit/ObligationAuditBrief78.lean`, all with no
  premises. No status changed.

## Brief 77 — the linear sieve, part 1: the source, the blueprint, and Rosser's weights

> **Superseded in part (Brief 82).** `linearSieve_obligation` is now proved (`linearSieve_proved`), and Chen's argument for `2p + 1` assumes `siegelWalfisz_obligation` alone (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`; see `docs/STATUS.md` and `docs/ENDPOINTS.md`). The section below is the record as of its brief and is kept unchanged.

**Unconditional: Rosser's weights at `β = 2` satisfy the sandwich
`Σ_{d ∣ n} λ⁻(d) ⩽ 1_{(n, P) = 1} ⩽ Σ_{d ∣ n} λ⁺(d)`, and the sifted sum lies
between `X·G⁻ − R` and `X·G⁺ + R`** (`rosserLower_sandwich`,
`rosserUpper_sandwich`, `siftedSum_ge_rosser`, `siftedSum_le_rosser`).

The honesty frame, in full:
- No obligation changes status. `linearSieve_obligation` stays open. Its proof
  has begun, and this is its first stage.
- The sandwich and the reduction to `G±` are classical and elementary. They
  say nothing yet about the size of `G±`, which is where the analytic content
  of the linear sieve lies (Briefs 78–82, `docs/linear_sieve_plan.md`).
- The `P₂` endpoint for `2p + 1` is still conditional on
  `linearSieve_obligation` and `siegelWalfisz_obligation`, neither proved here.
- Nothing here is new, nothing here is about Sophie Germain primes, and the
  Brun survivor bound remains the only unconditional lower-bound result.

Files:
- **WS0** (§34.1): the sources. Motohashi's TIFR lectures were unavailable
  (HTTP 404), so by the user's decision the permitted arXiv sources were used:
  Kumchev–Tolev math/0412220 §4.2, Lichtman 2109.02851 Lemma 4.3,
  Bordignon–Johnston–Starichkova 2207.09452 §2, and Bordignon 2007.08774. The
  implication of the stated linear sieve to the registration is recorded with
  its reductions.
- **WS1** (§34.2, `docs/linear_sieve_plan.md`): the blueprint, stages A–E. The
  analytic heart is resolved on paper: `F` and `f` are built as series of the
  compactly supported `f_n`, the constant `2e^γ` comes from adjoint functions
  and mathlib's integral formula for `γ`, and the dimension condition enters as
  `(1 + ε)` after removing the small primes.
- **WS2** (`RosserWeights.lean`, unconditional): the weights, the insertion rule,
  the sign induction, the sandwich, `|λ±| ⩽ 1`, the supports, the trivial case,
  and the reduction pair. The sanity script `scripts/rosser_sandwich_check.py`
  found no violation for `n ⩽ 10⁴` (§34.3).
- **Audit**: seven headlines in `Audit/ObligationAuditBrief77.lean`, all with no
  premises. No status changed.
