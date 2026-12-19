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

## 4. What is currently unconditional in the sieve track

`SophieGermain/Sieve.lean` places the polynomial congruence sieve in mathlib's
`BoundingSieve`/`SelbergSieve` framework.  Its unconditional contents include:

- `sgNu`: the multiplicative local-density function, with prime values `1/2`
  at `2` and `2/p` at odd primes;
- `sgNu_mult`, `sgNu_pos_of_prime`, `sgNu_lt_one_of_prime`, and
  `sgNu_prime_eq_sgLocalDensity`;
- `sgSieveSupport x`, the values `n(2n+1)` for `1 ≤ n ≤ x`;
- `card_sgSieveSupport`, using strict monotonicity of `n ↦ n(2n+1)`;
- the structures `sgBoundingSieve` and `sgSelbergSieve`;
- `sgSiftedSum_eq_card`, identifying the sifted sum with the number of support
  values coprime to the primorial sieve modulus;
- `sgSieve_sum_weights_eq_totalMass`;
- `sgSieve_multSum_eq_card`, identifying each divisibility sum with the exact
  number of `n ≤ x` for which `d ∣ n(2n+1)`;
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

The last inequality is exact but unevaluated.  It is a scaffold, not yet the
analytic upper bound.  In particular the repository does **not** currently
prove either

```lean
piSG x ≤ C x / (log x)^2
```

eventually, or convergence of the reciprocal sum of Sophie Germain primes.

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
Möbius-inversion algebra for truncated optimal Selberg weights.  (The finite
algebra is adapted from Apache-2.0-licensed public code, as recorded in the
file header.)  For cutoff `R`, the resulting weights are normalized, supported
on divisors at most `R`, bounded absolutely by `1`, and satisfy the exact
finite main-term identity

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

(`piSG_le_truncated_optimal_crude_error`).  This is a finite sieve identity
with explicit objects, not yet an asymptotic upper bound: the missing input is
a lower bound for the truncated Selberg denominator.  The elementary target is
that this denominator be comparable to `(log R)^2` for a suitable sieve height
`z`; that estimate is not currently proved here.

`SophieGermain/Mertens.lean` contains the exact Abel-summation identity

```lean
primeReciprocalSum x =
  π⌊x⌋/x + ∫₂ˣ π⌊t⌋/t² dt
```

(`primeReciprocalSum_eq_pi_div_add_integral`).  This is unconditional, but the
Mertens estimates needed to use it are not yet proved in the repository.

Accordingly, of the suggested milestones:

- **M1:** partial — exact partial-summation infrastructure only;
- **M2:** landed — the polynomial sieve is set up in mathlib's framework, with
  exact CRT root counts and congruence remainder control;
- **M3:** partial — the exact finite optimal-weight main-term identity is
  proved, but the required lower bound for the truncated denominator is not;
- **M4:** partial — the pointwise remainder and a crude finite error-sum bound
  are proved, but the error sum has not yet been inserted into an asymptotic
  cutoff choice;
- **M5:** not landed — no eventual `piSG` upper-bound theorem;
- **M6:** not landed — no reciprocal-summability theorem.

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

## 8. Classification summary

### Unconditional Lean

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
- the exact Abel-summation identity in `Mertens.lean`.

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
- group-theoretic Sophie Germain endpoints such as `sophieGermain_sharp` and
  `sophieGermain_attained`, hypotheses: primality of the particular `q` and
  `2q+1`.

### Open or heuristic, not proved in Lean

- `SGInfinite`;
- `SGDyadic`;
- the Hardy–Littlewood/Bateman–Horn asymptotic;
- every lower-bound statement for `piSG`;
- the stronger statement that `2p+1` is prime infinitely often, as opposed to
  the Chen-type almost-prime alternatives.

### Computational only

- the counts, ratios and gaps in `data/brief29_sg_scan.csv`;
- agreement with tabulated values in the checked finite range;
- all small-prime gap observations.
