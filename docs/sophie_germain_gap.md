# The gap from sieve upper bounds to Chen-type almost-prime results

> **Status: early literature map, superseded in role.** This note was written
> before the lower-bound programme existed. Its successor documents are
> `docs/sg_lower_bound_route.md` (Brief 44 — the route analysis, tier table,
> and cost accounting), which machine-checks the combinatorial core described
> here only qualitatively, and `docs/sg_chen_bridge.md` (Brief 48 — the
> obligation-level audit of the analytic inputs). Read those first; this note
> remains useful mainly for its reference list. The content below is retained
> unchanged for provenance.

This note is a literature map, not a claim of progress towards the Sophie
Germain conjecture.  Statements about the literature are accompanied by
references at the end.  Interpretations of what those methods would mean for
this repository are labelled as such.

## 1. What is known

Chen's theorem, in its original Goldbach form, says that every sufficiently
large even integer is the sum of a prime and an integer with at most two prime
factors, counted with multiplicity.  Chen's paper is [Chen1973]; a detailed
proof is in Chapter 11 of Halberstam and Richert's *Sieve Methods*
[HalberstamRichert1974], and Halberstam's exposition [Halberstam1975] gives a
quantitative form of the theorem.

The standard Sophie Germain almost-prime variant is:

> There are infinitely many primes `p` for which `2p+1` has at most two prime
> factors, counted with multiplicity.

Equivalently, for those primes, `2p+1` is either prime or a product of two
primes.  Goldston, Graham, Pintz and Yıldırım explicitly state that Chen's
method, referring to Chapter 11 of [HalberstamRichert1974], proves this
`2p+1` alternative; see the discussion around equation (1.2)–(1.4) of
[GGPY2011].  Thus the variant is standard literature, but the citation
available here is a secondary source describing Chen's method rather than a
separate theorem isolated in Chen's original Goldbach paper.  This
distinction is worth retaining.  In the quantitative exposition in
[Halberstam1975], the displayed linear-form theorem has coefficient `a = ±1`;
the `2p+1` case is a closely related linear-form application of Chen's method,
not literally that displayed specialization.

This almost-prime statement does not decide whether `2p+1` is prime or a
product of two primes.  In particular it does not by itself identify any of
those companions as prime.

## 2. Ingredients of Chen's proof

The proof of Chen-type theorems has three principal ingredients.

1. **A lower-bound sieve.**  The linear sieve of Jurkat–Richert, or the
   Rosser–Iwaniec linear sieve in modern presentations, gives both upper and
   lower bounds for sifted sets.  Chen's argument uses a weighted version of
   this lower-bound sieve.  The weighting is arranged so that integers with
   too many prime factors do not contribute positively.  A detailed account is
   Chapter 11 of [HalberstamRichert1974].

2. **Level of distribution one-half.**  For prime sequences one needs averaged
   control of primes in arithmetic progressions.  Bombieri–Vinogradov type
   information supplies, in classical terms, level of distribution `1/2`.
   This controls the accumulated remainder terms after the sieve is applied.
   Standard statements and references can be found in Friedlander and
   Iwaniec's book [FriedlanderIwaniec2010]; the original large-sieve work of
   Bombieri and Vinogradov is the usual primary source.

3. **Chen's switching principle.**  The most delicate part is the term
   counting companions with three prime factors.  Chen rearranges or switches
   this term into a different sifted sequence, to which an upper-bound sieve
   can be applied.  The gain from subtracting this upper-bound contribution is
   what leaves a positive lower bound for companions with at most two prime
   factors.  This is the argument exposed in Chapter 11 of
   [HalberstamRichert1974] and in [Halberstam1975].

The present repository has only some of the surrounding infrastructure:

- a fully formal upper Selberg `Λ²` sieve for the polynomial values
  `n(2n+1)`;
- exact finite CRT congruence counting and pointwise remainder bounds;
- Chebyshev prime-counting estimates and explicit prime-reciprocal upper
  bounds;
- finite arithmetic-progression versions of the upper sieve.

It does **not** have a lower-bound linear sieve, the Jurkat–Richert or
Rosser sieve, weighted Chen sieves, Bombieri–Vinogradov, or a formalization of
the switching argument.  Consequently the existence of a finite upper-sieve
main term in this repository is not evidence either for or against a future
lower-bound argument.

## 3. The parity barrier

The parity problem is a limitation of classical sieve axioms.  In the form
emphasized by Friedlander and Iwaniec, a sieve whose input consists only of
congruence distribution information cannot distinguish integers according to
the parity of their number of prime factors.  Chapter 16 of *Opera de Cribro*,
"Asymptotic sieve and the parity principle" [FriedlanderIwaniec2010], is the
standard book reference.  Selberg's examples, also discussed in
[GGPY2011], show that the extremal functions of the linear sieve are attained
on sequences concentrated on opposite parity classes.

The mechanism can be described without any technical formulation.  Suppose two
weighted sequences have essentially the same distribution in arithmetic
progressions to every modulus relevant to the sieve, but one is supported on
integers with an even number of prime factors and the other on integers with an
odd number.  The sieve axioms see only the arithmetic-progression distribution,
so they assign the same main terms and acceptable remainder sums to the two
sequences.  Any conclusion proved from those axioms alone must therefore be
compatible with both parity classes.  It cannot force the surviving companion
to have the odd number of prime factors required for primality.

Increasing the level of distribution does not by itself remove this problem.
Level of distribution says how large the moduli may be before the averaged
error becomes unacceptable; it does not change the fact that equidistribution
in residue classes is parity-insensitive.  For the Sophie Germain problem this
is exactly the final step that Chen's theorem cannot perform: a companion with
at most two prime factors may have one or two such factors, and sieve input of
the classical kind cannot separate those alternatives.  This parity obstruction
is standard; the application of the general principle to this repository is
the author's reading.

## 4. What extra information would suffice

The known ways around parity use additional, sequence-specific bilinear
information.  Friedlander and Iwaniec's asymptotic sieve for primes adds a
bilinear cancellation hypothesis to the classical sieve framework
[FriedlanderIwaniec1998b].  Their proof that `a²+b⁴` captures its primes
[FriedlanderIwaniec1998a] verifies the required input for that very special
sparse sequence.  Heath-Brown's proof that `x³+2y³` represents infinitely many
primes [HeathBrown2001] uses a different but related package of slicing and
bilinear exponential-sum information.

In broad terms, Type I information concerns distribution of the sequence in
residue classes and is close to the classical sieve input.  Type II, or
bilinear, information concerns cancellation in sums of convolution type: one
suitable variable is not confined to a single residue class, and cancellation
in its coefficient sequence can be exploited.  This additional input can see
the difference between primes and products of two primes because it is not
merely a list of congruence distribution facts.

No such bilinear estimate is presently known for the Sophie Germain sequence.
For the companion sequence one would need, roughly speaking, strong uniform
cancellation for bilinear convolution weights applied to values generated by
the linked linear forms `n` and `2n+1`, together with enough control of the
relevant congruence sums to feed an asymptotic sieve.  A precise hypothesis
would have to specify the coefficient supports, the uniformity in moduli and
in the convolution variables, and the required saving.  Merely restating
Bombieri–Vinogradov level one-half, or even a hypothetical larger level of
distribution, would remain Type I information and would not break parity.

The reason the known examples do not transfer is structural.  In
`a²+b⁴` and `x³+2y³`, the variables are independent enough that delicate
factorization and lattice/character-sum transformations produce usable
bilinear forms.  For Sophie Germain primes the two
linear forms share the same
underlying integer `n`, and the primality of `n` itself is part of the binary
problem.  There is no known independent second variable or factorization trick
that produces the required Type II cancellation.  This paragraph is the
author's interpretation of the literature, not a theorem from the cited
sources.

## 5. Where this project stands

The repository now proves unconditionally, in Lean, the classical upper bound
`π_SG(x) = O(x/(log x)²)`, convergence of the sum of reciprocals of Sophie
Germain primes, almost-prime factor constraints for survivors of the finite
upper sieve, an arithmetic-progression version of that sieve, explicit
upper prime-reciprocal Mertens bounds, and width-dependent upper bounds for
sieve survivors stratified by the location of a companion prime factor.  These are upper-bound and structural
results.  They do not supply a lower-bound sieve, averaged distribution
information at the level required by Chen's method, or any parity-breaking
bilinear estimate.  Nothing in the present work should be read as progress
towards the Sophie Germain conjecture.

## References

- [Chen1973] J. R. Chen, "On the representation of a large even integer as the
  sum of a prime and the product of at most two primes", *Scientia Sinica* 16
  (1973), 157–176.
- [HalberstamRichert1974] H. Halberstam and H.-E. Richert, *Sieve Methods*,
  Academic Press, 1974, especially Chapter 11.  Dover reprint, 2011.
- [Halberstam1975] H. Halberstam, "A proof of Chen's theorem", *Astérisque*
  24–25 (1975), 281–293.
- [FriedlanderIwaniec1998a] J. Friedlander and H. Iwaniec, "The polynomial
  `X²+Y⁴` captures its primes", *Annals of Mathematics* 148 (1998), 945–1040.
- [FriedlanderIwaniec1998b] J. Friedlander and H. Iwaniec, "Asymptotic sieve
  for primes", *Annals of Mathematics* 148 (1998), 1041–1065.
- [FriedlanderIwaniec2010] J. Friedlander and H. Iwaniec, *Opera de Cribro*,
  American Mathematical Society Colloquium Publications 57, 2010, especially
  Chapter 16, "Asymptotic sieve and the parity principle".
- [HeathBrown2001] D. R. Heath-Brown, "Primes represented by `x³+2y³`",
  *Acta Mathematica* 186 (2001), 1–84.
- [GGPY2011] D. A. Goldston, S. W. Graham, J. Pintz and C. Y. Yıldırım,
  "Small gaps between almost primes, the parity problem, and some conjectures
  of Erdős on consecutive integers", *International Mathematics Research
  Notices* 2011, no. 7, 1439–1450, doi:10.1093/imrn/rnq124.
