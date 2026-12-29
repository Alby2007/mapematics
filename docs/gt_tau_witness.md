# Second-family witnesses for the `tau` frontier

**gt-brief-11 working document, 2026-12-27.** This document verifies the
second-family witness route to `tau q < c(q)`, extracts the relevant
large-prime-factor literature, records the supporting computation, prices the
Lean attachment, and separates the consequences for the paper from the
evidence. Nothing here edits a `.lean` file or the paper.

The observation being checked is not assumed in advance. Workstream 1 below
verifies the algebraic part and also sharpens it; the literature and
computation sections are filled in their own workstreams.

## gt-brief-12 formalisation status, 2026-12-27

The interface scoped in §4 is now machine-checked in
`lean/PsiQ2/GeneralQ/WitnessArithmetic.lean`. The formalised arithmetic is
exactly the scoped comparison chain: `tau q < 2/q²`, `2/q² ≤ 1/p` from
`2p ≤ q²`, `1/p < u p 1`, and `u p 1 < sgConfigValue ℓ p`. In particular,
`tau_lt_configMax_of_secondFamilyWitness` is the machine-checked form of the
paper's Proposition 9′ at the configuration-maximum interface, and
`generalQ_sharp_of_largeFactorWitness` is the sharp frontier theorem with the
per-prime witness still explicit.

The uniform existence statement `SecondFamilyWitnessesFrom q₀` is **not**
proved. It is a named propositional input, visible in the obligation audit,
and is consumed only by the explicitly conditional endpoint
`generalQ_sharp_of_secondFamilyWitnesses`. No computed witness, primality
search, finite range, or large-prime-factor analytic theorem has been imported
into the Lean development. The small primes `q ∈ {5, 7, 11}`, the finite
intermediate range, and formalisation of the analytic input remain outside
the machine-checked development.

## 1. The algebra of the second-family witness

### 1.1 Formulas read from the current tree

No formula in this section is copied from the brief specification alone. The
current Lean tree gives:

- `u r a = (r^a : ℚ) / psiC (r^a)`, `General/CyclicArithmetic.lean:874`.
- `sgConfigValue ℓ p = (1 - u p 1) / (psiC ℓ : ℚ) + u p 1`,
  `GeneralQ/Main.lean:23-24`.
- `qConfigValue q p = (1 - u p 1) * ((psiC q : ℚ) / psiC (q^2)) + u p 1`,
  `GeneralQ/Main.lean:28-29`.
- `tau q = (1 + (q+1)^2/(2q^3))/(q^2+3q+3) + (q+1)^2/q^4`,
  `General/NonNormalSylowGeneral.lean:23-26`.
- For prime `p`, `u_prime_one_eq` gives
  `u p 1 = p/(p² - p + 1)`, `Parametric/SophieGermain.lean:68-70`.
- For prime `ℓ`, `psiC_prime_rat` gives
  `psiC ℓ = ℓ² - ℓ + 1`, `Parametric/SophieGermain.lean:29-30`.
- `tau_eq_closed` gives
  `tau q = (4q⁴ + 11q³ + 22q² + 19q + 6)/(2q⁴(q²+3q+3))`,
  `GeneralQ/TauArithmetic.lean:19-22`.

In this document, for prime `p` write

```text
U(p) = p/(p² - p + 1).
```

### 1.2 The two strict comparison steps

Let `ℓ` and `p` be primes. First,

```text
1 - U(p)
  = 1 - p/(p² - p + 1)
  = (p - 1)²/(p² - p + 1)
  > 0,
```

because `p > 1` and `p² - p + 1 = p(p-1) + 1 > 0`. Also

```text
psiC ℓ = ℓ² - ℓ + 1 > 0.
```

Consequently the first summand of the second-family value is strictly
positive:

```text
sgConfigValue ℓ p - U(p)
  = (1 - U(p))/(ℓ² - ℓ + 1)
  > 0,
```

so

```text
sgConfigValue ℓ p > U(p).                                        (1)
```

This is slightly stronger than the non-strict lower bound stated in the
brief observation.

Next,

```text
U(p) - 1/p
  = p/(p² - p + 1) - 1/p
  = (p - 1)/(p(p² - p + 1))
  > 0,
```

again because `p > 1`. Hence

```text
U(p) > 1/p.                                                      (2)
```

Combining (1) and (2),

```text
sgConfigValue ℓ p > 1/p.                                         (3)
```

The divisibility hypothesis `ℓ ∣ p - 1` and the inequality `q < ℓ` are not
used in (3); they are exactly the hypotheses needed for the value to belong
to the second configuration family.

### 1.3 The comparison `tau q < 3/q²`

Exact rational algebra gives

```text
3/q² - tau q
  = (2q⁴ + 7q³ - 4q² - 19q - 6) /
      (2q⁴(q² + 3q + 3)).                                      (4)
```

The denominator is positive for `q > 0`. The numerator does not itself have
positive coefficients, so put `q = s + 5`. Exact expansion gives

```text
2q⁴ + 7q³ - 4q² - 19q - 6
  = 2s⁴ + 47s³ + 401s² + 1466s + 1924.                           (5)
```

For `q ≥ 5`, `s = q - 5 ≥ 0`, so every term on the right of (5) is
nonnegative and the constant term is positive. Thus the numerator is
positive and

```text
tau q < 3/q²        for every real q ≥ 5, in particular every prime q ≥ 5.
                                                                 (6)
```

CAS verification record. With sympy 1.14.0, using exact rational symbolic
algebra and no floating-point arithmetic, the command fragment was

```python
q, s = sp.symbols('q s')
tau = (4*q**4 + 11*q**3 + 22*q**2 + 19*q + 6) / \
    (2*q**4*(q**2 + 3*q + 3))
num, den = sp.fraction(sp.together(3/q**2 - tau))
sp.expand(num), sp.factor(den), sp.expand(num.subs(q, s + 5))
```

The relevant output was

```text
numerator expanded  = 2*q**4 + 7*q**3 - 4*q**2 - 19*q - 6
denominator factored = 2*q**4*(q**2 + 3*q + 3)
shifted numerator    = 2*s**4 + 47*s**3 + 401*s**2 + 1466*s + 1924
```

### 1.4 Lemma W in the reviewer's constant

**Lemma W₃.** Let `q ≥ 5` be prime, let `ℓ` and `p` be primes with `q < ℓ`
and `ℓ ∣ p - 1`, and suppose

```text
3p ≤ q².
```

Then

```text
sgConfigValue ℓ p > tau q.
```

Proof. From `3p ≤ q²` and positivity,

```text
1/p ≥ 3/q².                                                       (7)
```

Now chain (3), (7), and (6):

```text
sgConfigValue ℓ p
  > 1/p
  ≥ 3/q²
  > tau q.
```

Every comparison is displayed above; in fact the first two inequalities in
the chain are strict. ∎

### 1.5 The sharp coefficient boundary and the recommended constant

The constant `3` is not the boundary of the numerical comparison. Define

```text
B(q) = q² tau q
     = (4q⁴ + 11q³ + 22q² + 19q + 6) /
         (2q²(q² + 3q + 3)).
```

At `q = 5`,

```text
B(5) = 2263/1075.
```

Exact algebra gives the stronger uniform comparison

```text
(2263/1075)/q² - tau q
  = (q - 5)(226q³ + 2883q² + 4343q + 1290) /
      (2150q⁴(q² + 3q + 3)).                                      (8)
```

For real `q ≥ 5` the right side is nonnegative, and it vanishes exactly at
`q = 5`. Therefore

```text
tau q ≤ (2263/1075)/q²        for all q ≥ 5.                      (9)
```

Since equality occurs at `q = 5`, no smaller constant can satisfy the
coefficient comparison `tau q ≤ C/q²` uniformly for all real `q ≥ 5`. Thus

```text
C_uniform(5 ≤ q) = 2263/1075
```

is the sharp boundary **of the coefficient comparison used in the proof**.
This is not a claim about the exact logical optimum over prime pairs
`(ℓ,p)` satisfying the arithmetic-progression divisibility constraints;
that is a different number-theoretic quantity and is not needed here.

The asymptotic boundary is smaller. Exact algebra gives

```text
2 - B(q)
  = (q³ - 10q² - 19q - 6) /
      (2q²(q² + 3q + 3)).                                        (10)
```

With `q = s + 13`,

```text
q³ - 10q² - 19q - 6 = s³ + 29s² + 228s + 254,                    (11)
```

whose coefficients are all positive. The CAS verification for the boundary
used the same exact-rational sympy session:

```python
C0 = sp.Rational(2263, 1075)
sp.factor(C0/q**2 - tau)
sp.factor(2 - q**2*tau)
sp.expand((q**3 - 10*q**2 - 19*q - 6).subs(q, s + 13))
```

with output

```text
(C0/q² - tau)
  = (q - 5)*(226*q**3 + 2883*q**2 + 4343*q + 1290) /
      (2150*q**4*(q**2 + 3*q + 3))
2 - q²*tau
  = (q**3 - 10*q**2 - 19*q - 6) /
      (2*q**2*(q**2 + 3*q + 3))
shifted cubic = s**3 + 29*s**2 + 228*s + 254
```

Hence

```text
tau q < 2/q²        for every real q ≥ 13.                       (12)
```

On the other hand,

```text
B(q) - 2 = -(q³ - 10q² - 19q - 6)/(2q²(q² + 3q + 3)),
```

so `B(q) → 2` from below as `q → ∞` along the large-`q` range; the cubic in
the numerator has its unique positive root at approximately `11.671885`.
Thus `2` is the asymptotic coefficient boundary: no constant below `2` can
work for all sufficiently large `q`, while `2` itself works for `q ≥ 13`.
The uniform-over-`q ≥ 5` boundary `2263/1075` is attained at `q = 5`; the
asymptotic boundary `2` is approached, not attained, as `q → ∞`.

This gives a sharper form of Lemma W in the range that matters for the
large-prime-factor input:

**Lemma W₂.** Let `q ≥ 13` be prime, let `ℓ` and `p` be primes with
`q < ℓ` and `ℓ ∣ p - 1`, and suppose

```text
2p ≤ q².
```

Then

```text
sgConfigValue ℓ p > tau q.
```

Proof. Exactly as in Lemma W₃, but with `1/p ≥ 2/q²` and `2/q² > tau q`
from (12). ∎

The small primes `q = 5,7,11` are a finite initial segment. They are not an
obstacle to the asymptotic application, and per-`q` computation can certify
them separately. For the rest of this brief the recommended clean constant
is therefore **2**, with the lemma stated for `q ≥ 13`, rather than the
reviewer's deliberately conservative `3`. If a single constant valid by the
same coefficient proof for every `q ≥ 5` is wanted instead, the sharp one
is `2263/1075`; a simple rational above it is `11/5`, and the reviewer's
`3` is still valid but weaker.

### 1.6 Consumption through `IsConfigMax`

The configuration definitions in the current tree are exact:

```lean
def IsSGConfigurationValue (q : ℕ) (v : ℚ) : Prop :=
  ∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ v = sgConfigValue ℓ p
```

at `GeneralQ/Main.lean:48-49`, and

```lean
def IsGeneralQConfigurationValue (q : ℕ) (v : ℚ) : Prop :=
  IsQConfigurationValue q v ∨ IsSGConfigurationValue q v
```

at `GeneralQ/Main.lean:52-53`. The maximum predicate is

```lean
def IsGeneralQConfigurationMaximum (q : ℕ) (M : ℚ) : Prop :=
  IsGeneralQConfigurationValue q M ∧
    ∀ v : ℚ, IsGeneralQConfigurationValue q v → v ≤ M
```

at `GeneralQ/Main.lean:59-61`, and

```lean
abbrev IsConfigMax (q : ℕ) (c : ℚ) : Prop :=
  IsGeneralQConfigurationMaximum q c
```

at `GeneralQ/ConfigMax.lean:303-304`.

The second-family side conditions are therefore exactly

```text
ℓ.Prime,   q < ℓ,   p.Prime,   ℓ ∣ p - 1.
```

They match the second disjunct of `IsGeneralQExtremal` at
`GeneralQ/Equality.lean:53-57`:

```lean
(∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧
  c = sgConfigValue ℓ p ∧ IsPrimePrimeExtremalAt ℓ p G)
```

Consequently, under the hypotheses of either Lemma W₂ or Lemma W₃,

```text
IsSGConfigurationValue q (sgConfigValue ℓ p)
```

holds by construction, hence

```text
IsGeneralQConfigurationValue q (sgConfigValue ℓ p)
```

holds by the right disjunct. If `IsConfigMax q c`, the second component of
the maximum predicate gives

```text
sgConfigValue ℓ p ≤ c.
```

Combining this with Lemma W₂ or W₃ gives

```text
tau q < c.                                                       (13)
```

This is precisely the numerical hypothesis consumed by

```lean
theorem generalQ_sharp_of_tau (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q)
    (c : ℚ) (hc : IsConfigMax q c) (htau : tau q < c)
```

at `GeneralQ/FrontierV4.lean:18-23`. Thus the exact shape of the witness
hypothesis sufficient to discharge `htau` is, in the recommended constant,

```lean
∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ 2 * p ≤ q ^ 2
```

for `13 ≤ q`; replacing `2` by `3` gives the reviewer's original `q ≥ 5`
form. No defect in `IsConfigMax` was found: it does include and upper-bound
the second family with exactly the required side conditions.

### 1.7 The first-family crossover, for contrast

For prime `q,p`, write

```text
A(q) = q² - q + 1,
D(q) = q⁴ - q³ + q² - q + 1.
```

The definition of `qConfigValue` simplifies exactly to

```text
qConfigValue q p
  = ((p - 1)² A(q) + pD(q)) /
      ((p² - p + 1)D(q)).                                        (14)
```

Define

```text
R(q) = 2q⁸ + 3q⁷ + 13q⁶ + 4q⁵ - 4q⁴ + 2q³ + 9q² + 13q + 6,
S(q) = 2q¹⁰ + 4q⁹ + 2q⁸ - 3q⁷ + 13q⁶ + 4q⁵ - 4q⁴
       + 2q³ + 9q² + 13q + 6,
T(q) = S(q)/R(q).
```

Exact rational algebra gives

```text
qConfigValue q p - tau q
  = (-R(q)p² + S(q)p - R(q)) /
      (2q⁴(p² - p + 1)(q² + 3q + 3)D(q))                         (15)
  = pR(q)(T(q) - (p + 1/p)) /
      (2q⁴(p² - p + 1)(q² + 3q + 3)D(q)).                        (16)
```

For `q = s + 5`, exact expansion gives

```text
R(q) = 2s⁸ + 83s⁷ + 1518s⁶ + 15969s⁵ + 105596s⁴ + 449047s³
       + 1198189s² + 1832628s + 1229296,
S(q) = 2s¹⁰ + 104s⁹ + 2432s⁸ + 33677s⁷ + 305808s⁶ + 1902819s⁵
       + 8216846s⁴ + 24317797s³ + 47210689s² + 54301378s + 28104296,
```

so `R(q) > 0` and `S(q) > 0` for `q ≥ 5`. Also

```text
T(q) - 2
  = (q+1)(q+2)(2q⁴ - 2q² - 5q - 3)(q⁴ - q³ + q² - q + 1)/R(q)
```

is positive for `q ≥ 5`; after the same substitution its numerator expands
with all positive coefficients. Hence `T(q) > 2`, the equation

```text
p + 1/p = T(q)
```

has a unique root larger than `1`, namely

```text
p*(q) = (T(q) + sqrt(T(q)² - 4))/2,                              (17)
```

and `p + 1/p` is strictly increasing for `p ≥ 1`. Therefore the exact
real-variable comparison is

```text
qConfigValue q p > tau q   ⇔   p < p*(q)                         (18)
```

for `p ≥ 1` and `q ≥ 5`.

The large-`q` expansion of the crossover is

```text
T(q) = q² + q/2 - 25/4 + 21/(8q) + 707/(16q²) - 2203/(32q³)
       - 13357/(64q⁴) + 86517/(128q⁵) + O(q^-6),
```

and since `p*(q) = T(q) + 1/T(q) + O(T(q)^-3)`,

```text
p*(q) = q² + q/2 - 25/4 + o(1),
p*(q)/q² = 1 + 1/(2q) - 25/(4q²) + 21/(8q³) + O(q^-4).           (19)
```

High-precision evaluation of the exact formula (17) gives

```text
p*(101)/101²        ≈ 1.00434076614218397783,
p*(1000000)/1000000² ≈ 1.00000049999375000263.
```

The second line is a formal algebraic evaluation at `q = 10⁶`; `10⁶` is not
prime and is not an instance of Theorem 8. This distinction is carried into
Workstream 3.

Thus the first family really does have a crossover of size `q² + O(q)`. In
particular `(q - 1)² = q² - 2q + 1` is of the correct order, and a hypothesis
allowing the first-family prime to be as large as `q² log q` cannot certify
the first-family comparison: beyond a constant slightly above `q²`, the
first-family value is already below `tau q`. The word “tight” here means
tight in growth scale; the exact crossover is larger than `(q - 1)²` by
asymptotically about `5q/2`, so it is not the same numerical threshold.

## 2. Sources for large prime factors of `p - 1`

### 2.1 Opened source artifacts

The literature claims below were checked against opened copies, not against
snippets. The copies are local temporary artifacts under `tmp/gt11/`, which
is gitignored; the hashes are recorded here so the extraction can be audited.

| source | opened artifact | SHA-256 |
|---|---|---|
| Harman 2005, Math. Comp. 74, 2035-2041 | archived AMS PDF, 7 pages | `530a7344d1fa021867be6c7b496ae632af8561bd15cafb7dd808c38bb2cc1033` |
| Akbary-Hambrook, Math. Comp. 84 (2015), 1901-1932 | archived AMS PDF, 32 pages | `842621129898ada8f3993562dab9d2906579cfc8ffd67b14464fba5a51d77de7` |
| Lamzouri-Li-Soundararajan, Math. Comp. 84 (2015), 2391-2412 | archived AMS PDF, 22 pages | `79ad045d0f204842005d96db2ffb5d63daadbec67bab6cf58f0d3cfa7e2ffdab` |
| its 2017 corrigendum, Math. Comp. 86, 2551-2554 | archived AMS PDF, 4 pages | `42004f1656fbcaf14f05cce1c63789bc958266ca2131b9efc90962d08a8e439a` |
| Baker-Harman 1998, Acta Arith. 83, 331-361 | archived ICM/Acta scan, 31 pages | `ae78a465f525fb040c5821321702a3f213d58830d676a2670b845e5ed5f0071a` |
| Goldfeld 1969, Mathematika 16, 23-27 | author's Columbia scan, 5 pages | `dd24f355783610e2f7c2bee4d85f36a732173131b0a2d5deff0dd58d4c37a68e` |
| Fouvry 1985, Invent. Math. 79, 383-407 | GDZ scan pages assembled locally | `5995081643f84e83ace963fc0bca2b836dc300f71a94b29d4ece57c069c4818f` |
| Li 2025 preprint, arXiv:2508.18285v3 | arXiv PDF, 30 pages | `8e892c0037cfe528cbf28c07db7a16ee1226087bf5d10d6886f9397339657003` |

The Baker-Harman 1996 proceedings chapter *The Brun-Titchmarsh theorem on
average* (Progress in Mathematics 138, pp. 39-103) was located
bibliographically but not opened: the publisher route did not yield the
chapter, and the accessible scanned-book routes were access-restricted. No
statement below is attributed directly to that unopened chapter.

### 2.2 Harman's effective theorem

Harman's Theorem 2 (paper pp. 2035-2036) states:

```text
Let a ∈ ℤ and θ < 1 - (1/2) exp(-1/4) = 0.6105... . Then there exist
effectively computable constants X₁(a,θ), δ(θ) > 0 such that, if x > X₁,
    #{p ≤ x : P(p+a) > x^θ} > δ(θ) x/log x.
```

Here `P(n)` is the greatest prime factor of `n`. The case needed below is
`a = -1`, for which `p+a = p-1`.

The theorem is effective but not numerically explicit. Harman says on
p. 2036 that he will explain why all constants are effective but “will make
no attempt to calculate them”, while asserting that a reader could work out a
permissible value for `θ = 0.6`, `a = -1`. Thus Harman alone does not supply
a usable `X₁`; one would have to trace:

- the explicit prime-number-theorem error used in the Chebyshev device;
- the small-modulus Brun-Titchmarsh contributions;
- the absolute constants in his prime-moduli Bombieri-Vinogradov variant
  (his Theorem 3, p. 2039), itself obtained by scrutinising Vaughan's proof;
- the parameter choices `U`, `V` and the final comparison in Section 4.

The mechanism is explicit in the paper. Writing `U(x,N)` for the weighted
small-factor contribution, equation (2.2) is

```text
∑_{p₁≤x} ∑_{p₂∣p₁−1, p₂>N} log p₂ = x - U(x,N) + o(x),
```

and if `U(x,N) < (1-η)x` then the number of `p ≤ x` with `P(p-1) > N` is
asymptotically at least `ηx/(2log x)` (equations (2.2)-(2.4), p. 2037).
Harman's Theorem 3 is an effective Bombieri-Vinogradov-type estimate whose
moduli are restricted to primes; avoiding exceptional-character ineffectivity
is the point of the paper. Section 4 chooses parameters and obtains the
exponent limit `α < 1 - ½exp(-1/4)`.

### 2.3 Akbary-Hambrook's explicit effective threshold

Akbary and Hambrook supply exactly the missing numerical tracing. Their
Theorem 2.5 (paper p. 1906) states that for `ε > 0` and

```text
1/2 ≤ θ < 1 - (1/2)exp(-1/4) = 0.6105...,
δ(θ) = 1/2 + 2 log(2-2θ),
```

there is an effectively computable `C₀(θ,ε)` such that

```text
∑_{p₁≤x} ∑_{x^θ < p₂ ≤ x, p₂∣p₁−1} log p₂
  > δ(θ)x - (26+ε) x loglog x/log x
```

for `x ≥ C₀(θ,ε)`. Corollary 2.6(ii) (p. 1907) converts this weighted lower
bound to the counting statement: for fixed positive integer `n`, if `x` is
large enough that `loglog x/log x < δ(θ)/(n(26+ε))`, then

```text
#{p₁ ≤ x : P(p₁-1) > x^θ}
  > δ(θ)(1 - 1/n) x/log x.
```

Most importantly, Corollary 2.7(ii) (p. 1907) gives numerical constants for
`θ = 0.6`, `n = 100`, `ε = 2`:

```text
for x ≥ exp(exp(13.47)),
    #{p ≤ x : P(p-1) > x^0.6} > 0.0531 x/log x.        (20)
```

This is an every-sufficiently-large-`x` positive-proportion statement, not an
infinitely-often statement. The numerical value is consistent with
`δ(0.6)(1-1/100) = 0.05317576839786477...`, rounded down to `0.0531`.

The decimal size of the threshold is relevant:

```text
X_AH = exp(exp(13.47)),
log₁₀ X_AH = e^13.47/log 10 ≈ 307419.196089488.
```

Thus `X_AH` has approximately `307420` decimal digits.

### 2.4 Goldfeld, Fouvry, and Baker-Harman

**Goldfeld 1969.** Goldfeld's Theorem 1 (paper p. 23) states, for fixed
integer `a` and `x > e`,

```text
∑_{p≤x} ∑_{x^{1/2}<q≤x, q∣p+a} log q
  = x/2 + O(x loglog x/log x),
```

where `p` and `q` are primes. On the same page he derives

```text
N_a(x,x^{1/2})
  ≥ x/(2log x) + O(x loglog x/(log x)^2),
```

where `N_a(x,y)` counts primes `p ≤ x` for which `p+a` has a prime factor
greater than `y`. For large `x` this is positive at the square-root barrier.
The closing remark on p. 25 says that a further Brun-Titchmarsh argument
gives a nonzero `c₀`, with `c₀ ≈ 1/12` working in that method, yielding a
nontrivial lower bound up to exponent `1/2+c₀`; this is the source of the
often-quoted `7/12 = 0.5833...` exponent. The proof uses the classical
Bombieri theorem with unspecified constants and is ineffective for present
purposes. This agrees with Harman p. 2036 and Akbary-Hambrook p. 1902, both
of which describe these classical proofs as ineffective.

**Fouvry 1985.** The first page of Fouvry's paper defines, for nonzero
integer `a`, `x ≥ 2`, and `δ ≥ 0`,

```text
A_a(x,δ)
  = |{p : a+2 ≤ p ≤ x, P⁺(p-a) ≥ x^δ}|,
A*_a(x,δ)
  = |{p : a+2 ≤ p ≤ x, p ≡ 2 mod 3, P⁺(p-a) ≥ x^δ}|.
```

It then isolates the assertion that there exist `c₀(δ,a) > 0` and
`x₀(δ,a)` such that, for every `x > x₀(δ,a)`,

```text
A*_a(x,δ) ≥ c₀ x/log x.                                           (21)
```

Théorème 1 states that assertion (21) is true for

```text
δ = δ₀ = 0.6687.
```

This is exactly the every-large-`x` positive-proportion quantifier shape,
with an additional harmless congruence restriction `p ≡ 2 mod 3`. Taking
`a = 1` gives shifted primes `p-1`. No value or computable formula for `x₀`
is given; the proof is ineffective in the same classical sense. For the
present question Fouvry is important because it is an opened source that
itself has the required quantifier shape, independently of any later
attribution to Baker-Harman.

**Baker-Harman 1998.** The opened Acta Arithmetica paper states, as its
Theorem 2 on p. 332:

```text
For infinitely many primes p, P⁺(p-a) > p^0.677.
```

That printed theorem is an **infinitely-often** statement with exponent
measured against `p`, not the every-large-`x` positive-proportion statement
with exponent measured against `x`. It therefore does not, by itself, have
the quantifier shape required here. This is a quantifier finding, not a
hidden algebraic patch: no use is made of Theorem 2 as a positive-density
input.

Harman 2005 nevertheless states as its Theorem 1, citing Baker-Harman
references [2,3], that for `θ ≤ 0.677` and all large `x > X₀(a,θ)`,

```text
#{p ≤ x : P(p+a) > x^θ} > δ(θ)x/log x
```

for some `δ(θ) > 0`, adding that the method gives the displayed lower bound
even though it was not stated explicitly. Akbary-Hambrook likewise describes
the `0.677` result in that positive-density form. Since the 1996 proceedings
chapter [2] was not opened and the opened 1998 paper's Theorem 2 has the
weaker quantifier shape, the positive-density `0.677` attribution is recorded
as **not fully verified at source**. This does not affect the outcome:
Fouvry's opened Théorème 1 already gives the same quantifier shape at
`0.6687`, and Akbary-Hambrook gives the explicit effective statement at
`0.6`.

**Li 2025 preprint.** A current preprint search found Runbo Li,
arXiv:2508.18285v3, whose Theorem 1 states that there are infinitely many
primes `p` with `P⁺(p+a) > p^{0.679-ε}`. It is an infinitely-often
statement, so it is not applicable to the every-large-`x` input needed here.
It is recorded only as a search candidate and is not relied on.

### 2.5 The exact form needed and the resulting thresholds

Use the sharper Lemma W₂ of Section 1.5. It is enough to find primes `p,ℓ`
with

```text
p ≤ q²/2,    ℓ = P(p-1) > q,    ℓ ∣ p-1.
```

The second and third conditions are automatic from `ℓ = P(p-1)`. Apply a
positive-density theorem at

```text
x = q²/2.
```

If the theorem uses exponent `θ`, then

```text
x^θ > q
⇔ (q²/2)^θ > q
⇔ q^{2θ-1} > 2^θ
⇔ q > 2^{θ/(2θ-1)}.                                              (22)
```

More generally, at `x = q²/C` the same comparison is

```text
q^{2θ-1} > C^θ
⇔ q > C^{θ/(2θ-1)}.                                              (23)
```

For the explicit Akbary-Hambrook exponent `θ = 0.6` and `C = 2`,

```text
q > 2^{0.6/0.2} = 2^3 = 8.
```

Hence for every prime `q ≥ 11`, and in particular for every `q ≥ 13` in the
scope of Lemma W₂, a prime counted by (20) at `x = q²/2` has
`P(p-1) > q`. Since `p ≤ x` means `2p ≤ q²`, Lemma W₂ applies. Therefore

```text
for every prime q with q²/2 ≥ exp(exp(13.47)),
    c(q) > tau(q)                                                (24)
```

follows from Akbary-Hambrook Corollary 2.7(ii), Lemma W₂, and
`IsConfigMax`. Equivalently the effective threshold is

```text
q₁ = the least prime q with q ≥ sqrt(2 exp(exp(13.47))).           (25)
```

Its decimal scale is

```text
log₁₀ sqrt(2 X_AH) ≈ 153709.748559742,
sqrt(2 X_AH) ≈ 5.6048 × 10^153709,
```

so `q₁` is a number of approximately `153710` decimal digits. This is not a
remote computational target; it is astronomically beyond any conceivable
per-`q` enumeration. The theorem statement is nevertheless explicit and
effective in the logical sense.

For comparison, the same algebra for the reviewer's original constant
`C = 3` gives `q > 3^3 = 27` at `θ = 0.6`; using `C = 2` is what removes the
small-prime gap between 13 and 29. At Fouvry's ineffective exponent
`θ = 0.6687` and `C = 2`, the comparison inequality is already `q > 3.9502`;
at Baker-Harman's quoted `0.677` it would be `q > 3.7644`. These small
algebraic thresholds are irrelevant beside the unknown or astronomical
analytic thresholds, but they confirm that exponent margin is not the issue.
Any fixed `θ > 1/2` eventually satisfies (22).

The unconditional certified computation in the existing Lean development
reaches only finite `q` ranges around `10^8` (see Workstream 3 for the
witness computation planned here). Thus even in outcome row A there remains
a gigantic uncertified interval

```text
10^8-ish  <  q  <  q₁ ≈ 10^(1.5371 × 10^5),
```

unless the computation is extended or a much better explicit analytic
threshold is proved. No source opened here supplies such a better explicit
threshold.

### 2.6 The GRH arithmetic-progression comparison

Lamzouri, Li, and Soundararajan state Corollary 1.2 (paper p. 2393) as
follows:

```text
Assume GRH. Let q > 3, and let a (mod q) be a reduced residue class.
The least prime in the arithmetic progression a (mod q) satisfies
    P(a,q) ≤ (φ(q)log q)^2.
```

The corollary combines their Theorem 1.4 with a computer check of moduli
`q ≤ 20000`; the paper's Section 4.3 gives the large-`q` contradiction
argument. The 2017 corrigendum says that the error it corrects affects only
the asymptotic bounds in Theorems 1.2 and 1.3 and that “all the other
results in the paper, including all explicit bounds, remain unaltered.”
Corollary 1.2 is an explicit bound and is therefore unaffected.

For prime modulus `q` and residue class `a = 1`, `φ(q) = q-1`, so the GRH
bound becomes

```text
P(1,q) ≤ ((q-1)log q)^2.                                         (26)
```

The first-family condition (IC) asks instead for

```text
P(1,q) ≤ (q-1)^2.                                                (27)
```

The right side of (26) is worse than the right side of (27) by a factor
`(log q)^2`. Consequently (IC) does not follow from this general GRH bound.
Moreover the paper's heuristic scale `≈ q log² q` is smaller than the general
GRH upper scale `(q-1)^2(log q)^2` by a factor of approximately `q`. The
external feedback is therefore correct on this point: even GRH, in the best
general explicit form opened here, is far from sufficient for (IC). This is
a separate issue from the second-family witness route, which does not ask
for the least prime in the progression `1 mod q`.

### 2.7 UNVERIFIED or not-relied-on literature items

- **UNVERIFIED:** Baker-Harman 1996, *The Brun-Titchmarsh theorem on
  average*, exact theorem statements. Bibliographically located but not
  opened. In particular the precise origin of the positive-density `0.676`
  or `0.677` formulation is not verified here.
- **Not usable in the needed form:** Baker-Harman 1998 Theorem 2, opened and
  exact, but infinitely often rather than every large `x`.
- **Not relied on:** the positive-density `0.677` formulation quoted by
  Harman 2005 and Akbary-Hambrook, because its citation chain was not fully
  verified at source. Fouvry supplies an opened ineffective substitute at
  `0.6687`; Akbary-Hambrook supplies an opened explicit effective statement
  at `0.6`.
- **Not applicable:** Li 2025 preprint Theorem 1, opened, because it is also
  infinitely often.
- No further published result with a smaller explicit every-large-`x`
  threshold was found in the searches performed. This is a search result,
  not a proof of absence.

## 3. Witness computation

### 3.1 Script and certification method

The computation is `scripts/gt_tau_witness.py`. It writes no output files. The
two commands used here are

```bash
python scripts/gt_tau_witness.py --limit 100000000
python scripts/gt_tau_witness.py --no-range --reviewer-points
```

The script uses the sharper constant `C = 2` of Lemma W₂. Its natural search
is exactly the one suggested in the brief: start with `ℓ = nextprime(q)`, try

```text
p = 2jℓ + 1      (j = 1,2,...)
```

while `2p ≤ q²`, and fall back to the next prime `ℓ` if necessary. Every
reported witness is then certified in exact rational arithmetic:

- `ℓ` and `p` are prime;
- `q < ℓ`;
- `ℓ ∣ p - 1` (by construction and checked again);
- `2p ≤ q²`;
- `sgConfigValue ℓ p > tau q`, using `Fraction` objects and the formulas read
  from `GeneralQ/Main.lean` and `GeneralQ/TauArithmetic.lean`.

Primality is tested by the deterministic Miller-Rabin base set

```text
[2, 325, 9375, 28178, 450775, 9780504, 1795265022],
```

which is exact for integers below `2⁶⁴`. Every integer tested in this work is
below that bound; for the main range `q ≤ 10⁸`, the size constraint alone
gives `p ≤ 5 × 10¹⁵ < 2⁶⁴`. This is not a probabilistic certification.

### 3.2 Main range result

The full command output was:

```text
range report
  primes q with 13 <= q <= 100000000: 5761450
  exact-certified witnesses: 5761450
  failures: 0 []
  worst j: q=73342091 ell=73342163 j=142 p=20829174293 ell_tries=1 exact_ok=True
  most ell tries: q=13 ell=23 j=1 p=47 ell_tries=3 exact_ok=True
  last q: q=99999989 ell=100000007 j=9 p=1800000127 ell_tries=1 exact_ok=True
  candidate primality tests: 57396703
  runtime_seconds: 324.397
```

The machine line was
Windows 11, Python 3.14.0, AMD64 Family 25 Model 97 Stepping 2, 12 logical
CPUs; the script is single-process. Thus:

- range: every prime `13 ≤ q ≤ 100,000,000`;
- number of primes: **5,761,450**;
- exact-certified witnesses: **5,761,450**;
- failures within the search budget: **none**;
- worst `j`: **142**, at `q = 73,342,091`, with
  `(ℓ,p) = (73,342,163, 20,829,174,293)`;
- largest number of distinct `ℓ` values tried: **3**, occurring at the small
  boundary case `q = 13`;
- candidate primality tests: **57,396,703**;
- runtime: **324.397 seconds**.

A failure would have been information about the search budget, not a proof of
nonexistence; there were no failures. The computation does not prove anything
about any individual `q > 10⁸`, and it is not part of the Lean development.

The natural-search witnesses are generally much smaller than the outer bound
`q²/2`: `p` is of order a small multiple of `q` times the index `j`, not of
order `q²`. That is why the computation is cheap. The worst case is therefore
best reported by the index `j`, not by closeness to `q²/2`.

### 3.3 The reviewer's five data points

The brief did not record the reviewer's exact pairs, only their scale. The
script reconstructs independent pairs at that scale by the large-`ℓ` device

```text
ℓ ≈ q²/12,     p = 2ℓ + 1 ≈ q²/6.
```

It scans forward through primes `ℓ` until `p` is prime, then performs the same
exact certification. The output was:

| `q` | reconstructed `(ℓ,p)` | `p/q²` | `value·q²` | `tau(q)·q²` | exact |
|---:|---|---:|---:|---:|---|
| 101 | `(911, 1823)` | 0.178707969807 | 5.611089120175 | 1.995678533691 | yes |
| 1009 | `(85049, 170099)` | 0.167078061569 | 5.985402186688 | 1.999510836156 | yes |
| 10007 | `(8345171, 16690343)` | 0.166670010317 | 5.999881428405 | 1.999950099876 | yes |
| 100003 | `(833384003, 1666768007)` | 0.166666800542 | 5.999995198492 | 1.999995000800 | yes |
| 1000000 | `(83333333483, 166666666967)` | 0.166666666967 | 5.999999989368 | 1.999999500007 | yes, formal |

The last row is formal algebra only: `10⁶` is composite, so it is not an
instance of the prime-`q` theorem. The script prints `q_prime=False` for that
row. The first row is less close to `q²/6` than the later ones, but still has
the same scale and an exact certified inequality. For the four larger prime
values, the reconstruction is extremely close to the reviewer's reported
`p ≈ q²/6`, `value·q² ≈ 6`, `tau(q)q² ≈ 2`. Thus the reviewer's numerical
evidence is independently confirmed in substance. Since the exact pairs were
not in the brief, identity with the reviewer's original pairs is not claimed.

For contrast, the natural small-`ℓ` first witnesses at these five values are

```text
q = 101:     (ℓ,p,j) = (103, 619, 3)
q = 1009:    (ℓ,p,j) = (1013, 2027, 1)
q = 10007:   (ℓ,p,j) = (10009, 40037, 2)
q = 100003:  (ℓ,p,j) = (100019, 1800343, 9)
q = 1000000: (ℓ,p,j) = (1000003, 36000109, 18)    [formal]
```

These have much smaller `p` and much larger margins, but they are not at the
reviewer's illustrative `p ≈ q²/6` scale.

### 3.4 Feasible cap and comparison with the analytic threshold

The demonstrated cap in this brief is `q ≤ 10⁸`, exactly certified in about
5.4 minutes. Nothing in the algorithm suggests a mathematical obstruction to
pushing somewhat farther; the limiting resources are the odd-only sieve memory
and serial Miller-Rabin time. A move to `10⁹` was not run and is not needed:
even optimistic extrapolation does not change the comparison with the analytic
threshold.

The explicit Akbary-Hambrook threshold from Section 2 is

```text
q₁ ≈ sqrt(2 exp(exp(13.47))) ≈ 5.6048 × 10^153709,
```

a number with about `153710` decimal digits. The computed range `10⁸` and
`q₁` are not merely separated by a large factor in the ordinary computational
sense; they are separated by more than `153700` decimal digits. No per-`q`
enumeration program can bridge that interval. Consequently the computation
and the explicit analytic theorem do **not** combine into a theorem for every
prime `q`. They establish two ends of a finite-but-astronomical gap:

```text
13 ≤ q ≤ 10⁸             exact per-`q` witnesses computed here;
q ≥ q₁                   witnesses guaranteed by Akbary-Hambrook + Lemma W₂;
10⁸ < q < q₁             not covered by either computation or the explicit theorem.
```

The ineffective Fouvry theorem covers the tail in the all-but-finitely-many
sense but gives no explicit location for the tail, so it does not shrink the
uncertified intermediate interval in any computable way.

## 4. Lean-side scoping and cost

This section is read-only scoping. No `.lean` file was created, edited, or
built in this brief.

### 4.1 The attachment point

The correct attachment point is `GeneralQ/TauArithmetic.lean`, not
`FrontierV4.lean`. The reason is structural:

- `FrontierV4.lean` is the short universal assembly containing only
  `generalQ_sharp_of_tau`;
- `TauArithmetic.lean` already contains the closed form `tau_eq_closed`,
  the family-A comparison certificates, the definition `IC`,
  `tau_lt_configMax_of_IC`, `generalQ_sharp_of_IC`, and
  `generalQ_sharp_of_NT_or_IC`;
- the witness proof is another arithmetic certificate consumed through
  `IsConfigMax` in exactly the same way as `tau_lt_configMax_of_IC`.

The additive declarations would therefore sit next to the existing `IC`
lemmas in `TauArithmetic.lean` (or, if the file is judged too crowded, in a
new additive module importing it; the mathematically natural home is still
the `TauArithmetic` certificate layer). No frozen declaration need move or
change.

The individual witness predicate could be

```lean
def HasSecondFamilyWitness (q : ℕ) : Prop :=
  ∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ 2 * p ≤ q ^ 2
```

and the uniform unproved arithmetic input could be

```lean
def SecondFamilyWitnessesFrom (q₀ : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q₀ ≤ q → HasSecondFamilyWitness q
```

The numerical certificate would have the shape

```lean
theorem tau_lt_configMax_of_secondFamilyWitness {q : ℕ} {c : ℚ}
    (hq : q.Prime) (h13 : 13 ≤ q)
    (hc : IsConfigMax q c) (hw : HasSecondFamilyWitness q) :
    tau q < c
```

and the frontier theorem would have exactly the same group-theoretic
conclusion as `generalQ_sharp_of_IC`:

```lean
theorem generalQ_sharp_of_largeFactorWitness (q : ℕ)
    (hq : q.Prime) (h13 : 13 ≤ q) (hw : HasSecondFamilyWitness q)
    (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G)
```

Its proof is the two-line assembly once
`tau_lt_configMax_of_secondFamilyWitness` exists:

```lean
have htau : tau q < c :=
  tau_lt_configMax_of_secondFamilyWitness hq h13 hc hw
exact generalQ_sharp_of_tau q hq (by omega) c hc htau G
```

A uniform conditional wrapper could additionally take
`SecondFamilyWitnessesFrom q₀` and instantiate `hw` at the ambient `q`. That
wrapper would be convenience packaging, not a stronger theorem.

### 4.2 What the certificate costs

The naive one-step rational certificate is unattractive. If the difference

```text
sgConfigValue ℓ p - tau q
```

is put directly over a common denominator, exact computer algebra gives a
numerator of total degree `9` in `(q,ℓ,p)` with `55` monomials, over a
denominator of total degree `10`. That direct form is not even positive
without the size constraint, so using it would force a large multi-variable
absorption argument.

The proof in Section 1 avoids that certificate entirely. It is a chain of
three small comparisons:

```text
sgConfigValue ℓ p - u(p)
  = (p-1)² / ((ℓ²-ℓ+1)(p²-p+1)) > 0,

u(p) - 1/p
  = (p-1) / (p(p²-p+1)) > 0,

2/q² - tau q
  = (q³ - 10q² - 19q - 6) / (2q⁴(q²+3q+3)) > 0
    for q ≥ 13.
```

For the third step the shifted numerator is

```text
q³ - 10q² - 19q - 6
  = s³ + 29s² + 228s + 254,    q = s + 13,
```

with all coefficients positive. Thus the certificate layer is three small
fraction identities plus positivity/nonzero bookkeeping, not a degree-9
three-variable polynomial. The needed prime formulas already exist:
`u_prime_one_eq`, `psiC_prime_rat`, `sg_u_prime_one_lt_one`, and
`sg_u_prime_one_pos`. The remaining friction is the usual one in this
repository: natural-to-rational casts, denominator positivity, subtraction
versus `lt`/`le` normal forms, and correct use of `field_simp`/`ring` without
generating fragile goals.

Using the gt-brief-07 calibration honestly — actual `3175` lines against a
`1300–2300` envelope, about `38%` above the top of that range — the cost is:

| component | estimate |
|---|---:|
| witness predicates and docstrings | 30–50 lines |
| `sgConfigValue ℓ p > u(p)` and `u(p) > 1/p` | 60–110 lines |
| `tau q < 2/q²` for `q ≥ 13` | 60–110 lines |
| chaining a witness to `tau q < sgConfigValue ℓ p` | 40–70 lines |
| consumption through `IsConfigMax` | 30–60 lines |
| frontier and optional uniform conditional wrappers | 50–90 lines |
| obligation-audit/fingerprint registration glue | 20–40 lines |
| **base estimate** | **290–520 lines** |
| **planning envelope after the gt-brief-07 overrun calibration** | **400–700 lines** |

This is a small arithmetic/interface brief by repository standards, not a
structural brief. The estimate depends on using the three-step chain. A
direct degree-9 certificate strategy could plausibly double it and should not
be chosen.

### 4.3 Fingerprint and obligation-audit registration

Adding declarations does not by itself alter any frozen statement: the
fingerprint checker compares frozen baseline entries and permits additional
current entries. At the freeze of a future proof brief, however, the normal
registration would be:

1. generate the current fingerprint with `PsiQ2/fingerprint.sh`;
2. add a new `FINGERPRINT_gtbriefNN.txt` for that proof brief;
3. add one corresponding `fingerprint_check.py ... --extended` line to
   `check.sh`;
4. add `generalQ_sharp_of_largeFactorWitness` (and, if treated as a headline,
   the uniform conditional wrapper) to the headline list of a new additive
   obligation-audit module for that proof brief;
5. regenerate `OBLIGATIONS_baseline.txt` deliberately with the documented
   command, since the audit output would then include the new headline.

None of that is done here. In particular, no Lean verification is claimed for
the witness lemma today.

### 4.4 The unproved arithmetic input, honestly

For a suitable threshold `q₀` — explicitly, the astronomical `q₁` of
Section 2 — the statement

```text
for every prime q ≥ q₀, HasSecondFamilyWitness q
```

follows from the analytic number theory extracted in Section 2, but it is
**not proved in this repository**. If it is used in
Lean, it must appear as a named `Prop` hypothesis, exactly in the project's
established pattern. The honest conditional wrapper would state plainly in
its docstring:

```text
This theorem is conditional on SecondFamilyWitnessesFrom q₀, an unproved
number-theoretic input in this repository. The group-theoretic reduction is
machine-checked; the shifted-prime input is not. This is not an unconditional
all-q theorem, and it is not evidence about Sophie Germain primes.
```

That docstring pattern is necessary even though the input is true in the
outside literature: formal verification status is about what this repository
checks, not about external truth.

The frozen sieve snapshot already contains substantial machinery but not the
needed theorem. The README states that Bombieri–Vinogradov for `Λ` is
machine-checked conditional on Siegel–Walfisz alone, and that
Siegel–Walfisz is not proved here and is ineffective. The architecture
inventory says the same for `bombieriVinogradov_of_siegelWalfisz`. Any claim
that the upstream sieve track has since proved Siegel–Walfisz cannot be
verified against code in this repository and is therefore **UNVERIFIED** for
present purposes. Under the fossilization contract, upstream progress would
enter here only by deliberate manual cherry-pick.

A Lean proof of even the Goldfeld-strength input would need, at minimum:

- a Bombieri–Vinogradov-type average equidistribution input at the strength
  and indexing actually consumed by Goldfeld's argument;
- the Chebyshev double-counting identity for the weighted large-prime-factor
  sum;
- Brun–Titchmarsh upper bounds in the corresponding ranges;
- enough prime-number-theorem error control to make the main term positive;
- final packaging as an every-large-`x` existence or positive-density theorem.

The existing conditional Bombieri–Vinogradov endpoint is relevant but is not
a drop-in completion of that list: the Goldfeld argument consumes particular
weighted sums and elementary sieve upper bounds, and the effective
Akbary–Hambrook version would additionally require explicit constants through
the whole analytic chain. The much deeper Fouvry/Baker–Harman improvements
are not needed for the present exponent margin; Goldfeld's `θ > 1/2` shape is
already enough asymptotically. Nevertheless this is an analytic-number-theory
formalisation project of a different scale from the 400–700-line arithmetic
witness lemma, and under the fossilization contract it belongs upstream or in
a deliberate cherry-picked sequence, not silently inside the group-theory
frontier.

## 5. Consequences for the paper and recommendation

Nothing in this section edits the paper. The drafts below are for the reviewer
to adapt or reject. In particular, every existing formal-verification claim in
the paper remains true today: no `.lean` file was changed in this brief, no
new Lean theorem exists yet, and the analytic number-theoretic inputs are not
machine-checked in this repository.

### 5.1 Outcome matrix

The direct answer to the brief is: **yes, asymptotically**. The second family
`(C_p ⋊ C_ℓ) × C_{q²}`, combined with published large-prime-factor results
for `p − 1`, proves `c(q) > τ(q)` for every sufficiently large prime `q`. It
does not prove the inequality for every `q`; the explicit effective tail is
astronomically far beyond the computed range. Nor is that asymptotic input
machine-checked in this repository.

| row | evidence status | what is unconditional | what is conditional or unproved here | what is computed | honest paper status |
|---|---|---|---|---|---|
| **A. Effective threshold** | **Realized.** Lemma W₂ is verified; Akbary-Hambrook Corollary 2.7(ii) is opened and has the every-large-`x` quantifier shape with explicit threshold `X_AH = exp(exp(13.47))`. | In the ordinary literature sense, the conclusion of Theorem 8 holds for every prime `q` with `q²/2 ≥ X_AH`, equivalently essentially for `q ≥ q₁`, `q₁ ≈ 5.6048 × 10^153709`. The group-theoretic reduction is machine-checked; the analytic input is a cited published theorem, not formalised here. | In any Lean use, `SecondFamilyWitnessesFrom q₁` would still be a named unproved `Prop` in this repository. | Exact witnesses for every prime `13 ≤ q ≤ 10⁸`. | The paper may say the sharp theorem is now known for `q ≤ 10⁸` and for `q ≥ q₁`, with a finite but astronomically large intermediate interval unresolved. It may not say the remaining obstacle is simply the least-prime progression problem. |
| **B. Ineffective tail only** | **Also realized independently.** Fouvry's opened Théorème 1 has the required positive-proportion shape at `δ = 0.6687`, with no computable `x₀`. | In the ordinary literature sense, the conclusion of Theorem 8 holds for all sufficiently large primes `q`. This is unconditional but ineffective: no exceptional bound is computable from the proof as extracted. | Same formalisation status as row A; the literature input is not machine-checked here. | Same finite computation to `10⁸`. | The paper may say “for all sufficiently large `q`” even without mentioning the explicit but useless `q₁`; it must still say that the intermediate range is not decided. |
| **C. No applicable opened source** | **Counterfactual, not the outcome.** Sources in the needed form were opened. | Nothing beyond the already proved finite/conditional results. | The witness input would remain only a named hypothesis. | Same finite computation. | The present paper framing could remain essentially unchanged, though the finite witness computation could be added as evidence only. |
| **D. Lemma W fails** | **Refuted as a possibility.** The algebra in Section 1 is exact and checked. | None from this route. | None. | Any found pairs would at most be isolated exact checks, not a general route. | No paper revision toward the witness route; the algebra error would have to be reported and the observation withdrawn. |

Rows A and B are not alternatives in the evidence: both are realized. Row A
gives an explicit threshold, but that threshold is so large that row B's
ineffective formulation is the more readable asymptotic consequence. Neither
row closes the intermediate interval.

The logical core of rows A/B is short enough to state exactly:

```text
positive-density shifted-prime theorem at x = q²/2
  ⇒ ∃ p ≤ q²/2 with ℓ = P(p-1) > q
  ⇒ HasSecondFamilyWitness q
  ⇒ sgConfigValue ℓ p > tau q                  (Lemma W₂)
  ⇒ tau q < c                                  (IsConfigMax)
  ⇒ conclusion of generalQ_sharp_of_tau.
```

For Akbary-Hambrook's `θ = 0.6`, the comparison `x^θ > q` at `x = q²/2` is
already true for `q > 8`. For Fouvry's larger exponent it is true even
earlier. Thus there is no hidden small-`q` algebraic obstruction after the
`q ≥ 13` hypothesis of Lemma W₂.

### 5.2 Passage list and draft replacement wording

The following list covers every passage of
`paper/Sharp bound sums of element orders odd order.md` whose accuracy or
emphasis is affected. The current statements are not all literally false; the
main defect is that they present (IC) as the remaining conceptual bottleneck
when the weaker second-family input already settles the asymptotic question in
the literature.

#### 1. Abstract: “It is enough that the least prime …” and “The remaining obstacle …”

Current problem: the first sentence remains true as a sufficient condition,
but the final sentence is no longer an accurate description of the asymptotic
obstacle. The finite-range `q ≤ 10⁸` sentence remains true.

**Draft for outcome A/B (actual):**

> It is enough that the least prime congruent to 1 modulo q is at most
> (q − 1)², but a weaker arithmetic condition already suffices: some prime
> p ≤ q²/2 has a prime divisor ℓ > q of p − 1. Known positive-density results
> on large prime factors of shifted primes imply that this weaker condition
> holds for all sufficiently large q; an explicit effective form gives it for
> q above a computable but astronomically large threshold. Direct computation
> certifies it for every prime 13 ≤ q ≤ 10⁸. Thus the sharp bound and
> classification are known at both ends, while the finite intermediate range
> remains open. The group-theoretic part is complete.

If the abstract cannot accommodate the long formulation, the last sentence
can be:

> The remaining unconditional problem is a finite intermediate range of
> arithmetic certificates, not a gap in the group theory and not solely the
> least-prime progression problem.

**Draft for outcome C:** retain the current abstract; at most add finite
witness computations as numerical evidence, with no asymptotic claim.

**Draft for outcome D:** retain the current abstract; do not mention the
witness route.

#### 2. Theorem 9 and the paragraph after it

Current problem: Theorem 9's (IC)/(NT) alternatives remain true but are no
longer the sharpest arithmetic sufficient condition. The post-proof paragraph
says the weaker Step 1 replaces (NT) by (IC); it should now say that (IC) is
itself only a first-family sufficient condition.

**Draft addition for outcome A/B (actual):**

> There is a still weaker second-family sufficient condition. If primes
> ℓ and p satisfy q < ℓ, ℓ ∣ p − 1 and 2p ≤ q², then the value of
> (C_p ⋊ C_ℓ) × C_{q²} exceeds τ(q). Indeed its value is greater than 1/p,
> while τ(q) < 2/q² for q ≥ 13. Thus (IC) is best viewed as a convenient
> first-family certificate, not as the natural boundary of the method.

A new displayed alternative could be added to Theorem 9 if the reviewer wants
the theorem statement itself updated:

> (W) there are primes ℓ, p with q < ℓ, ℓ ∣ p − 1 and 2p ≤ q².

The comparison proof of this alternative requires `q ≥ 13`; the small primes
are covered by their existing direct arguments.

**Draft for outcome C:** no change is required; a remark may say the algebra
of (W) was checked but no literature input in the needed form was opened.

**Draft for outcome D:** no change; the proposed alternative is false and
must not appear.

#### 3. The computation paragraph before Corollary 10

Current problem: the paragraph accurately reports the computer search for
(IC), but after the witness computation it is incomplete as a description of
the numerical evidence.

**Draft addition for outcome A/B (actual):**

> A second computation searches directly for the weaker witnesses (W). For
> every prime 13 ≤ q ≤ 10⁸ it finds primes ℓ, p with q < ℓ, ℓ ∣ p − 1 and
> 2p ≤ q², and certifies the rational inequality for the corresponding
> configuration value exactly. The largest progression index needed in the
> natural search is 142; there are no failures in the range. This computation
> is evidence and finite certification, not part of the Lean development.

**Draft for outcome C:** the same finite computation may be reported, but no
asymptotic consequence may be drawn.

**Draft for outcome D:** omit the computation or report it as testing a
failed algebraic claim.

#### 4. Corollary 10

Current problem: none literally. The corollary's finite range remains true.
What changes is that it is no longer the end of the known range.

**Draft addition for outcome A (actual):**

> **Corollary 10A.** *For every prime q with q²/2 ≥ exp(exp(13.47)), the
> conclusion of Theorem 8 holds.* Indeed, Akbary and Hambrook's explicit
> shifted-prime estimate supplies a prime p in that range with
> P(p − 1) > q, and the second-family comparison gives c(q) > τ(q). The
> analytic input is a cited theorem and is not part of the Lean formalisation.

A more readable ineffective version, already available from Fouvry, is:

> **Corollary 10B.** *The conclusion of Theorem 8 holds for every
> sufficiently large prime q.* The proof is ineffective: the extracted
> shifted-prime input does not determine the least such q.

**Draft for outcome B:** use only Corollary 10B.

**Draft for outcome C/D:** no addition.

#### 5. “What is proved and what is open”

Current problem: this is the principal passage requiring revision. The
group-theory sentence remains true; the assertion that the remaining obstacle
is the least-prime problem is no longer the right mathematical description.

**Draft replacement for outcome A/B (actual):**

> **What is proved and what is open.** The group theory is complete. For
> every prime q ≥ 5, the sharp bound and the classification follow from the
> single inequality c(q) > τ(q) (Theorem 8). That inequality is now known in
> two ranges. Computations certify it for every prime 5 ≤ q ≤ 10⁸, with the
> range q ≤ 10⁴ checked entirely in Lean through (IC). At the other end,
> large-prime-factor theorems for shifted primes imply it for all
> sufficiently large q: Fouvry's positive-density theorem gives an
> ineffective tail, and the explicit theorem of Akbary and Hambrook gives the
> effective but enormous threshold q²/2 ≥ exp(exp(13.47)). What remains open
> is the finite intermediate range. The condition (IC) remains a useful
> first-family certificate and an interesting arithmetic-progression question
> in its own right, but it is no longer the correct description of the
> asymptotic obstacle. Sophie Germain primes still enter in Theorem 11, which
> describes the maximiser more precisely. That the first family wins only for
> Sophie Germain primes and 7 and 13, that the winner always uses ℓ₁, and
> that ties never occur are, beyond the computed ranges, observations.

If the paper does not want the explicit threshold in the main text, replace
the third sentence of the middle block by:

> Large-prime-factor theorems for shifted primes imply it for all
> sufficiently large q, ineffectively; an explicit effective version exists
> but with a threshold far beyond computation.

**Draft for outcome C:** retain the current paragraph essentially unchanged.

**Draft for outcome D:** retain the current paragraph and record elsewhere
that the proposed second-family shortcut was checked and failed.

#### 6. Question 12

Current problem: the first question remains mathematically meaningful, but an
affirmative answer is no longer needed for the asymptotic form of Theorem 8.
As written, the question incorrectly presents (IC) as the route to an
unconditional all-`q` theorem.

**Draft replacement for outcome A/B (actual):**

> **Question 12.** *Does the conclusion of Theorem 8 hold for every odd prime
> q? The remaining problem is the finite intermediate range between the
> computed witnesses and the shifted-prime tail. Independently, is
> the least prime congruent to 1 modulo an odd prime q always at most
> (q − 1)² for q ≥ 5? The latter is a natural arithmetic-progression
> question, but it is no longer the principal route to the former.*

If an effective-threshold emphasis is wanted:

> *Can the explicit shifted-prime threshold be lowered enough, or per-`q`
> computation pushed far enough, to make the two certified ranges meet?*

That second formulation is mostly rhetorical: the current explicit threshold
has about `153710` decimal digits in its `q`-scale, so no computation can
meet it. A meaningful version would require a much stronger effective
analytic theorem, not just more computation.

**Draft for outcome C:** the current question can remain unchanged.

**Draft for outcome D:** the current question can remain unchanged.

#### 7. Section 6, the formal-verification account

Current problem: none in the existing declarations. Every sentence about
`generalQ_sharp_of_tau`, `generalQ_sharp_of_IC`,
`generalQ_sharp_of_NT_or_IC`, `generalQ_sharp_of_le_10000`, and the scripts
to `10⁸` remains true. The danger is only in overclaiming after the paper's
mathematical text is revised.

**Draft addition for outcome A/B (actual):**

> The second-family witness lemma is not yet part of the Lean development.
> The large-prime-factor theorems of Fouvry and of Akbary and Hambrook are
> cited mathematical inputs and are not machine-checked here. The witness
> search to 10⁸ is a script, like the earlier (IC) searches, and is not part
> of the Lean development. Consequently every asymptotic consequence of those
> inputs is ordinary published mathematics, not a new formalised endpoint.

If the optional Lean brief is later completed, this paragraph can be updated
additively with the exact declaration names and the obligation-audit entry.
Until then no existing formal-verification sentence needs weakening.

**Draft for outcome C/D:** no addition is needed.

### 5.3 The companion Sophie Germain paper

The companion sentence is:

> “It is then enough that the least prime congruent to 1 modulo q is at most
> (q − 1)², so the group-theoretic results no longer depend on Sophie Germain
> primes.”

That sentence remains true as written under every outcome: (IC) is indeed
sufficient, and the group-theoretic results do not logically depend on Sophie
Germain primes. The witness route does not make it false; it only means that
(IC) is not the weakest sufficient arithmetic input.

Under rows A/B, an upstream revision could optionally add a sentence such as

> A still weaker second-family arithmetic input suffices asymptotically; the
> least-prime condition nevertheless remains the simple first-family
> certificate relevant to the finite computations.

No such edit is required for correctness, and none is made here. The
companion paper is frozen in this repository. Under rows C/D no companion
wording should change at all.

### 5.4 Recommendation

The evidence supports revision of the main paper. The reason is not that the
old theorems are wrong; it is that the explanatory frame is now wrong. In
particular, the least-prime progression condition is no longer the correct
account of the asymptotic obstacle, and Question 12 is moot as the principal
route to Theorem 8 even though it remains an interesting independent question.

Recommended order:

1. **Revise the paper first.** Add the second-family algebra, the exact
   citations, the finite computation, and the explicit/ineffective tail
   distinction. Keep the formal-verification section scrupulously unchanged
   except for an honesty addition that these analytic inputs are not
   machine-checked here.
2. **Then schedule the small Lean witness-interface brief if the track wants
   the machine statement to match the revised paper.** The estimated cost is
   400–700 lines after calibration. It is good value as a small arithmetic
   interface because it adds the true witness-shaped numerical input alongside
   the least-prime-shaped one. It is not a blocker for the paper revision,
   because the paper can state the algebra with a displayed proof.
3. **Do not prioritise a full formal proof of the large-prime-factor input
   as the next upstream item solely for this paper.** Even a complete
   Goldfeld-strength formalisation would not close the astronomical finite
   gap, and if routed through the current frozen snapshot it would still
   depend on Siegel–Walfisz unless that upstream input is also discharged.
   It is a reasonable long-range analytic-formalisation project, but its
   mission payoff here is disproportionately small compared with its cost.
4. **Do not edit the companion paper in this repository.** Its quoted
   sentence is true as written.

The exact payoff statement is therefore narrow but important: the witness
route changes what the paper should say is open; it does not yet change any
machine-checked endpoint, it does not close the all-`q` problem, and it does
not affect the Sophie Germain conjecture or the truth of any existing
formal-verification claim.
