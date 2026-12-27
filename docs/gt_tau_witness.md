# Second-family witnesses for the `tau` frontier

**gt-brief-11 working document, 2026-12-27.** This document verifies the
second-family witness route to `tau q < c(q)`, extracts the relevant
large-prime-factor literature, records the supporting computation, prices the
Lean attachment, and separates the consequences for the paper from the
evidence. Nothing here edits a `.lean` file or the paper.

The observation being checked is not assumed in advance. Workstream 1 below
verifies the algebraic part and also sharpens it; the literature and
computation sections are filled in their own workstreams.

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

_To be completed in Workstream 2._

## 3. Witness computation

_To be completed in Workstream 3._

## 4. Lean-side scoping and cost

_To be completed in Workstream 4._

## 5. Consequences for the paper and recommendation

_To be completed in Workstream 5._
