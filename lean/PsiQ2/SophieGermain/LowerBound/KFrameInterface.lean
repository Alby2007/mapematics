import PsiQ2.SophieGermain.LowerBound.AnalyticObligations
import PsiQ2.SophieGermain.LowerBound.CharacterObligations

/-!
# The K-frame interface, frozen at the type level (Brief 60, WS1)

**This file is the compile-only contract of the Koukoulopoulos-frame route:
definitions and `Prop` registrations only — no proofs, no proof attempts, and
no obligation is discharged anywhere in this brief.** Brief 59 decided the
frame (`docs/sg_character_large_sieve.md` §15): the type-II machinery is the
Koukoulopoulos ch. 26 template, the consumption shape is the
well-factorable-weighted remainder of the modern Chen literature, and the
small-conductor input is pinned in the restriction-aware form of Theorem
26.4. This file types that contract exactly. The honesty frame is unchanged:
nothing here is a distribution estimate, nothing distributional is proved,
and the Brun survivor lower bound remains the project's only unconditional
lower-bound result.

## What was reused verbatim versus what is new

**Reused verbatim, not re-registered** (Brief 48/48a registrations, unchanged
and fingerprint-frozen — the audit of WS3 compares against them, it does not
rewrite them):

- the weight classes `WellFactorable` / `MSWellFactorable` with the
  machine-checked equivalence (`WellFactorable.lean`);
- the consumption-side weighted remainder `msWeightedRemSum`,
  `msBilinearRemSum`, `msRemainder` — *what the remainder `r(A,d)` is at the
  type level is already written out there*: the instance count
  `msPrimeAPCount` minus its coprime-mean main term;
- the type-II input proposition in consumption shape (`typeII_obligation`),
  with every quantifier as the literature uses it: moduli odd squarefree, the
  level `x^{1/2−ε}`, the savings `x/(log x)^10`, uniformity inside `∀ x`;
- `wellFactorableBV_obligation`, the critical consumption registration.

**New in this file**: the supply-side contract of the K-frame — the pieces
Brief 59's decision added to the picture, none of which existed at the type
level before:

1. `PrimeConvolvedWellFactorable` — the second coefficient class of MS
   Hypothesis 6.3(1), extracted as a named definition (previously embedded
   inline in the second conjunct of `wellFactorableBV_obligation`).
2. `typeIICharacterSum_obligation` — the exact shape of Koukoulopoulos
   Theorem 26.6, the engine of the large-conductor limb. **Classification
   honesty**: this is *not* a genuine analytic input — Brief 59's extraction
   showed its only non-elementary input is the primitive character large
   sieve, which the project holds machine-checked as
   `characterLargeSieve_holds`. It is registered as a `Prop` because it is
   the exact formalization target the costing of WS4 prices; nothing here
   asserts it is proved.
3. `RestrictionAwareSmallConductorInput` and `smallConductorInput_obligation`
   — the small-conductor limb in the exact shape of Koukoulopoulos Theorem
   26.4: coprimality restrictions inside, log-power moduli, uniformity in
   the restriction parameter. **This is a genuine analytic obligation** —
   the interface the eventual type-I/Siegel–Walfisz derivation must supply,
   never an assumption in use anywhere in the library.

## Design decisions, each with its source anchor

- **Binder structure**: parameters `M N x Q` are naturals; real parameters
  (levels, exponents, savings) are reals cast at the use site, matching the
  established style of `AnalyticObligations.lean` exactly. Arithmetic
  functions are plain `ℕ → ℂ` / `ℕ → ℝ` sequences — the project's universal
  convention — never mathlib's `ArithmeticFunction` ring, so that the
  support conditions are visible as explicit hypotheses rather than bundled.
- **Support conditions as explicit hypotheses**: 26.6's "supported on
  `[1, M]`" is written `∀ m, m ∉ Finset.Icc 1 M → f m = 0` — verbatim the
  quantifier content, with positivity of the support endpoints visible.
- **The convolution**: `dirichletConvC` is the complex-valued analogue of
  the project's `dirichletConv`, same divisor-set definition. For `n = 0`
  it vanishes; arithmetic functions are understood as supported on positive
  integers, matching every source.
- **The maximum over `y`**: 26.6 writes `max_{y ≤ x}` over real `y`, but
  the truncated sum is constant on `[k, k+1)`, so the maximum over reals
  equals the maximum over integers `0 ≤ y ≤ x` — this is a verbatim-content
  reduction, not an approximation. It is written as `Finset.sup'` over
  `range (x+1)` (always nonempty, witness `0`) of the pointwise norms. For
  26.4's window `√x ≤ y ≤ x` the range is filtered by the real inequality;
  the `sup` is into `ℝ≥0` (which has `OrderBot`), coerced back — the
  collapse-to-zero on the empty range is harmless because the obligation is
  eventual in `x` with an explicit threshold, in whose regime the filtered
  range is nonempty (`y = x` is always a member for `x ≥ 1`); documented
  here rather than silently.
- **Coprimality placement**: the restriction `1_{(n,r)=1}` of Theorem 26.4
  is *inside* the twisted sum, exactly as in the source — not outside, not
  on the modulus. This placement is the content of Brief 59's re-pinning.
- **Level and savings parameterisation**: 26.4's `≪_{A,C}` is written as
  `∃ K` *after* `∀ A C` and *before* `∀ x, U, V, q, χ, r` — the constant is
  uniform in everything but the exponents, which is the load-bearing
  uniformity of the source (stated there by the subscript of `≪_{A,C}`).
- **The object `Λ♭`**: Theorem 26.4's convolution object is opened in the
  source itself (p. 292: `Λ♭(n) = Σ_{kℓ=n}(1∗Λ_{>U})(k)μ_{>V}(ℓ)`); the
  pieces are typed here explicitly as `oneConvTruncMangoldtAbove` and
  `truncMoebiusAbove` from mathlib's `Λ` and `μ`, with truncations written
  as real-threshold indicators. The ranges `U ∈ [1,x]`,
  `V ∈ [e^{√log x}, x]` are universally quantified *inside* `∀ x`, verbatim
  the source's quantifier order.
- **The lower bound on `x` in the 26.6 registration** is `2 ≤ x`, where the
  source writes `x, Q ≥ 1` (p. 294). The deviation is the exactness
  resolution of asymptotic notation, not a weakening: at `x = 1` the
  logarithm factor vanishes while the truncated sums need not, so the
  literal inequality cannot hold there — the source's `x ≥ 1` is the
  conventional sloppiness of `≪`-statements, which assert growth behaviour
  for large `x`. The registration writes the meaningful range explicitly.
- **What was fixed verbatim from which source line**: the 26.6 bracket
  `(√MN + √MQ + √NQ + Q²)(log x)‖f‖₂‖g‖₂` from p. 294; the 26.4 savings
  `x/(log x)^A` and modulus cap `(log x)^C` from p. 292; the weight-class
  parameters `P ∈ [x^{1/10}, x^{1/3−ε}]`, `2P ≥ P' ≥ P` documented at
  `PrimeConvolvedWellFactorable` from MS2017 Hypothesis 6.3(1) as previously
  re-extracted verbatim into `AnalyticObligations.lean`.
-/

namespace PsiQ2

open Finset Real Complex DirichletCharacter ZMod
open scoped NNReal

noncomputable section

-- Real-inequality filters and character primitivity are propositional, not
-- computable; the classical decidability instance is the established project
-- pattern (`AnalyticObligations.lean`), local to this file only.
attribute [local instance] Classical.propDecidable

section WeightClasses

/-- **The prime-convolved well-factorable class** — the second coefficient
shape of MS2017 Hypothesis 6.3(1), extracted as a named definition: `λ` is
the Dirichlet convolution of the prime-range indicator `1_{p ∈ [P,P')}` with
a weight `λ'` well-factorable of the reduced level `D/P`. The range
hypotheses of the source (`2P ≥ P' ≥ P`, `P ∈ [x^{1/10}, x^{1/3−ε}]`) are
*not* part of the class — they are quantifier context in the hypothesis and
live at the use site, exactly as they already do in the second conjunct of
`wellFactorableBV_obligation`, whose inline structure this definition
extracts verbatim. -/
def PrimeConvolvedWellFactorable (lam : ℕ → ℝ) (P P' D : ℝ) : Prop :=
  ∃ lam' : ℕ → ℝ, MSWellFactorable lam' (D / P) ∧
    ∀ d : ℕ, lam d = dirichletConv (primeRangeIndicator P P') lam' d

end WeightClasses

section TypeIIEngine

/-- **The complex Dirichlet convolution** `(f ∗ g)(n) = Σ_{m ∣ n} f(m)·g(n/m)`
— the complex-valued analogue of the project's `dirichletConv`, same
divisor-set definition. Vanishes at `n = 0` (empty divisor set), matching the
positive-integer support convention of every source. -/
def dirichletConvC (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors, f m * g (n / m)

/-- **The maximum truncated character sum** `max_{y ≤ x} ‖Σ_{n ≤ y} c(n)χ(n)‖`
— the object inside Theorem 26.6's first-moment sum. The real-`y` maximum of
the source equals the integer maximum because the truncated sum is constant
on unit intervals (verbatim-content reduction, documented in the header);
`range (x+1)` is always nonempty with witness `0`. -/
noncomputable def maxTruncatedCharSum (q x : ℕ) (c : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.range (x + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos x)⟩
    (fun y => ‖∑ n ∈ Finset.range (y + 1), c n * χ (n : ZMod q)‖)

/-- **OBLIGATION: the type-II character-sum estimate** — Koukoulopoulos,
Theorem 26.6 (GSM 203, p. 294), verbatim shape:

```
Σ_{q≤Q} Σ*_{χ mod q} (q/φ(q)) · max_{y≤x} |Σ_{n≤y} (f∗g)(n)χ(n)|
  ≪ (√MN + √MQ + √NQ + Q²)·(log x)·‖f‖₂·‖g‖₂
```

for arithmetic functions `f`, `g` supported on `[1,M]`, `[1,N]`, the sum
over primitive characters only, the implicit constant absolute. The `∃ C`
binder is the `≪` of the source, uniform in everything.

**Classification honesty — not a genuine analytic input.** Brief 59's
extraction (§15.1–15.4) showed the proof consumes exactly one non-elementary
input: the primitive character large sieve, Theorem 25.15 — whose shape the
project holds machine-checked as `characterLargeSieve_holds` (at the relaxed
constant `πN + Q²`, which is immaterial to the `≪`). What remains is
elementary harmonic analysis and finite algebra — Perron inversion at
classical strength, Cauchy–Schwarz, the half-integer separation argument.
This registration is the **formalization target** the costing prices; its
status as a `Prop` records that nothing here is proved, not that a new
analytic input is needed. *Source anchor*: p. 294, statement re-extracted
verbatim for this file. -/
def typeIICharacterSum_obligation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M N x Q : ℕ), 1 ≤ M → 1 ≤ N → 2 ≤ x → 1 ≤ Q →
    ∀ f g : ℕ → ℂ,
      (∀ m : ℕ, m ∉ Finset.Icc 1 M → f m = 0) →
      (∀ n : ℕ, n ∉ Finset.Icc 1 N → g n = 0) →
        (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ => χ.IsPrimitive),
            maxTruncatedCharSum q x (dirichletConvC f g) χ) ≤
        C * (Real.sqrt ((M : ℝ) * N) + Real.sqrt ((M : ℝ) * Q) +
              Real.sqrt ((N : ℝ) * Q) + (Q : ℝ) ^ 2) *
          Real.log x *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖f m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖g n‖ ^ 2)

end TypeIIEngine

section SmallConductorInput

/-- **The truncated von Mangoldt function above `U`** — `Λ_{>U}(n)` of the
sources: `Λ(n)` for `n > U`, zero else. Plain sequence, real-threshold
indicator, mathlib's `Λ` coerced pointwise. -/
noncomputable def truncMangoldtAbove (U : ℝ) (n : ℕ) : ℂ :=
  if (U : ℝ) < n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0

/-- **The truncated Möbius function above `V`** — `μ_{>V}(n)` of the sources,
same convention. -/
noncomputable def truncMoebiusAbove (V : ℝ) (n : ℕ) : ℂ :=
  if (V : ℝ) < n then (ArithmeticFunction.moebius n : ℂ) else 0

/-- **The convolution `(1 ∗ Λ_{>U})(k)`** — the first factor of the opened
`Λ♭` convolution of Theorem 26.4's proof (p. 292). The constant-`1` sequence
is the literal arithmetic function `1` of the convolution, positive-integer
supported. -/
noncomputable def oneConvTruncMangoldtAbove (U : ℝ) (k : ℕ) : ℂ :=
  ∑ m ∈ k.divisors, (1 : ℂ) * truncMangoldtAbove U (k / m)

/-- **The object `Λ♭`** of Theorem 26.4, exactly as the source opens it:
`Λ♭(n) = Σ_{kℓ=n} (1∗Λ_{>U})(k)·μ_{>V}(ℓ)` (p. 292). -/
noncomputable def lambdaFlat (U V : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ n.divisors, oneConvTruncMangoldtAbove U k * truncMoebiusAbove V (n / k)

/-- **The restriction-aware twisted truncated sum** — `Σ_{n ≤ y} c(n)·χ(n)·
1_{(n,r)=1}` with the coprimality restriction *inside*, exactly the shape of
Theorem 26.4's controlled object. -/
noncomputable def restrictedTwistedSum (q y : ℕ) (c : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (y + 1),
    (if Nat.Coprime n r then c n * χ (n : ZMod q) else 0)

/-- **The windowed maximum** `max_{√x ≤ y ≤ x} ‖·‖` of Theorem 26.4 — the
`y`-range filtered by the real inequality, the `sup` into `ℝ≥0` (which has
`OrderBot`) coerced back to `ℝ`. Design decision documented in the header:
on the nonempty range — which is the entire regime of the obligation, since
`y = x` satisfies `√x ≤ x` for `x ≥ 1` — this is exactly the pointwise
maximum of the source; on the empty range it collapses to `0`, which can
only occur below the obligation's eventual threshold and is therefore
content-free. -/
noncomputable def windowedMaxRestricted (q x : ℕ) (c : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (r : ℕ) : ℝ :=
  ((((Finset.range (x + 1)).filter (fun y : ℕ => Real.sqrt (x : ℝ) ≤ (y : ℝ))).sup
    (fun y => ‖restrictedTwistedSum q y c χ r‖₊) : ℝ≥0) : ℝ)

/-- **The restriction-aware small-conductor input predicate on a sequence** —
the exact quantifier shape of Koukoulopoulos Theorem 26.4 (GSM 203, p. 292):

```
max_{√x ≤ y ≤ x} |Σ_{n ≤ y} c(n)·χ(n)·1_{(n,r)=1}| ≤ K·x/(log x)^A
```

for characters of modulus `q ≤ (log x)^C`, uniformly in the restriction
parameter `r ≤ x`, with `K` depending only on the exponents `A, C` — the
`≪_{A,C}` of the source, whose subscript is exactly this uniformity. The
predicate is sequence-parameterized because the input is *sequence-specific*
in kind: it cannot hold uniformly over coefficient classes (no cancellation
exists in a twistless adversarial sequence), and the sequences it is
eventually instantiated at are pinned by the assembly — the audit of WS3
maps exactly which. -/
def RestrictionAwareSmallConductorInput (c : ℕ → ℂ) : Prop :=
  ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ C →
      ∀ χ : DirichletCharacter ℂ q, ∀ r : ℕ, r ≤ x →
        windowedMaxRestricted q x c χ r ≤ K * x / (Real.log x) ^ A

/-- **OBLIGATION: the small-conductor input of the K-frame** — Theorem 26.4's
shape at its verbatim object, the convolution `Λ♭`, with the source's exact
quantifier nesting: the parameters `U ∈ [1, x]`, `V ∈ [e^{√log x}, x]` of the
truncated pieces are universally quantified *inside* `∀ x` (the object is
`x`-dependent in the source), and the constant `K` is uniform over them —
the `≪_{A,C}` subscript again. *Source anchor*: p. 292, statement
re-extracted verbatim for this file.

**Classification honesty — a genuine analytic obligation.** This is the
interface the eventual type-I/Siegel–Walfisz derivation must supply:
prime-distribution input at log-power moduli with coprimality restrictions
carried inside, in the shape whose proof in the literature runs through
Corollary 13.4 (Siegel–Walfisz-strength Möbius-in-progressions input). It
carries the documented ineffectivity of that lineage — no effective constant
is asserted anywhere. It is *named*, per the brief's discipline: never an
assumption in use anywhere in the library, and nothing in this brief
discharges it. -/
def smallConductorInput_obligation : Prop :=
  ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ,
    ∀ x : ℕ, x₀ ≤ x →
      ∀ U V : ℝ, 1 ≤ U → U ≤ x →
        Real.exp (Real.sqrt (Real.log x)) ≤ V → V ≤ x →
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ C →
            ∀ χ : DirichletCharacter ℂ q, ∀ r : ℕ, r ≤ x →
              windowedMaxRestricted q x (lambdaFlat U V) χ r ≤
                K * x / (Real.log x) ^ A

end SmallConductorInput

end

end PsiQ2
