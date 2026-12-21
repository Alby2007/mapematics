import PsiQ2.SophieGermain.LowerBound.ChenDecomposition
import PsiQ2.SophieGermain.LowerBound.ChenExceptionBound

/-!
# The re-anchored conditional chain (Brief 48, WS4 item 3)

The transparent sieve-output-level hypotheses of the Chen argument, the
machine-checked derivation of weighted-sum positivity from them, and the
chaining through the existing combinatorics to the infinitude conclusion.

## The stratification discipline

The hypotheses of `ChenSieveOutputInput` are **L2 sieve-output-level
estimates**: statements about the sifted counts themselves — the main sifted
sum `S1` below, the switched correction sums `S2`, `T1`, `T2` above — at the
scale `x/(log x)²` with explicit constant comparison. They are not
distribution estimates (those are L4, catalogued in `AnalyticObligations.lean`)
and they do not mention the weighted sum: the passage from sieve outputs to
the weighted-sum positivity is *machine-checked here*, through the
decomposition algebra of `ChenDecomposition.lean` — it is not hypothesised.
What is not here is the machine that would *prove* the estimates — the linear
sieve with well-factorable remainder, the L3 missing span, which the
literature supplies through [MS2017] Lemma A.1 and the appendix constant
comparison. That absence is a named gap of the map, not a hidden hypothesis.

## The literature anchors, hypothesis by hypothesis

- `main_lower` — in the literature, the linear sieve **lower** bound applied
  to the Sophie Germain sequence, with the distribution input of [MS2017]
  Hypothesis 6.3(1) (the well-factorable remainder at level `x^{1/2−ε}`) and
  the prime-moduli input of 6.3(2) for the large prime factors; the constant
  `c₁` packages the singular series, the sieve function `f(s)`, and the
  normalisation. L3 machinery applied to L4 inputs — neither present here.
- `small_upper` — the linear sieve **upper** bound applied to the switched
  small correction `S2`, summed over the primes `q ∈ [z, y)` as in [MS2017]
  §A.2; the same machinery, upper-bound side.
- `triplesSmall_upper`, `triplesLarge_upper` — the type-II estimates of the
  switching argument, [MS2017] §A.3: the correction sums in switched form are
  sieved with the roles of the linear forms reversed, and the bilinear
  structure is what the type-II input of Hypothesis 6.3(3) controls.
- `margin_pos` — the constant comparison of [MS2017] §A.4: the weighted
  construction is positive because `2c₁ − c₂ − c₃ − 2c₄ > 0` at the sieve
  coefficients. In the literature this is a numerical fact about explicit
  sieve functions; here it is a hypothesis on the packaging constants.
- `exception_dominance` — the numerology constraint coupling the parameter
  growth to the margin scale: the exception ceiling `(2x+1)/(z−1)` — now a
  **proved** upper bound, `chenExceptions_card_le`, not an estimate — is
  eventually dominated by the margin term. At the literature's parameters
  `z = x^{1/10}` this is `x^{0.9} = o(x/(log x)²)`, the one piece of genuine
  asymptotic content in the parameter cluster; its verification at concrete
  parameters is the consistency audit's test case (Workstream 4 item 4).

## The relationship to the old input

`chenWeightedSieveInput_of_sieveOutput` proves, in machine-checked form, that
the transparent hypotheses are a **strict refinement** of the black-boxed
`ChenWeightedSieveInput`: they imply it, with the same parameters, by finite
algebra and the proved exception bound. The converse is false — the old input
asserts the positivity comparison without decomposing it, so no proof of it
can be extracted into sieve-output estimates; this non-equivalence is
documented in `docs/sg_chen_bridge.md` and visible in the dependency
structure of the map.
-/

namespace PsiQ2

open Finset Filter

/-- The transparent sieve-output-level input of the Chen argument: weighting
parameters with their numerology and growth constraints, four sieve-output
estimates at the scale `x/(log x)²`, and the margin comparison. Each field's
literature anchor is documented in the module header. Nothing here is a
distribution estimate; nothing here mentions the weighted sum. -/
structure ChenSieveOutputInput where
  /-- The truncation parameter of the weighting device, `z = x^{1/10}`-scale
  in the literature. -/
  z : ℕ → ℕ
  /-- The switching parameter of the weighting device, `y = x^{1/3−ε}` in
  the literature. -/
  y : ℕ → ℕ
  /-- The parameter ordering. -/
  zle : ∀ x, z x ≤ y x
  /-- The numerology `2x + 1 < z·y³` of the weighting device — the constraint
  that makes the weight of a non-exceptional value vanish unless it is a
  `P₂` (the machine-checked `chenWeight2_pos_isAlmostPrime`). -/
  numerology : ∀ᶠ x : ℕ in atTop, 2 * x + 1 < z x * (y x) ^ 3
  /-- The truncation level grows. -/
  ztends : Filter.Tendsto z atTop atTop
  /-- The main-term constant — packaging of the singular series, the sieve
  function and the normalisation of the linear sieve lower bound. -/
  c₁ : ℝ
  /-- The small-correction constant. -/
  c₂ : ℝ
  /-- The small-triple correction constant. -/
  c₃ : ℝ
  /-- The large-triple correction constant. -/
  c₄ : ℝ
  /-- The margin comparison of the weighted construction — in the literature
  a numerical fact about explicit sieve coefficients. -/
  margin_pos : 0 < 2 * c₁ - c₂ - c₃ - 2 * c₄
  /-- **L2 hypothesis, main term**: the linear sieve lower bound applied to
  the Sophie Germain sequence. Literature anchor: [MS2017] Lemma A.1 with the
  distribution inputs of Hypothesis 6.3(1)–(2). -/
  main_lower : ∀ᶠ x : ℕ in atTop,
    c₁ * ((x : ℝ) / (Real.log x) ^ 2) ≤ (chenMainSiftedCount x (z x) : ℝ)
  /-- **L2 hypothesis, small correction**: the linear sieve upper bound
  applied to the switched correction, summed over `q ∈ [z, y)`. Literature
  anchor: [MS2017] §A.2. -/
  small_upper : ∀ᶠ x : ℕ in atTop,
    (chenSmallPrimeCorrection x (z x) (y x) : ℝ) ≤ c₂ * ((x : ℝ) / (Real.log x) ^ 2)
  /-- **L2 hypothesis, small triples**: the type-II estimate of the switching
  argument in its small range. Literature anchor: [MS2017] §A.3. -/
  triplesSmall_upper : ∀ᶠ x : ℕ in atTop,
    (chenTriplesSmallCorrection x (z x) (y x) : ℝ) ≤ c₃ * ((x : ℝ) / (Real.log x) ^ 2)
  /-- **L2 hypothesis, large triples**: the type-II estimate of the switching
  argument in its large range. Literature anchor: [MS2017] §A.3. -/
  triplesLarge_upper : ∀ᶠ x : ℕ in atTop,
    (chenTriplesLargeCorrection x (z x) (y x) : ℝ) ≤ c₄ * ((x : ℝ) / (Real.log x) ^ 2)
  /-- **The exception-dominance numerology**: the proved exception ceiling is
  eventually dominated by half the margin scale. A parameter-cluster
  constraint — no analytic content of its own, since the exception count is
  now a theorem; its satisfiability at the literature's parameters is the
  consistency audit's test case. -/
  exception_dominance : ∀ᶠ x : ℕ in atTop,
    (2 * (x : ℝ) + 1) / ((z x : ℝ) - 1) <
      (2 * c₁ - c₂ - c₃ - 2 * c₄) / 2 * ((x : ℝ) / (Real.log x) ^ 2)

/-- **The re-anchored positivity**: the transparent sieve-output hypotheses
imply the eventual positivity comparison of the weighted sum against the
exception count. The proof is exact finite algebra: the machine-checked
decomposition `two_mul_chenWeightedSum_eq` turns the four sieve-output
estimates into a lower bound on the weighted sum, and the **proved**
exception bound `chenExceptions_card_le` — no hypothesis — turns the
exception-dominance numerology into the strict comparison. No analytic
machinery enters; the analytic content is entirely inside the hypotheses,
where the map can see it. -/
theorem weightedSum_gt_exceptions_of_sieveOutput (h : ChenSieveOutputInput) :
    ∀ᶠ x : ℕ in atTop,
      ((chenExceptions x (h.z x) (h.y x)).card : ℝ) < chenWeightedSum x (h.z x) (h.y x) := by
  have hz2 : ∀ᶠ x : ℕ in atTop, 2 ≤ h.z x := h.ztends.eventually_ge_atTop 2
  filter_upwards [h.main_lower, h.small_upper, h.triplesSmall_upper, h.triplesLarge_upper,
    h.exception_dominance, hz2] with x h1 h2 h3 h4 hdom hz2x
  -- the shared scale
  set s : ℝ := (x : ℝ) / (Real.log x) ^ 2 with hs
  -- the exception ceiling, proved
  have hex := chenExceptions_card_le x (h.z x) (h.y x) hz2x
  -- the weighted-sum lower bound from the decomposition identity
  have hdecomp := two_mul_chenWeightedSum_eq x (h.z x) (h.y x)
  -- everything is linear in the scale `s` now
  have hmargin : 0 < 2 * h.c₁ - h.c₂ - h.c₃ - 2 * h.c₄ := h.margin_pos
  -- cast shapes: the correction quantities are naturals cast to ℝ
  have key : 2 * chenWeightedSum x (h.z x) (h.y x) ≥
      (2 * h.c₁ - h.c₂ - h.c₃ - 2 * h.c₄) * s := by
    have e1 : (chenMainSiftedCount x (h.z x) : ℝ) ≥ h.c₁ * s := h1
    have e2 : (chenSmallPrimeCorrection x (h.z x) (h.y x) : ℝ) ≤ h.c₂ * s := h2
    have e3 : (chenTriplesSmallCorrection x (h.z x) (h.y x) : ℝ) ≤ h.c₃ * s := h3
    have e4 : (chenTriplesLargeCorrection x (h.z x) (h.y x) : ℝ) ≤ h.c₄ * s := h4
    linarith
  -- the strict chain: exceptions ≤ ceiling < half-margin scale ≤ weighted sum
  have hchain : ((chenExceptions x (h.z x) (h.y x)).card : ℝ) <
      (2 * h.c₁ - h.c₂ - h.c₃ - 2 * h.c₄) / 2 * s :=
    lt_of_le_of_lt hex hdom
  have hhalf : (2 * h.c₁ - h.c₂ - h.c₃ - 2 * h.c₄) / 2 * s ≤
      chenWeightedSum x (h.z x) (h.y x) := by
    linarith
  exact lt_of_lt_of_le hchain hhalf

/-- **The machine-checked relationship**: the transparent sieve-output input
is a strict refinement of the black-boxed `ChenWeightedSieveInput` — same
parameters, same numerology, and the positivity comparison now derived rather
than asserted. The converse does not hold: the old input cannot be decomposed
into sieve-output estimates. This is the spec-required relationship between
old architecture and new, machine-checked in the direction that is true. -/
theorem chenWeightedSieveInput_of_sieveOutput (h : ChenSieveOutputInput) :
    ChenWeightedSieveInput :=
  ⟨h.z, h.y, h.zle, h.numerology, h.ztends, weightedSum_gt_exceptions_of_sieveOutput h⟩

/-- **The re-anchored conditional chain**: the transparent sieve-output
hypotheses imply the infinitude conclusion — unboundedly many primes `p` with
`2p + 1` a `P₂` — through the machine-checked refinement and the existing
finite combinatorics of `ConditionalChen.lean`. The theorem is conditional in
exactly the way the stratification describes: the analytic content lives in
the L2 hypotheses, the L3 machine that would prove them is absent (a named
gap of the map), and everything else — the decomposition algebra, the
exception bound, the weighting device, the infinitude chaining — is
machine-checked here unconditionally. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_sieveOutput
    (h : ChenSieveOutputInput) (P₀ : ℕ) :
    ∃ p : ℕ, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  exists_prime_almostPrime_two_mul_add_one_of_chenInput
    (chenWeightedSieveInput_of_sieveOutput h) P₀

end PsiQ2
