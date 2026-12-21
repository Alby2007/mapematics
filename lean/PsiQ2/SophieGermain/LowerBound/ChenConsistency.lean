import PsiQ2.SophieGermain.LowerBound.ChenSieveOutputChain

/-!
# The consistency audit (Brief 48, Workstream 4 item 4)

The parameter compatibility analysis of the re-anchored hypothesis set — an
acceptance test, not a documentation nicety. Hypotheses drawn from different
stages of the sieve literature can be individually well-formed yet jointly
vacuous; this module extracts every parameter inequality of
`ChenSieveOutputInput`, identifies the shared parameters, and machine-checks
the elementary compatibility content. **Updated in Brief 49**: the one item
this audit originally deferred — the exception-dominance comparison at
concrete parameters — is closed in `ChenDominance.lean`; the open-item Prop
is retained as the specification, now inhabited, and this module's docstrings
are corrected in place, correction-visible.

## (a) The parameter inequalities of the hypothesis set, extracted

From `ChenSieveOutputInput`, in order:

| # | constraint | source field | shared parameters |
|---|---|---|---|
| C1 | `z x ≤ y x` for all `x` | `zle` | z, y |
| C2 | `2x + 1 < z x · (y x)³` eventually | `numerology` | z, y, x |
| C3 | `z → ∞` | `ztends` | z |
| C4 | `0 < 2c₁ − c₂ − c₃ − 2c₄` | `margin_pos` | the constants |
| C5 | `c₁·x/log²x ≤ S1` eventually | `main_lower` | c₁, x, z (through S1) |
| C6 | `S2 ≤ c₂·x/log²x` eventually | `small_upper` | c₂, x, z, y |
| C7 | `T1 ≤ c₃·x/log²x` eventually | `triplesSmall_upper` | c₃, x, z, y |
| C8 | `T2 ≤ c₄·x/log²x` eventually | `triplesLarge_upper` | c₄, x, z, y |
| C9 | `(2x+1)/(z x −1) < (margin/2)·x/log²x` eventually | `exception_dominance` | z, x, the constants |

## (b) Shared parameters

`z` appears in every constraint — it is the pivotal shared parameter, exactly
as in the literature: the truncation level couples the numerology (C2, needs
`z` large jointly with `y`), the growth (C3), the exception dominance (C9,
needs `z` to outgrow `log²x` times the margin constant), and the sieve-output
scale (C5, fails if `z` outgrows the sifting level — the tension that the
literature resolves at `z = x^{1/10}`). The constants are shared between the
margin (C4) and the dominance scale (C9) — the coupling machine-checked in
`exception_dominance_impossible_at_zero_margin` below.

## (c) The simultaneous admissible range

The canonical failure shape — one proposition demanding `Q ≤ x^{1/2−ε}`,
another `Q ≥ x^{1/2+δ}` — does **not** occur within the pure parameter
cluster C1–C4, C9: no constraint upper-bounds `z` or `y` at all. The only
upper pressure on `z` is implicit in C5 (the sieve output itself), which is
analytic content, not parameter arithmetic — its consistency is inseparable
from the missing L3 machine and is therefore not part of the elementary
audit. The exponent-side content of consistency is machine-checked as
`chen_exponent_polytope_nonempty`: at power-scale parameters `z ≍ x^α`,
`y ≍ x^β` the constraints C1–C3, C9-feasibility reduce to rational
inequalities with a nonempty solution polytope, and the literature's own
parameters are a witness.

## (d) Machine-checked elementary compatibility

- `chen_exponent_polytope_nonempty` — the exponent polytope is nonempty, with
  the literature's own exponents `α = 1/10`, `β = 1/3 − 1/60` (i.e.
  `ε = 1/60`) as witness. **The literature's parameters pass the first test
  case.**
- `chen_margin_witness_nonempty` — the constant constraint C4 is satisfiable.
- `exception_dominance_impossible_at_zero_margin` — the audit's consistency
  direction: at zero margin the dominance constraint cannot hold for any
  parameter choice (the exception ceiling is positive), so C4 is a *necessary*
  companion of C9, not an independent assumption. The constants are genuinely
  coupled.

## (e) The open compatibility item — explicit

The full asymptotic verification of C9 at concrete parameters — e.g.
`z x = ⌊x^{1/10}⌋` — requires the real asymptotic `log²x = o(x^{1/10})`-scale
input (available in mathlib as `isLittleO` facts through the rpow machinery)
chained into the eventually-inequality with explicit witnesses. **Closed in
Brief 49** — and notably without the `isLittleO` machinery this audit
predicted: `ChenDominance.lean` proves the comparison by explicit inequality
chaining from the power-log bound `log x ≤ 30·x^{1/30}` at extractible
thresholds, with the literature-scale witness `z(x) = ⌊x^{1/10}⌋`,
`y(x) = ⌊x^{19/60}⌋` — including the joint compatibility of the full
constraint system (the growth, the numerology `z·y³ > 2x+1`, the parameter
ordering). The specification `chen_exception_dominance_open_item` below is
now inhabited by `chen_exception_dominance_witnessed`; the original
deferral note is corrected here, correction-visible, per the track's
practice.
-/

namespace PsiQ2

open Finset Filter

/-- **The exponent polytope is nonempty** — the elementary consistency core
of the audit. At power-scale parameters `z ≍ x^α`, `y ≍ x^β`, the parameter
constraints of the hypothesis set reduce to rational inequalities: the
ordering `α ≤ β` (C1), the growth `0 < α` (C3), the numerology `1 < α + 3β`
(C2 at the power scale — `z·y³` must outgrow `x`), and the dominance
feasibility `α < 1` (C9 — only then can `x/z` outgrow the logarithmic powers
the margin term carries). The witness is the literature's own choice
`α = 1/10`, `β = 1/3 − ε` at `ε = 1/60` — the first test case of the audit,
passed. -/
theorem chen_exponent_polytope_nonempty :
    ∃ α β : ℚ, 0 < α ∧ α < 1 ∧ α ≤ β ∧ 1 < α + 3 * β := by
  exact ⟨1/10, 19/60, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The literature's strictness margin in the numerology: at `ε < 1/30` the
exponent sum `1/10 + 3·(1/3 − ε) = 11/10 − 3ε` strictly exceeds `1` — the
machine-checked form of the bridge document's paper verification
(`z·y³ = x^{1.1−3ε} > 2x+1` for large `x`). -/
theorem chen_literature_numerology_strict (ε : ℚ) (hε : ε < 1/30) :
    1 < 1/10 + 3 * (1/3 - ε) := by
  linarith

/-- **The constant constraint is satisfiable** — the margin comparison C4
admits explicit witnesses. (In the literature the constants are sieve
coefficients with a numerical sign-definite comparison; the hypothesis
structure records only the positivity the argument consumes.) -/
theorem chen_margin_witness_nonempty :
    ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < 2 * c₁ - c₂ - c₃ - 2 * c₄ :=
  ⟨1, 1/2, 1/2, 1/4, by norm_num⟩

/-- **The coupling of the constants is necessary**: at zero margin the
exception-dominance constraint C9 cannot hold for any parameters — the
exception ceiling is strictly positive wherever it applies, so a nonpositive
margin makes the hypothesis set vacuous. This machine-checks the audit's
central consistency observation: C4 is not decorative, it is load-bearing for
C9, and the two constraints share the constants exactly as the literature's
constant comparison requires. -/
theorem exception_dominance_impossible_at_zero_margin (z : ℕ → ℕ)
    (c₁ c₂ c₃ c₄ : ℝ) (hmargin : 2 * c₁ - c₂ - c₃ - 2 * c₄ ≤ 0)
    (hdom : ∀ᶠ x : ℕ in atTop,
      (2 * (x : ℝ) + 1) / ((z x : ℝ) - 1) <
        (2 * c₁ - c₂ - c₃ - 2 * c₄) / 2 * ((x : ℝ) / (Real.log x) ^ 2))
    (hz2 : ∀ᶠ x : ℕ in atTop, 2 ≤ z x) (hx1 : ∀ᶠ x : ℕ in atTop, 1 ≤ x) :
    False := by
  have hall : ∀ᶠ x : ℕ in atTop,
      (2 * (x : ℝ) + 1) / ((z x : ℝ) - 1) <
          (2 * c₁ - c₂ - c₃ - 2 * c₄) / 2 * ((x : ℝ) / (Real.log x) ^ 2) ∧
        2 ≤ z x ∧ 1 ≤ x := by
    filter_upwards [hdom, hz2, hx1] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨x, hdx, hz2x, hx1x⟩ := hall.exists
  -- the exception ceiling is strictly positive: numerator positive, and the
  -- inequality forces the denominator positive since the RHS is nonpositive
  have hnum : (0 : ℝ) < 2 * (x : ℝ) + 1 := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx1x
    linarith
  have hscale : (0 : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  have hrhs : (2 * c₁ - c₂ - c₃ - 2 * c₄) / 2 * ((x : ℝ) / (Real.log x) ^ 2) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · linarith
    · exact hscale
  -- so `(2x+1)/(z−1) < 0`-ish — impossible for a positive numerator unless
  -- the denominator is negative, but `z x ≥ 2` forces it positive
  have hden : (0 : ℝ) < (z x : ℝ) - 1 := by
    have : (2 : ℝ) ≤ z x := by exact_mod_cast hz2x
    linarith
  have hpos : (0 : ℝ) < (2 * (x : ℝ) + 1) / ((z x : ℝ) - 1) :=
    div_pos hnum hden
  linarith

/-- **The exception-dominance specification** — formerly the audit's open
compatibility item, **closed in Brief 49** by
`chen_exception_dominance_witnessed` (`ChenDominance.lean`): the
literature-scale witness `z(x) = ⌊x^{1/10}⌋` is exhibited, with the dominance
comparison proved by explicit inequality chaining at extractible thresholds
(the power-log comparison `log x ≤ 30·x^{1/30}`, no asymptotic machinery, no
nonconstructive compactness argument). The Prop is retained as the
specification of what the constraint means — now an inhabited one. -/
def chen_exception_dominance_open_item : Prop :=
  ∃ z : ℕ → ℕ, Filter.Tendsto z atTop atTop ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
      (2 * (x : ℝ) + 1) / ((z x : ℝ) - 1) < c * ((x : ℝ) / (Real.log x) ^ 2)

/-- The dominance constraint at any positive margin follows from the
specification — the machine-checked reduction showing exactly what the
witness parameters deliver: one parameter function dominating every fixed
constant multiple of the logarithmic scale. In Brief 49 this reduction is
discharged at the exhibited witness: see `chenWeightedSum_gt_exceptions_at_witness`
in `ChenDominance.lean` for the end-to-end consumption. -/

theorem dominance_of_open_item (z : ℕ → ℕ)
    (_hz : Filter.Tendsto z atTop atTop)
    (hdom : ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
      (2 * (x : ℝ) + 1) / ((z x : ℝ) - 1) < c * ((x : ℝ) / (Real.log x) ^ 2))
    (c₁ c₂ c₃ c₄ : ℝ) (hmargin : 0 < 2 * c₁ - c₂ - c₃ - 2 * c₄) :
    ∀ᶠ x : ℕ in atTop,
      (2 * (x : ℝ) + 1) / ((z x : ℝ) - 1) <
        (2 * c₁ - c₂ - c₃ - 2 * c₄) / 2 * ((x : ℝ) / (Real.log x) ^ 2) := by
  have hmargin' : (0 : ℝ) < (2 * c₁ - c₂ - c₃ - 2 * c₄) / 2 := by linarith
  exact hdom _ hmargin'

end PsiQ2
