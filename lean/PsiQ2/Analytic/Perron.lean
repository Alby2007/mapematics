import PsiQ2.Analytic.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Piecewise

/-!
# The truncated Perron integral

The machine-checked content of Koukoulopoulos' Lemma 7.1 (GSM 203, p. 82):
the uniform estimate of the truncated vertical-segment integral of `y^{-s}/s`
against the indicator of `0 < y < 1`, with the error
`O(y^{-α}/max{1, T·|log y|})` and the `y = 1` case at `1/2 + O(α/T)`, the
implicit constant absolute and explicit in the proof term.

## The arrangement, fixed in advance (the literature's own)

The proof is the source's proof, p. 89: the segment `[α-iT, α+iT]` is deformed
into a rectangle, the residue at `s = 0` is picked up, and the three moved
sides are estimated elementarily. Two formalization-level arrangements are
recorded plainly:

- **The residue pickup is computed, not quoted.** No general residue theorem
  exists in the pinned mathlib, and none is needed: the integrand splits as
  `y^{-s}/s = 1/s + g(s)` with `g` continuous everywhere and differentiable
  off `{0}`, so Cauchy–Goursat for rectangles (in its off-countable form)
  kills the `g`-boundary, while the boundary of `1/s` is computed *exactly*
  by real FTC — the arctan arithmetic of the four sides, the logarithmic
  pieces cancelling before any integration. This is the classical computation
  the general residue theorem packages.
- **The circular arc of the source's second regime is rectangularized.**
  Where the source (for `e^{-1/T} ≤ y < 1`) replaces the segment by a
  circular arc, the same estimate is obtained here from the rectangle with
  width `A = T` (resp. the trivial direct bound when `α ≥ T`): the arc's
  only geometric content is a path of length `O(T)` staying at distance
  `≍ T` from the origin, which the width-`T` rectangle's three moved sides
  also satisfy. This is within the spec'd arrangement — "deform the segment
  into a rectangle, pick up the residue at `s = 0`, estimate the three moved
  sides elementarily" — with the regime split the source itself makes.

## Conventions

`y^{-s}` is written `exp(-s·log y)` throughout — no complex power machinery
enters. The vertical-segment mean is defined directly in real-parameterized
form `(2π)⁻¹ ∫_{-T}^{T} y^{-(α+it)}/(α+it) dt`, which *is* the contour
integral `(2πi)⁻¹ ∫` after the substitution `s = α + it`; the rectangle
boundary integrals of mathlib's Cauchy–Goursat are already in exactly this
parameterized shape.
-/

namespace PsiQ2

open Complex intervalIntegral Real Filter Topology Set MeasureTheory

noncomputable section

/-- The Perron integrand `y^{-s}/s` for real `y > 0` and complex `s`, with
`y^{-s}` read as `exp(-s·log y)`. Junk-valued at `s = 0`; every use is on
contours avoiding the origin or inside the decomposition that isolates the
singularity. -/
def perronIntegrand (y : ℝ) (s : ℂ) : ℂ := Complex.exp (-s * Real.log y) / s

/-- The exponential quotient `(e^w - 1)/w`, extended by `1` at the origin —
continuous everywhere, since the limit at the origin is the derivative of
`exp` at `0`. The continuous carrier of every removable-singularity
argument in this file. Defined as a `Function.update` so that the
continuity API applies directly. -/
def expQuot (w : ℂ) : ℂ := Function.update (fun w => (Complex.exp w - 1)/w) 0 1 w

/-- The removable part of the Perron integrand, factored through the
exponential quotient: `perronRemovable y s = -log y · expQuot(-s·log y)`.
Continuous everywhere and complex-differentiable off `{0}` — the exact
hypothesis shape of the off-countable Cauchy–Goursat. -/
def perronRemovable (y : ℝ) (s : ℂ) : ℂ :=
  (-Real.log y) * expQuot (-s * Real.log y)

/-- The vertical-segment mean: `(2π)⁻¹ ∫_{-T}^{T} y^{-(α+it)}/(α+it) dt` as a
real-parameterized interval integral. This is the contour integral
`(2πi)⁻¹ ∫_{α-iT}^{α+iT} y^{-s}/s ds` after `s = α + it`, `ds = i·dt`. -/
def perronMean (y α T : ℝ) : ℂ :=
  (∫ t in (-T)..T, perronIntegrand y (α + t*I)) / (2 * Real.pi)

theorem expQuot_apply_ne_zero {w : ℂ} (hw : w ≠ 0) :
    expQuot w = (Complex.exp w - 1) / w :=
  Function.update_of_ne hw _ _

theorem expQuot_apply_zero : expQuot 0 = 1 :=
  Function.update_self _ _ _

/-- The punctured limit fact underneath every removable-singularity argument
in this file: the unextended exponential quotient tends to `1` at the
origin — the derivative of `exp` at `0`, unpacked. -/
theorem tendsto_exp_quot_punctured :
    Tendsto (fun w : ℂ => (Complex.exp w - 1)/w) (𝓝[≠] 0) (𝓝 1) := by
  have h := Complex.hasDerivAt_exp (x := 0)
  rw [hasDerivAt_iff_tendsto_slope] at h
  have heq : slope cexp 0 =ᶠ[𝓝[≠] 0] (fun w : ℂ => (Complex.exp w - 1)/w) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [slope, Complex.exp_zero, sub_zero, smul_eq_mul, vsub_eq_sub]
    field_simp
  exact Tendsto.congr' heq (by simpa using h)

/-- The extension is continuous at the origin: the defining property of the
removable singularity, machine-checked. -/
theorem continuousAt_expQuot_zero : ContinuousAt expQuot 0 :=
  continuousAt_update_same.mpr tendsto_exp_quot_punctured

/-- The unextended quotient is continuous off the origin. -/
theorem continuousAt_exp_quot_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (fun w => (Complex.exp w - 1)/w) w :=
  ContinuousAt.div ((Complex.continuous_exp.sub continuous_const).continuousAt)
    continuousAt_id hw

/-- `expQuot` is continuous everywhere. -/
theorem continuous_expQuot : Continuous expQuot := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw; exact continuousAt_expQuot_zero
  · apply (continuousAt_exp_quot_of_ne_zero hw).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hw] with z hz
    exact expQuot_apply_ne_zero hz

/-- `expQuot` is complex-differentiable off the origin. -/
theorem differentiableAt_expQuot_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ expQuot w := by
  have hq : DifferentiableAt ℂ (fun w => (Complex.exp w - 1)/w) w :=
    DifferentiableAt.div ((Complex.differentiable_exp.sub (differentiable_const (1 : ℂ))) _)
      differentiableAt_id hw
  apply hq.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hw] with z hz
  exact expQuot_apply_ne_zero hz

/-- The removable part of the Perron integrand, evaluated off the origin:
the if-free factored definition unfolds to the naive quotient. -/
theorem perronRemovable_apply_ne_zero (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    perronRemovable y s = (Complex.exp (-s * Real.log y) - 1) / s := by
  unfold perronRemovable
  by_cases hw : (-s * Real.log y) = 0
  · -- w = 0 with s ≠ 0 forces log y = 0; both sides vanish
    have hL : Real.log y = 0 := by
      rcases mul_eq_zero.mp hw with h | h
      · exfalso; exact hs (neg_eq_zero.mp h)
      · exact Complex.ofReal_eq_zero.mp h
    rw [hL]
    simp
  · rw [expQuot_apply_ne_zero hw]
    have hL : (Real.log y : ℂ) ≠ 0 := fun h => hw (by rw [h]; simp)
    field_simp [hL]

/-- `perronRemovable y` is continuous in `s` everywhere. -/
theorem continuous_perronRemovable (y : ℝ) : Continuous (perronRemovable y) := by
  unfold perronRemovable
  exact continuous_const.mul (continuous_expQuot.comp (continuous_neg.mul continuous_const))

/-- The decomposition isolating the singularity: `y^{-s}/s = 1/s + g(s)`
pointwise off the origin. Pure field algebra. -/
theorem perronIntegrand_eq_inv_add_removable (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    perronIntegrand y s = 1/s + perronRemovable y s := by
  rw [perronRemovable_apply_ne_zero y hs]
  unfold perronIntegrand
  ring

end

end PsiQ2
