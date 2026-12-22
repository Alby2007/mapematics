import PsiQ2.Analytic.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Real.Pi.Bounds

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

/-- The real FTC instance every arctan computation in this file reduces to:
`∫ c/(x²+c²) = arctan(x/c)` between endpoints. -/
theorem perron_arctan_ftc (a b c : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, c / (x^2 + c^2) = Real.arctan (b/c) - Real.arctan (a/c) := by
  have hnn : ∀ x : ℝ, (0:ℝ) < x^2 + c^2 := fun x => by
    have hc2 : (0:ℝ) < c^2 := by positivity
    positivity
  have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun y => Real.arctan (y/c)) (c/(x^2+c^2)) x := by
    intro x _
    have h1 : HasDerivAt (fun y => y/c) (1/c) x := (hasDerivAt_id x).div_const c
    have h3 := (hasDerivAt_arctan (x/c)).comp x h1
    have heq : (1/(1+(x/c)^2)) * (1/c) = c/(x^2+c^2) := by
      field_simp
      ring
    rw [← heq]; exact h3
  have hint : IntervalIntegrable (fun x => c/(x^2+c^2)) MeasureTheory.volume a b :=
    (continuous_const.div (by continuity) (fun x => (hnn x).ne')).intervalIntegrable a b
  exact integral_eq_sub_of_hasDerivAt hder hint

/-- The horizontal pair of the `1/s` rectangle boundary, combined before
integration: the real (logarithmic) parts cancel pointwise and what remains
is pure arctan. The first half of the explicit residue computation. -/
theorem perron_horizontal_inv (A α T : ℝ) (hT : 0 < T) :
    (∫ x in (-A)..α, ((x:ℂ) - T*I)⁻¹) - (∫ x in (-A)..α, ((x:ℂ) + T*I)⁻¹)
      = 2*I*(Real.arctan (α/T) + Real.arctan (A/T)) := by
  have hne1 : ∀ x : ℝ, ((x:ℂ) - T*I) ≠ 0 := by
    intro x h
    have him := congrArg Complex.im h
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_im] at him
    ring_nf at him
    exact hT.ne' (neg_eq_zero.mp him)
  have hne2 : ∀ x : ℝ, ((x:ℂ) + T*I) ≠ 0 := by
    intro x h
    have him := congrArg Complex.im h
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at him
    ring_nf at him
    exact hT.ne' him
  have hcont1 : Continuous fun x : ℝ => ((x:ℂ) - T*I)⁻¹ :=
    Continuous.inv₀ (by continuity) hne1
  have hcont2 : Continuous fun x : ℝ => ((x:ℂ) + T*I)⁻¹ :=
    Continuous.inv₀ (by continuity) hne2
  rw [← integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have halg : ∀ x : ℝ, ((x:ℂ) - T*I)⁻¹ - ((x:ℂ) + T*I)⁻¹ = 2*T*I/(x^2+T^2) := by
    intro x
    have h1 := hne1 x
    have h2 := hne2 x
    have hp : (0:ℝ) < x^2+T^2 := by positivity
    have h3 : ((x:ℂ)^2 + (T:ℂ)^2) ≠ 0 := by
      have heq : ((x:ℂ)^2 + (T:ℂ)^2) = ((x^2+T^2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      exact_mod_cast hp.ne'
    field_simp
    ring_nf
    have hi3 : (I:ℂ)^3 = -I := by rw [pow_succ, Complex.I_sq]; ring
    rw [hi3]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => halg x)]
  have hcast : ∀ x : ℝ, (2*T*I/(x^2+T^2) : ℂ) = (2*I) * ((T/(x^2+T^2) : ℝ) : ℂ) := by
    intro x
    rw [div_eq_mul_inv]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hcast x),
    intervalIntegral.integral_const_mul]
  have hreal : ∫ x in (-A)..α, ((T/(x^2+T^2) : ℝ) : ℂ)
      = ((Real.arctan (α/T) - Real.arctan ((-A)/T) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, perron_arctan_ftc (-A) α T hT.ne']
  rw [hreal]
  have hodd : Real.arctan ((-A)/T) = -Real.arctan (A/T) := by
    rw [neg_div, Real.arctan_neg]
  rw [hodd]
  push_cast
  ring

/-- The symmetric vertical integral of `1/(σ + ti)` for nonzero real `σ`,
computed by the pairing arrangement: the integral equals its image under
`t ↦ -t`, hence half the integral of the pair sum `2σ/(σ²+t²)` — real, and
integrating to arctan exactly. -/
theorem perron_vertical_inv (σ T : ℝ) (hσ : σ ≠ 0) (hT : 0 < T) :
    ∫ t in (-T)..T, ((σ:ℂ) + t*I)⁻¹ = 2*Real.arctan (T/σ) := by
  have hne : ∀ t : ℝ, ((σ:ℂ) + t*I) ≠ 0 := by
    intro t h
    have hr := congrArg Complex.re h
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re] at hr
    ring_nf at hr
    exact hσ hr
  have hne' : ∀ t : ℝ, ((σ:ℂ) - t*I) ≠ 0 := by
    intro t h
    have hr := congrArg Complex.re h
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re] at hr
    ring_nf at hr
    exact hσ hr
  have hcont : Continuous fun t : ℝ => ((σ:ℂ) + t*I)⁻¹ :=
    Continuous.inv₀ (by continuity) hne
  have hcont' : Continuous fun t : ℝ => ((σ:ℂ) - t*I)⁻¹ :=
    Continuous.inv₀ (by continuity) hne'
  have hneg : (∫ t in (-T)..T, ((σ:ℂ) + t*I)⁻¹) = ∫ t in (-T)..T, ((σ:ℂ) - t*I)⁻¹ := by
    have key := intervalIntegral.integral_comp_neg (fun t => ((σ:ℂ) + t*I)⁻¹) (a := -T) (b := T)
    simp only [neg_neg] at key
    -- key : ∫ t in (-T)..T, (σ + (-t)*I)⁻¹ = ∫ t in (-T)..T, (σ + t*I)⁻¹
    rw [← key]
    have hfun : (fun t => ((σ:ℂ) + (-t)*I)⁻¹) = (fun t => ((σ:ℂ) - t*I)⁻¹) := by
      funext t
      congr 1
      ring
    exact intervalIntegral.integral_congr (a := -T) (b := T)
      (f := fun t => ((σ:ℂ) + (-t)*I)⁻¹) (g := fun t => ((σ:ℂ) - t*I)⁻¹)
      (fun t _ => by
        show ((σ:ℂ) + (-t)*I)⁻¹ = ((σ:ℂ) - t*I)⁻¹
        congr 1
        ring)
  have hpair : ∀ t : ℝ, ((σ:ℂ) + t*I)⁻¹ + ((σ:ℂ) - t*I)⁻¹ = 2*σ/(σ^2+t^2) := by
    intro t
    have h1 := hne t
    have h2 := hne' t
    have hp : (0:ℝ) < σ^2+t^2 := by positivity
    have h3 : ((σ:ℂ)^2 + (t:ℂ)^2) ≠ 0 := by
      have heq : ((σ:ℂ)^2 + (t:ℂ)^2) = ((σ^2+t^2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      exact_mod_cast hp.ne'
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdbl : 2 * (∫ t in (-T)..T, ((σ:ℂ) + t*I)⁻¹)
      = ∫ t in (-T)..T, (2*σ/(σ^2+t^2) : ℂ) := by
    have hsum : (∫ t in (-T)..T, ((σ:ℂ) + t*I)⁻¹) + (∫ t in (-T)..T, ((σ:ℂ) - t*I)⁻¹)
        = ∫ t in (-T)..T, (((σ:ℂ) + t*I)⁻¹ + ((σ:ℂ) - t*I)⁻¹) := by
      rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hcont'.intervalIntegrable _ _)]
    have h2f : 2 * (∫ t in (-T)..T, ((σ:ℂ) + t*I)⁻¹)
        = (∫ t in (-T)..T, ((σ:ℂ) + t*I)⁻¹) + (∫ t in (-T)..T, ((σ:ℂ) - t*I)⁻¹) := by
      rw [hneg]
      ring
    rw [h2f, hsum]
    exact intervalIntegral.integral_congr (a := -T) (b := T)
      (f := fun t => ((σ:ℂ) + t*I)⁻¹ + ((σ:ℂ) - t*I)⁻¹) (g := fun t => (2*σ/(σ^2+t^2) : ℂ))
      (fun t _ => hpair t)
  have hreal : (∫ t in (-T)..T, (2*σ/(σ^2+t^2) : ℂ))
      = ((2*(Real.arctan (T/σ) - Real.arctan ((-T)/σ)) : ℝ) : ℂ) := by
    have hcast : ∀ t : ℝ, (2*σ/(σ^2+t^2) : ℂ) = 2 * ((σ/(t^2+σ^2) : ℝ) : ℂ) := by
      intro t
      rw [div_eq_mul_inv]
      push_cast
      ring
    rw [intervalIntegral.integral_congr (a := -T) (b := T)
      (f := fun t => (2*σ/(σ^2+t^2) : ℂ)) (g := fun t => 2 * ((σ/(t^2+σ^2) : ℝ) : ℂ))
      (fun t _ => hcast t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, perron_arctan_ftc (-T) T σ hσ]
    push_cast
    ring
  -- final assembly: 2F = 4·arctan(T/σ) as a complex equality, then halve
  have hodd : Real.arctan ((-T)/σ) = -Real.arctan (T/σ) := by
    rw [neg_div, Real.arctan_neg]
  have hfin : (2:ℂ) * (∫ t in (-T)..T, ((σ:ℂ) + t*I)⁻¹)
      = (2:ℂ) * (2*Real.arctan (T/σ) : ℂ) := by
    rw [hdbl, hreal, hodd]
    push_cast
    ring
  exact mul_left_cancel₀ two_ne_zero hfin

/-- The full rectangle boundary integral of `s ↦ 1/s` over the rectangle with
vertices `-A - iT` and `α + iT` is exactly `2πi` — the explicit residue
computation, by real FTC and the arctan addition law; no residue theorem
anywhere. This is the entire content of the residue pickup in the Perron
deformation. -/
theorem perron_boundary_inv (A α T : ℝ) (hA : 0 < A) (hα : 0 < α) (hT : 0 < T) :
    (∫ x in (-A)..α, ((x:ℂ) - T*I)⁻¹) - (∫ x in (-A)..α, ((x:ℂ) + T*I)⁻¹) +
      I • (∫ t in (-T)..T, ((α:ℂ) + t*I)⁻¹) - I • (∫ t in (-T)..T, (((-A:ℝ):ℂ) + t*I)⁻¹)
      = 2*Real.pi*I := by
  rw [perron_horizontal_inv A α T hT, perron_vertical_inv α T hα.ne' hT,
    perron_vertical_inv (-A) T (neg_ne_zero.mpr hA.ne') hT]
  have hαT : (0:ℝ) < α/T := div_pos hα hT
  have hAT : (0:ℝ) < A/T := div_pos hA hT
  have hp1 : Real.arctan (T/α) = Real.pi/2 - Real.arctan (α/T) := by
    have hu : T/α = (α/T)⁻¹ := by field_simp
    rw [hu, Real.arctan_inv_of_pos hαT]
  have hp2 : Real.arctan (T/(-A)) = -Real.arctan (T/A) := by
    rw [div_neg, Real.arctan_neg]
  have hp3 : Real.arctan (T/A) = Real.pi/2 - Real.arctan (A/T) := by
    have hu : T/A = (A/T)⁻¹ := by field_simp
    rw [hu, Real.arctan_inv_of_pos hAT]
  rw [hp2, hp1, hp3]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- `perronRemovable y` is complex-differentiable at every nonzero point:
the chain rule through the exponential quotient, with the `log y = 0`
degeneracy constant. -/
theorem differentiableAt_perronRemovable (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (perronRemovable y) s := by
  unfold perronRemovable
  by_cases hL : Real.log y = 0
  · have hzero : (fun s' => (-(Real.log y) : ℂ) * expQuot (-s' * Real.log y)) = fun _ => 0 := by
      funext s'
      rw [hL]
      simp
    rw [hzero]
    exact differentiableAt_const 0
  · have hLc : (Real.log y : ℂ) ≠ 0 := by exact_mod_cast hL
    have hinner : (-s * Real.log y) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hs) hLc
    have hin : DifferentiableAt ℂ (fun s' => -s' * (Real.log y : ℂ)) s := by fun_prop
    exact ((differentiableAt_expQuot_of_ne_zero hinner).comp s hin).const_mul _

/-- The rectangle boundary of the removable part vanishes — the off-countable
Cauchy–Goursat with exception set `{0}`. This is the exact machine-checked
content of "the deformation picks up no residue from `g`". -/
theorem perron_boundary_removable (y : ℝ) (A α T : ℝ) (hA : 0 < A) (hα : 0 < α) (hT : 0 < T) :
    (∫ x in (-A)..α, perronRemovable y ((x:ℂ) - T*I)) - (∫ x in (-A)..α, perronRemovable y ((x:ℂ) + T*I)) +
      I • (∫ t in (-T)..T, perronRemovable y ((α:ℂ) + t*I)) -
      I • (∫ t in (-T)..T, perronRemovable y (((-A:ℝ):ℂ) + t*I)) = 0 := by
  have key := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (perronRemovable y) ⟨-A, -T⟩ ⟨α, T⟩ {0} (countable_singleton 0)
    (continuous_perronRemovable y).continuousOn
    (fun x hx => differentiableAt_perronRemovable y (by
      have h2 := hx.2
      simp only [mem_singleton_iff] at h2
      exact h2))
  have hbot : ∀ x : ℝ, (↑x + ↑(-T) * I : ℂ) = (↑x - ↑T * I) := by
    intro x; push_cast; ring
  rw [intervalIntegral.integral_congr (f := fun x => perronRemovable y (↑x + ↑(-T) * I))
    (g := fun x => perronRemovable y (↑x - ↑T * I)) (fun x _ => by
      show perronRemovable y (↑x + ↑(-T) * I) = perronRemovable y (↑x - ↑T * I)
      rw [hbot x])] at key
  simpa using key

/-- Side-splitting: on any parameterized side avoiding the origin, the
integrand's interval integral splits into the `1/s` and removable pieces. -/
theorem perron_side_split (y : ℝ) (a b : ℝ) (f : ℝ → ℂ)
    (hcont : Continuous f) (hne : ∀ x, f x ≠ 0) :
    ∫ x in a..b, perronIntegrand y (f x) =
      (∫ x in a..b, (f x)⁻¹) + ∫ x in a..b, perronRemovable y (f x) := by
  have hsplit : ∀ x : ℝ, perronIntegrand y (f x) = (f x)⁻¹ + perronRemovable y (f x) := by
    intro x
    rw [perronIntegrand_eq_inv_add_removable y (hne x), one_div]
  rw [intervalIntegral.integral_congr (fun x _ => hsplit x)]
  exact intervalIntegral.integral_add
    ((hcont.inv₀ hne).continuousOn.intervalIntegrable)
    (((continuous_perronRemovable y).comp hcont).continuousOn.intervalIntegrable)

/-- The deformation equation, exact for every width `A`: the vertical mean is
the residue `1` minus the horizontal correction plus the left-side correction.
This is the machine-checked content of the contour rearrangement in Lemma
7.1's proof — the residue `1` computed by real FTC, the removable part killed
by Cauchy–Goursat, the sides split by the pointwise decomposition. -/
theorem perronMean_deformation (y : ℝ) (A α T : ℝ) (hA : 0 < A) (hα : 0 < α) (hT : 0 < T) :
    perronMean y α T = 1 - ((∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
      (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I)))/(2*Real.pi*I) +
      (∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I))/(2*Real.pi) := by
  have hbnd := perron_boundary_inv A α T hA hα hT
  have hbR := perron_boundary_removable y A α T hA hα hT
  have hbotf : Continuous fun x : ℝ => ((x:ℂ) - T*I) := by fun_prop
  have htopf : Continuous fun x : ℝ => ((x:ℂ) + T*I) := by fun_prop
  have hrightf : Continuous fun t : ℝ => ((α:ℂ) + t*I) := by fun_prop
  have hleftf : Continuous fun t : ℝ => (((-A:ℝ):ℂ) + t*I) := by fun_prop
  have hne1 : ∀ x : ℝ, ((x:ℂ) - T*I) ≠ 0 := by
    intro x h
    have him := congrArg Complex.im h
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_im] at him
    ring_nf at him
    exact hT.ne' (neg_eq_zero.mp him)
  have hne2 : ∀ x : ℝ, ((x:ℂ) + T*I) ≠ 0 := by
    intro x h
    have him := congrArg Complex.im h
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_im] at him
    ring_nf at him
    exact hT.ne' him
  have hne3 : ∀ t : ℝ, ((α:ℂ) + t*I) ≠ 0 := by
    intro t h
    have hr := congrArg Complex.re h
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re] at hr
    ring_nf at hr
    exact hα.ne' hr
  have hne4 : ∀ t : ℝ, (((-A:ℝ):ℂ) + t*I) ≠ 0 := by
    intro t h
    have hr := congrArg Complex.re h
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re] at hr
    ring_nf at hr
    exact neg_ne_zero.mpr hA.ne' hr
  have hsplitbot := perron_side_split y (-A) α (fun x : ℝ => ((x:ℂ) - T*I)) hbotf hne1
  have hsplittop := perron_side_split y (-A) α (fun x : ℝ => ((x:ℂ) + T*I)) htopf hne2
  have hsplitright := perron_side_split y (-T) T (fun t : ℝ => ((α:ℂ) + t*I)) hrightf hne3
  have hsplitleft := perron_side_split y (-T) T (fun t : ℝ => (((-A:ℝ):ℂ) + t*I)) hleftf hne4
  have hbI : (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
      (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I)) +
      I • (∫ t in (-T)..T, perronIntegrand y ((α:ℂ) + t*I)) -
      I • (∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I)) = 2*Real.pi*I := by
    rw [hsplitbot, hsplittop, hsplitright, hsplitleft]
    simp only [smul_eq_mul] at hbnd hbR ⊢
    linear_combination hbnd + hbR
  unfold perronMean
  have hpi : (2*Real.pi*I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hpi2 : (2*Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  simp only [smul_eq_mul] at hbI
  set bIv := ∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I) with hbIn
  set tIv := ∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I) with htIn
  set rIv := ∫ t in (-T)..T, perronIntegrand y ((α:ℂ) + t*I) with hrIn
  set lIv := ∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I) with hlIn
  field_simp [hpi, hpi2]
  linear_combination hbI

/-- The norm of the exponential numerator: `‖exp(-s·L)‖ = exp(-re(s)·L)` for
real `L`, by the real/imaginary decomposition. -/
theorem perron_norm_exp (s : ℂ) (L : ℝ) :
    ‖Complex.exp (-s * (L:ℂ))‖ = Real.exp (-s.re * L) := by
  have hdecomp : -s * (L:ℂ) = ((-s.re * L : ℝ):ℂ) + ((-s.im * L : ℝ):ℂ) * I := by
    have hs : s = (s.re:ℂ) + (s.im:ℂ) * I := (Complex.re_add_im s).symm
    conv_lhs => rw [hs]
    push_cast
    ring
  rw [hdecomp, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The pointwise integrand norm, exact. -/
theorem perronIntegrand_norm_eq (y : ℝ) (s : ℂ) :
    ‖perronIntegrand y s‖ = Real.exp (-s.re * Real.log y) / ‖s‖ := by
  unfold perronIntegrand
  rw [norm_div, perron_norm_exp]

/-- The horizontal-side denominator bound: the imaginary part is `±T`. -/
theorem perron_horizontal_norm_ge (x T : ℝ) (hT : 0 < T) :
    T ≤ ‖(x:ℂ) - T*I‖ ∧ T ≤ ‖(x:ℂ) + T*I‖ := by
  have him1 : ((x:ℂ) - T*I).im = -T := by simp
  have him2 : ((x:ℂ) + T*I).im = T := by simp
  have hTa : |T| = T := abs_of_pos hT
  constructor
  · have h := Complex.abs_im_le_norm ((x:ℂ) - T*I)
    rw [him1, abs_neg, hTa] at h
    exact h
  · have h := Complex.abs_im_le_norm ((x:ℂ) + T*I)
    rw [him2, hTa] at h
    exact h

/-- The vertical-side denominator bound: the real part is `σ`. -/
theorem perron_vertical_norm_ge (σ t : ℝ) (hσ : 0 < σ) :
    σ ≤ ‖(σ:ℂ) + t*I‖ := by
  have hre : ((σ:ℂ) + t*I).re = σ := by simp
  have h := Complex.abs_re_le_norm ((σ:ℂ) + t*I)
  rw [hre] at h
  have h2 : |σ| = σ := abs_of_pos hσ
  rw [h2] at h
  exact h

/-- The pointwise horizontal integrand bound, both signs. -/
theorem perronIntegrand_horizontal_le (y T x : ℝ) (hT : 0 < T) :
    ‖perronIntegrand y ((x:ℂ) - T*I)‖ ≤ Real.exp (-x * Real.log y) / T ∧
    ‖perronIntegrand y ((x:ℂ) + T*I)‖ ≤ Real.exp (-x * Real.log y) / T := by
  have hn := perron_horizontal_norm_ge x T hT
  have hre1 : ((x:ℂ) - T*I).re = x := by simp
  have hre2 : ((x:ℂ) + T*I).re = x := by simp
  have hexp : 0 ≤ Real.exp (-x * Real.log y) := Real.exp_nonneg _
  constructor
  · rw [perronIntegrand_norm_eq, hre1]
    exact div_le_div_of_nonneg_left hexp hT hn.1
  · rw [perronIntegrand_norm_eq, hre2]
    exact div_le_div_of_nonneg_left hexp hT hn.2

/-- The real exponential integral, exact by FTC: the antiderivative of
`exp(c·x)` is `exp(c·x)/c`. -/
theorem perron_exp_integral (a b c : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun x => Real.exp (c * x) / c)
      (Real.exp (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => c * x) c x := by
      have h0 := (hasDerivAt_id x).const_mul c
      simpa using h0
    have h2 := (Real.hasDerivAt_exp (c * x)).comp x h1
    have h3 := h2.div_const c
    have heq : Real.exp (c * x) * c / c = Real.exp (c * x) := by
      field_simp
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun x => Real.exp (c * x)) MeasureTheory.volume a b :=
    ((continuous_const.mul continuous_id).rexp).intervalIntegrable a b
  rw [integral_eq_sub_of_hasDerivAt hder hint]
  ring

/-- The horizontal integral norm bound, uniform in `A` — the machine-checked
content of the source's `(1/T)∫_{-A}^α y^{-σ}dσ ≤ y^{-α}/(T|log y|)`: exact
integration of the exponential majorant, the subtracted piece positive. -/
theorem perron_horizontal_integral_le (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (A α T : ℝ) (hA : 0 < A) (hα : 0 < α) (hT : 0 < T) :
    ‖∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)‖ ≤
      Real.exp (-α * Real.log y) / (T * |Real.log y|) ∧
    ‖∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I)‖ ≤
      Real.exp (-α * Real.log y) / (T * |Real.log y|) := by
  have hLneg : Real.log y < 0 := Real.log_neg hy0 hy1
  have hLne : Real.log y ≠ 0 := ne_of_lt hLneg
  have hab : -A ≤ α := by linarith
  have hLabs : |Real.log y| = -Real.log y := abs_of_neg hLneg
  have hpos_denom : (0:ℝ) < |Real.log y| := abs_pos.mpr hLne
  have hconv : (fun x => Real.exp (-x * Real.log y)) =
      (fun x => Real.exp ((-Real.log y) * x)) := by
    funext x; congr 1; ring
  have hexact : ∫ x in (-A)..α, Real.exp (-x * Real.log y) =
      (Real.exp (-α * Real.log y) - Real.exp (A * Real.log y)) / |Real.log y| := by
    rw [hconv, perron_exp_integral (-A) α (-Real.log y) (neg_ne_zero.mpr hLne)]
    have he1 : (-Real.log y) * α = -α * Real.log y := by ring
    have he2 : (-Real.log y) * (-A) = A * Real.log y := by ring
    rw [he1, he2, ← hLabs]
  have hsub : Real.exp (-α * Real.log y) - Real.exp (A * Real.log y) ≤
      Real.exp (-α * Real.log y) :=
    sub_le_self _ (Real.exp_nonneg _)
  have hbound1 : ∫ x in (-A)..α, Real.exp (-x * Real.log y) / T ≤
      Real.exp (-α * Real.log y) / (T * |Real.log y|) := by
    rw [intervalIntegral.integral_div, hexact, div_div, mul_comm |Real.log y| T]
    have hpos2 : (0:ℝ) < T * |Real.log y| := mul_pos hT hpos_denom
    exact (div_le_div_iff_of_pos_right hpos2).mpr hsub
  constructor
  · have hstep1 : ‖∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)‖ ≤
        ∫ x in (-A)..α, Real.exp (-x * Real.log y) / T := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab
      · filter_upwards with x _
        exact (perronIntegrand_horizontal_le y T x hT).1
      · exact (((continuous_neg.mul continuous_const).rexp).div_const T).intervalIntegrable _ _
    exact hstep1.trans hbound1
  · have hstep2 : ‖∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I)‖ ≤
        ∫ x in (-A)..α, Real.exp (-x * Real.log y) / T := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab
      · filter_upwards with x _
        exact (perronIntegrand_horizontal_le y T x hT).2
      · exact (((continuous_neg.mul continuous_const).rexp).div_const T).intervalIntegrable _ _
    exact hstep2.trans hbound1

/-- The left-vertical integral bound: numerator `exp(A·log y)` decaying,
denominator at least `A`, length `2T`. -/
theorem perron_left_integral_le (y : ℝ) (A T : ℝ) (hA : 0 < A) (hT : 0 < T) :
    ‖∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I)‖ ≤
      2 * T * Real.exp (A * Real.log y) / A := by
  have hpt : ∀ t : ℝ, ‖perronIntegrand y (((-A:ℝ):ℂ) + t*I)‖ ≤
      Real.exp (A * Real.log y) / A := by
    intro t
    have hre : (((-A:ℝ):ℂ) + t*I).re = -A := by simp
    have hnormA : A ≤ ‖((-A:ℝ):ℂ) + t*I‖ := by
      have h := Complex.abs_re_le_norm (((-A:ℝ):ℂ) + t*I)
      rw [hre, abs_neg, abs_of_pos hA] at h
      exact h
    rw [perronIntegrand_norm_eq, hre]
    have heq : -(-A) * Real.log y = A * Real.log y := by ring
    rw [heq]
    have hexp : 0 ≤ Real.exp (A * Real.log y) := Real.exp_nonneg _
    exact div_le_div_of_nonneg_left hexp hA hnormA
  have hab : -T ≤ T := le_trans (neg_nonpos.mpr hT.le) hT.le
  have hstep : ‖∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I)‖ ≤
      ∫ t in (-T)..T, Real.exp (A * Real.log y) / A := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · filter_upwards with t _
      exact hpt t
    · exact continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_const] at hstep
  simp only [smul_eq_mul, sub_neg_eq_add] at hstep
  have heq : (T + T) * (Real.exp (A * Real.log y) / A) = 2 * T * Real.exp (A * Real.log y) / A := by
    ring
  rw [heq] at hstep
  exact hstep

/-- The width-`A` estimate for `y < 1`: the deformation triangle with the
horizontal and left bounds inserted — exact at every width. -/
theorem perronMean_sub_one_le_width (y α T A : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (hα : 0 < α) (hT : 0 < T) (hA : 0 < A) :
    ‖perronMean y α T - 1‖ ≤ Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) +
      T * Real.exp (A * Real.log y) / (Real.pi * A) := by
  have hdef := perronMean_deformation y A α T hA hα hT
  have hbnd := perron_horizontal_integral_le y hy0 hy1 A α T hA hα hT
  have hleft := perron_left_integral_le y A T hA hT
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have h1 : perronMean y α T - 1 =
      -(((∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I)))/(2*Real.pi*I)) +
        (∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I))/(2*Real.pi) := by
    rw [hdef]
    ring
  have hn1 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one]
    simp [abs_of_pos hpi]
  have hn2 : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul]
    simp [abs_of_pos hpi]
  calc ‖perronMean y α T - 1‖
      = ‖-(((∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I)))/(2*Real.pi*I)) +
          (∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I))/(2*Real.pi)‖ := by
        rw [h1]
    _ ≤ ‖-(((∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I)))/(2*Real.pi*I))‖ +
          ‖(∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I))/(2*Real.pi)‖ :=
        norm_add_le _ _
    _ = ‖(∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I))‖/(2*Real.pi) +
          ‖(∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I))/(2*Real.pi)‖ := by
        rw [norm_neg, norm_div, hn1]
    _ = ‖(∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I))‖/(2*Real.pi) +
          ‖∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I)‖/(2*Real.pi) := by
        rw [norm_div, hn2]
    _ ≤ ((Real.exp (-α * Real.log y) / (T * |Real.log y|) +
          Real.exp (-α * Real.log y) / (T * |Real.log y|)))/(2*Real.pi) +
          (2 * T * Real.exp (A * Real.log y) / A)/(2*Real.pi) := by
        have hsub : ‖(∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
            (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I))‖ ≤
            Real.exp (-α * Real.log y) / (T * |Real.log y|) +
            Real.exp (-α * Real.log y) / (T * |Real.log y|) :=
          (norm_sub_le _ _).trans (add_le_add hbnd.1 hbnd.2)
        have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
        have hs1 : ‖(∫ x in (-A)..α, perronIntegrand y ((x:ℂ) - T*I)) -
            (∫ x in (-A)..α, perronIntegrand y ((x:ℂ) + T*I))‖/(2*Real.pi) ≤
            (Real.exp (-α * Real.log y) / (T * |Real.log y|) +
            Real.exp (-α * Real.log y) / (T * |Real.log y|))/(2*Real.pi) :=
          (div_le_div_iff_of_pos_right h2pi).mpr hsub
        have hs2 : ‖∫ t in (-T)..T, perronIntegrand y (((-A:ℝ):ℂ) + t*I)‖/(2*Real.pi) ≤
            (2 * T * Real.exp (A * Real.log y) / A)/(2*Real.pi) :=
          (div_le_div_iff_of_pos_right h2pi).mpr hleft
        exact add_le_add hs1 hs2
    _ = Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) +
          T * Real.exp (A * Real.log y) / (Real.pi * A) := by
        ring

/-- The width elimination: `exp(A·log y) → 0` for `y < 1`, so the width-`A`
estimate degenerates to the width-free bound — the machine-checked content of
the source's "letting `A → ∞`, we have `I0 → 0`". The width-free bound is
exactly the source's `y^{-α}/(T·|log y|)` at constant `1/π`. -/
theorem perronMean_sub_one_le (y α T : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (hα : 0 < α) (hT : 0 < T) :
    ‖perronMean y α T - 1‖ ≤ Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) := by
  have hLneg : Real.log y < 0 := Real.log_neg hy0 hy1
  have hLne : Real.log y ≠ 0 := ne_of_lt hLneg
  have hLabs : |Real.log y| = -Real.log y := abs_of_neg hLneg
  have hAL : Filter.Tendsto (fun A : ℝ => A * Real.log y) Filter.atTop Filter.atBot := by
    have hpos : Filter.Tendsto (fun A : ℝ => A * |Real.log y|) Filter.atTop Filter.atTop := by
      have h0 : (0:ℝ) < |Real.log y| := abs_pos.mpr hLne
      exact (tendsto_mul_const_atTop_of_pos h0).mpr tendsto_id
    have hneg : (fun A : ℝ => A * Real.log y) = fun A => -(A * |Real.log y|) := by
      funext A
      rw [hLabs]
      ring
    rw [hneg]
    exact (tendsto_neg_atBot_iff).mpr hpos
  have hexp0 : Filter.Tendsto (fun A : ℝ => Real.exp (A * Real.log y)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hAL
  have le_of_eps : ∀ x c : ℝ, (∀ ε, 0 < ε → x ≤ c + ε) → x ≤ c := by
    intro x c h
    by_contra hlt
    push_neg at hlt
    have h2 := h ((x - c)/2) (by linarith)
    linarith
  apply le_of_eps
  intro ε hε
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hcp : (0:ℝ) < ε * Real.pi / T := by positivity
  have hev : ∀ᶠ A in Filter.atTop, Real.exp (A * Real.log y) < ε * Real.pi / T :=
    hexp0.eventually (Iio_mem_nhds hcp)
  obtain ⟨A, hA1, hAeps⟩ := ((Filter.eventually_ge_atTop 1).and hev).exists
  have hA0 : (0:ℝ) < A := by linarith
  have key := perronMean_sub_one_le_width y α T A hy0 hy1 hα hT hA0
  have hcorr : T * Real.exp (A * Real.log y) / (Real.pi * A) ≤ T * Real.exp (A * Real.log y) / Real.pi := by
    have hnum : (0:ℝ) ≤ T * Real.exp (A * Real.log y) := by positivity
    have hle : Real.pi ≤ Real.pi * A := by
      have h3 := mul_le_mul_of_nonneg_left hA1 hpi.le
      rw [mul_one] at h3
      exact h3
    exact div_le_div_of_nonneg_left hnum hpi hle
  have hfinal : T * Real.exp (A * Real.log y) / Real.pi < ε := by
    rw [div_lt_iff₀ hpi]
    calc T * Real.exp (A * Real.log y) < T * (ε * Real.pi / T) :=
          mul_lt_mul_of_pos_left hAeps hT
      _ = ε * Real.pi := by field_simp
  have htotal : T * Real.exp (A * Real.log y) / (Real.pi * A) < ε := hcorr.trans_lt hfinal
  linarith

/-- The `y = 1` case, exact: the integrand degenerates to `1/s`, whose
vertical integral is the already-computed arctan. -/
theorem perronMean_one (α T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    perronMean 1 α T = Real.arctan (T/α) / Real.pi := by
  unfold perronMean
  have hpts : ∀ t : ℝ, perronIntegrand 1 ((α:ℂ) + t*I) = ((α:ℂ) + t*I)⁻¹ := by
    intro t
    unfold perronIntegrand
    rw [Real.log_one]
    simp
  rw [intervalIntegral.integral_congr (fun t _ => hpts t), perron_vertical_inv α T hα.ne' hT]
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- `arctan u ≤ u` for positive `u`, through `x ≤ tan x`. -/
theorem perron_arctan_le (u : ℝ) (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have h1 : 0 ≤ Real.arctan u := Real.arctan_nonneg.mpr hu
  have h2 : Real.arctan u < Real.pi/2 := Real.arctan_lt_pi_div_two u
  have h3 := Real.le_tan h1 h2
  rwa [Real.tan_arctan] at h3

/-- The `y = 1` error, exact shape first: `mean - 1/2 = -arctan(α/T)/π`. -/
theorem perronMean_one_sub_half_eq (α T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    perronMean 1 α T - 1/2 = -((Real.arctan (α/T)/Real.pi : ℝ) : ℂ) := by
  rw [perronMean_one α T hα hT]
  have hαT : (0:ℝ) < α/T := div_pos hα hT
  have hp1 : Real.arctan (T/α) = Real.pi/2 - Real.arctan (α/T) := by
    have hu : T/α = (α/T)⁻¹ := by field_simp
    rw [hu, Real.arctan_inv_of_pos hαT]
  rw [hp1]
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The `y = 1` error bound, explicit: `arctan(α/T)/π ≤ α/(πT)`. -/
theorem perronMean_one_sub_half (α T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    ‖perronMean 1 α T - 1/2‖ ≤ α/(Real.pi * T) := by
  rw [perronMean_one_sub_half_eq α T hα hT, norm_neg]
  have hnn0 : 0 ≤ Real.arctan (α/T) := Real.arctan_nonneg.mpr (div_pos hα hT).le
  have hnn : 0 ≤ Real.arctan (α/T)/Real.pi := div_nonneg hnn0 Real.pi_pos.le
  have hnrm : ‖((Real.arctan (α/T)/Real.pi : ℝ) : ℂ)‖ = Real.arctan (α/T)/Real.pi := by
    simp [abs_of_nonneg hnn]
    positivity
  rw [hnrm]
  calc Real.arctan (α/T)/Real.pi ≤ (α/T)/Real.pi :=
        (div_le_div_iff_of_pos_right Real.pi_pos).mpr (perron_arctan_le _ (div_pos hα hT).le)
    _ = α/(Real.pi * T) := by ring

/-- The horizontal integrand sup-bound for the small regime: for `x ≤ α` the
exponent `-x·log y` is at most `α·|log y|` — no division by `|log y|` anywhere,
which is exactly why this arrangement exists. -/
theorem perronIntegrand_horizontal_le_sup (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (T x α : ℝ) (hT : 0 < T) (hx : x ≤ α) :
    ‖perronIntegrand y ((x:ℂ) - T*I)‖ ≤ Real.exp (α * |Real.log y|) / T ∧
    ‖perronIntegrand y ((x:ℂ) + T*I)‖ ≤ Real.exp (α * |Real.log y|) / T := by
  have hLneg : Real.log y < 0 := Real.log_neg hy0 hy1
  have hb := perronIntegrand_horizontal_le y T x hT
  have hexp_le : Real.exp (-x * Real.log y) ≤ Real.exp (α * |Real.log y|) := by
    apply Real.exp_le_exp.mpr
    have he : -x * Real.log y = x * |Real.log y| := by
      rw [abs_of_neg hLneg]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  constructor
  · exact hb.1.trans ((div_le_div_iff_of_pos_right hT).mpr hexp_le)
  · exact hb.2.trans ((div_le_div_iff_of_pos_right hT).mpr hexp_le)

/-- The small-regime horizontal integral bound at width `T`: length times sup,
no integration — the arrangement that avoids dividing by `|log y|`. Uses the
membership-aware constant bound so the pointwise hypothesis only has to hold
on the interval. -/
theorem perron_horizontal_integral_le_sup (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (α T : ℝ) (hα : 0 < α) (hT : 0 < T) (hαT : α ≤ T) :
    ‖∫ x in (-T)..α, perronIntegrand y ((x:ℂ) - T*I)‖ ≤ 2 * Real.exp (α * |Real.log y|) ∧
    ‖∫ x in (-T)..α, perronIntegrand y ((x:ℂ) + T*I)‖ ≤ 2 * Real.exp (α * |Real.log y|) := by
  have hmem : ∀ x ∈ Set.uIoc (-T) α, x ≤ α := by
    intro x hx
    rcases Set.mem_uIoc.mp hx with h | h
    · exact h.2
    · linarith
  have hlen : |α - (-T)| = α + T := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
  have hexpnn : 0 ≤ Real.exp (α * |Real.log y|) := Real.exp_nonneg _
  have halg : Real.exp (α * |Real.log y|) / T * (α + T) ≤ 2 * Real.exp (α * |Real.log y|) := by
    have h1 : Real.exp (α * |Real.log y|) / T * (α + T) =
        ((α + T)/T) * Real.exp (α * |Real.log y|) := by ring
    rw [h1]
    have h2 : (α + T)/T ≤ 2 := by
      rw [div_le_iff₀ hT]
      linarith
    exact mul_le_mul_of_nonneg_right h2 hexpnn
  constructor
  · have hb1 : ∀ x ∈ Set.uIoc (-T) α, ‖perronIntegrand y ((x:ℂ) - T*I)‖ ≤
        Real.exp (α * |Real.log y|) / T := by
      intro x hx
      exact (perronIntegrand_horizontal_le_sup y hy0 hy1 T x α hT (hmem x hx)).1
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb1
    rw [hlen] at h
    exact h.trans halg
  · have hb2 : ∀ x ∈ Set.uIoc (-T) α, ‖perronIntegrand y ((x:ℂ) + T*I)‖ ≤
        Real.exp (α * |Real.log y|) / T := by
      intro x hx
      exact (perronIntegrand_horizontal_le_sup y hy0 hy1 T x α hT (hmem x hx)).2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb2
    rw [hlen] at h
    exact h.trans halg

/-- The small-regime assembly at width `T`: `T·|log y| ≤ 1` and `α ≤ T`, so
the horizontal pieces cost at most `2·y^{-α}` each by length-times-sup and the
left piece at most `2` outright — total `3·y^{-α}/π` after the `2π` division. -/
theorem perronMean_sub_one_le_small (y α T : ℝ) (hy0 : 0 < y) (hy1 : y < 1)
    (hα : 0 < α) (hT : 0 < T) (hαT : α ≤ T) :
    ‖perronMean y α T - 1‖ ≤ 3 * Real.exp (α * |Real.log y|) / Real.pi := by
  have hdef := perronMean_deformation y T α T hT hα hT
  have hbnd := perron_horizontal_integral_le_sup y hy0 hy1 α T hα hT hαT
  have hleft := perron_left_integral_le y T T hT hT
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hLneg : Real.log y < 0 := Real.log_neg hy0 hy1
  have hEpos : (0:ℝ) < Real.exp (α * |Real.log y|) := Real.exp_pos _
  have hEge : (1:ℝ) ≤ Real.exp (α * |Real.log y|) := by
    apply Real.one_le_exp
    apply mul_nonneg hα.le (abs_nonneg _)
  have hleftdecay : Real.exp (T * Real.log y) ≤ 1 := by
    have : T * Real.log y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT.le hLneg.le
    exact Real.exp_le_one_iff.mpr this
  have h1 : perronMean y α T - 1 =
      -(((∫ x in (-T)..α, perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in (-T)..α, perronIntegrand y ((x:ℂ) + T*I)))/(2*Real.pi*I)) +
        (∫ t in (-T)..T, perronIntegrand y (((-T:ℝ):ℂ) + t*I))/(2*Real.pi) := by
    rw [hdef]
    ring
  have hn1 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one]
    simp [abs_of_pos hpi]
  have hn2 : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul]
    simp [abs_of_pos hpi]
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hsub : ‖(∫ x in (-T)..α, perronIntegrand y ((x:ℂ) - T*I)) -
      (∫ x in (-T)..α, perronIntegrand y ((x:ℂ) + T*I))‖ ≤
      2 * Real.exp (α * |Real.log y|) + 2 * Real.exp (α * |Real.log y|) :=
    (norm_sub_le _ _).trans (add_le_add hbnd.1 hbnd.2)
  have hleft2 : 2 * T * Real.exp (T * Real.log y) / T ≤ 2 := by
    have hc : 2 * T * Real.exp (T * Real.log y) / T = 2 * Real.exp (T * Real.log y) := by
      field_simp
    rw [hc]
    linarith [hleftdecay]
  calc ‖perronMean y α T - 1‖
      = ‖-(((∫ x in (-T)..α, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in (-T)..α, perronIntegrand y ((x:ℂ) + T*I)))/(2*Real.pi*I)) +
          (∫ t in (-T)..T, perronIntegrand y (((-T:ℝ):ℂ) + t*I))/(2*Real.pi)‖ := by
        rw [h1]
    _ ≤ ‖-(((∫ x in (-T)..α, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in (-T)..α, perronIntegrand y ((x:ℂ) + T*I)))/(2*Real.pi*I))‖ +
          ‖(∫ t in (-T)..T, perronIntegrand y (((-T:ℝ):ℂ) + t*I))/(2*Real.pi)‖ :=
        norm_add_le _ _
    _ = ‖(∫ x in (-T)..α, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in (-T)..α, perronIntegrand y ((x:ℂ) + T*I))‖/(2*Real.pi) +
          ‖∫ t in (-T)..T, perronIntegrand y (((-T:ℝ):ℂ) + t*I)‖/(2*Real.pi) := by
        rw [norm_neg, norm_div, hn1, norm_div, hn2]
    _ ≤ (2 * Real.exp (α * |Real.log y|) + 2 * Real.exp (α * |Real.log y|))/(2*Real.pi) +
          (2 * T * Real.exp (T * Real.log y) / T)/(2*Real.pi) := by
        exact add_le_add ((div_le_div_iff_of_pos_right h2pi).mpr hsub)
          ((div_le_div_iff_of_pos_right h2pi).mpr hleft)
    _ ≤ (2 * Real.exp (α * |Real.log y|) + 2 * Real.exp (α * |Real.log y|))/(2*Real.pi) +
          2/(2*Real.pi) := by
        have hdiv2 : 2 * T * Real.exp (T * Real.log y) / T/(2*Real.pi) ≤ 2/(2*Real.pi) :=
          (div_le_div_iff_of_pos_right h2pi).mpr hleft2
        linarith
    _ = 2 * Real.exp (α * |Real.log y|)/Real.pi + 1/Real.pi := by ring
    _ ≤ 2 * Real.exp (α * |Real.log y|)/Real.pi + Real.exp (α * |Real.log y|)/Real.pi := by
        have hEpi : (1:ℝ)/Real.pi ≤ Real.exp (α * |Real.log y|)/Real.pi :=
          (div_le_div_iff_of_pos_right hpi).mpr hEge
        linarith
    _ = 3 * Real.exp (α * |Real.log y|) / Real.pi := by ring

/-- The trivial vertical mean bound, no contour needed: pointwise numerator
`exp(-α·log y)`, denominator at least `α`, length `2T`. Valid for every `y`
in every regime — the `α ≥ T` case's only input. -/
theorem perronMean_norm_le (y α T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    ‖perronMean y α T‖ ≤ T * Real.exp (-α * Real.log y) / (Real.pi * α) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hpt : ∀ t : ℝ, ‖perronIntegrand y ((α:ℂ) + t*I)‖ ≤
      Real.exp (-α * Real.log y) / α := by
    intro t
    have hre : ((α:ℂ) + t*I).re = α := by simp
    have hdenom := perron_vertical_norm_ge α t hα
    rw [perronIntegrand_norm_eq, hre]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hα hdenom
  have hab : -T ≤ T := le_trans (neg_nonpos.mpr hT.le) hT.le
  have hstep : ‖∫ t in (-T)..T, perronIntegrand y ((α:ℂ) + t*I)‖ ≤
      ∫ t in (-T)..T, Real.exp (-α * Real.log y) / α := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · filter_upwards with t _
      exact hpt t
    · exact continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_const] at hstep
  simp only [smul_eq_mul, sub_neg_eq_add] at hstep
  have hn2 : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul]
    simp [abs_of_pos hpi]
  unfold perronMean
  rw [norm_div, hn2]
  have heq : (T + T) * (Real.exp (-α * Real.log y) / α) = 2 * T * Real.exp (-α * Real.log y) / α := by
    ring
  rw [heq] at hstep
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  calc ‖∫ t in (-T)..T, perronIntegrand y ((α:ℂ) + t*I)‖/(2*Real.pi)
      ≤ (2 * T * Real.exp (-α * Real.log y) / α)/(2*Real.pi) :=
        (div_le_div_iff_of_pos_right h2pi).mpr hstep
    _ = T * Real.exp (-α * Real.log y) / (Real.pi * α) := by ring

/-- The integrand itself is differentiable off the origin — for the `y > 1`
rightward deformation, where no pole lies inside and Cauchy–Goursat applies
directly. -/
theorem differentiableAt_perronIntegrand (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (perronIntegrand y) s := by
  unfold perronIntegrand
  apply DifferentiableAt.div _ differentiableAt_id hs
  fun_prop

/-- The integrand is continuous at every nonzero point. -/
theorem continuousAt_perronIntegrand (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    ContinuousAt (perronIntegrand y) s :=
  (differentiableAt_perronIntegrand y hs).continuousAt

/-- A complex number with positive real part is nonzero — the rectangle
membership extraction's only output. -/
theorem perron_ne_zero_of_re_pos {x : ℂ} {c : ℝ} (hc : 0 < c) (hx : c ≤ x.re) : x ≠ 0 := by
  intro h0
  rw [h0] at hx
  simp at hx
  linarith

/-- The right-rectangle boundary of the integrand vanishes — direct
Cauchy–Goursat, no residue anywhere, the `y > 1` deformation's core. -/
theorem perron_boundary_integrand_right (y : ℝ) (A α T : ℝ)
    (hα : 0 < α) (hαA : α < A) (hT : 0 < T) :
    (∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) - (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)) +
      I • (∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)) -
      I • (∫ t in (-T)..T, perronIntegrand y ((α:ℂ) + t*I)) = 0 := by
  have hrect_re : ∀ x : ℂ, x ∈ Set.uIcc α A ×ℂ Set.uIcc (-T) T → α ≤ x.re := by
    intro x hx
    have hxre := (Complex.mem_reProdIm.mp hx).1
    rcases Set.mem_uIcc.mp hxre with h | h
    · exact h.1
    · linarith
  have Hc : ContinuousOn (perronIntegrand y) (Set.uIcc α A ×ℂ Set.uIcc (-T) T) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact continuousAt_perronIntegrand y (perron_ne_zero_of_re_pos hα (hrect_re x hx))
  have key := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (perronIntegrand y) ⟨α, -T⟩ ⟨A, T⟩ {0} (countable_singleton 0) Hc
    (fun x hx => differentiableAt_perronIntegrand y (by
      have h2 := hx.2
      simp only [mem_singleton_iff] at h2
      exact h2))
  have hbot : ∀ x : ℝ, (↑x + ↑(-T) * I : ℂ) = (↑x - ↑T * I) := by
    intro x; push_cast; ring
  rw [intervalIntegral.integral_congr (f := fun x => perronIntegrand y (↑x + ↑(-T) * I))
    (g := fun x => perronIntegrand y (↑x - ↑T * I)) (fun x _ => by
      show perronIntegrand y (↑x + ↑(-T) * I) = perronIntegrand y (↑x - ↑T * I)
      rw [hbot x])] at key
  simpa using key

/-- The horizontal integral bound mirrored for the right rectangle,
`y > 1`: exact exponential integration over `[α, A]`, the subtracted piece
positive — uniform in `A` at the source's `y^{-α}/(T·|log y|)` shape. -/
theorem perron_horizontal_integral_le_right (y : ℝ) (hy1 : 1 < y)
    (A α T : ℝ) (hα : 0 < α) (hT : 0 < T) (hαA : α ≤ A) :
    ‖∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)‖ ≤
      Real.exp (-α * Real.log y) / (T * |Real.log y|) ∧
    ‖∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)‖ ≤
      Real.exp (-α * Real.log y) / (T * |Real.log y|) := by
  have hy0 : 0 < y := by linarith
  have hLpos : 0 < Real.log y := Real.log_pos hy1
  have hLne : Real.log y ≠ 0 := ne_of_gt hLpos
  have hLabs : |Real.log y| = Real.log y := abs_of_pos hLpos
  rw [hLabs]
  have hpos_denom : (0:ℝ) < Real.log y := hLpos
  have hconv : (fun x => Real.exp (-x * Real.log y)) =
      (fun x => Real.exp ((-Real.log y) * x)) := by
    funext x; congr 1; ring
  have hexact : ∫ x in α..A, Real.exp (-x * Real.log y) =
      (Real.exp (-α * Real.log y) - Real.exp (-A * Real.log y)) / Real.log y := by
    rw [hconv, perron_exp_integral α A (-Real.log y) (neg_ne_zero.mpr hLne)]
    have he1 : (-Real.log y) * α = -α * Real.log y := by ring
    have he2 : (-Real.log y) * A = -A * Real.log y := by ring
    rw [he1, he2]
    field_simp
    ring
  have hsub : Real.exp (-α * Real.log y) - Real.exp (-A * Real.log y) ≤
      Real.exp (-α * Real.log y) :=
    sub_le_self _ (Real.exp_nonneg _)
  have hbound1 : ∫ x in α..A, Real.exp (-x * Real.log y) / T ≤
      Real.exp (-α * Real.log y) / (T * Real.log y) := by
    rw [intervalIntegral.integral_div, hexact, div_div, mul_comm (Real.log y) T]
    have hpos2 : (0:ℝ) < T * Real.log y := mul_pos hT hpos_denom
    exact (div_le_div_iff_of_pos_right hpos2).mpr hsub
  constructor
  · have hstep1 : ‖∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)‖ ≤
        ∫ x in α..A, Real.exp (-x * Real.log y) / T := by
      apply intervalIntegral.norm_integral_le_of_norm_le hαA
      · filter_upwards with x _
        exact (perronIntegrand_horizontal_le y T x hT).1
      · exact (((continuous_neg.mul continuous_const).rexp).div_const T).intervalIntegrable _ _
    exact hstep1.trans hbound1
  · have hstep2 : ‖∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)‖ ≤
        ∫ x in α..A, Real.exp (-x * Real.log y) / T := by
      apply intervalIntegral.norm_integral_le_of_norm_le hαA
      · filter_upwards with x _
        exact (perronIntegrand_horizontal_le y T x hT).2
      · exact (((continuous_neg.mul continuous_const).rexp).div_const T).intervalIntegrable _ _
    exact hstep2.trans hbound1

/-- The right-vertical integral bound: numerator `exp(-A·log y)` decaying for
`y > 1`, denominator at least `A`, length `2T`. -/
theorem perron_right_integral_le (y : ℝ) (A T : ℝ) (hA : 0 < A) (hT : 0 < T) :
    ‖∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)‖ ≤
      2 * T * Real.exp (-A * Real.log y) / A := by
  have hpt : ∀ t : ℝ, ‖perronIntegrand y ((A:ℂ) + t*I)‖ ≤
      Real.exp (-A * Real.log y) / A := by
    intro t
    have hre : ((A:ℂ) + t*I).re = A := by simp
    have hdenom := perron_vertical_norm_ge A t hA
    rw [perronIntegrand_norm_eq, hre]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hA hdenom
  have hab : -T ≤ T := le_trans (neg_nonpos.mpr hT.le) hT.le
  have hstep : ‖∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)‖ ≤
      ∫ t in (-T)..T, Real.exp (-A * Real.log y) / A := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · filter_upwards with t _
      exact hpt t
    · exact continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_const] at hstep
  simp only [smul_eq_mul, sub_neg_eq_add] at hstep
  have heq : (T + T) * (Real.exp (-A * Real.log y) / A) = 2 * T * Real.exp (-A * Real.log y) / A := by
    ring
  rw [heq] at hstep
  exact hstep


/-- The rightward deformation equation, exact for every width: the vertical
mean is the right-side correction minus the horizontal correction — no
residue, since none lies inside. The `y > 1` rearrangement. -/
theorem perronMean_right_deformation (y : ℝ) (A α T : ℝ)
    (hα : 0 < α) (hαA : α < A) (hT : 0 < T) :
    perronMean y α T = ((∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)) -
      I * ((∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I))))/(2*Real.pi) := by
  have hcg := perron_boundary_integrand_right y A α T hα hαA hT
  simp only [smul_eq_mul] at hcg
  unfold perronMean
  set B := (∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) with hB
  set Tp := (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)) with hTp
  set VA := (∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)) with hVA
  set Va := (∫ t in (-T)..T, perronIntegrand y ((α:ℂ) + t*I)) with hVa
  have key : Va = VA - I*(B - Tp) := by
    have hmul : I * (VA - I*(B - Tp)) = I * Va := by
      have hII : I*I = -1 := I_mul_I
      calc I * (VA - I*(B - Tp)) = I*VA - I*I*(B - Tp) := by ring
        _ = I*VA + (B - Tp) := by rw [hII]; ring
        _ = I * Va := by linear_combination hcg
    exact mul_left_cancel₀ Complex.I_ne_zero hmul.symm
  rw [key]

/-- The width-`A` estimate for `y > 1`: the rightward deformation triangle
with horizontal and right-side bounds inserted — exact at every width. -/
theorem perronMean_norm_le_width_right (y α T A : ℝ) (hy1 : 1 < y)
    (hα : 0 < α) (hT : 0 < T) (hαA : α < A) :
    ‖perronMean y α T‖ ≤ Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) +
      T * Real.exp (-A * Real.log y) / (Real.pi * A) := by
  have hdef := perronMean_right_deformation y A α T hα hαA hT
  have hbnd := perron_horizontal_integral_le_right y hy1 A α T hα hT hαA.le
  have hright := perron_right_integral_le y A T (by linarith) hT
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hn2 : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul]
    simp [abs_of_pos hpi]
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  rw [hdef, norm_div, hn2]
  have hsub : ‖(∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)) -
      I * ((∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)))‖ ≤
      2 * T * Real.exp (-A * Real.log y) / A +
        (Real.exp (-α * Real.log y) / (T * |Real.log y|) +
          Real.exp (-α * Real.log y) / (T * |Real.log y|)) := by
    have h1 : ‖(∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)) -
        I * ((∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)))‖ ≤
        ‖∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)‖ +
          ‖I * ((∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
            (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)))‖ :=
      norm_sub_le _ _
    have h2 : ‖I * ((∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)))‖ =
        ‖(∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I))‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have h3 : ‖(∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I))‖ ≤
        Real.exp (-α * Real.log y) / (T * |Real.log y|) +
          Real.exp (-α * Real.log y) / (T * |Real.log y|) :=
      (norm_sub_le _ _).trans (add_le_add hbnd.1 hbnd.2)
    rw [h2] at h1
    exact h1.trans (add_le_add hright h3)
  calc ‖(∫ t in (-T)..T, perronIntegrand y ((A:ℂ) + t*I)) -
        I * ((∫ x in α..A, perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in α..A, perronIntegrand y ((x:ℂ) + T*I)))‖/(2*Real.pi)
      ≤ (2 * T * Real.exp (-A * Real.log y) / A +
          (Real.exp (-α * Real.log y) / (T * |Real.log y|) +
            Real.exp (-α * Real.log y) / (T * |Real.log y|)))/(2*Real.pi) :=
        (div_le_div_iff_of_pos_right h2pi).mpr hsub
    _ = Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) +
          T * Real.exp (-A * Real.log y) / (Real.pi * A) := by ring

/-- The width elimination for `y > 1`: `exp(-A·log y) → 0` since `log y > 0`,
so the width-`A` estimate degenerates to the width-free bound — the `y > 1`
mirror of the main limit argument. -/
theorem perronMean_norm_le_right (y α T : ℝ) (hy1 : 1 < y)
    (hα : 0 < α) (hT : 0 < T) :
    ‖perronMean y α T‖ ≤ Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) := by
  have hLpos : 0 < Real.log y := Real.log_pos hy1
  have hAL : Filter.Tendsto (fun A : ℝ => A * Real.log y) Filter.atTop Filter.atTop :=
    (tendsto_mul_const_atTop_of_pos hLpos).mpr tendsto_id
  have hALbot : Filter.Tendsto (fun A : ℝ => -(A * Real.log y)) Filter.atTop Filter.atBot :=
    (tendsto_neg_atBot_iff).mpr hAL
  have hexp0 : Filter.Tendsto (fun A : ℝ => Real.exp (-A * Real.log y)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun A : ℝ => Real.exp (-(A * Real.log y))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hALbot
    have heq : (fun A : ℝ => Real.exp (-(A * Real.log y))) = fun A => Real.exp (-A * Real.log y) := by
      funext A; congr 1; ring
    rw [heq] at h1
    exact h1
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have le_of_eps : ∀ x c : ℝ, (∀ ε, 0 < ε → x ≤ c + ε) → x ≤ c := by
    intro x c h
    by_contra hlt
    push_neg at hlt
    have h2 := h ((x - c)/2) (by linarith)
    linarith
  apply le_of_eps
  intro ε hε
  have hcp : (0:ℝ) < ε * Real.pi / T := by positivity
  have hev : ∀ᶠ A in Filter.atTop, Real.exp (-A * Real.log y) < ε * Real.pi / T :=
    hexp0.eventually (Iio_mem_nhds hcp)
  obtain ⟨A, ⟨⟨hA1, hAα⟩, hAeps⟩⟩ := (((Filter.eventually_ge_atTop 1).and
    (Filter.eventually_gt_atTop α)).and hev).exists
  have hA0 : (0:ℝ) < A := by linarith
  have key := perronMean_norm_le_width_right y α T A hy1 hα hT hAα
  have hcorr : T * Real.exp (-A * Real.log y) / (Real.pi * A) ≤ T * Real.exp (-A * Real.log y) / Real.pi := by
    have hnum : (0:ℝ) ≤ T * Real.exp (-A * Real.log y) := by positivity
    have hle : Real.pi ≤ Real.pi * A := by
      have h3 := mul_le_mul_of_nonneg_left hA1 hpi.le
      rw [mul_one] at h3
      exact h3
    exact div_le_div_of_nonneg_left hnum hpi hle
  have hfinal : T * Real.exp (-A * Real.log y) / Real.pi < ε := by
    rw [div_lt_iff₀ hpi]
    calc T * Real.exp (-A * Real.log y) < T * (ε * Real.pi / T) :=
          mul_lt_mul_of_pos_left hAeps hT
      _ = ε * Real.pi := by field_simp
  have htotal : T * Real.exp (-A * Real.log y) / (Real.pi * A) < ε := hcorr.trans_lt hfinal
  linarith


/-- The right-edge pointwise sup-bound for the small `y > 1` regime: at real
part `α+T` the numerator decays below `exp(-α·log y)` (since `log y > 0`) and
the denominator is at least `T` — a length-times-sup input, nothing integrated. -/
theorem perronIntegrand_right_edge_le_sup (y : ℝ) (hy1 : 1 < y) (α T t : ℝ)
    (hα : 0 < α) (hT : 0 < T) :
    ‖perronIntegrand y (((α+T : ℝ) : ℂ) + t*I)‖ ≤ Real.exp (-α * Real.log y) / T := by
  have hLpos : 0 < Real.log y := Real.log_pos hy1
  have hAT : (0:ℝ) < α + T := by positivity
  have hre : (((α+T : ℝ) : ℂ) + t*I).re = α + T := by simp
  have hdenom : T ≤ ‖(((α+T : ℝ) : ℂ) + t*I)‖ :=
    le_trans (by linarith) (perron_vertical_norm_ge (α+T) t hAT)
  rw [perronIntegrand_norm_eq, hre]
  have hnum : Real.exp (-(α+T) * Real.log y) ≤ Real.exp (-α * Real.log y) := by
    apply Real.exp_le_exp.mpr
    have h2 : α * Real.log y ≤ (α+T) * Real.log y :=
      mul_le_mul_of_nonneg_right (by linarith) hLpos.le
    linarith
  have hnormpos : (0:ℝ) < ‖(((α+T : ℝ) : ℂ) + t*I)‖ := lt_of_lt_of_le hT hdenom
  calc Real.exp (-(α+T) * Real.log y) / ‖(((α+T : ℝ) : ℂ) + t*I)‖
      ≤ Real.exp (-α * Real.log y) / ‖(((α+T : ℝ) : ℂ) + t*I)‖ :=
        (div_le_div_iff_of_pos_right hnormpos).mpr hnum
    _ ≤ Real.exp (-α * Real.log y) / T :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) hT hdenom

/-- The horizontal pointwise sup-bound for the small `y > 1` regime: for
`α ≤ x` the exponent `-x·log y` is at most `-α·log y` since `log y > 0`. -/
theorem perronIntegrand_horizontal_le_sup_right (y : ℝ) (hy1 : 1 < y)
    (T x α : ℝ) (hT : 0 < T) (hx : α ≤ x) :
    ‖perronIntegrand y ((x:ℂ) - T*I)‖ ≤ Real.exp (-α * Real.log y) / T ∧
    ‖perronIntegrand y ((x:ℂ) + T*I)‖ ≤ Real.exp (-α * Real.log y) / T := by
  have hLpos : 0 < Real.log y := Real.log_pos hy1
  have hb := perronIntegrand_horizontal_le y T x hT
  have hexp_le : Real.exp (-x * Real.log y) ≤ Real.exp (-α * Real.log y) := by
    apply Real.exp_le_exp.mpr
    have h2 : α * Real.log y ≤ x * Real.log y :=
      mul_le_mul_of_nonneg_right hx hLpos.le
    linarith
  constructor
  · exact hb.1.trans ((div_le_div_iff_of_pos_right hT).mpr hexp_le)
  · exact hb.2.trans ((div_le_div_iff_of_pos_right hT).mpr hexp_le)

/-- The small-regime horizontal integral bound on `[α, α+T]` for `y > 1`:
length `T` times sup `y^{-α}/T` — no integration, exactly as in the `y < 1`
small regime. -/
theorem perron_horizontal_integral_le_sup_right (y : ℝ) (hy1 : 1 < y)
    (α T : ℝ) (hT : 0 < T) :
    ‖∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)‖ ≤ Real.exp (-α * Real.log y) ∧
    ‖∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I)‖ ≤ Real.exp (-α * Real.log y) := by
  have hmem : ∀ x ∈ Set.uIoc α (α+T), α ≤ x := by
    intro x hx
    rcases Set.mem_uIoc.mp hx with h | h
    · exact h.1.le
    · linarith
  have hlen : |(α+T) - α| = T := by
    rw [add_sub_cancel_left, abs_of_pos hT]
  have hT0 : T ≠ 0 := hT.ne'
  have halg : Real.exp (-α * Real.log y) / T * T = Real.exp (-α * Real.log y) := by
    field_simp
  constructor
  · have hb1 : ∀ x ∈ Set.uIoc α (α+T), ‖perronIntegrand y ((x:ℂ) - T*I)‖ ≤
        Real.exp (-α * Real.log y) / T := by
      intro x hx
      exact (perronIntegrand_horizontal_le_sup_right y hy1 T x α hT (hmem x hx)).1
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb1
    rw [hlen] at h
    rw [halg] at h
    exact h
  · have hb2 : ∀ x ∈ Set.uIoc α (α+T), ‖perronIntegrand y ((x:ℂ) + T*I)‖ ≤
        Real.exp (-α * Real.log y) / T := by
      intro x hx
      exact (perronIntegrand_horizontal_le_sup_right y hy1 T x α hT (hmem x hx)).2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb2
    rw [hlen] at h
    rw [halg] at h
    exact h

/-- The right-edge integral bound at width `α+T` for the small `y > 1` regime:
length `2T` times sup `y^{-α}/T`, giving `2·y^{-α}` outright. -/
theorem perron_right_integral_le_sup_small (y : ℝ) (hy1 : 1 < y) (α T : ℝ)
    (hα : 0 < α) (hT : 0 < T) :
    ‖∫ t in (-T)..T, perronIntegrand y (((α+T : ℝ) : ℂ) + t*I)‖ ≤
      2 * Real.exp (-α * Real.log y) := by
  have hb : ∀ t ∈ Set.uIoc (-T) T, ‖perronIntegrand y (((α+T : ℝ) : ℂ) + t*I)‖ ≤
      Real.exp (-α * Real.log y) / T := by
    intro t _
    exact perronIntegrand_right_edge_le_sup y hy1 α T t hα hT
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |T - (-T)| = 2 * T := by
    have h2 : T - (-T) = 2 * T := by ring
    rw [h2]
    exact abs_of_pos (by linarith)
  rw [hlen] at h
  have hT0 : T ≠ 0 := hT.ne'
  have halg : Real.exp (-α * Real.log y) / T * (2 * T) = 2 * Real.exp (-α * Real.log y) := by
    field_simp
  rw [halg] at h
  exact h

/-- The small-regime assembly for `y > 1`: the right rectangle of width `T`
carries no residue, the right edge costs at most `2·y^{-α}` and the two
horizontal edges at most `y^{-α}` each, all by length times sup — total
`2·y^{-α}/π` after the `2π` division. -/
theorem perronMean_norm_le_right_small (y α T : ℝ) (hy1 : 1 < y)
    (hα : 0 < α) (hT : 0 < T) (_hαT : α ≤ T) :
    ‖perronMean y α T‖ ≤ 2 * Real.exp (-α * Real.log y) / Real.pi := by
  have hdef := perronMean_right_deformation y (α+T) α T hα (by linarith) hT
  have hbnd := perron_horizontal_integral_le_sup_right y hy1 α T hT
  have hright := perron_right_integral_le_sup_small y hy1 α T hα hT
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hn2 : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul]
    simp [abs_of_pos hpi]
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  rw [hdef, norm_div, hn2]
  have hsub : ‖(∫ t in (-T)..T, perronIntegrand y (((α+T : ℝ) : ℂ) + t*I)) -
      I * ((∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I)))‖ ≤
      2 * Real.exp (-α * Real.log y) +
        (Real.exp (-α * Real.log y) + Real.exp (-α * Real.log y)) := by
    have h1 : ‖(∫ t in (-T)..T, perronIntegrand y (((α+T : ℝ) : ℂ) + t*I)) -
        I * ((∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I)))‖ ≤
        ‖∫ t in (-T)..T, perronIntegrand y (((α+T : ℝ) : ℂ) + t*I)‖ +
          ‖I * ((∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)) -
            (∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I)))‖ :=
      norm_sub_le _ _
    have h2 : ‖I * ((∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I)))‖ =
        ‖(∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I))‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have h3 : ‖(∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)) -
        (∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I))‖ ≤
        Real.exp (-α * Real.log y) + Real.exp (-α * Real.log y) :=
      (norm_sub_le _ _).trans (add_le_add hbnd.1 hbnd.2)
    rw [h2] at h1
    exact h1.trans (add_le_add hright h3)
  calc ‖(∫ t in (-T)..T, perronIntegrand y (((α+T : ℝ) : ℂ) + t*I)) -
        I * ((∫ x in α..(α+T), perronIntegrand y ((x:ℂ) - T*I)) -
          (∫ x in α..(α+T), perronIntegrand y ((x:ℂ) + T*I)))‖/(2*Real.pi)
      ≤ (2 * Real.exp (-α * Real.log y) +
          (Real.exp (-α * Real.log y) + Real.exp (-α * Real.log y)))/(2*Real.pi) :=
        (div_le_div_iff_of_pos_right h2pi).mpr hsub
    _ = 2 * Real.exp (-α * Real.log y) / Real.pi := by ring

/-- The uniform scaling step shared by every leaf of the assembled case split:
a bound of shape `c·E/m` with `c ≤ 2` is a bound by `2·E/m`. -/
theorem perron_scale_bound {x E m : ℝ} (hE : 0 ≤ E) (hm : 0 < m)
    (c : ℝ) (hc : c ≤ 2) (h : x ≤ c * E / m) : x ≤ 2 * E / m := by
  apply h.trans
  apply (div_le_div_iff_of_pos_right hm).mpr
  exact mul_le_mul_of_nonneg_right hc hE

/-- The trivial-regime ratio bound: with `T ≤ α` the no-contour estimate
`T·y^{-α}/(π·α)` improves to `y^{-α}/π`. -/
theorem perron_trivial_ratio (y α T : ℝ) (hα : 0 < α) (hTα : T ≤ α) :
    T * Real.exp (-α * Real.log y) / (Real.pi * α) ≤
      Real.exp (-α * Real.log y) / Real.pi := by
  have hTdiv : T/α ≤ 1 := by
    rw [div_le_one hα]
    exact hTα
  have hα0 : α ≠ 0 := hα.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hid : T * Real.exp (-α * Real.log y) / (Real.pi * α) =
      (T/α) * (Real.exp (-α * Real.log y) / Real.pi) := by
    field_simp
  rw [hid]
  have hEπnn : 0 ≤ Real.exp (-α * Real.log y) / Real.pi := by positivity
  calc (T/α) * (Real.exp (-α * Real.log y) / Real.pi)
      ≤ 1 * (Real.exp (-α * Real.log y) / Real.pi) :=
        mul_le_mul_of_nonneg_right hTdiv hEπnn
    _ = Real.exp (-α * Real.log y) / Real.pi := one_mul _

/-- **Lemma 7.1 of Koukoulopoulos, assembled**: the truncated Perron integral
at height `T ≥ 1` approximates the indicator of `y < 1` with error
`2·y^{-α}/max{1, T·|log y|}` — the uniform explicit constant `2` collected
over the six regime leaves, each of which is one machine-checked estimation
lemma plus monotone division. The `y = 1` case is `perronMean_one_sub_half`. -/
theorem perron_lemma (y α T : ℝ) (hy0 : 0 < y) (hyne : y ≠ 1)
    (hα : 0 < α) (hT : 1 ≤ T) :
    ‖perronMean y α T - (if y < 1 then 1 else 0)‖
      ≤ 2 * Real.exp (-α * Real.log y) / max 1 (T * |Real.log y|) := by
  have hT0 : (0:ℝ) < T := lt_of_lt_of_le one_pos hT
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hEnn : 0 ≤ Real.exp (-α * Real.log y) := Real.exp_nonneg _
  have hc2 : (1:ℝ)/Real.pi ≤ 2 := by
    rw [div_le_iff₀ hpi]
    linarith [Real.pi_gt_three]
  rcases lt_or_gt_of_ne hyne with hy1 | hy1
  · rw [ite_eq_left hy1]
    have hLneg : Real.log y < 0 := Real.log_neg hy0 hy1
    have hLabs : |Real.log y| = -Real.log y := abs_of_neg hLneg
    have hLapos : (0:ℝ) < |Real.log y| := abs_pos.mpr (ne_of_lt hLneg)
    have hmpos : (0:ℝ) < T * |Real.log y| := mul_pos hT0 hLapos
    have hErw : Real.exp (α * |Real.log y|) = Real.exp (-α * Real.log y) := by
      congr 1
      rw [hLabs]
      ring
    have hEge1 : (1:ℝ) ≤ Real.exp (-α * Real.log y) := by
      apply Real.one_le_exp
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hLneg.le
    by_cases hm1 : 1 ≤ T * |Real.log y|
    · rw [max_eq_right hm1]
      have key : ‖perronMean y α T - 1‖ ≤
          (1/Real.pi) * Real.exp (-α * Real.log y) / (T * |Real.log y|) := by
        have hmain := perronMean_sub_one_le y α T hy0 hy1 hα hT0
        have hshape : Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) =
            (1/Real.pi) * Real.exp (-α * Real.log y) / (T * |Real.log y|) := by ring
        rw [hshape] at hmain
        exact hmain
      exact perron_scale_bound hEnn hmpos _ hc2 key
    · rw [max_eq_left (lt_of_not_ge hm1).le]
      by_cases hαT : α ≤ T
      · have key : ‖perronMean y α T - 1‖ ≤
            (3/Real.pi) * Real.exp (-α * Real.log y) / 1 := by
          have hsmall := perronMean_sub_one_le_small y α T hy0 hy1 hα hT0 hαT
          rw [hErw] at hsmall
          have hshape : 3 * Real.exp (-α * Real.log y) / Real.pi =
              (3/Real.pi) * Real.exp (-α * Real.log y) / 1 := by ring
          rw [hshape] at hsmall
          exact hsmall
        have hc3 : (3:ℝ)/Real.pi ≤ 2 := by
          rw [div_le_iff₀ hpi]
          linarith [Real.pi_gt_three]
        exact perron_scale_bound hEnn one_pos _ hc3 key
      · have htriv := perronMean_norm_le y α T hα hT0
        have hαgt : T < α := lt_of_not_ge hαT
        have hstep1 := perron_trivial_ratio y α T hα hαgt.le
        have htri : ‖perronMean y α T - 1‖ ≤ ‖perronMean y α T‖ + 1 := by
          have h := norm_sub_le (perronMean y α T) (1:ℂ)
          rw [norm_one] at h
          exact h
        have key : ‖perronMean y α T - 1‖ ≤
            (1/Real.pi + 1) * Real.exp (-α * Real.log y) / 1 := by
          calc ‖perronMean y α T - 1‖
              ≤ ‖perronMean y α T‖ + 1 := htri
            _ ≤ Real.exp (-α * Real.log y) / Real.pi + 1 :=
                add_le_add (htriv.trans hstep1) le_rfl
            _ ≤ Real.exp (-α * Real.log y) / Real.pi + Real.exp (-α * Real.log y) :=
                add_le_add le_rfl hEge1
            _ = (1/Real.pi + 1) * Real.exp (-α * Real.log y) / 1 := by ring
        have hc4 : (1:ℝ)/Real.pi + 1 ≤ 2 := by
          have h1p : (1:ℝ)/Real.pi ≤ 1 := by
            rw [div_le_iff₀ hpi]
            linarith [Real.pi_gt_three]
          linarith
        exact perron_scale_bound hEnn one_pos _ hc4 key
  · rw [ite_eq_right (not_lt.mpr hy1.le), sub_zero]
    have hLpos : 0 < Real.log y := Real.log_pos hy1
    have hLapos : (0:ℝ) < |Real.log y| := abs_pos.mpr (ne_of_gt hLpos)
    have hmpos : (0:ℝ) < T * |Real.log y| := mul_pos hT0 hLapos
    by_cases hm1 : 1 ≤ T * |Real.log y|
    · rw [max_eq_right hm1]
      have key : ‖perronMean y α T‖ ≤
          (1/Real.pi) * Real.exp (-α * Real.log y) / (T * |Real.log y|) := by
        have hmain := perronMean_norm_le_right y α T hy1 hα hT0
        have hshape : Real.exp (-α * Real.log y) / (Real.pi * T * |Real.log y|) =
            (1/Real.pi) * Real.exp (-α * Real.log y) / (T * |Real.log y|) := by ring
        rw [hshape] at hmain
        exact hmain
      exact perron_scale_bound hEnn hmpos _ hc2 key
    · rw [max_eq_left (lt_of_not_ge hm1).le]
      by_cases hαT : α ≤ T
      · have key : ‖perronMean y α T‖ ≤
            (2/Real.pi) * Real.exp (-α * Real.log y) / 1 := by
          have hsmall := perronMean_norm_le_right_small y α T hy1 hα hT0 hαT
          have hshape : 2 * Real.exp (-α * Real.log y) / Real.pi =
              (2/Real.pi) * Real.exp (-α * Real.log y) / 1 := by ring
          rw [hshape] at hsmall
          exact hsmall
        have hc5 : (2:ℝ)/Real.pi ≤ 2 := by
          rw [div_le_iff₀ hpi]
          linarith [Real.pi_gt_three]
        exact perron_scale_bound hEnn one_pos _ hc5 key
      · have htriv := perronMean_norm_le y α T hα hT0
        have hαgt : T < α := lt_of_not_ge hαT
        have hstep1 := perron_trivial_ratio y α T hα hαgt.le
        have hcomb := htriv.trans hstep1
        have hshape : Real.exp (-α * Real.log y) / Real.pi =
            (1/Real.pi) * Real.exp (-α * Real.log y) / 1 := by ring
        rw [hshape] at hcomb
        exact perron_scale_bound hEnn one_pos _ hc2 hcomb

end

end PsiQ2
