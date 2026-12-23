import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Brief 73: Chen's constant comparison at `ε = 1/1000`, rigorously

[MS2017] (Matomäki–Shao, arXiv:1512.03213v2, Appendix A, pp. 30–33) reduce the
positivity of Chen's weighted sum to the positivity of one explicit combination of
values of the linear-sieve functions `F` and `f`. Normalised by `2e^γ`, on the
ranges used, those functions have the closed forms

* `F₀(s) = 1/s` on `[1, 3]`, `F₀(s) = (1 + I(s))/s` on `[3, 5]`, where
  `I(s) = ∫_2^{s−1} log(u − 1)/u du`;
* `f₀(s) = log(s − 1)/s` on `[2, 4]`, `f₀(s) = (log(s − 1) + ∫_3^{s−1} I(t)/t dt)/s`
  on `[4, 6]`.

The quantity is

`M(ε) = f₀(5 − 10ε) − ½∫_{1/10}^{1/3−ε} F₀(5 − 10ε − 10t) dt/t − (3/5)F₀(3 − 6ε)(½δ₁(ε) + δ₂(ε))`,

with `δ₁`, `δ₂` the densities (6.3) of [MS2017] (p. 16). §30.1 of
`docs/sg_character_large_sieve.md` records the extraction: the paper prints the final
inequality at `ε = 0`, and combining its printed bounds at `ε > 0` gives exactly
`M(ε)`, with coefficient 1 on `δ₂`.

This file proves `1/100 ⩽ M(1/1000)` (`chenMargin_ge`). It is **unconditional**: an
inequality about explicit real functions. **By itself it does not make Chen's weighted
sum positive**; that still needs the linear sieve (which supplies the sieve-output
estimates with these constants) and the switched-sums distribution. The closed forms
are checked against the delay-differential system of [MS2017] Lemma A.1 (WS3). The
positivity of Chen's constant is classical ([MS2017] cites Halberstam–Richert,
ch. 11); nothing here is new.

The definitions use `max` so that one formula covers every range: `max s 3` makes
`F₀(s) = 1/s` for `s ⩽ 3`, because `I(3) = 0`; `max s 2` and `max s 4` do the same
for `f₀`. The piecewise forms are proved as lemmas.
-/

namespace PsiQ2.ChenMargin

open Real intervalIntegral MeasureTheory Set

/-! ### Definitions -/

/-- `I(s) = ∫_2^{s−1} log(u − 1)/u du`. -/
noncomputable def sieveI (s : ℝ) : ℝ := ∫ u in (2 : ℝ)..(s - 1), Real.log (u - 1) / u

/-- The normalised upper linear-sieve function `F₀ = F/(2e^γ)` on `[1, 5]`:
`1/s` for `s ⩽ 3` and `(1 + I(s))/s` for `s ⩾ 3`. -/
noncomputable def sieveF0 (s : ℝ) : ℝ := (1 + sieveI (max s 3)) / s

/-- The normalised lower linear-sieve function `f₀ = f/(2e^γ)` on `[1, 6]`: `0` for
`s ⩽ 2`, `log(s − 1)/s` on `[2, 4]`, and `(log(s − 1) + ∫_3^{s−1} I(t)/t dt)/s` for
`s ⩾ 4`. -/
noncomputable def sieveSmallF0 (s : ℝ) : ℝ :=
  (Real.log (max s 2 - 1) + ∫ t in (3 : ℝ)..(max s 4 - 1), sieveI t / t) / s

/-- The density `δ(B₁)` of [MS2017] (6.3). -/
noncomputable def chenDelta1 (ε : ℝ) : ℝ :=
  ∫ a₁ in (1 / 10 : ℝ)..(1 / 3 - ε),
    ∫ a₂ in (1 / 3 - ε)..((1 - a₁) / 2), 1 / (a₁ * a₂ * (1 - a₁ - a₂))

/-- The density `δ(B₂)` of [MS2017] (6.3). -/
noncomputable def chenDelta2 (ε : ℝ) : ℝ :=
  ∫ a₁ in (1 / 3 - ε)..(1 / 3 : ℝ), ∫ a₂ in a₁..((1 - a₁) / 2), 1 / (a₁ * a₂ * (1 - a₁ - a₂))

/-- **Chen's constant comparison** `M(ε)`, normalised by `2e^γ`. -/
noncomputable def chenMargin (ε : ℝ) : ℝ :=
  sieveSmallF0 (5 - 10 * ε)
    - 1 / 2 * ∫ t in (1 / 10 : ℝ)..(1 / 3 - ε), sieveF0 (5 - 10 * ε - 10 * t) / t
    - 3 / 5 * sieveF0 (3 - 6 * ε) * (1 / 2 * chenDelta1 ε + chenDelta2 ε)

/-! ### The auxiliary primitive `Iu` -/

/-- `φ(u) = log(u − 1)/u`. -/
noncomputable def phiI (u : ℝ) : ℝ := Real.log (u - 1) / u

/-- `φ` frozen below 2: `φ(max u 2)`. It is continuous everywhere and vanishes for
`u ⩽ 2`. -/
noncomputable def phiC (u : ℝ) : ℝ := phiI (max u 2)

/-- `Iu v = ∫_2^v φ(max u 2) du`, so that `I(s) = Iu (s − 1)` for `s ⩾ 3`. -/
noncomputable def Iu (v : ℝ) : ℝ := ∫ u in (2 : ℝ)..v, phiC u

theorem phiI_continuousOn : ContinuousOn phiI (Ici 2) := by
  unfold phiI
  refine ContinuousOn.div ?_ continuousOn_id ?_
  · refine ContinuousOn.log (continuousOn_id.sub continuousOn_const) ?_
    intro u hu
    have : (2 : ℝ) ≤ u := hu
    linarith
  · intro u hu
    have : (2 : ℝ) ≤ u := hu
    show u ≠ 0
    linarith

theorem phiC_continuous : Continuous phiC :=
  phiI_continuousOn.comp_continuous (continuous_id.max continuous_const)
    (fun u => le_max_right u 2)

theorem phiI_nonneg {u : ℝ} (hu : 2 ≤ u) : 0 ≤ phiI u :=
  div_nonneg (Real.log_nonneg (by linarith)) (by linarith)

theorem phiC_nonneg (u : ℝ) : 0 ≤ phiC u := phiI_nonneg (le_max_right u 2)

theorem phiC_of_le {u : ℝ} (hu : u ≤ 2) : phiC u = 0 := by
  unfold phiC phiI
  rw [max_eq_right hu]; norm_num

theorem phiC_of_ge {u : ℝ} (hu : 2 ≤ u) : phiC u = phiI u := by
  unfold phiC; rw [max_eq_left hu]

theorem Iu_hasDerivAt (v : ℝ) : HasDerivAt Iu (phiC v) v :=
  (phiC_continuous.integral_hasStrictDerivAt 2 v).hasDerivAt

theorem Iu_differentiable : Differentiable ℝ Iu := fun v => (Iu_hasDerivAt v).differentiableAt

theorem Iu_continuous : Continuous Iu := Iu_differentiable.continuous

theorem Iu_monotone : Monotone Iu :=
  monotone_of_deriv_nonneg Iu_differentiable fun v => by
    rw [(Iu_hasDerivAt v).deriv]; exact phiC_nonneg v

theorem Iu_two : Iu 2 = 0 := by simp [Iu]

theorem Iu_of_le {v : ℝ} (hv : v ≤ 2) : Iu v = 0 := by
  unfold Iu
  rw [integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => by
    rw [uIcc_of_ge hv] at hu
    exact phiC_of_le hu.2)]
  simp

theorem Iu_nonneg_of_ge {v : ℝ} (hv : 2 ≤ v) : 0 ≤ Iu v := Iu_two ▸ Iu_monotone hv

theorem Iu_nonneg (v : ℝ) : 0 ≤ Iu v := by
  rcases le_total v 2 with h | h
  · rw [Iu_of_le h]
  · exact Iu_nonneg_of_ge h

/-- `I(s) = Iu (s − 1)` for `s ⩾ 3`. -/
theorem sieveI_eq {s : ℝ} (hs : 3 ≤ s) : sieveI s = Iu (s - 1) := by
  unfold sieveI Iu
  refine integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith)] at hu
  simp only [phiC_of_ge hu.1, phiI]

theorem sieveI_three : sieveI 3 = 0 := by
  rw [sieveI_eq le_rfl]; norm_num [Iu_two]

theorem sieveI_nonneg {s : ℝ} (hs : 3 ≤ s) : 0 ≤ sieveI s := by
  rw [sieveI_eq hs]; exact Iu_nonneg _

/-- `F₀` through `Iu`, valid for every `s`. -/
theorem sieveF0_eq (s : ℝ) : sieveF0 s = (1 + Iu (max s 3 - 1)) / s := by
  unfold sieveF0; rw [sieveI_eq (le_max_right s 3)]

/-! ### The piecewise forms -/

/-- `F₀(s) = 1/s` for `s ⩽ 3`. -/
theorem sieveF0_of_le {s : ℝ} (hs : s ≤ 3) : sieveF0 s = 1 / s := by
  unfold sieveF0; rw [max_eq_right hs, sieveI_three, add_zero]

/-- `F₀(s) = (1 + I(s))/s` for `s ⩾ 3`. -/
theorem sieveF0_of_ge {s : ℝ} (hs : 3 ≤ s) : sieveF0 s = (1 + sieveI s) / s := by
  unfold sieveF0; rw [max_eq_left hs]

/-- `f₀(s) = 0` for `s ⩽ 2`. -/
theorem sieveSmallF0_of_le_two {s : ℝ} (hs : s ≤ 2) : sieveSmallF0 s = 0 := by
  unfold sieveSmallF0
  rw [max_eq_right hs, max_eq_right (by linarith : s ≤ 4)]
  norm_num

/-- `f₀(s) = log(s − 1)/s` on `[2, 4]`. -/
theorem sieveSmallF0_of_mem {s : ℝ} (h2 : 2 ≤ s) (h4 : s ≤ 4) :
    sieveSmallF0 s = Real.log (s - 1) / s := by
  unfold sieveSmallF0
  rw [max_eq_left h2, max_eq_right h4]
  norm_num

/-- `f₀(s) = (log(s − 1) + ∫_3^{s−1} I(t)/t dt)/s` for `s ⩾ 4`. -/
theorem sieveSmallF0_of_ge {s : ℝ} (h4 : 4 ≤ s) :
    sieveSmallF0 s = (Real.log (s - 1) + ∫ t in (3 : ℝ)..(s - 1), sieveI t / t) / s := by
  unfold sieveSmallF0
  rw [max_eq_left (by linarith : 2 ≤ s), max_eq_left h4]

/-! ### The single-integral reductions of `δ₁` and `δ₂` -/

/-- The inner integral: for `0 < α < 1` and `0 < lo ⩽ hi` with `2 hi ⩽ 1 − α`,
`∫_lo^hi dx/(αx(1 − α − x)) = (log(hi/(1−α−hi)) − log(lo/(1−α−lo)))/(α(1 − α))`. -/
theorem inner_integral_eq (α lo hi : ℝ) (hα : 0 < α) (hα1 : α < 1) (hlo : 0 < lo)
    (hlh : lo ≤ hi) (hhi : 2 * hi ≤ 1 - α) :
    ∫ x in lo..hi, 1 / (α * x * (1 - α - x)) =
      (Real.log (hi / (1 - α - hi)) - Real.log (lo / (1 - α - lo))) / (α * (1 - α)) := by
  have hc : 0 < 1 - α := by linarith
  have key : ∀ x ∈ uIcc lo hi, 0 < x ∧ 0 < 1 - α - x := by
    intro x hx
    rw [uIcc_of_le hlh] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => Real.log (x / (1 - α - x)) / (α * (1 - α)))]
  · ring
  · intro x hx
    obtain ⟨hx0, hx1⟩ := key x hx
    have h1 : HasDerivAt (fun x => x / (1 - α - x))
        ((1 * (1 - α - x) - x * (-1)) / (1 - α - x) ^ 2) x := by
      have := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub (1 - α)) hx1.ne'
      convert this using 1
    have h2 := (h1.log (div_pos hx0 hx1).ne').div_const (α * (1 - α))
    convert h2 using 1
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    obtain ⟨hx0, hx1⟩ := key x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hx2 : α * x * (1 - α - x) ≠ 0 := by positivity
    refine continuousAt_const.div ?_ hx2
    exact (continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub continuousAt_id)

/-- **`δ₁` as a single integral**:
`δ₁(ε) = ∫_{1/10}^{1/3−ε} log((2/3 + ε − α)/(1/3 − ε))/(α(1 − α)) dα` for
`0 ⩽ ε ⩽ 7/30`. -/
theorem chenDelta1_eq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 7 / 30) :
    chenDelta1 ε = ∫ α in (1 / 10 : ℝ)..(1 / 3 - ε),
      Real.log ((2 / 3 + ε - α) / (1 / 3 - ε)) / (α * (1 - α)) := by
  unfold chenDelta1
  refine integral_congr fun α hα => ?_
  rw [uIcc_of_le (by linarith)] at hα
  obtain ⟨hα1, hα2⟩ := hα
  rw [inner_integral_eq α (1 / 3 - ε) ((1 - α) / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)]
  have hc : 1 - α ≠ 0 := by linarith
  have e1 : (1 - α) / 2 / (1 - α - (1 - α) / 2) = 1 := by
    rw [show 1 - α - (1 - α) / 2 = (1 - α) / 2 by ring]
    exact div_self (by positivity)
  have hp : 0 < 1 / 3 - ε := by linarith
  have hq : 0 < 1 - α - (1 / 3 - ε) := by linarith
  rw [e1, Real.log_one, zero_sub, ← Real.log_inv, inv_div]
  congr 2
  ring

/-- **`δ₂` as a single integral**:
`δ₂(ε) = ∫_{1/3−ε}^{1/3} log((1 − 2α)/α)/(α(1 − α)) dα` for `0 ⩽ ε < 1/3`. -/
theorem chenDelta2_eq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1 / 3) :
    chenDelta2 ε = ∫ α in (1 / 3 - ε)..(1 / 3 : ℝ),
      Real.log ((1 - 2 * α) / α) / (α * (1 - α)) := by
  unfold chenDelta2
  refine integral_congr fun α hα => ?_
  rw [uIcc_of_le (by linarith)] at hα
  obtain ⟨hα1, hα2⟩ := hα
  rw [inner_integral_eq α α ((1 - α) / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)]
  have hc : 1 - α ≠ 0 := by linarith
  have e1 : (1 - α) / 2 / (1 - α - (1 - α) / 2) = 1 := by
    rw [show 1 - α - (1 - α) / 2 = (1 - α) / 2 by ring]
    exact div_self (by positivity)
  rw [e1, Real.log_one, zero_sub, ← Real.log_inv, inv_div]
  congr 2
  ring

/-! ### Generic tools for the enclosures -/

/-- One step of a chain of upper bounds: extend `∫_a^b f ⩽ C` across `[b, c]` using a
constant upper bound for `f` there. -/
theorem chain_step {f : ℝ → ℝ} {a b c C P : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hfi : IntervalIntegrable f volume a c) (h1 : ∫ x in a..b, f x ≤ C)
    (hb : ∀ x ∈ Icc b c, f x ≤ P) : ∫ x in a..c, f x ≤ C + (c - b) * P := by
  have hi1 : IntervalIntegrable f volume a b :=
    hfi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc le_rfl hbc)
  have hi2 : IntervalIntegrable f volume b c :=
    hfi.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc hab le_rfl)
  rw [← integral_add_adjacent_intervals hi1 hi2]
  have : ∫ x in b..c, f x ≤ ∫ _ in b..c, P :=
    integral_mono_on hbc hi2 intervalIntegrable_const hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The degree-13 Taylor polynomial of `exp`. -/
noncomputable def expPoly (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 +
    x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 + x ^ 11 / 39916800 +
    x ^ 12 / 479001600 + x ^ 13 / 6227020800

theorem expPoly_eq_sum (x : ℝ) :
    expPoly x = ∑ m ∈ Finset.range 14, x ^ m / (m.factorial : ℝ) := by
  simp only [expPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- **Rational upper bounds for `log`**: if `y ⩽ expPoly r` with `r ⩾ 0`, then
`log y ⩽ r`. -/
theorem log_le_of_le_expPoly {y r : ℝ} (hy : 0 < y) (hr : 0 ≤ r) (h : y ≤ expPoly r) :
    Real.log y ≤ r := by
  rw [Real.log_le_iff_le_exp hy]
  exact h.trans ((expPoly_eq_sum r).le.trans (Real.sum_le_exp_of_nonneg hr 14))

/-- **Rational lower bounds for `log`**: if `0 ⩽ x ⩽ 1` and
`(expPoly x + x^14·15/(14!·14))² ⩽ y`, then `2x ⩽ log y`. -/
theorem two_mul_le_log_of {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : (expPoly x + x ^ 14 * (15 / (87178291200 * 14))) ^ 2 ≤ y) :
    2 * x ≤ Real.log y := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 14) (by norm_num)
  rw [← expPoly_eq_sum, abs_of_nonneg hx0] at hb
  have hfact : ((Nat.factorial 14 : ℕ) : ℝ) = 87178291200 := by norm_num [Nat.factorial]
  rw [hfact] at hb
  have hle : Real.exp x ≤ expPoly x + x ^ 14 * (15 / (87178291200 * 14)) := by
    have := (abs_le.mp hb).2
    norm_num at this ⊢
    linarith
  have hE : 0 < expPoly x + x ^ 14 * (15 / (87178291200 * 14)) := by
    unfold expPoly; positivity
  have hy : 0 < y := lt_of_lt_of_le (pow_pos hE 2) h
  rw [Real.le_log_iff_exp_le hy, show 2 * x = x + x by ring, Real.exp_add]
  calc Real.exp x * Real.exp x = Real.exp x ^ 2 := by ring
    _ ≤ (expPoly x + x ^ 14 * (15 / (87178291200 * 14))) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos x).le hle 2
    _ ≤ y := h

/-! ### Piece bounds for the three integrals at `ε = 1/1000` -/

/-- On `[lo, hi] ⊆ [2, ∞)`, `φ ⩽ r/lo` once `log(hi − 1) ⩽ r`. -/
theorem phiC_le_of_mem {lo hi x r : ℝ} (h2 : 2 ≤ lo) (hx : x ∈ Icc lo hi)
    (hr : Real.log (hi - 1) ≤ r) : phiC x ≤ r / lo := by
  obtain ⟨hx1, hx2⟩ := hx
  rw [phiC_of_ge (by linarith), phiI]
  have hl0 : 0 ≤ Real.log (x - 1) := Real.log_nonneg (by linarith)
  have hl : Real.log (x - 1) ≤ r :=
    (Real.log_le_log (by linarith) (by linarith)).trans hr
  calc Real.log (x - 1) / x ≤ r / x := div_le_div_of_nonneg_right hl (by linarith)
    _ ≤ r / lo := div_le_div_of_nonneg_left (hl0.trans hl) (by linarith) hx1

/-- One step of the chain of upper bounds for `Iu`. -/
theorem Iu_step {lo hi U r : ℝ} (h2 : 2 ≤ lo) (hlh : lo ≤ hi) (hU : Iu lo ≤ U)
    (hr : Real.log (hi - 1) ≤ r) : Iu hi ≤ U + (hi - lo) * (r / lo) :=
  chain_step h2 hlh (phiC_continuous.intervalIntegrable _ _) hU
    (fun _ hx => phiC_le_of_mem h2 hx hr)

/-- The `S₂` integrand at `ε = 1/1000`: `F₀(4.99 − 10t)/t`. -/
noncomputable def chenG (t : ℝ) : ℝ := sieveF0 (499 / 100 - 10 * t) / t

theorem chenG_continuousOn : ContinuousOn chenG (Icc (1 / 10) (997 / 3000)) := by
  have h : ∀ t ∈ Icc (1 / 10 : ℝ) (997 / 3000),
      chenG t = (1 + Iu (max (499 / 100 - 10 * t) 3 - 1)) / ((499 / 100 - 10 * t) * t) := by
    intro t _
    rw [chenG, sieveF0_eq, div_div]
  refine ContinuousOn.congr ?_ h
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_const.add (Iu_continuous.comp
      (((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const).sub
        continuous_const))).continuousOn
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_id).continuousOn
  · intro t ht
    obtain ⟨h1, h2⟩ := ht
    have ha : 0 < 499 / 100 - 10 * t := by linarith
    have hb : 0 < t := by linarith
    exact (mul_pos ha hb).ne'

theorem chenG_intervalIntegrable {a b : ℝ} (ha : 1 / 10 ≤ a) (hab : a ≤ b) (hb : b ≤ 997 / 3000) :
    IntervalIntegrable chenG volume a b :=
  (chenG_continuousOn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- On `[tlo, thi] ⊆ [1/10, 1/5]` with `tlo ⩽ 199/1000`,
`F₀(4.99 − 10t)/t ⩽ (1 + U)/((4.99 − 10 thi)·tlo)` once `Iu(3.99 − 10 tlo) ⩽ U`. -/
theorem chenG_le {tlo thi t v U : ℝ} (h1 : 1 / 10 ≤ tlo) (h2 : tlo ≤ 199 / 1000)
    (h3 : thi ≤ 1 / 5) (ht : t ∈ Icc tlo thi) (hv : 399 / 100 - 10 * tlo = v)
    (hU : Iu v ≤ U) : chenG t ≤ (1 + U) / ((499 / 100 - 10 * thi) * tlo) := by
  obtain ⟨ht1, ht2⟩ := ht
  have hs : 0 < 499 / 100 - 10 * thi := by linarith
  have ht0 : 0 < tlo := by linarith
  have hmono : Iu (max (499 / 100 - 10 * t) 3 - 1) ≤ U := by
    refine le_trans (Iu_monotone ?_) hU
    rw [← hv]
    rcases le_total (499 / 100 - 10 * t) 3 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hnum : 0 ≤ 1 + Iu (max (499 / 100 - 10 * t) 3 - 1) := by linarith [Iu_nonneg (max (499 / 100 - 10 * t) 3 - 1)]
  rw [chenG, sieveF0_eq, div_div]
  calc (1 + Iu (max (499 / 100 - 10 * t) 3 - 1)) / ((499 / 100 - 10 * t) * t)
      ≤ (1 + U) / ((499 / 100 - 10 * t) * t) :=
        div_le_div_of_nonneg_right (by linarith) (by nlinarith)
    _ ≤ (1 + U) / ((499 / 100 - 10 * thi) * tlo) := by
        refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
        exact mul_le_mul (by linarith) ht1 ht0.le (by linarith)

/-- The `δ₁` integrand at `ε = 1/1000`. -/
noncomputable def chenD1 (α : ℝ) : ℝ :=
  Real.log ((2003 / 3000 - α) / (997 / 3000)) / (α * (1 - α))

theorem chenD1_continuousOn : ContinuousOn chenD1 (Icc (1 / 10) (997 / 3000)) := by
  unfold chenD1
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.log ?_ ?_
    · exact ((continuous_const.sub continuous_id).div_const _).continuousOn
    · intro α hα
      obtain ⟨_, h2⟩ := hα
      have ha : 0 < 2003 / 3000 - α := by linarith
      exact (div_pos ha (by norm_num)).ne'
  · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  · intro α hα
    obtain ⟨h1, h2⟩ := hα
    have ha : 0 < α := by linarith
    have hb : 0 < 1 - α := by linarith
    exact (mul_pos ha hb).ne'

theorem chenD1_intervalIntegrable {a b : ℝ} (ha : 1 / 10 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 997 / 3000) : IntervalIntegrable chenD1 volume a b :=
  (chenD1_continuousOn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

/-- On `[lo, hi] ⊆ [1/10, 997/3000]` the `δ₁` integrand is at most
`r/(lo(1 − lo))` once `log((2003/3000 − lo)/(997/3000)) ⩽ r`. -/
theorem chenD1_le {lo hi α r : ℝ} (h1 : 1 / 10 ≤ lo) (h2 : hi ≤ 997 / 3000)
    (hα : α ∈ Icc lo hi) (hr : Real.log ((2003 / 3000 - lo) / (997 / 3000)) ≤ r) :
    chenD1 α ≤ r / (lo * (1 - lo)) := by
  obtain ⟨hα1, hα2⟩ := hα
  have hl0 : 0 ≤ Real.log ((2003 / 3000 - α) / (997 / 3000)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hl : Real.log ((2003 / 3000 - α) / (997 / 3000)) ≤ r := by
    refine le_trans (Real.log_le_log (by apply div_pos <;> linarith) ?_) hr
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hlo : 0 < lo * (1 - lo) := mul_pos (by linarith) (by linarith)
  have hmul : lo * (1 - lo) ≤ α * (1 - α) := by nlinarith
  unfold chenD1
  calc Real.log ((2003 / 3000 - α) / (997 / 3000)) / (α * (1 - α))
      ≤ r / (α * (1 - α)) := div_le_div_of_nonneg_right hl (by linarith)
    _ ≤ r / (lo * (1 - lo)) := div_le_div_of_nonneg_left (hl0.trans hl) hlo hmul

/-- **`δ₂(1/1000)` is tiny**: at most `((1 − 3a)/a)/(a(1 − a))·(1/1000)` with
`a = 997/3000`, which is below `4.081·10⁻⁵`. -/
theorem chenDelta2_le : chenDelta2 (1 / 1000) ≤ 40806 / 1000000000 := by
  rw [chenDelta2_eq (by norm_num) (by norm_num)]
  have hK : ∀ α ∈ Icc (1 / 3 - 1 / 1000 : ℝ) (1 / 3),
      Real.log ((1 - 2 * α) / α) / (α * (1 - α)) ≤ 40806 / 1000000 := by
    intro α hα
    obtain ⟨h1, h2⟩ := hα
    have hα0 : 0 < α := by linarith
    have hl0 : 0 ≤ Real.log ((1 - 2 * α) / α) :=
      Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
    have hl : Real.log ((1 - 2 * α) / α) ≤ (1 - 3 * α) / α := by
      have := Real.log_le_sub_one_of_pos (show 0 < (1 - 2 * α) / α by
        apply div_pos <;> linarith)
      rw [show (1 - 2 * α) / α - 1 = (1 - 3 * α) / α by field_simp; ring] at this
      exact this
    have hq : (1 - 3 * α) / α ≤ 9 / 997 := by
      rw [div_le_iff₀ hα0]; nlinarith
    have hm : 1 / 3 * (1 - 1 / 3) - 1 / 1000 ≤ α * (1 - α) := by nlinarith
    calc Real.log ((1 - 2 * α) / α) / (α * (1 - α))
        ≤ (9 / 997) / (α * (1 - α)) :=
          div_le_div_of_nonneg_right (hl.trans hq) (by nlinarith)
      _ ≤ (9 / 997) / (1 / 3 * (1 - 1 / 3) - 1 / 1000) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
      _ ≤ 40806 / 1000000 := by norm_num
  have hint : IntervalIntegrable (fun α : ℝ => Real.log ((1 - 2 * α) / α) / (α * (1 - α)))
      volume (1 / 3 - 1 / 1000) (1 / 3) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.log ?_ ?_
      · refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          continuousOn_id fun α hα => ?_
        obtain ⟨h1, h2⟩ := hα
        show α ≠ 0
        linarith
      · intro α hα; obtain ⟨h1, h2⟩ := hα
        have ha : 0 < α := by linarith
        have hb : 0 < 1 - 2 * α := by linarith
        exact (div_pos hb ha).ne'
    · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    · intro α hα; obtain ⟨h1, h2⟩ := hα
      have ha : 0 < α := by linarith
      have hb : 0 < 1 - α := by linarith
      exact (mul_pos ha hb).ne'
  calc ∫ α in (1 / 3 - 1 / 1000 : ℝ)..(1 / 3), Real.log ((1 - 2 * α) / α) / (α * (1 - α))
      ≤ ∫ _ in (1 / 3 - 1 / 1000 : ℝ)..(1 / 3), (40806 / 1000000 : ℝ) :=
        integral_mono_on (by norm_num) hint intervalIntegrable_const hK
    _ = 40806 / 1000000000 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- **The `f₀` term**: `f₀(4.99) ⩾ log(3.99)/4.99`. The dropped term
`∫_3^{3.99} I(t)/t dt` is nonnegative. -/
theorem sieveSmallF0_ge : Real.log (399 / 100) / (499 / 100) ≤ sieveSmallF0 (499 / 100) := by
  rw [sieveSmallF0_of_ge (by norm_num)]
  have h0 : 0 ≤ ∫ t in (3 : ℝ)..(499 / 100 - 1), sieveI t / t :=
    integral_nonneg (by norm_num) fun t ht =>
      div_nonneg (sieveI_nonneg ht.1) (by linarith [ht.1])
  have e : (499 / 100 : ℝ) - 1 = 399 / 100 := by norm_num
  rw [e] at h0 ⊢
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- **`J₂` in closed form**: `∫_{1/5}^{997/3000} F₀(4.99 − 10t)/t dt = log(2.98103)/4.99`,
since `F₀(s) = 1/s` for `s ⩽ 3`. -/
theorem chenG_integral_upper :
    ∫ t in (1 / 5 : ℝ)..(997 / 3000), chenG t = Real.log (298103 / 100000) / (499 / 100) := by
  have hcongr : EqOn chenG (fun t => 1 / (t * (499 / 100 - 10 * t))) (uIcc (1 / 5) (997 / 3000)) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    obtain ⟨h1, h2⟩ := ht
    simp only [chenG]
    rw [sieveF0_of_le (by linarith)]
    have : 0 < 499 / 100 - 10 * t := by linarith
    have : 0 < t := by linarith
    field_simp
  rw [integral_congr hcongr]
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (t / (499 / 100 - 10 * t)) / (499 / 100))]
  · have ha : (997 / 3000 : ℝ) / (499 / 100 - 10 * (997 / 3000)) ≠ 0 := by norm_num
    have hb : (1 / 5 : ℝ) / (499 / 100 - 10 * (1 / 5)) ≠ 0 := by norm_num
    rw [← sub_div, ← Real.log_div ha hb]
    norm_num
  · intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    obtain ⟨h1, h2⟩ := ht
    have hd : 0 < 499 / 100 - 10 * t := by linarith
    have ht0 : 0 < t := by linarith
    have h1' : HasDerivAt (fun t => t / (499 / 100 - 10 * t))
        ((1 * (499 / 100 - 10 * t) - t * (-(10 * 1))) / (499 / 100 - 10 * t) ^ 2) t :=
      (hasDerivAt_id' t).div (((hasDerivAt_id' t).const_mul 10).const_sub (499 / 100)) hd.ne'
    have h2' := (h1'.log (div_pos ht0 hd).ne').div_const (499 / 100)
    convert h2' using 1
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    · intro t ht; obtain ⟨h1, h2⟩ := ht
      have ha : 0 < 499 / 100 - 10 * t := by linarith
      have hb : 0 < t := by linarith
      exact (mul_pos hb ha).ne'

/-! ### Consistency with the delay-differential system (WS3)

[MS2017] Lemma A.1 (p. 30) defines `F` and `f` as the continuous solutions of
`sF(s) = 2e^γ` on `[1, 3]`, `sf(s) = 0` on `[1, 2]`, `(sF(s))′ = f(s − 1)` for `s > 3`
and `(sf(s))′ = F(s − 1)` for `s > 2`. After division by `2e^γ`, the closed forms
satisfy this system on the ranges they are used on. -/

/-- `I` frozen below 3, divided by its argument: `t ↦ I(max t 3)/max t 3`. It is
continuous everywhere and vanishes for `t ⩽ 3`. -/
noncomputable def psiC (t : ℝ) : ℝ := Iu (max t 3 - 1) / max t 3

theorem psiC_continuous : Continuous psiC := by
  unfold psiC
  refine Continuous.div ?_ (continuous_id.max continuous_const) fun t => ?_
  · exact Iu_continuous.comp ((continuous_id.max continuous_const).sub continuous_const)
  · have := le_max_right t 3
    show max t 3 ≠ 0
    linarith

theorem psiC_of_le {t : ℝ} (ht : t ≤ 3) : psiC t = 0 := by
  unfold psiC; rw [max_eq_right ht]; norm_num [Iu_two]

/-- The `f₀` integral through `psiC`, valid for every `s`. -/
theorem sieveSmallF0_integral_eq (s : ℝ) :
    ∫ t in (3 : ℝ)..(max s 4 - 1), sieveI t / t = ∫ t in (3 : ℝ)..(s - 1), psiC t := by
  rcases le_total 4 s with h | h
  · rw [max_eq_left h]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [psiC, max_eq_left ht.1, sieveI_eq ht.1]
  · rw [max_eq_right h]
    norm_num
    rw [integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [uIcc_of_ge (by linarith)] at ht
      exact psiC_of_le ht.2)]
    simp

theorem sieveSmallF0_eq (s : ℝ) :
    sieveSmallF0 s = (Real.log (max s 2 - 1) + ∫ t in (3 : ℝ)..(s - 1), psiC t) / s := by
  unfold sieveSmallF0; rw [sieveSmallF0_integral_eq]

/-- `sF₀(s) = 1` on `[1, 3]`. -/
theorem mul_sieveF0_of_mem {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) : s * sieveF0 s = 1 := by
  rw [sieveF0_of_le h3]; field_simp

/-- `sf₀(s) = 0` on `[1, 2]`. -/
theorem mul_sieveSmallF0_of_mem {s : ℝ} (_h1 : 1 ≤ s) (h2 : s ≤ 2) : s * sieveSmallF0 s = 0 := by
  rw [sieveSmallF0_of_le_two h2, mul_zero]

/-- `(sF₀(s))′ = f₀(s − 1)` on `(3, 5)`. -/
theorem hasDerivAt_mul_sieveF0 {s : ℝ} (h3 : 3 < s) (h5 : s < 5) :
    HasDerivAt (fun s => s * sieveF0 s) (sieveSmallF0 (s - 1)) s := by
  have hd : HasDerivAt (fun s => 1 + Iu (s - 1)) (phiC (s - 1)) s := by
    have := (Iu_hasDerivAt (s - 1)).comp s ((hasDerivAt_id' s).sub_const 1)
    simpa using this.const_add 1
  have hval : phiC (s - 1) = sieveSmallF0 (s - 1) := by
    rw [phiC_of_ge (by linarith), sieveSmallF0_of_mem (by linarith) (by linarith), phiI]
  rw [← hval]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h3] with x hx
  rw [sieveF0_eq, max_eq_left hx.le]
  field_simp

/-- `(sf₀(s))′ = F₀(s − 1)` on `(2, 6)`. -/
theorem hasDerivAt_mul_sieveSmallF0 {s : ℝ} (h2 : 2 < s) (_h6 : s < 6) :
    HasDerivAt (fun s => s * sieveSmallF0 s) (sieveF0 (s - 1)) s := by
  have hlog : HasDerivAt (fun s => Real.log (s - 1)) (1 / (s - 1)) s := by
    have := ((hasDerivAt_id' s).sub_const 1).log (by linarith : s - 1 ≠ 0)
    simpa using this
  have hint : HasDerivAt (fun s => ∫ t in (3 : ℝ)..(s - 1), psiC t) (psiC (s - 1)) s := by
    have := (psiC_continuous.integral_hasStrictDerivAt 3 (s - 1)).hasDerivAt.comp s
      ((hasDerivAt_id' s).sub_const 1)
    rw [mul_one] at this
    exact this
  have hval : 1 / (s - 1) + psiC (s - 1) = sieveF0 (s - 1) := by
    have hs1 : 0 < s - 1 := by linarith
    rw [sieveF0_eq]
    rcases le_total (s - 1) 3 with h | h
    · rw [psiC_of_le h, max_eq_right h]; norm_num [Iu_two]
    · simp only [psiC, max_eq_left h]
      field_simp
  rw [← hval]
  refine (hlog.add hint).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h2] with x hx
  rw [sieveSmallF0_eq, max_eq_left hx.le]
  simp only [Pi.add_apply]
  field_simp

/-- `F₀` is continuous on `(0, ∞)`, in particular at the join `s = 3`. -/
theorem sieveF0_continuousOn : ContinuousOn sieveF0 (Ioi 0) := by
  have h : ∀ s, sieveF0 s = (1 + Iu (max s 3 - 1)) / s := sieveF0_eq
  refine ContinuousOn.congr ?_ (fun s _ => h s)
  refine ContinuousOn.div ?_ continuousOn_id fun s hs => ?_
  · exact (continuous_const.add (Iu_continuous.comp
      ((continuous_id.max continuous_const).sub continuous_const))).continuousOn
  · exact (ne_of_gt hs)

/-- `f₀` is continuous on `(0, ∞)`, in particular at the joins `s = 2` and `s = 4`. -/
theorem sieveSmallF0_continuousOn : ContinuousOn sieveSmallF0 (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun s _ => sieveSmallF0_eq s)
  refine ContinuousOn.div ?_ continuousOn_id fun s hs => ne_of_gt hs
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.log ?_ fun s _ => ?_
    · exact ((continuous_id.max continuous_const).sub continuous_const).continuousOn
    · have := le_max_right s 2
      show max s 2 - 1 ≠ 0
      linarith
  · exact (continuous_primitive (psiC_continuous.intervalIntegrable) 3 |>.comp
      (continuous_id.sub continuous_const)).continuousOn

theorem sieveF0_continuousAt_three : ContinuousAt sieveF0 3 :=
  sieveF0_continuousOn.continuousAt (Ioi_mem_nhds (by norm_num))

theorem sieveSmallF0_continuousAt_four : ContinuousAt sieveSmallF0 4 :=
  sieveSmallF0_continuousOn.continuousAt (Ioi_mem_nhds (by norm_num))

end PsiQ2.ChenMargin
