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
    - 1 / 2 * (∫ t in (1 / 10 : ℝ)..(1 / 3 - ε), sieveF0 (5 - 10 * ε - 10 * t) / t)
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

/-! ### The enclosures (WS2), generated

The rational tables below were computed in exact rational arithmetic; each step is a
separate theorem checked by `norm_num`.
* `Iu_le_tab_j : Iu(2 + j/100) ⩽ U_j` (right-endpoint bounds, 99 steps);
* `chenG_int_le_tab_k : ∫_{1/10}^{1/10 + k/1000} F₀(4.99 − 10t)/t dt ⩽ C_k` (100 steps);
* `chenD1_int_le_tab_k`: the `δ₁` integral up to `1/10 + 697k/180000` is `⩽ D_k`
  (60 steps).
Every log value is bounded above by a rational `r` with `y ⩽ expPoly r`. -/

theorem Iu_le_tab_0 : Iu (200 / 100 : ℝ) ≤ (0 : ℝ) := by
  rw [show (200 / 100 : ℝ) = 2 by norm_num, Iu_two]

theorem Iu_le_tab_1 : Iu (201 / 100 : ℝ) ≤ (49752 / 1000000000 : ℝ) :=
  (Iu_step (lo := 200 / 100) (hi := 201 / 100) (by norm_num) (by norm_num) Iu_le_tab_0
    (log_le_of_le_expPoly (r := (995035 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_2 : Iu (202 / 100 : ℝ) ≤ (148273 / 1000000000 : ℝ) :=
  (Iu_step (lo := 201 / 100) (hi := 202 / 100) (by norm_num) (by norm_num) Iu_le_tab_1
    (log_le_of_le_expPoly (r := (1980264 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_3 : Iu (203 / 100 : ℝ) ≤ (294604 / 1000000000 : ℝ) :=
  (Iu_step (lo := 202 / 100) (hi := 203 / 100) (by norm_num) (by norm_num) Iu_le_tab_2
    (log_le_of_le_expPoly (r := (2955882 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_4 : Iu (204 / 100 : ℝ) ≤ (487810 / 1000000000 : ℝ) :=
  (Iu_step (lo := 203 / 100) (hi := 204 / 100) (by norm_num) (by norm_num) Iu_le_tab_3
    (log_le_of_le_expPoly (r := (3922073 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_5 : Iu (205 / 100 : ℝ) ≤ (726978 / 1000000000 : ℝ) :=
  (Iu_step (lo := 204 / 100) (hi := 205 / 100) (by norm_num) (by norm_num) Iu_le_tab_4
    (log_le_of_le_expPoly (r := (4879018 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_6 : Iu (206 / 100 : ℝ) ≤ (1011217 / 1000000000 : ℝ) :=
  (Iu_step (lo := 205 / 100) (hi := 206 / 100) (by norm_num) (by norm_num) Iu_le_tab_5
    (log_le_of_le_expPoly (r := (5826892 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_7 : Iu (207 / 100 : ℝ) ≤ (1339658 / 1000000000 : ℝ) :=
  (Iu_step (lo := 206 / 100) (hi := 207 / 100) (by norm_num) (by norm_num) Iu_le_tab_6
    (log_le_of_le_expPoly (r := (6765866 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_8 : Iu (208 / 100 : ℝ) ≤ (1711451 / 1000000000 : ℝ) :=
  (Iu_step (lo := 207 / 100) (hi := 208 / 100) (by norm_num) (by norm_num) Iu_le_tab_7
    (log_le_of_le_expPoly (r := (7696106 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_9 : Iu (209 / 100 : ℝ) ≤ (2125767 / 1000000000 : ℝ) :=
  (Iu_step (lo := 208 / 100) (hi := 209 / 100) (by norm_num) (by norm_num) Iu_le_tab_8
    (log_le_of_le_expPoly (r := (8617771 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_10 : Iu (210 / 100 : ℝ) ≤ (2581797 / 1000000000 : ℝ) :=
  (Iu_step (lo := 209 / 100) (hi := 210 / 100) (by norm_num) (by norm_num) Iu_le_tab_9
    (log_le_of_le_expPoly (r := (9531019 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_11 : Iu (211 / 100 : ℝ) ≤ (3078750 / 1000000000 : ℝ) :=
  (Iu_step (lo := 210 / 100) (hi := 211 / 100) (by norm_num) (by norm_num) Iu_le_tab_10
    (log_le_of_le_expPoly (r := (10436003 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_12 : Iu (212 / 100 : ℝ) ≤ (3615853 / 1000000000 : ℝ) :=
  (Iu_step (lo := 211 / 100) (hi := 212 / 100) (by norm_num) (by norm_num) Iu_le_tab_11
    (log_le_of_le_expPoly (r := (11332870 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_13 : Iu (213 / 100 : ℝ) ≤ (4192352 / 1000000000 : ℝ) :=
  (Iu_step (lo := 212 / 100) (hi := 213 / 100) (by norm_num) (by norm_num) Iu_le_tab_12
    (log_le_of_le_expPoly (r := (12221765 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_14 : Iu (214 / 100 : ℝ) ≤ (4807509 / 1000000000 : ℝ) :=
  (Iu_step (lo := 213 / 100) (hi := 214 / 100) (by norm_num) (by norm_num) Iu_le_tab_13
    (log_le_of_le_expPoly (r := (13102828 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_15 : Iu (215 / 100 : ℝ) ≤ (5460603 / 1000000000 : ℝ) :=
  (Iu_step (lo := 214 / 100) (hi := 215 / 100) (by norm_num) (by norm_num) Iu_le_tab_14
    (log_le_of_le_expPoly (r := (13976196 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_16 : Iu (216 / 100 : ℝ) ≤ (6150929 / 1000000000 : ℝ) :=
  (Iu_step (lo := 215 / 100) (hi := 216 / 100) (by norm_num) (by norm_num) Iu_le_tab_15
    (log_le_of_le_expPoly (r := (14842002 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_17 : Iu (217 / 100 : ℝ) ≤ (6877799 / 1000000000 : ℝ) :=
  (Iu_step (lo := 216 / 100) (hi := 217 / 100) (by norm_num) (by norm_num) Iu_le_tab_16
    (log_le_of_le_expPoly (r := (15700376 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_18 : Iu (218 / 100 : ℝ) ≤ (7640539 / 1000000000 : ℝ) :=
  (Iu_step (lo := 217 / 100) (hi := 218 / 100) (by norm_num) (by norm_num) Iu_le_tab_17
    (log_le_of_le_expPoly (r := (16551445 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_19 : Iu (219 / 100 : ℝ) ≤ (8438491 / 1000000000 : ℝ) :=
  (Iu_step (lo := 218 / 100) (hi := 219 / 100) (by norm_num) (by norm_num) Iu_le_tab_18
    (log_le_of_le_expPoly (r := (17395332 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_20 : Iu (220 / 100 : ℝ) ≤ (9271010 / 1000000000 : ℝ) :=
  (Iu_step (lo := 219 / 100) (hi := 220 / 100) (by norm_num) (by norm_num) Iu_le_tab_19
    (log_le_of_le_expPoly (r := (18232157 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_21 : Iu (221 / 100 : ℝ) ≤ (10137467 / 1000000000 : ℝ) :=
  (Iu_step (lo := 220 / 100) (hi := 221 / 100) (by norm_num) (by norm_num) Iu_le_tab_20
    (log_le_of_le_expPoly (r := (19062037 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_22 : Iu (222 / 100 : ℝ) ≤ (11037245 / 1000000000 : ℝ) :=
  (Iu_step (lo := 221 / 100) (hi := 222 / 100) (by norm_num) (by norm_num) Iu_le_tab_21
    (log_le_of_le_expPoly (r := (19885087 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_23 : Iu (223 / 100 : ℝ) ≤ (11969742 / 1000000000 : ℝ) :=
  (Iu_step (lo := 222 / 100) (hi := 223 / 100) (by norm_num) (by norm_num) Iu_le_tab_22
    (log_le_of_le_expPoly (r := (20701418 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_24 : Iu (224 / 100 : ℝ) ≤ (12934368 / 1000000000 : ℝ) :=
  (Iu_step (lo := 223 / 100) (hi := 224 / 100) (by norm_num) (by norm_num) Iu_le_tab_23
    (log_le_of_le_expPoly (r := (21511139 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_25 : Iu (225 / 100 : ℝ) ≤ (13930545 / 1000000000 : ℝ) :=
  (Iu_step (lo := 224 / 100) (hi := 225 / 100) (by norm_num) (by norm_num) Iu_le_tab_24
    (log_le_of_le_expPoly (r := (22314357 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_26 : Iu (226 / 100 : ℝ) ≤ (14957709 / 1000000000 : ℝ) :=
  (Iu_step (lo := 225 / 100) (hi := 226 / 100) (by norm_num) (by norm_num) Iu_le_tab_25
    (log_le_of_le_expPoly (r := (23111174 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_27 : Iu (227 / 100 : ℝ) ≤ (16015306 / 1000000000 : ℝ) :=
  (Iu_step (lo := 226 / 100) (hi := 227 / 100) (by norm_num) (by norm_num) Iu_le_tab_26
    (log_le_of_le_expPoly (r := (23901692 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_28 : Iu (228 / 100 : ℝ) ≤ (17102796 / 1000000000 : ℝ) :=
  (Iu_step (lo := 227 / 100) (hi := 228 / 100) (by norm_num) (by norm_num) Iu_le_tab_27
    (log_le_of_le_expPoly (r := (24686009 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_29 : Iu (229 / 100 : ℝ) ≤ (18219648 / 1000000000 : ℝ) :=
  (Iu_step (lo := 228 / 100) (hi := 229 / 100) (by norm_num) (by norm_num) Iu_le_tab_28
    (log_le_of_le_expPoly (r := (25464223 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_30 : Iu (230 / 100 : ℝ) ≤ (19365344 / 1000000000 : ℝ) :=
  (Iu_step (lo := 229 / 100) (hi := 230 / 100) (by norm_num) (by norm_num) Iu_le_tab_29
    (log_le_of_le_expPoly (r := (26236428 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_31 : Iu (231 / 100 : ℝ) ≤ (20539376 / 1000000000 : ℝ) :=
  (Iu_step (lo := 230 / 100) (hi := 231 / 100) (by norm_num) (by norm_num) Iu_le_tab_30
    (log_le_of_le_expPoly (r := (27002715 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_32 : Iu (232 / 100 : ℝ) ≤ (21741246 / 1000000000 : ℝ) :=
  (Iu_step (lo := 231 / 100) (hi := 232 / 100) (by norm_num) (by norm_num) Iu_le_tab_31
    (log_le_of_le_expPoly (r := (27763175 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_33 : Iu (233 / 100 : ℝ) ≤ (22970466 / 1000000000 : ℝ) :=
  (Iu_step (lo := 232 / 100) (hi := 233 / 100) (by norm_num) (by norm_num) Iu_le_tab_32
    (log_le_of_le_expPoly (r := (28517896 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_34 : Iu (234 / 100 : ℝ) ≤ (24226559 / 1000000000 : ℝ) :=
  (Iu_step (lo := 233 / 100) (hi := 234 / 100) (by norm_num) (by norm_num) Iu_le_tab_33
    (log_le_of_le_expPoly (r := (29266963 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_35 : Iu (235 / 100 : ℝ) ≤ (25509058 / 1000000000 : ℝ) :=
  (Iu_step (lo := 234 / 100) (hi := 235 / 100) (by norm_num) (by norm_num) Iu_le_tab_34
    (log_le_of_le_expPoly (r := (30010461 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_36 : Iu (236 / 100 : ℝ) ≤ (26817504 / 1000000000 : ℝ) :=
  (Iu_step (lo := 235 / 100) (hi := 236 / 100) (by norm_num) (by norm_num) Iu_le_tab_35
    (log_le_of_le_expPoly (r := (30748471 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_37 : Iu (237 / 100 : ℝ) ≤ (28151448 / 1000000000 : ℝ) :=
  (Iu_step (lo := 236 / 100) (hi := 237 / 100) (by norm_num) (by norm_num) Iu_le_tab_36
    (log_le_of_le_expPoly (r := (31481075 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_38 : Iu (238 / 100 : ℝ) ≤ (29510451 / 1000000000 : ℝ) :=
  (Iu_step (lo := 237 / 100) (hi := 238 / 100) (by norm_num) (by norm_num) Iu_le_tab_37
    (log_le_of_le_expPoly (r := (32208351 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_39 : Iu (239 / 100 : ℝ) ≤ (30894081 / 1000000000 : ℝ) :=
  (Iu_step (lo := 238 / 100) (hi := 239 / 100) (by norm_num) (by norm_num) Iu_le_tab_38
    (log_le_of_le_expPoly (r := (32930376 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_40 : Iu (240 / 100 : ℝ) ≤ (32301915 / 1000000000 : ℝ) :=
  (Iu_step (lo := 239 / 100) (hi := 240 / 100) (by norm_num) (by norm_num) Iu_le_tab_39
    (log_le_of_le_expPoly (r := (33647225 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_41 : Iu (241 / 100 : ℝ) ≤ (33733539 / 1000000000 : ℝ) :=
  (Iu_step (lo := 240 / 100) (hi := 241 / 100) (by norm_num) (by norm_num) Iu_le_tab_40
    (log_le_of_le_expPoly (r := (34358972 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_42 : Iu (242 / 100 : ℝ) ≤ (35188547 / 1000000000 : ℝ) :=
  (Iu_step (lo := 241 / 100) (hi := 242 / 100) (by norm_num) (by norm_num) Iu_le_tab_41
    (log_le_of_le_expPoly (r := (35065689 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_43 : Iu (243 / 100 : ℝ) ≤ (36666541 / 1000000000 : ℝ) :=
  (Iu_step (lo := 242 / 100) (hi := 243 / 100) (by norm_num) (by norm_num) Iu_le_tab_42
    (log_le_of_le_expPoly (r := (35767446 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_44 : Iu (244 / 100 : ℝ) ≤ (38167131 / 1000000000 : ℝ) :=
  (Iu_step (lo := 243 / 100) (hi := 244 / 100) (by norm_num) (by norm_num) Iu_le_tab_43
    (log_le_of_le_expPoly (r := (36464313 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_45 : Iu (245 / 100 : ℝ) ≤ (39689933 / 1000000000 : ℝ) :=
  (Iu_step (lo := 244 / 100) (hi := 245 / 100) (by norm_num) (by norm_num) Iu_le_tab_44
    (log_le_of_le_expPoly (r := (37156357 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_46 : Iu (246 / 100 : ℝ) ≤ (41234572 / 1000000000 : ℝ) :=
  (Iu_step (lo := 245 / 100) (hi := 246 / 100) (by norm_num) (by norm_num) Iu_le_tab_45
    (log_le_of_le_expPoly (r := (37843645 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_47 : Iu (247 / 100 : ℝ) ≤ (42800680 / 1000000000 : ℝ) :=
  (Iu_step (lo := 246 / 100) (hi := 247 / 100) (by norm_num) (by norm_num) Iu_le_tab_46
    (log_le_of_le_expPoly (r := (38526242 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_48 : Iu (248 / 100 : ℝ) ≤ (44387895 / 1000000000 : ℝ) :=
  (Iu_step (lo := 247 / 100) (hi := 248 / 100) (by norm_num) (by norm_num) Iu_le_tab_47
    (log_le_of_le_expPoly (r := (39204210 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_49 : Iu (249 / 100 : ℝ) ≤ (45995864 / 1000000000 : ℝ) :=
  (Iu_step (lo := 248 / 100) (hi := 249 / 100) (by norm_num) (by norm_num) Iu_le_tab_48
    (log_le_of_le_expPoly (r := (39877613 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_50 : Iu (250 / 100 : ℝ) ≤ (47624238 / 1000000000 : ℝ) :=
  (Iu_step (lo := 249 / 100) (hi := 250 / 100) (by norm_num) (by norm_num) Iu_le_tab_49
    (log_le_of_le_expPoly (r := (40546512 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_51 : Iu (251 / 100 : ℝ) ≤ (49272677 / 1000000000 : ℝ) :=
  (Iu_step (lo := 250 / 100) (hi := 251 / 100) (by norm_num) (by norm_num) Iu_le_tab_50
    (log_le_of_le_expPoly (r := (41210967 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_52 : Iu (252 / 100 : ℝ) ≤ (50940846 / 1000000000 : ℝ) :=
  (Iu_step (lo := 251 / 100) (hi := 252 / 100) (by norm_num) (by norm_num) Iu_le_tab_51
    (log_le_of_le_expPoly (r := (41871035 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_53 : Iu (253 / 100 : ℝ) ≤ (52628417 / 1000000000 : ℝ) :=
  (Iu_step (lo := 252 / 100) (hi := 253 / 100) (by norm_num) (by norm_num) Iu_le_tab_52
    (log_le_of_le_expPoly (r := (42526775 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_54 : Iu (254 / 100 : ℝ) ≤ (54335067 / 1000000000 : ℝ) :=
  (Iu_step (lo := 253 / 100) (hi := 254 / 100) (by norm_num) (by norm_num) Iu_le_tab_53
    (log_le_of_le_expPoly (r := (43178243 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_55 : Iu (255 / 100 : ℝ) ≤ (56060481 / 1000000000 : ℝ) :=
  (Iu_step (lo := 254 / 100) (hi := 255 / 100) (by norm_num) (by norm_num) Iu_le_tab_54
    (log_le_of_le_expPoly (r := (43825495 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_56 : Iu (256 / 100 : ℝ) ≤ (57804348 / 1000000000 : ℝ) :=
  (Iu_step (lo := 255 / 100) (hi := 256 / 100) (by norm_num) (by norm_num) Iu_le_tab_55
    (log_le_of_le_expPoly (r := (44468584 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_57 : Iu (257 / 100 : ℝ) ≤ (59566363 / 1000000000 : ℝ) :=
  (Iu_step (lo := 256 / 100) (hi := 257 / 100) (by norm_num) (by norm_num) Iu_le_tab_56
    (log_le_of_le_expPoly (r := (45107563 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_58 : Iu (258 / 100 : ℝ) ≤ (61346227 / 1000000000 : ℝ) :=
  (Iu_step (lo := 257 / 100) (hi := 258 / 100) (by norm_num) (by norm_num) Iu_le_tab_57
    (log_le_of_le_expPoly (r := (45742486 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_59 : Iu (259 / 100 : ℝ) ≤ (63143646 / 1000000000 : ℝ) :=
  (Iu_step (lo := 258 / 100) (hi := 259 / 100) (by norm_num) (by norm_num) Iu_le_tab_58
    (log_le_of_le_expPoly (r := (46373403 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_60 : Iu (260 / 100 : ℝ) ≤ (64958332 / 1000000000 : ℝ) :=
  (Iu_step (lo := 259 / 100) (hi := 260 / 100) (by norm_num) (by norm_num) Iu_le_tab_59
    (log_le_of_le_expPoly (r := (47000364 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_61 : Iu (261 / 100 : ℝ) ≤ (66790002 / 1000000000 : ℝ) :=
  (Iu_step (lo := 260 / 100) (hi := 261 / 100) (by norm_num) (by norm_num) Iu_le_tab_60
    (log_le_of_le_expPoly (r := (47623419 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_62 : Iu (262 / 100 : ℝ) ≤ (68638379 / 1000000000 : ℝ) :=
  (Iu_step (lo := 261 / 100) (hi := 262 / 100) (by norm_num) (by norm_num) Iu_le_tab_61
    (log_le_of_le_expPoly (r := (48242616 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_63 : Iu (263 / 100 : ℝ) ≤ (70503189 / 1000000000 : ℝ) :=
  (Iu_step (lo := 262 / 100) (hi := 263 / 100) (by norm_num) (by norm_num) Iu_le_tab_62
    (log_le_of_le_expPoly (r := (48858003 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_64 : Iu (264 / 100 : ℝ) ≤ (72384164 / 1000000000 : ℝ) :=
  (Iu_step (lo := 263 / 100) (hi := 264 / 100) (by norm_num) (by norm_num) Iu_le_tab_63
    (log_le_of_le_expPoly (r := (49469626 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_65 : Iu (265 / 100 : ℝ) ≤ (74281041 / 1000000000 : ℝ) :=
  (Iu_step (lo := 264 / 100) (hi := 265 / 100) (by norm_num) (by norm_num) Iu_le_tab_64
    (log_le_of_le_expPoly (r := (50077530 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_66 : Iu (266 / 100 : ℝ) ≤ (76193561 / 1000000000 : ℝ) :=
  (Iu_step (lo := 265 / 100) (hi := 266 / 100) (by norm_num) (by norm_num) Iu_le_tab_65
    (log_le_of_le_expPoly (r := (50681762 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_67 : Iu (267 / 100 : ℝ) ≤ (78121470 / 1000000000 : ℝ) :=
  (Iu_step (lo := 266 / 100) (hi := 267 / 100) (by norm_num) (by norm_num) Iu_le_tab_66
    (log_le_of_le_expPoly (r := (51282364 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_68 : Iu (268 / 100 : ℝ) ≤ (80064518 / 1000000000 : ℝ) :=
  (Iu_step (lo := 267 / 100) (hi := 268 / 100) (by norm_num) (by norm_num) Iu_le_tab_67
    (log_le_of_le_expPoly (r := (51879381 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_69 : Iu (269 / 100 : ℝ) ≤ (82022461 / 1000000000 : ℝ) :=
  (Iu_step (lo := 268 / 100) (hi := 269 / 100) (by norm_num) (by norm_num) Iu_le_tab_68
    (log_le_of_le_expPoly (r := (52472854 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_70 : Iu (270 / 100 : ℝ) ≤ (83995057 / 1000000000 : ℝ) :=
  (Iu_step (lo := 269 / 100) (hi := 270 / 100) (by norm_num) (by norm_num) Iu_le_tab_69
    (log_le_of_le_expPoly (r := (53062827 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_71 : Iu (271 / 100 : ℝ) ≤ (85982070 / 1000000000 : ℝ) :=
  (Iu_step (lo := 270 / 100) (hi := 271 / 100) (by norm_num) (by norm_num) Iu_le_tab_70
    (log_le_of_le_expPoly (r := (53649339 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_72 : Iu (272 / 100 : ℝ) ≤ (87983267 / 1000000000 : ℝ) :=
  (Iu_step (lo := 271 / 100) (hi := 272 / 100) (by norm_num) (by norm_num) Iu_le_tab_71
    (log_le_of_le_expPoly (r := (54232431 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_73 : Iu (273 / 100 : ℝ) ≤ (89998420 / 1000000000 : ℝ) :=
  (Iu_step (lo := 272 / 100) (hi := 273 / 100) (by norm_num) (by norm_num) Iu_le_tab_72
    (log_le_of_le_expPoly (r := (54812142 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_74 : Iu (274 / 100 : ℝ) ≤ (92027304 / 1000000000 : ℝ) :=
  (Iu_step (lo := 273 / 100) (hi := 274 / 100) (by norm_num) (by norm_num) Iu_le_tab_73
    (log_le_of_le_expPoly (r := (55388513 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_75 : Iu (275 / 100 : ℝ) ≤ (94069698 / 1000000000 : ℝ) :=
  (Iu_step (lo := 274 / 100) (hi := 275 / 100) (by norm_num) (by norm_num) Iu_le_tab_74
    (log_le_of_le_expPoly (r := (55961580 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_76 : Iu (276 / 100 : ℝ) ≤ (96125385 / 1000000000 : ℝ) :=
  (Iu_step (lo := 275 / 100) (hi := 276 / 100) (by norm_num) (by norm_num) Iu_le_tab_75
    (log_le_of_le_expPoly (r := (56531382 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_77 : Iu (277 / 100 : ℝ) ≤ (98194152 / 1000000000 : ℝ) :=
  (Iu_step (lo := 276 / 100) (hi := 277 / 100) (by norm_num) (by norm_num) Iu_le_tab_76
    (log_le_of_le_expPoly (r := (57097956 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_78 : Iu (278 / 100 : ℝ) ≤ (100275789 / 1000000000 : ℝ) :=
  (Iu_step (lo := 277 / 100) (hi := 278 / 100) (by norm_num) (by norm_num) Iu_le_tab_77
    (log_le_of_le_expPoly (r := (57661338 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_79 : Iu (279 / 100 : ℝ) ≤ (102370090 / 1000000000 : ℝ) :=
  (Iu_step (lo := 278 / 100) (hi := 279 / 100) (by norm_num) (by norm_num) Iu_le_tab_78
    (log_le_of_le_expPoly (r := (58221563 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_80 : Iu (280 / 100 : ℝ) ≤ (104476853 / 1000000000 : ℝ) :=
  (Iu_step (lo := 279 / 100) (hi := 280 / 100) (by norm_num) (by norm_num) Iu_le_tab_79
    (log_le_of_le_expPoly (r := (58778668 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_81 : Iu (281 / 100 : ℝ) ≤ (106595878 / 1000000000 : ℝ) :=
  (Iu_step (lo := 280 / 100) (hi := 281 / 100) (by norm_num) (by norm_num) Iu_le_tab_80
    (log_le_of_le_expPoly (r := (59332686 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_82 : Iu (282 / 100 : ℝ) ≤ (108726969 / 1000000000 : ℝ) :=
  (Iu_step (lo := 281 / 100) (hi := 282 / 100) (by norm_num) (by norm_num) Iu_le_tab_81
    (log_le_of_le_expPoly (r := (59883652 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_83 : Iu (283 / 100 : ℝ) ≤ (110869934 / 1000000000 : ℝ) :=
  (Iu_step (lo := 282 / 100) (hi := 283 / 100) (by norm_num) (by norm_num) Iu_le_tab_82
    (log_le_of_le_expPoly (r := (60431598 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_84 : Iu (284 / 100 : ℝ) ≤ (113024583 / 1000000000 : ℝ) :=
  (Iu_step (lo := 283 / 100) (hi := 284 / 100) (by norm_num) (by norm_num) Iu_le_tab_83
    (log_le_of_le_expPoly (r := (60976559 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_85 : Iu (285 / 100 : ℝ) ≤ (115190730 / 1000000000 : ℝ) :=
  (Iu_step (lo := 284 / 100) (hi := 285 / 100) (by norm_num) (by norm_num) Iu_le_tab_84
    (log_le_of_le_expPoly (r := (61518565 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_86 : Iu (286 / 100 : ℝ) ≤ (117368192 / 1000000000 : ℝ) :=
  (Iu_step (lo := 285 / 100) (hi := 286 / 100) (by norm_num) (by norm_num) Iu_le_tab_85
    (log_le_of_le_expPoly (r := (62057650 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_87 : Iu (287 / 100 : ℝ) ≤ (119556788 / 1000000000 : ℝ) :=
  (Iu_step (lo := 286 / 100) (hi := 287 / 100) (by norm_num) (by norm_num) Iu_le_tab_86
    (log_le_of_le_expPoly (r := (62593845 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_88 : Iu (288 / 100 : ℝ) ≤ (121756342 / 1000000000 : ℝ) :=
  (Iu_step (lo := 287 / 100) (hi := 288 / 100) (by norm_num) (by norm_num) Iu_le_tab_87
    (log_le_of_le_expPoly (r := (63127179 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_89 : Iu (289 / 100 : ℝ) ≤ (123966679 / 1000000000 : ℝ) :=
  (Iu_step (lo := 288 / 100) (hi := 289 / 100) (by norm_num) (by norm_num) Iu_le_tab_88
    (log_le_of_le_expPoly (r := (63657684 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_90 : Iu (290 / 100 : ℝ) ≤ (126187627 / 1000000000 : ℝ) :=
  (Iu_step (lo := 289 / 100) (hi := 290 / 100) (by norm_num) (by norm_num) Iu_le_tab_89
    (log_le_of_le_expPoly (r := (64185390 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_91 : Iu (291 / 100 : ℝ) ≤ (128419018 / 1000000000 : ℝ) :=
  (Iu_step (lo := 290 / 100) (hi := 291 / 100) (by norm_num) (by norm_num) Iu_le_tab_90
    (log_le_of_le_expPoly (r := (64710326 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_92 : Iu (292 / 100 : ℝ) ≤ (130660686 / 1000000000 : ℝ) :=
  (Iu_step (lo := 291 / 100) (hi := 292 / 100) (by norm_num) (by norm_num) Iu_le_tab_91
    (log_le_of_le_expPoly (r := (65232520 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_93 : Iu (293 / 100 : ℝ) ≤ (132912467 / 1000000000 : ℝ) :=
  (Iu_step (lo := 292 / 100) (hi := 293 / 100) (by norm_num) (by norm_num) Iu_le_tab_92
    (log_le_of_le_expPoly (r := (65752002 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_94 : Iu (294 / 100 : ℝ) ≤ (135174201 / 1000000000 : ℝ) :=
  (Iu_step (lo := 293 / 100) (hi := 294 / 100) (by norm_num) (by norm_num) Iu_le_tab_93
    (log_le_of_le_expPoly (r := (66268799 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_95 : Iu (295 / 100 : ℝ) ≤ (137445730 / 1000000000 : ℝ) :=
  (Iu_step (lo := 294 / 100) (hi := 295 / 100) (by norm_num) (by norm_num) Iu_le_tab_94
    (log_le_of_le_expPoly (r := (66782939 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_96 : Iu (296 / 100 : ℝ) ≤ (139726898 / 1000000000 : ℝ) :=
  (Iu_step (lo := 295 / 100) (hi := 296 / 100) (by norm_num) (by norm_num) Iu_le_tab_95
    (log_le_of_le_expPoly (r := (67294449 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_97 : Iu (297 / 100 : ℝ) ≤ (142017552 / 1000000000 : ℝ) :=
  (Iu_step (lo := 296 / 100) (hi := 297 / 100) (by norm_num) (by norm_num) Iu_le_tab_96
    (log_le_of_le_expPoly (r := (67803356 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_98 : Iu (298 / 100 : ℝ) ≤ (144317542 / 1000000000 : ℝ) :=
  (Iu_step (lo := 297 / 100) (hi := 298 / 100) (by norm_num) (by norm_num) Iu_le_tab_97
    (log_le_of_le_expPoly (r := (68309686 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem Iu_le_tab_99 : Iu (299 / 100 : ℝ) ≤ (146626719 / 1000000000 : ℝ) :=
  (Iu_step (lo := 298 / 100) (hi := 299 / 100) (by norm_num) (by norm_num) Iu_le_tab_98
    (log_le_of_le_expPoly (r := (68813465 / 100000000 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num [expPoly]))).trans (by norm_num)

theorem chenG_int_le_tab_0 : ∫ t in (1 / 10 : ℝ)..(100 / 1000), chenG t ≤ (0 : ℝ) := by
  rw [show (100 / 1000 : ℝ) = 1 / 10 by norm_num, intervalIntegral.integral_same]

theorem chenG_int_le_tab_1 :
    ∫ t in (1 / 10 : ℝ)..(101 / 1000), chenG t ≤ (2880972 / 1000000000 : ℝ) :=
  (chain_step (b := 100 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_0
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 299 / 100) (by norm_num) Iu_le_tab_99)).trans (by norm_num)

theorem chenG_int_le_tab_2 :
    ∫ t in (1 / 10 : ℝ)..(102 / 1000), chenG t ≤ (5734846 / 1000000000 : ℝ) :=
  (chain_step (b := 101 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_1
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 298 / 100) (by norm_num) Iu_le_tab_98)).trans (by norm_num)

theorem chenG_int_le_tab_3 :
    ∫ t in (1 / 10 : ℝ)..(103 / 1000), chenG t ≤ (8562182 / 1000000000 : ℝ) :=
  (chain_step (b := 102 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_2
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 297 / 100) (by norm_num) Iu_le_tab_97)).trans (by norm_num)

theorem chenG_int_le_tab_4 :
    ∫ t in (1 / 10 : ℝ)..(104 / 1000), chenG t ≤ (11363527 / 1000000000 : ℝ) :=
  (chain_step (b := 103 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_3
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 296 / 100) (by norm_num) Iu_le_tab_96)).trans (by norm_num)

theorem chenG_int_le_tab_5 :
    ∫ t in (1 / 10 : ℝ)..(105 / 1000), chenG t ≤ (14139410 / 1000000000 : ℝ) :=
  (chain_step (b := 104 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_4
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 295 / 100) (by norm_num) Iu_le_tab_95)).trans (by norm_num)

theorem chenG_int_le_tab_6 :
    ∫ t in (1 / 10 : ℝ)..(106 / 1000), chenG t ≤ (16890348 / 1000000000 : ℝ) :=
  (chain_step (b := 105 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_5
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 294 / 100) (by norm_num) Iu_le_tab_94)).trans (by norm_num)

theorem chenG_int_le_tab_7 :
    ∫ t in (1 / 10 : ℝ)..(107 / 1000), chenG t ≤ (19616842 / 1000000000 : ℝ) :=
  (chain_step (b := 106 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_6
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 293 / 100) (by norm_num) Iu_le_tab_93)).trans (by norm_num)

theorem chenG_int_le_tab_8 :
    ∫ t in (1 / 10 : ℝ)..(108 / 1000), chenG t ≤ (22319380 / 1000000000 : ℝ) :=
  (chain_step (b := 107 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_7
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 292 / 100) (by norm_num) Iu_le_tab_92)).trans (by norm_num)

theorem chenG_int_le_tab_9 :
    ∫ t in (1 / 10 : ℝ)..(109 / 1000), chenG t ≤ (24998438 / 1000000000 : ℝ) :=
  (chain_step (b := 108 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_8
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 291 / 100) (by norm_num) Iu_le_tab_91)).trans (by norm_num)

theorem chenG_int_le_tab_10 :
    ∫ t in (1 / 10 : ℝ)..(110 / 1000), chenG t ≤ (27654479 / 1000000000 : ℝ) :=
  (chain_step (b := 109 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_9
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 290 / 100) (by norm_num) Iu_le_tab_90)).trans (by norm_num)

theorem chenG_int_le_tab_11 :
    ∫ t in (1 / 10 : ℝ)..(111 / 1000), chenG t ≤ (30287953 / 1000000000 : ℝ) :=
  (chain_step (b := 110 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_10
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 289 / 100) (by norm_num) Iu_le_tab_89)).trans (by norm_num)

theorem chenG_int_le_tab_12 :
    ∫ t in (1 / 10 : ℝ)..(112 / 1000), chenG t ≤ (32899301 / 1000000000 : ℝ) :=
  (chain_step (b := 111 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_11
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 288 / 100) (by norm_num) Iu_le_tab_88)).trans (by norm_num)

theorem chenG_int_le_tab_13 :
    ∫ t in (1 / 10 : ℝ)..(113 / 1000), chenG t ≤ (35488950 / 1000000000 : ℝ) :=
  (chain_step (b := 112 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_12
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 287 / 100) (by norm_num) Iu_le_tab_87)).trans (by norm_num)

theorem chenG_int_le_tab_14 :
    ∫ t in (1 / 10 : ℝ)..(114 / 1000), chenG t ≤ (38057318 / 1000000000 : ℝ) :=
  (chain_step (b := 113 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_13
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 286 / 100) (by norm_num) Iu_le_tab_86)).trans (by norm_num)

theorem chenG_int_le_tab_15 :
    ∫ t in (1 / 10 : ℝ)..(115 / 1000), chenG t ≤ (40604812 / 1000000000 : ℝ) :=
  (chain_step (b := 114 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_14
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 285 / 100) (by norm_num) Iu_le_tab_85)).trans (by norm_num)

theorem chenG_int_le_tab_16 :
    ∫ t in (1 / 10 : ℝ)..(116 / 1000), chenG t ≤ (43131829 / 1000000000 : ℝ) :=
  (chain_step (b := 115 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_15
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 284 / 100) (by norm_num) Iu_le_tab_84)).trans (by norm_num)

theorem chenG_int_le_tab_17 :
    ∫ t in (1 / 10 : ℝ)..(117 / 1000), chenG t ≤ (45638757 / 1000000000 : ℝ) :=
  (chain_step (b := 116 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_16
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 283 / 100) (by norm_num) Iu_le_tab_83)).trans (by norm_num)

theorem chenG_int_le_tab_18 :
    ∫ t in (1 / 10 : ℝ)..(118 / 1000), chenG t ≤ (48125975 / 1000000000 : ℝ) :=
  (chain_step (b := 117 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_17
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 282 / 100) (by norm_num) Iu_le_tab_82)).trans (by norm_num)

theorem chenG_int_le_tab_19 :
    ∫ t in (1 / 10 : ℝ)..(119 / 1000), chenG t ≤ (50593852 / 1000000000 : ℝ) :=
  (chain_step (b := 118 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_18
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 281 / 100) (by norm_num) Iu_le_tab_81)).trans (by norm_num)

theorem chenG_int_le_tab_20 :
    ∫ t in (1 / 10 : ℝ)..(120 / 1000), chenG t ≤ (53042749 / 1000000000 : ℝ) :=
  (chain_step (b := 119 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_19
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 280 / 100) (by norm_num) Iu_le_tab_80)).trans (by norm_num)

theorem chenG_int_le_tab_21 :
    ∫ t in (1 / 10 : ℝ)..(121 / 1000), chenG t ≤ (55473019 / 1000000000 : ℝ) :=
  (chain_step (b := 120 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_20
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 279 / 100) (by norm_num) Iu_le_tab_79)).trans (by norm_num)

theorem chenG_int_le_tab_22 :
    ∫ t in (1 / 10 : ℝ)..(122 / 1000), chenG t ≤ (57885006 / 1000000000 : ℝ) :=
  (chain_step (b := 121 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_21
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 278 / 100) (by norm_num) Iu_le_tab_78)).trans (by norm_num)

theorem chenG_int_le_tab_23 :
    ∫ t in (1 / 10 : ℝ)..(123 / 1000), chenG t ≤ (60279047 / 1000000000 : ℝ) :=
  (chain_step (b := 122 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_22
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 277 / 100) (by norm_num) Iu_le_tab_77)).trans (by norm_num)

theorem chenG_int_le_tab_24 :
    ∫ t in (1 / 10 : ℝ)..(124 / 1000), chenG t ≤ (62655471 / 1000000000 : ℝ) :=
  (chain_step (b := 123 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_23
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 276 / 100) (by norm_num) Iu_le_tab_76)).trans (by norm_num)

theorem chenG_int_le_tab_25 :
    ∫ t in (1 / 10 : ℝ)..(125 / 1000), chenG t ≤ (65014601 / 1000000000 : ℝ) :=
  (chain_step (b := 124 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_24
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 275 / 100) (by norm_num) Iu_le_tab_75)).trans (by norm_num)

theorem chenG_int_le_tab_26 :
    ∫ t in (1 / 10 : ℝ)..(126 / 1000), chenG t ≤ (67356751 / 1000000000 : ℝ) :=
  (chain_step (b := 125 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_25
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 274 / 100) (by norm_num) Iu_le_tab_74)).trans (by norm_num)

theorem chenG_int_le_tab_27 :
    ∫ t in (1 / 10 : ℝ)..(127 / 1000), chenG t ≤ (69682230 / 1000000000 : ℝ) :=
  (chain_step (b := 126 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_26
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 273 / 100) (by norm_num) Iu_le_tab_73)).trans (by norm_num)

theorem chenG_int_le_tab_28 :
    ∫ t in (1 / 10 : ℝ)..(128 / 1000), chenG t ≤ (71991340 / 1000000000 : ℝ) :=
  (chain_step (b := 127 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_27
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 272 / 100) (by norm_num) Iu_le_tab_72)).trans (by norm_num)

theorem chenG_int_le_tab_29 :
    ∫ t in (1 / 10 : ℝ)..(129 / 1000), chenG t ≤ (74284377 / 1000000000 : ℝ) :=
  (chain_step (b := 128 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_28
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 271 / 100) (by norm_num) Iu_le_tab_71)).trans (by norm_num)

theorem chenG_int_le_tab_30 :
    ∫ t in (1 / 10 : ℝ)..(130 / 1000), chenG t ≤ (76561630 / 1000000000 : ℝ) :=
  (chain_step (b := 129 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_29
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 270 / 100) (by norm_num) Iu_le_tab_70)).trans (by norm_num)

theorem chenG_int_le_tab_31 :
    ∫ t in (1 / 10 : ℝ)..(131 / 1000), chenG t ≤ (78823383 / 1000000000 : ℝ) :=
  (chain_step (b := 130 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_30
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 269 / 100) (by norm_num) Iu_le_tab_69)).trans (by norm_num)

theorem chenG_int_le_tab_32 :
    ∫ t in (1 / 10 : ℝ)..(132 / 1000), chenG t ≤ (81069914 / 1000000000 : ℝ) :=
  (chain_step (b := 131 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_31
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 268 / 100) (by norm_num) Iu_le_tab_68)).trans (by norm_num)

theorem chenG_int_le_tab_33 :
    ∫ t in (1 / 10 : ℝ)..(133 / 1000), chenG t ≤ (83301496 / 1000000000 : ℝ) :=
  (chain_step (b := 132 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_32
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 267 / 100) (by norm_num) Iu_le_tab_67)).trans (by norm_num)

theorem chenG_int_le_tab_34 :
    ∫ t in (1 / 10 : ℝ)..(134 / 1000), chenG t ≤ (85518395 / 1000000000 : ℝ) :=
  (chain_step (b := 133 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_33
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 266 / 100) (by norm_num) Iu_le_tab_66)).trans (by norm_num)

theorem chenG_int_le_tab_35 :
    ∫ t in (1 / 10 : ℝ)..(135 / 1000), chenG t ≤ (87720874 / 1000000000 : ℝ) :=
  (chain_step (b := 134 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_34
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 265 / 100) (by norm_num) Iu_le_tab_65)).trans (by norm_num)

theorem chenG_int_le_tab_36 :
    ∫ t in (1 / 10 : ℝ)..(136 / 1000), chenG t ≤ (89909190 / 1000000000 : ℝ) :=
  (chain_step (b := 135 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_35
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 264 / 100) (by norm_num) Iu_le_tab_64)).trans (by norm_num)

theorem chenG_int_le_tab_37 :
    ∫ t in (1 / 10 : ℝ)..(137 / 1000), chenG t ≤ (92083596 / 1000000000 : ℝ) :=
  (chain_step (b := 136 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_36
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 263 / 100) (by norm_num) Iu_le_tab_63)).trans (by norm_num)

theorem chenG_int_le_tab_38 :
    ∫ t in (1 / 10 : ℝ)..(138 / 1000), chenG t ≤ (94244339 / 1000000000 : ℝ) :=
  (chain_step (b := 137 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_37
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 262 / 100) (by norm_num) Iu_le_tab_62)).trans (by norm_num)

theorem chenG_int_le_tab_39 :
    ∫ t in (1 / 10 : ℝ)..(139 / 1000), chenG t ≤ (96391662 / 1000000000 : ℝ) :=
  (chain_step (b := 138 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_38
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 261 / 100) (by norm_num) Iu_le_tab_61)).trans (by norm_num)

theorem chenG_int_le_tab_40 :
    ∫ t in (1 / 10 : ℝ)..(140 / 1000), chenG t ≤ (98525805 / 1000000000 : ℝ) :=
  (chain_step (b := 139 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_39
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 260 / 100) (by norm_num) Iu_le_tab_60)).trans (by norm_num)

theorem chenG_int_le_tab_41 :
    ∫ t in (1 / 10 : ℝ)..(141 / 1000), chenG t ≤ (100647002 / 1000000000 : ℝ) :=
  (chain_step (b := 140 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_40
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 259 / 100) (by norm_num) Iu_le_tab_59)).trans (by norm_num)

theorem chenG_int_le_tab_42 :
    ∫ t in (1 / 10 : ℝ)..(142 / 1000), chenG t ≤ (102755484 / 1000000000 : ℝ) :=
  (chain_step (b := 141 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_41
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 258 / 100) (by norm_num) Iu_le_tab_58)).trans (by norm_num)

theorem chenG_int_le_tab_43 :
    ∫ t in (1 / 10 : ℝ)..(143 / 1000), chenG t ≤ (104851477 / 1000000000 : ℝ) :=
  (chain_step (b := 142 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_42
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 257 / 100) (by norm_num) Iu_le_tab_57)).trans (by norm_num)

theorem chenG_int_le_tab_44 :
    ∫ t in (1 / 10 : ℝ)..(144 / 1000), chenG t ≤ (106935205 / 1000000000 : ℝ) :=
  (chain_step (b := 143 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_43
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 256 / 100) (by norm_num) Iu_le_tab_56)).trans (by norm_num)

theorem chenG_int_le_tab_45 :
    ∫ t in (1 / 10 : ℝ)..(145 / 1000), chenG t ≤ (109006887 / 1000000000 : ℝ) :=
  (chain_step (b := 144 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_44
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 255 / 100) (by norm_num) Iu_le_tab_55)).trans (by norm_num)

theorem chenG_int_le_tab_46 :
    ∫ t in (1 / 10 : ℝ)..(146 / 1000), chenG t ≤ (111066739 / 1000000000 : ℝ) :=
  (chain_step (b := 145 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_45
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 254 / 100) (by norm_num) Iu_le_tab_54)).trans (by norm_num)

theorem chenG_int_le_tab_47 :
    ∫ t in (1 / 10 : ℝ)..(147 / 1000), chenG t ≤ (113114973 / 1000000000 : ℝ) :=
  (chain_step (b := 146 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_46
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 253 / 100) (by norm_num) Iu_le_tab_53)).trans (by norm_num)

theorem chenG_int_le_tab_48 :
    ∫ t in (1 / 10 : ℝ)..(148 / 1000), chenG t ≤ (115151799 / 1000000000 : ℝ) :=
  (chain_step (b := 147 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_47
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 252 / 100) (by norm_num) Iu_le_tab_52)).trans (by norm_num)

theorem chenG_int_le_tab_49 :
    ∫ t in (1 / 10 : ℝ)..(149 / 1000), chenG t ≤ (117177422 / 1000000000 : ℝ) :=
  (chain_step (b := 148 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_48
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 251 / 100) (by norm_num) Iu_le_tab_51)).trans (by norm_num)

theorem chenG_int_le_tab_50 :
    ∫ t in (1 / 10 : ℝ)..(150 / 1000), chenG t ≤ (119192046 / 1000000000 : ℝ) :=
  (chain_step (b := 149 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_49
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 250 / 100) (by norm_num) Iu_le_tab_50)).trans (by norm_num)

theorem chenG_int_le_tab_51 :
    ∫ t in (1 / 10 : ℝ)..(151 / 1000), chenG t ≤ (121195870 / 1000000000 : ℝ) :=
  (chain_step (b := 150 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_50
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 249 / 100) (by norm_num) Iu_le_tab_49)).trans (by norm_num)

theorem chenG_int_le_tab_52 :
    ∫ t in (1 / 10 : ℝ)..(152 / 1000), chenG t ≤ (123189091 / 1000000000 : ℝ) :=
  (chain_step (b := 151 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_51
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 248 / 100) (by norm_num) Iu_le_tab_48)).trans (by norm_num)

theorem chenG_int_le_tab_53 :
    ∫ t in (1 / 10 : ℝ)..(153 / 1000), chenG t ≤ (125171904 / 1000000000 : ℝ) :=
  (chain_step (b := 152 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_52
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 247 / 100) (by norm_num) Iu_le_tab_47)).trans (by norm_num)

theorem chenG_int_le_tab_54 :
    ∫ t in (1 / 10 : ℝ)..(154 / 1000), chenG t ≤ (127144500 / 1000000000 : ℝ) :=
  (chain_step (b := 153 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_53
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 246 / 100) (by norm_num) Iu_le_tab_46)).trans (by norm_num)

theorem chenG_int_le_tab_55 :
    ∫ t in (1 / 10 : ℝ)..(155 / 1000), chenG t ≤ (129107068 / 1000000000 : ℝ) :=
  (chain_step (b := 154 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_54
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 245 / 100) (by norm_num) Iu_le_tab_45)).trans (by norm_num)

theorem chenG_int_le_tab_56 :
    ∫ t in (1 / 10 : ℝ)..(156 / 1000), chenG t ≤ (131059795 / 1000000000 : ℝ) :=
  (chain_step (b := 155 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_55
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 244 / 100) (by norm_num) Iu_le_tab_44)).trans (by norm_num)

theorem chenG_int_le_tab_57 :
    ∫ t in (1 / 10 : ℝ)..(157 / 1000), chenG t ≤ (133002865 / 1000000000 : ℝ) :=
  (chain_step (b := 156 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_56
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 243 / 100) (by norm_num) Iu_le_tab_43)).trans (by norm_num)

theorem chenG_int_le_tab_58 :
    ∫ t in (1 / 10 : ℝ)..(158 / 1000), chenG t ≤ (134936460 / 1000000000 : ℝ) :=
  (chain_step (b := 157 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_57
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 242 / 100) (by norm_num) Iu_le_tab_42)).trans (by norm_num)

theorem chenG_int_le_tab_59 :
    ∫ t in (1 / 10 : ℝ)..(159 / 1000), chenG t ≤ (136860760 / 1000000000 : ℝ) :=
  (chain_step (b := 158 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_58
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 241 / 100) (by norm_num) Iu_le_tab_41)).trans (by norm_num)

theorem chenG_int_le_tab_60 :
    ∫ t in (1 / 10 : ℝ)..(160 / 1000), chenG t ≤ (138775942 / 1000000000 : ℝ) :=
  (chain_step (b := 159 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_59
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 240 / 100) (by norm_num) Iu_le_tab_40)).trans (by norm_num)

theorem chenG_int_le_tab_61 :
    ∫ t in (1 / 10 : ℝ)..(161 / 1000), chenG t ≤ (140682182 / 1000000000 : ℝ) :=
  (chain_step (b := 160 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_60
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 239 / 100) (by norm_num) Iu_le_tab_39)).trans (by norm_num)

theorem chenG_int_le_tab_62 :
    ∫ t in (1 / 10 : ℝ)..(162 / 1000), chenG t ≤ (142579653 / 1000000000 : ℝ) :=
  (chain_step (b := 161 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_61
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 238 / 100) (by norm_num) Iu_le_tab_38)).trans (by norm_num)

theorem chenG_int_le_tab_63 :
    ∫ t in (1 / 10 : ℝ)..(163 / 1000), chenG t ≤ (144468527 / 1000000000 : ℝ) :=
  (chain_step (b := 162 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_62
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 237 / 100) (by norm_num) Iu_le_tab_37)).trans (by norm_num)

theorem chenG_int_le_tab_64 :
    ∫ t in (1 / 10 : ℝ)..(164 / 1000), chenG t ≤ (146348973 / 1000000000 : ℝ) :=
  (chain_step (b := 163 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_63
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 236 / 100) (by norm_num) Iu_le_tab_36)).trans (by norm_num)

theorem chenG_int_le_tab_65 :
    ∫ t in (1 / 10 : ℝ)..(165 / 1000), chenG t ≤ (148221160 / 1000000000 : ℝ) :=
  (chain_step (b := 164 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_64
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 235 / 100) (by norm_num) Iu_le_tab_35)).trans (by norm_num)

theorem chenG_int_le_tab_66 :
    ∫ t in (1 / 10 : ℝ)..(166 / 1000), chenG t ≤ (150085255 / 1000000000 : ℝ) :=
  (chain_step (b := 165 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_65
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 234 / 100) (by norm_num) Iu_le_tab_34)).trans (by norm_num)

theorem chenG_int_le_tab_67 :
    ∫ t in (1 / 10 : ℝ)..(167 / 1000), chenG t ≤ (151941422 / 1000000000 : ℝ) :=
  (chain_step (b := 166 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_66
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 233 / 100) (by norm_num) Iu_le_tab_33)).trans (by norm_num)

theorem chenG_int_le_tab_68 :
    ∫ t in (1 / 10 : ℝ)..(168 / 1000), chenG t ≤ (153789825 / 1000000000 : ℝ) :=
  (chain_step (b := 167 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_67
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 232 / 100) (by norm_num) Iu_le_tab_32)).trans (by norm_num)

theorem chenG_int_le_tab_69 :
    ∫ t in (1 / 10 : ℝ)..(169 / 1000), chenG t ≤ (155630625 / 1000000000 : ℝ) :=
  (chain_step (b := 168 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_68
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 231 / 100) (by norm_num) Iu_le_tab_31)).trans (by norm_num)

theorem chenG_int_le_tab_70 :
    ∫ t in (1 / 10 : ℝ)..(170 / 1000), chenG t ≤ (157463983 / 1000000000 : ℝ) :=
  (chain_step (b := 169 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_69
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 230 / 100) (by norm_num) Iu_le_tab_30)).trans (by norm_num)

theorem chenG_int_le_tab_71 :
    ∫ t in (1 / 10 : ℝ)..(171 / 1000), chenG t ≤ (159290059 / 1000000000 : ℝ) :=
  (chain_step (b := 170 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_70
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 229 / 100) (by norm_num) Iu_le_tab_29)).trans (by norm_num)

theorem chenG_int_le_tab_72 :
    ∫ t in (1 / 10 : ℝ)..(172 / 1000), chenG t ≤ (161109010 / 1000000000 : ℝ) :=
  (chain_step (b := 171 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_71
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 228 / 100) (by norm_num) Iu_le_tab_28)).trans (by norm_num)

theorem chenG_int_le_tab_73 :
    ∫ t in (1 / 10 : ℝ)..(173 / 1000), chenG t ≤ (162920994 / 1000000000 : ℝ) :=
  (chain_step (b := 172 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_72
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 227 / 100) (by norm_num) Iu_le_tab_27)).trans (by norm_num)

theorem chenG_int_le_tab_74 :
    ∫ t in (1 / 10 : ℝ)..(174 / 1000), chenG t ≤ (164726166 / 1000000000 : ℝ) :=
  (chain_step (b := 173 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_73
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 226 / 100) (by norm_num) Iu_le_tab_26)).trans (by norm_num)

theorem chenG_int_le_tab_75 :
    ∫ t in (1 / 10 : ℝ)..(175 / 1000), chenG t ≤ (166524681 / 1000000000 : ℝ) :=
  (chain_step (b := 174 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_74
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 225 / 100) (by norm_num) Iu_le_tab_25)).trans (by norm_num)

theorem chenG_int_le_tab_76 :
    ∫ t in (1 / 10 : ℝ)..(176 / 1000), chenG t ≤ (168316693 / 1000000000 : ℝ) :=
  (chain_step (b := 175 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_75
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 224 / 100) (by norm_num) Iu_le_tab_24)).trans (by norm_num)

theorem chenG_int_le_tab_77 :
    ∫ t in (1 / 10 : ℝ)..(177 / 1000), chenG t ≤ (170102354 / 1000000000 : ℝ) :=
  (chain_step (b := 176 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_76
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 223 / 100) (by norm_num) Iu_le_tab_23)).trans (by norm_num)

theorem chenG_int_le_tab_78 :
    ∫ t in (1 / 10 : ℝ)..(178 / 1000), chenG t ≤ (171881817 / 1000000000 : ℝ) :=
  (chain_step (b := 177 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_77
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 222 / 100) (by norm_num) Iu_le_tab_22)).trans (by norm_num)

theorem chenG_int_le_tab_79 :
    ∫ t in (1 / 10 : ℝ)..(179 / 1000), chenG t ≤ (173655233 / 1000000000 : ℝ) :=
  (chain_step (b := 178 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_78
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 221 / 100) (by norm_num) Iu_le_tab_21)).trans (by norm_num)

theorem chenG_int_le_tab_80 :
    ∫ t in (1 / 10 : ℝ)..(180 / 1000), chenG t ≤ (175422752 / 1000000000 : ℝ) :=
  (chain_step (b := 179 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_79
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 220 / 100) (by norm_num) Iu_le_tab_20)).trans (by norm_num)

theorem chenG_int_le_tab_81 :
    ∫ t in (1 / 10 : ℝ)..(181 / 1000), chenG t ≤ (177184525 / 1000000000 : ℝ) :=
  (chain_step (b := 180 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_80
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 219 / 100) (by norm_num) Iu_le_tab_19)).trans (by norm_num)

theorem chenG_int_le_tab_82 :
    ∫ t in (1 / 10 : ℝ)..(182 / 1000), chenG t ≤ (178940701 / 1000000000 : ℝ) :=
  (chain_step (b := 181 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_81
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 218 / 100) (by norm_num) Iu_le_tab_18)).trans (by norm_num)

theorem chenG_int_le_tab_83 :
    ∫ t in (1 / 10 : ℝ)..(183 / 1000), chenG t ≤ (180691428 / 1000000000 : ℝ) :=
  (chain_step (b := 182 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_82
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 217 / 100) (by norm_num) Iu_le_tab_17)).trans (by norm_num)

theorem chenG_int_le_tab_84 :
    ∫ t in (1 / 10 : ℝ)..(184 / 1000), chenG t ≤ (182436855 / 1000000000 : ℝ) :=
  (chain_step (b := 183 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_83
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 216 / 100) (by norm_num) Iu_le_tab_16)).trans (by norm_num)

theorem chenG_int_le_tab_85 :
    ∫ t in (1 / 10 : ℝ)..(185 / 1000), chenG t ≤ (184177129 / 1000000000 : ℝ) :=
  (chain_step (b := 184 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_84
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 215 / 100) (by norm_num) Iu_le_tab_15)).trans (by norm_num)

theorem chenG_int_le_tab_86 :
    ∫ t in (1 / 10 : ℝ)..(186 / 1000), chenG t ≤ (185912398 / 1000000000 : ℝ) :=
  (chain_step (b := 185 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_85
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 214 / 100) (by norm_num) Iu_le_tab_14)).trans (by norm_num)

theorem chenG_int_le_tab_87 :
    ∫ t in (1 / 10 : ℝ)..(187 / 1000), chenG t ≤ (187642810 / 1000000000 : ℝ) :=
  (chain_step (b := 186 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_86
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 213 / 100) (by norm_num) Iu_le_tab_13)).trans (by norm_num)

theorem chenG_int_le_tab_88 :
    ∫ t in (1 / 10 : ℝ)..(188 / 1000), chenG t ≤ (189368511 / 1000000000 : ℝ) :=
  (chain_step (b := 187 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_87
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 212 / 100) (by norm_num) Iu_le_tab_12)).trans (by norm_num)

theorem chenG_int_le_tab_89 :
    ∫ t in (1 / 10 : ℝ)..(189 / 1000), chenG t ≤ (191089649 / 1000000000 : ℝ) :=
  (chain_step (b := 188 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_88
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 211 / 100) (by norm_num) Iu_le_tab_11)).trans (by norm_num)

theorem chenG_int_le_tab_90 :
    ∫ t in (1 / 10 : ℝ)..(190 / 1000), chenG t ≤ (192806370 / 1000000000 : ℝ) :=
  (chain_step (b := 189 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_89
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 210 / 100) (by norm_num) Iu_le_tab_10)).trans (by norm_num)

theorem chenG_int_le_tab_91 :
    ∫ t in (1 / 10 : ℝ)..(191 / 1000), chenG t ≤ (194518821 / 1000000000 : ℝ) :=
  (chain_step (b := 190 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_90
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 209 / 100) (by norm_num) Iu_le_tab_9)).trans (by norm_num)

theorem chenG_int_le_tab_92 :
    ∫ t in (1 / 10 : ℝ)..(192 / 1000), chenG t ≤ (196227148 / 1000000000 : ℝ) :=
  (chain_step (b := 191 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_91
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 208 / 100) (by norm_num) Iu_le_tab_8)).trans (by norm_num)

theorem chenG_int_le_tab_93 :
    ∫ t in (1 / 10 : ℝ)..(193 / 1000), chenG t ≤ (197931498 / 1000000000 : ℝ) :=
  (chain_step (b := 192 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_92
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 207 / 100) (by norm_num) Iu_le_tab_7)).trans (by norm_num)

theorem chenG_int_le_tab_94 :
    ∫ t in (1 / 10 : ℝ)..(194 / 1000), chenG t ≤ (199632019 / 1000000000 : ℝ) :=
  (chain_step (b := 193 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_93
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 206 / 100) (by norm_num) Iu_le_tab_6)).trans (by norm_num)

theorem chenG_int_le_tab_95 :
    ∫ t in (1 / 10 : ℝ)..(195 / 1000), chenG t ≤ (201328857 / 1000000000 : ℝ) :=
  (chain_step (b := 194 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_94
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 205 / 100) (by norm_num) Iu_le_tab_5)).trans (by norm_num)

theorem chenG_int_le_tab_96 :
    ∫ t in (1 / 10 : ℝ)..(196 / 1000), chenG t ≤ (203022160 / 1000000000 : ℝ) :=
  (chain_step (b := 195 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_95
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 204 / 100) (by norm_num) Iu_le_tab_4)).trans (by norm_num)

theorem chenG_int_le_tab_97 :
    ∫ t in (1 / 10 : ℝ)..(197 / 1000), chenG t ≤ (204712076 / 1000000000 : ℝ) :=
  (chain_step (b := 196 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_96
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 203 / 100) (by norm_num) Iu_le_tab_3)).trans (by norm_num)

theorem chenG_int_le_tab_98 :
    ∫ t in (1 / 10 : ℝ)..(198 / 1000), chenG t ≤ (206398753 / 1000000000 : ℝ) :=
  (chain_step (b := 197 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_97
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 202 / 100) (by norm_num) Iu_le_tab_2)).trans (by norm_num)

theorem chenG_int_le_tab_99 :
    ∫ t in (1 / 10 : ℝ)..(199 / 1000), chenG t ≤ (208082339 / 1000000000 : ℝ) :=
  (chain_step (b := 198 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_98
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 201 / 100) (by norm_num) Iu_le_tab_1)).trans (by norm_num)

theorem chenG_int_le_tab_100 :
    ∫ t in (1 / 10 : ℝ)..(200 / 1000), chenG t ≤ (209762984 / 1000000000 : ℝ) :=
  (chain_step (b := 199 / 1000) (by norm_num) (by norm_num)
    (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenG_int_le_tab_99
    (fun t ht => chenG_le (by norm_num) (by norm_num) (by norm_num) ht
      (v := 200 / 100) (by norm_num) Iu_le_tab_0)).trans (by norm_num)

/-- **The `S₂` integral on `[1/10, 1/5]`**, from 100 subintervals and the 99-step
table for `I`. -/
theorem chenG_integral_lower_le :
    ∫ t in (1 / 10 : ℝ)..(1 / 5), chenG t ≤ (209762984 / 1000000000 : ℝ) := by
  rw [show (1 / 5 : ℝ) = 200 / 1000 by norm_num]
  exact chenG_int_le_tab_100

theorem chenD1_int_le_tab_0 : ∫ α in (1 / 10 : ℝ)..(18000 / 180000), chenD1 α ≤ (0 : ℝ) := by
  rw [show (18000 / 180000 : ℝ) = 1 / 10 by norm_num, intervalIntegral.integral_same]

theorem chenD1_int_le_tab_1 :
    ∫ α in (1 / 10 : ℝ)..(18697 / 180000), chenD1 α ≤ (23035245 / 1000000000 : ℝ) :=
  (chain_step (b := 18000 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_0
    (fun α hα => chenD1_le (lo := 18000 / 180000) (hi := 18697 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (53539593 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_2 :
    ∫ α in (1 / 10 : ℝ)..(19394 / 180000), chenD1 α ≤ (45022855 / 1000000000 : ℝ) :=
  (chain_step (b := 18697 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_1
    (fun α hα => chenD1_le (lo := 18697 / 180000) (hi := 19394 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (52855126 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_3 :
    ∫ α in (1 / 10 : ℝ)..(20091 / 180000), chenD1 α ≤ (66034652 / 1000000000 : ℝ) :=
  (chain_step (b := 19394 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_2
    (fun α hα => chenD1_le (lo := 19394 / 180000) (hi := 20091 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (52165942 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_4 :
    ∫ α in (1 / 10 : ℝ)..(20788 / 180000), chenD1 α ≤ (86134912 / 1000000000 : ℝ) :=
  (chain_step (b := 20091 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_3
    (fun α hα => chenD1_le (lo := 20091 / 180000) (hi := 20788 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (51471975 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_5 :
    ∫ α in (1 / 10 : ℝ)..(21485 / 180000), chenD1 α ≤ (105381377 / 1000000000 : ℝ) :=
  (chain_step (b := 20788 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_4
    (fun α hα => chenD1_le (lo := 20788 / 180000) (hi := 21485 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (50773159 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_6 :
    ∫ α in (1 / 10 : ℝ)..(22182 / 180000), chenD1 α ≤ (123826102 / 1000000000 : ℝ) :=
  (chain_step (b := 21485 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_5
    (fun α hα => chenD1_le (lo := 21485 / 180000) (hi := 22182 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (50069425 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_7 :
    ∫ α in (1 / 10 : ℝ)..(22879 / 180000), chenD1 α ≤ (141516166 / 1000000000 : ℝ) :=
  (chain_step (b := 22182 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_6
    (fun α hα => chenD1_le (lo := 22182 / 180000) (hi := 22879 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (49360703 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_8 :
    ∫ α in (1 / 10 : ℝ)..(23576 / 180000), chenD1 α ≤ (158494278 / 1000000000 : ℝ) :=
  (chain_step (b := 22879 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_7
    (fun α hα => chenD1_le (lo := 22879 / 180000) (hi := 23576 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (48646923 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_9 :
    ∫ α in (1 / 10 : ℝ)..(24273 / 180000), chenD1 α ≤ (174799293 / 1000000000 : ℝ) :=
  (chain_step (b := 23576 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_8
    (fun α hα => chenD1_le (lo := 23576 / 180000) (hi := 24273 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (47928011 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_10 :
    ∫ α in (1 / 10 : ℝ)..(24970 / 180000), chenD1 α ≤ (190466650 / 1000000000 : ℝ) :=
  (chain_step (b := 24273 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_9
    (fun α hα => chenD1_le (lo := 24273 / 180000) (hi := 24970 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (47203893 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_11 :
    ∫ α in (1 / 10 : ℝ)..(25667 / 180000), chenD1 α ≤ (205528755 / 1000000000 : ℝ) :=
  (chain_step (b := 24970 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_10
    (fun α hα => chenD1_le (lo := 24970 / 180000) (hi := 25667 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (46474494 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_12 :
    ∫ α in (1 / 10 : ℝ)..(26364 / 180000), chenD1 α ≤ (220015307 / 1000000000 : ℝ) :=
  (chain_step (b := 25667 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_11
    (fun α hα => chenD1_le (lo := 25667 / 180000) (hi := 26364 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (45739735 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_13 :
    ∫ α in (1 / 10 : ℝ)..(27061 / 180000), chenD1 α ≤ (233953583 / 1000000000 : ℝ) :=
  (chain_step (b := 26364 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_12
    (fun α hα => chenD1_le (lo := 26364 / 180000) (hi := 27061 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (44999538 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_14 :
    ∫ α in (1 / 10 : ℝ)..(27758 / 180000), chenD1 α ≤ (247368685 / 1000000000 : ℝ) :=
  (chain_step (b := 27061 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_13
    (fun α hα => chenD1_le (lo := 27061 / 180000) (hi := 27758 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (44253821 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_15 :
    ∫ α in (1 / 10 : ℝ)..(28455 / 180000), chenD1 α ≤ (260283758 / 1000000000 : ℝ) :=
  (chain_step (b := 27758 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_14
    (fun α hα => chenD1_le (lo := 27758 / 180000) (hi := 28455 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (43502501 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_16 :
    ∫ α in (1 / 10 : ℝ)..(29152 / 180000), chenD1 α ≤ (272720179 / 1000000000 : ℝ) :=
  (chain_step (b := 28455 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_15
    (fun α hα => chenD1_le (lo := 28455 / 180000) (hi := 29152 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (42745493 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_17 :
    ∫ α in (1 / 10 : ℝ)..(29849 / 180000), chenD1 α ≤ (284697726 / 1000000000 : ℝ) :=
  (chain_step (b := 29152 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_16
    (fun α hα => chenD1_le (lo := 29152 / 180000) (hi := 29849 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (41982711 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_18 :
    ∫ α in (1 / 10 : ℝ)..(30546 / 180000), chenD1 α ≤ (296234722 / 1000000000 : ℝ) :=
  (chain_step (b := 29849 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_17
    (fun α hα => chenD1_le (lo := 29849 / 180000) (hi := 30546 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (41214066 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_19 :
    ∫ α in (1 / 10 : ℝ)..(31243 / 180000), chenD1 α ≤ (307348170 / 1000000000 : ℝ) :=
  (chain_step (b := 30546 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_18
    (fun α hα => chenD1_le (lo := 30546 / 180000) (hi := 31243 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (40439467 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_20 :
    ∫ α in (1 / 10 : ℝ)..(31940 / 180000), chenD1 α ≤ (318053868 / 1000000000 : ℝ) :=
  (chain_step (b := 31243 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_19
    (fun α hα => chenD1_le (lo := 31243 / 180000) (hi := 31940 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (39658822 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_21 :
    ∫ α in (1 / 10 : ℝ)..(32637 / 180000), chenD1 α ≤ (328366509 / 1000000000 : ℝ) :=
  (chain_step (b := 31940 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_20
    (fun α hα => chenD1_le (lo := 31940 / 180000) (hi := 32637 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (38872034 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_22 :
    ∫ α in (1 / 10 : ℝ)..(33334 / 180000), chenD1 α ≤ (338299779 / 1000000000 : ℝ) :=
  (chain_step (b := 32637 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_21
    (fun α hα => chenD1_le (lo := 32637 / 180000) (hi := 33334 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (38079006 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_23 :
    ∫ α in (1 / 10 : ℝ)..(34031 / 180000), chenD1 α ≤ (347866435 / 1000000000 : ℝ) :=
  (chain_step (b := 33334 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_22
    (fun α hα => chenD1_le (lo := 33334 / 180000) (hi := 34031 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (37279640 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_24 :
    ∫ α in (1 / 10 : ℝ)..(34728 / 180000), chenD1 α ≤ (357078380 / 1000000000 : ℝ) :=
  (chain_step (b := 34031 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_23
    (fun α hα => chenD1_le (lo := 34031 / 180000) (hi := 34728 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (36473832 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_25 :
    ∫ α in (1 / 10 : ℝ)..(35425 / 180000), chenD1 α ≤ (365946733 / 1000000000 : ℝ) :=
  (chain_step (b := 34728 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_24
    (fun α hα => chenD1_le (lo := 34728 / 180000) (hi := 35425 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (35661478 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_26 :
    ∫ α in (1 / 10 : ℝ)..(36122 / 180000), chenD1 α ≤ (374481884 / 1000000000 : ℝ) :=
  (chain_step (b := 35425 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_25
    (fun α hα => chenD1_le (lo := 35425 / 180000) (hi := 36122 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (34842470 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_27 :
    ∫ α in (1 / 10 : ℝ)..(36819 / 180000), chenD1 α ≤ (382693551 / 1000000000 : ℝ) :=
  (chain_step (b := 36122 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_26
    (fun α hα => chenD1_le (lo := 36122 / 180000) (hi := 36819 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (34016700 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_28 :
    ∫ α in (1 / 10 : ℝ)..(37516 / 180000), chenD1 α ≤ (390590828 / 1000000000 : ℝ) :=
  (chain_step (b := 36819 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_27
    (fun α hα => chenD1_le (lo := 36819 / 180000) (hi := 37516 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (33184054 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_29 :
    ∫ α in (1 / 10 : ℝ)..(38213 / 180000), chenD1 α ≤ (398182230 / 1000000000 : ℝ) :=
  (chain_step (b := 37516 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_28
    (fun α hα => chenD1_le (lo := 37516 / 180000) (hi := 38213 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (32344416 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_30 :
    ∫ α in (1 / 10 : ℝ)..(38910 / 180000), chenD1 α ≤ (405475733 / 1000000000 : ℝ) :=
  (chain_step (b := 38213 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_29
    (fun α hα => chenD1_le (lo := 38213 / 180000) (hi := 38910 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (31497669 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_31 :
    ∫ α in (1 / 10 : ℝ)..(39607 / 180000), chenD1 α ≤ (412478810 / 1000000000 : ℝ) :=
  (chain_step (b := 38910 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_30
    (fun α hα => chenD1_le (lo := 38910 / 180000) (hi := 39607 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (30643691 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_32 :
    ∫ α in (1 / 10 : ℝ)..(40304 / 180000), chenD1 α ≤ (419198465 / 1000000000 : ℝ) :=
  (chain_step (b := 39607 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_31
    (fun α hα => chenD1_le (lo := 39607 / 180000) (hi := 40304 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (29782357 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_33 :
    ∫ α in (1 / 10 : ℝ)..(41001 / 180000), chenD1 α ≤ (425641262 / 1000000000 : ℝ) :=
  (chain_step (b := 40304 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_32
    (fun α hα => chenD1_le (lo := 40304 / 180000) (hi := 41001 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (28913539 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_34 :
    ∫ α in (1 / 10 : ℝ)..(41698 / 180000), chenD1 α ≤ (431813354 / 1000000000 : ℝ) :=
  (chain_step (b := 41001 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_33
    (fun α hα => chenD1_le (lo := 41001 / 180000) (hi := 41698 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (28037107 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_35 :
    ∫ α in (1 / 10 : ℝ)..(42395 / 180000), chenD1 α ≤ (437720508 / 1000000000 : ℝ) :=
  (chain_step (b := 41698 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_34
    (fun α hα => chenD1_le (lo := 41698 / 180000) (hi := 42395 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (27152926 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_36 :
    ∫ α in (1 / 10 : ℝ)..(43092 / 180000), chenD1 α ≤ (443368127 / 1000000000 : ℝ) :=
  (chain_step (b := 42395 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_35
    (fun α hα => chenD1_le (lo := 42395 / 180000) (hi := 43092 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (26260857 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_37 :
    ∫ α in (1 / 10 : ℝ)..(43789 / 180000), chenD1 α ≤ (448761272 / 1000000000 : ℝ) :=
  (chain_step (b := 43092 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_36
    (fun α hα => chenD1_le (lo := 43092 / 180000) (hi := 43789 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (25360759 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_38 :
    ∫ α in (1 / 10 : ℝ)..(44486 / 180000), chenD1 α ≤ (453904682 / 1000000000 : ℝ) :=
  (chain_step (b := 43789 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_37
    (fun α hα => chenD1_le (lo := 43789 / 180000) (hi := 44486 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (24452485 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_39 :
    ∫ α in (1 / 10 : ℝ)..(45183 / 180000), chenD1 α ≤ (458802790 / 1000000000 : ℝ) :=
  (chain_step (b := 44486 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_38
    (fun α hα => chenD1_le (lo := 44486 / 180000) (hi := 45183 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (23535886 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_40 :
    ∫ α in (1 / 10 : ℝ)..(45880 / 180000), chenD1 α ≤ (463459741 / 1000000000 : ℝ) :=
  (chain_step (b := 45183 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_39
    (fun α hα => chenD1_le (lo := 45183 / 180000) (hi := 45880 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (22610807 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_41 :
    ∫ α in (1 / 10 : ℝ)..(46577 / 180000), chenD1 α ≤ (467879406 / 1000000000 : ℝ) :=
  (chain_step (b := 45880 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_40
    (fun α hα => chenD1_le (lo := 45880 / 180000) (hi := 46577 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (21677091 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_42 :
    ∫ α in (1 / 10 : ℝ)..(47274 / 180000), chenD1 α ≤ (472065397 / 1000000000 : ℝ) :=
  (chain_step (b := 46577 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_41
    (fun α hα => chenD1_le (lo := 46577 / 180000) (hi := 47274 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (20734575 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_43 :
    ∫ α in (1 / 10 : ℝ)..(47971 / 180000), chenD1 α ≤ (476021077 / 1000000000 : ℝ) :=
  (chain_step (b := 47274 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_42
    (fun α hα => chenD1_le (lo := 47274 / 180000) (hi := 47971 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (19783090 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_44 :
    ∫ α in (1 / 10 : ℝ)..(48668 / 180000), chenD1 α ≤ (479749573 / 1000000000 : ℝ) :=
  (chain_step (b := 47971 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_43
    (fun α hα => chenD1_le (lo := 47971 / 180000) (hi := 48668 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (18822465 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_45 :
    ∫ α in (1 / 10 : ℝ)..(49365 / 180000), chenD1 α ≤ (483253789 / 1000000000 : ℝ) :=
  (chain_step (b := 48668 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_44
    (fun α hα => chenD1_le (lo := 48668 / 180000) (hi := 49365 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (17852523 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_46 :
    ∫ α in (1 / 10 : ℝ)..(50062 / 180000), chenD1 α ≤ (486536412 / 1000000000 : ℝ) :=
  (chain_step (b := 49365 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_45
    (fun α hα => chenD1_le (lo := 49365 / 180000) (hi := 50062 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (16873080 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_47 :
    ∫ α in (1 / 10 : ℝ)..(50759 / 180000), chenD1 α ≤ (489599923 / 1000000000 : ℝ) :=
  (chain_step (b := 50062 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_46
    (fun α hα => chenD1_le (lo := 50062 / 180000) (hi := 50759 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (15883950 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_48 :
    ∫ α in (1 / 10 : ℝ)..(51456 / 180000), chenD1 α ≤ (492446605 / 1000000000 : ℝ) :=
  (chain_step (b := 50759 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_47
    (fun α hα => chenD1_le (lo := 50759 / 180000) (hi := 51456 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (14884938 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_49 :
    ∫ α in (1 / 10 : ℝ)..(52153 / 180000), chenD1 α ≤ (495078551 / 1000000000 : ℝ) :=
  (chain_step (b := 51456 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_48
    (fun α hα => chenD1_le (lo := 51456 / 180000) (hi := 52153 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (13875844 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_50 :
    ∫ α in (1 / 10 : ℝ)..(52850 / 180000), chenD1 α ≤ (497497669 / 1000000000 : ℝ) :=
  (chain_step (b := 52153 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_49
    (fun α hα => chenD1_le (lo := 52153 / 180000) (hi := 52850 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (12856465 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_51 :
    ∫ α in (1 / 10 : ℝ)..(53547 / 180000), chenD1 α ≤ (499705691 / 1000000000 : ℝ) :=
  (chain_step (b := 52850 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_50
    (fun α hα => chenD1_le (lo := 52850 / 180000) (hi := 53547 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (11826586 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_52 :
    ∫ α in (1 / 10 : ℝ)..(54244 / 180000), chenD1 α ≤ (501704177 / 1000000000 : ℝ) :=
  (chain_step (b := 53547 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_51
    (fun α hα => chenD1_le (lo := 53547 / 180000) (hi := 54244 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (10785991 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_53 :
    ∫ α in (1 / 10 : ℝ)..(54941 / 180000), chenD1 α ≤ (503494521 / 1000000000 : ℝ) :=
  (chain_step (b := 54244 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_52
    (fun α hα => chenD1_le (lo := 54244 / 180000) (hi := 54941 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (9734454 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_54 :
    ∫ α in (1 / 10 : ℝ)..(55638 / 180000), chenD1 α ≤ (505077956 / 1000000000 : ℝ) :=
  (chain_step (b := 54941 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_53
    (fun α hα => chenD1_le (lo := 54941 / 180000) (hi := 55638 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (8671741 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_55 :
    ∫ α in (1 / 10 : ℝ)..(56335 / 180000), chenD1 α ≤ (506455557 / 1000000000 : ℝ) :=
  (chain_step (b := 55638 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_54
    (fun α hα => chenD1_le (lo := 55638 / 180000) (hi := 56335 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (7597614 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_56 :
    ∫ α in (1 / 10 : ℝ)..(57032 / 180000), chenD1 α ≤ (507628246 / 1000000000 : ℝ) :=
  (chain_step (b := 56335 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_55
    (fun α hα => chenD1_le (lo := 56335 / 180000) (hi := 57032 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (6511823 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_57 :
    ∫ α in (1 / 10 : ℝ)..(57729 / 180000), chenD1 α ≤ (508596796 / 1000000000 : ℝ) :=
  (chain_step (b := 57032 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_56
    (fun α hα => chenD1_le (lo := 57032 / 180000) (hi := 57729 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (5414114 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_58 :
    ∫ α in (1 / 10 : ℝ)..(58426 / 180000), chenD1 α ≤ (509361833 / 1000000000 : ℝ) :=
  (chain_step (b := 57729 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_57
    (fun α hα => chenD1_le (lo := 57729 / 180000) (hi := 58426 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (4304221 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_59 :
    ∫ α in (1 / 10 : ℝ)..(59123 / 180000), chenD1 α ≤ (509923840 / 1000000000 : ℝ) :=
  (chain_step (b := 58426 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_58
    (fun α hα => chenD1_le (lo := 58426 / 180000) (hi := 59123 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (3181871 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

theorem chenD1_int_le_tab_60 :
    ∫ α in (1 / 10 : ℝ)..(59820 / 180000), chenD1 α ≤ (510283157 / 1000000000 : ℝ) :=
  (chain_step (b := 59123 / 180000) (by norm_num) (by norm_num)
    (chenD1_intervalIntegrable (by norm_num) (by norm_num) (by norm_num)) chenD1_int_le_tab_59
    (fun α hα => chenD1_le (lo := 59123 / 180000) (hi := 59820 / 180000) (by norm_num) (by norm_num) hα
      (log_le_of_le_expPoly (r := (2046782 / 100000000 : ℝ)) (by norm_num) (by norm_num)
        (by norm_num [expPoly])))).trans (by norm_num)

/-- **The `δ₁` integral at `ε = 1/1000`**, from 60 subintervals. -/
theorem chenD1_integral_le :
    ∫ α in (1 / 10 : ℝ)..(997 / 3000), chenD1 α ≤ (510283157 / 1000000000 : ℝ) := by
  rw [show (997 / 3000 : ℝ) = 59820 / 180000 by norm_num]
  exact chenD1_int_le_tab_60

/-! ### The margin theorem (WS4) -/

/-- `M(1/1000)` in terms of the normalised integrands. -/
theorem chenMargin_eq :
    chenMargin (1 / 1000) = sieveSmallF0 (499 / 100)
      - 1 / 2 * ((∫ t in (1 / 10 : ℝ)..(1 / 5), chenG t) + Real.log (298103 / 100000) / (499 / 100))
      - 3 / 5 * (1 / (2994 / 1000)) *
        (1 / 2 * (∫ α in (1 / 10 : ℝ)..(997 / 3000), chenD1 α) + chenDelta2 (1 / 1000)) := by
  have hsplit : ∫ t in (1 / 10 : ℝ)..(997 / 3000), chenG t =
      (∫ t in (1 / 10 : ℝ)..(1 / 5), chenG t) + ∫ t in (1 / 5 : ℝ)..(997 / 3000), chenG t :=
    (integral_add_adjacent_intervals
      (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))
      (chenG_intervalIntegrable (by norm_num) (by norm_num) (by norm_num))).symm
  have hδ1 : chenDelta1 (1 / 1000) = ∫ α in (1 / 10 : ℝ)..(997 / 3000), chenD1 α := by
    rw [chenDelta1_eq (by norm_num) (by norm_num), show (1 / 3 : ℝ) - 1 / 1000 = 997 / 3000 by norm_num,
      show (2 / 3 : ℝ) + 1 / 1000 = 2003 / 3000 by norm_num]
    rfl
  have hF : sieveF0 (3 - 6 * (1 / 1000)) = 1 / (2994 / 1000) := by
    rw [sieveF0_of_le (by norm_num)]; norm_num
  unfold chenMargin
  rw [hF, ← hδ1, ← chenG_integral_upper, ← hsplit,
    show (5 : ℝ) - 10 * (1 / 1000) = 499 / 100 by norm_num,
    show (1 / 3 : ℝ) - 1 / 1000 = 997 / 3000 by norm_num]
  rfl

/-- **Chen's constant comparison at `ε = 1/1000`**: `M(1/1000) ⩾ 1/100`.

Unconditional: a numerical inequality about the explicit functions `F₀`, `f₀`, `δ₁`,
`δ₂`, proved by rigorous rational enclosures (`chenG_integral_lower_le`,
`chenG_integral_upper`, `chenD1_integral_le`, `chenDelta2_le`, `sieveSmallF0_ge`). The
bound reached is `M(1/1000) ⩾ 0.01184`. **By itself this does not make Chen's weighted
sum positive**: that still needs the linear sieve, which gives the sieve-output
estimates with these constants, and the switched-sums distribution. The positivity of
Chen's constant is classical ([MS2017] cites Halberstam–Richert, ch. 11); nothing here
is new. -/
theorem chenMargin_ge : (1 : ℝ) / 100 ≤ chenMargin (1 / 1000) := by
  rw [chenMargin_eq]
  have hJ1 := chenG_integral_lower_le
  have hJ2 : Real.log (298103 / 100000) ≤ (109226889 / 100000000 : ℝ) :=
    log_le_of_le_expPoly (by norm_num) (by norm_num) (by norm_num [expPoly])
  have hD1 := chenD1_integral_le
  have hD2 := chenDelta2_le
  have hf := sieveSmallF0_ge
  have hl : 2 * (69189560 / 100000000 : ℝ) ≤ Real.log (399 / 100) :=
    two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  have hf' : 2 * (69189560 / 100000000 : ℝ) / (499 / 100) ≤ sieveSmallF0 (499 / 100) :=
    le_trans (div_le_div_of_nonneg_right hl (by norm_num)) hf
  linarith

/-- `M(1/1000) > 0`. -/
theorem chenMargin_pos : 0 < chenMargin (1 / 1000) :=
  lt_of_lt_of_le (by norm_num) chenMargin_ge

/-- The un-normalised form: with the factor `2e^γ` of [MS2017]'s `F` and `f` restored,
the comparison is still positive. The sign does not depend on `γ`. -/
theorem chenMargin_unnormalised_pos :
    0 < 2 * Real.exp Real.eulerMascheroniConstant * chenMargin (1 / 1000) :=
  mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) chenMargin_pos

end PsiQ2.ChenMargin
