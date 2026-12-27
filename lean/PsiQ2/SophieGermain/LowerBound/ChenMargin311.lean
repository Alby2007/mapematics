import PsiQ2.SophieGermain.LowerBound.SwitchedGrid311

/-!
# Brief 110, WS3: the margin at `(α, θ₁) = (3/11, 579/1000)` with the `j = 1` grid density

New file; no frozen declaration is edited. This proves, with no premises,

`1/100 ⩽ chenMarginDiagL (3/11) (579/1000) D₁³¹¹`, `D₁³¹¹ = 8484/100000`,

i.e. `1/100 ⩽ 2f₀(6369/3000) − 2·(6·(3/11)·F₀(2.994)·D₁³¹¹)` (doubled units). The branches
(our analysis, checked here in Lean):

* `s = θ₁/α = 6369/3000 = 2.123 ∈ [2, 4]`, so `f₀(s) = log(s − 1)/s = log(3369/3000)/s`
  (`sieveSmallF0_of_mem`); `log(1.123) ⩾ 2·29/500 = 0.116` by `two_mul_le_log_of` (the true value
  is `0.1160037…`);
* `6·(499/1000) = 2.994 ⩽ 3`, so `F₀(2.994) = 1/2.994` exactly (`sieveF0_of_le`).

The doubled bracket is at least `0.109278`; the switched part is `≈ 0.092740`; so the excess is
at least `≈ 0.016538`, against the budget `1/100`: **slack about `0.0065`** (doubled units; the
decision point of the brief, a margin below `1/100`, does not apply). The exact density
`δ₂(3/11) = 0.076201` would give `0.025987`. A constant comparison, not a count; it assumes
nothing about `H` and says nothing about primes.
-/

namespace PsiQ2.ChenMargin311

open Real PsiQ2.ChenMargin PsiQ2.ChenMarginLevel PsiQ2.SwitchedGrid311

/-- `θ₁/α = (579/1000)/(3/11) = 6369/3000`. -/
theorem cm311_arg : (579 / 1000 : ℝ) / (3 / 11) = 6369 / 3000 := by norm_num

/-- `f₀(6369/3000) ⩾ 2·(29/500)/(6369/3000)`, on the branch `f₀(s) = log(s − 1)/s`, `s ∈ [2, 4]`. -/
theorem cm311_sieveSmallF0_ge :
    2 * (29 / 500 : ℝ) / (6369 / 3000) ≤ sieveSmallF0 (6369 / 3000) := by
  rw [sieveSmallF0_of_mem (by norm_num) (by norm_num)]
  have hl : 2 * (29 / 500 : ℝ) ≤ Real.log (6369 / 3000 - 1) := by
    rw [show (6369 / 3000 : ℝ) - 1 = 3369 / 3000 by norm_num]
    exact two_mul_le_log_of (by norm_num) (by norm_num) (by norm_num [expPoly])
  exact div_le_div_of_nonneg_right hl (by norm_num)

/-- `F₀(6·(499/1000)) = 1/(2994/1000)`, on the branch `F₀(s) = 1/s` for `s ⩽ 3`. -/
theorem cm311_F0 : sieveF0 (6 * (499 / 1000)) = 1 / (2994 / 1000) := by
  rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
  exact sieveF0_of_le (by norm_num)

/-- **The margin at `(3/11, 579/1000)` with the grid density `D₁³¹¹`**: at least the budget
`1/100` (doubled units). Unconditional; a constant comparison, not a count. -/
theorem chenMargin311_ge :
    (1 : ℝ) / 100 ≤ chenMarginDiagL (3 / 11) (579 / 1000) switchedDensity311 := by
  unfold chenMarginDiagL switchedDensity311
  rw [cm311_arg, cm311_F0]
  have h1 := cm311_sieveSmallF0_ge
  norm_num at h1 ⊢
  linarith

end PsiQ2.ChenMargin311
