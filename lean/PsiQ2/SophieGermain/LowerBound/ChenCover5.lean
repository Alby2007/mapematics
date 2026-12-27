import PsiQ2.SophieGermain.LowerBound.ChenNumericsGen

/-!
# Brief 116, WS0: the cover lemma at threshold `1 + 10⁻⁵`

`ChenNumericsGen.four_mul_add_three_lt_of_tc` is stated at the threshold `2001/2000` (its
proof does not depend on the value: any threshold above `1` holds eventually). This file is
that lemma again at the threshold `100001/100000`, with the proof copied and the numerals
changed, for the grids of Brief 116 (notes §70.3: the finer grids need a cover threshold
closer to `1`). The existing file is not touched. Unconditional; inequalities about explicit
real numbers.
-/

namespace PsiQ2.ChenCover5

open Real Filter

/-- Eventually `4x + 3 < x^{100001/100000}`. -/
theorem eventually_four_mul_add_three_lt_tc5 :
    ∀ᶠ x : ℕ in atTop, 4 * (x : ℝ) + 3 < (x : ℝ) ^ ((100001 : ℝ) / 100000) := by
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 100000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 8, eventually_ge_atTop 1] with x hx hx1
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have : (x : ℝ) ^ ((100001 : ℝ) / 100000) = x * x ^ ((1 : ℝ) / 100000) := by
    rw [show (100001 : ℝ) / 100000 = 1 + 1 / 100000 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  rw [this]
  nlinarith

/-- **The cover lemma at threshold `100001/100000`**: from `p₁ ⩾ x^a`, `p₂ ⩾ x^b`,
`100001/100000 ⩽ a + 2b` and `4x + 3 < x^{100001/100000}`: `p₁p₂² > 4x + 3`. -/
theorem four_mul_add_three_lt_of_tc5 {x p₁ p₂ : ℕ} {a b : ℝ} (hx : 1 ≤ x)
    (h4 : 4 * (x : ℝ) + 3 < (x : ℝ) ^ ((100001 : ℝ) / 100000))
    (h1 : (x : ℝ) ^ a ≤ p₁) (h2 : (x : ℝ) ^ b ≤ p₂) (hab : 100001 / 100000 ≤ a + 2 * b) :
    4 * (x : ℝ) + 3 < (p₁ : ℝ) * p₂ ^ 2 := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hsq : ((x : ℝ) ^ b) ^ 2 ≤ (p₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hpow : (x : ℝ) ^ ((100001 : ℝ) / 100000) ≤ (x : ℝ) ^ a * ((x : ℝ) ^ b) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  calc 4 * (x : ℝ) + 3 < _ := h4
    _ ≤ _ := hpow
    _ ≤ (p₁ : ℝ) * p₂ ^ 2 := mul_le_mul h1 hsq (by positivity) (by positivity)

end PsiQ2.ChenCover5
