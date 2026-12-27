import PsiQ2.SophieGermain.LowerBound.ChenDiagonal

/-!
# Brief 109, WS3: the margin with the lower-sieve level as a parameter

New file; no frozen declaration is edited. The assembly's margin hypothesis `hm`
(`chenCountGen_lower_of`) is the inequality, in doubled units,

`c + 2·(6α·F₀(6·(499/1000))·(½D₀ + D₁)) ⩽ 2f₀((499/1000)/α) − ∫_α^β F₀((499/1000 − t)/α)/t dt`.

Here the lower-sieve level `499/1000` is replaced by a parameter `θ₁` **in the `S₁` term only**:
the `S₂` integral and the switched coefficient keep the library's level `499/1000` (the `S₂`
upper bound is at that level, and the switched sieve is the upper linear sieve at
`(x^{1/6})^{2.994}`). With the `S₁` bound an input (WS4), `θ₁` is free, so Brief 108's
`chenMainGenWF_lower` can supply any `θ₁ < θ_H`.

* `chenMarginGenL α β θ₁ D`: `2f₀(θ₁/α) − ∫_α^β F₀((499/1000 − t)/α)/t dt −
  2·6α·F₀(6·(499/1000))·(½D₀ + D₁)` — the bracket of the `β > α` assembly minus its switched
  part;
* `chenMarginDiagL α θ₁ D₁`: the same at `β = α`, where the integral vanishes and only `D₁`
  (the `j = 1` mass density) remains;
* consistency: at `θ₁ = 499/1000` and `D = (δ₁, δ₂)`, `chenMarginGenL` is
  `2·chenMarginGen α β (1/1000)` (`two_chenMarginGen_eq`); on the diagonal `δ₁(α, α) = 0`, so
  `chenMarginDiagL α (499/1000) δ₂(α) = 2·chenMarginGen α α (1/1000)`.

Unconditional: identities between explicit real functions. Nothing here is new, concerns primes
or asserts a count.
-/

namespace PsiQ2.ChenMarginLevel

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin PsiQ2.ChenMarginGeneral

/-- **The margin at a level parameter** (`β > α`, doubled units, switched part included):
`2f₀(θ₁/α) − ∫_α^β F₀((499/1000 − t)/α)/t dt − 2·(6α·F₀(6·(499/1000))·(½D₀ + D₁))`. The
assembly hypothesis is `c ⩽ chenMarginGenL α β θ₁ D`. -/
noncomputable def chenMarginGenL (α β θ₁ : ℝ) (D : Fin 2 → ℝ) : ℝ :=
  2 * sieveSmallF0 (θ₁ / α) - (∫ t in α..β, sieveF0 ((499 / 1000 - t) / α) / t) -
    2 * (6 * α * sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1))

/-- **The diagonal margin at a level parameter**: `2f₀(θ₁/α) − 2·(6α·F₀(6·(499/1000))·D₁)`.
The assembly hypothesis is `c ⩽ chenMarginDiagL α θ₁ D₁`. -/
noncomputable def chenMarginDiagL (α θ₁ D₁ : ℝ) : ℝ :=
  2 * sieveSmallF0 (θ₁ / α) - 2 * (6 * α * sieveF0 (6 * (499 / 1000)) * D₁)

/-- The assembly hypothesis `hm` of `chenCountGen_lower_of`, read as a margin. -/
theorem le_chenMarginGenL_iff {α β θ₁ c : ℝ} {D : Fin 2 → ℝ} :
    c + 2 * (6 * α * sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1)) ≤
        2 * sieveSmallF0 (θ₁ / α) - (∫ t in α..β, sieveF0 ((499 / 1000 - t) / α) / t) ↔
      c ≤ chenMarginGenL α β θ₁ D := by
  unfold chenMarginGenL
  constructor <;> intro h <;> linarith

/-- The diagonal hypothesis: `c + 2·6α·F₀·D₁ ⩽ 2f₀(θ₁/α)` is `c ⩽ chenMarginDiagL α θ₁ D₁`. -/
theorem le_chenMarginDiagL_iff {α θ₁ D₁ c : ℝ} :
    c + 2 * (6 * α * sieveF0 (6 * (499 / 1000)) * D₁) ≤ 2 * sieveSmallF0 (θ₁ / α) ↔
      c ≤ chenMarginDiagL α θ₁ D₁ := by
  unfold chenMarginDiagL
  constructor <;> intro h <;> linarith

/-- **Consistency (`β > α`)**: at `θ₁ = 499/1000` and `D = (δ₁, δ₂)` the margin is
`2·chenMarginGen α β (1/1000)`. -/
theorem chenMarginGenL_level (α β : ℝ) :
    chenMarginGenL α β (499 / 1000) (fun j => if j = 0 then chenDelta1Gen α β else chenDelta2Gen β) =
      2 * chenMarginGen α β (1 / 1000) := by
  have e : (1 : ℝ) / 2 - 1 / 1000 = 499 / 1000 := by norm_num
  unfold chenMarginGenL chenMarginGen
  simp only [e, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- On the diagonal the interval integral over `[α, α]` is `0`. -/
theorem integral_diag (α : ℝ) :
    (∫ t in α..α, sieveF0 ((499 / 1000 - t) / α) / t) = 0 := intervalIntegral.integral_same

/-- `δ₁(α, α) = 0`: the range of `p₁ ∈ [x^α, x^α)` is empty. -/
theorem chenDelta1Gen_diag (α : ℝ) : chenDelta1Gen α α = 0 := by
  unfold chenDelta1Gen
  exact intervalIntegral.integral_same

/-- The diagonal margin is the general one at `β = α` with `D₀ = 0`: the integral vanishes. -/
theorem chenMarginGenL_diag (α θ₁ D₁ : ℝ) :
    chenMarginGenL α α θ₁ (fun j => if j = 0 then 0 else D₁) = chenMarginDiagL α θ₁ D₁ := by
  unfold chenMarginGenL chenMarginDiagL
  rw [integral_diag]
  simp

/-- **Consistency (diagonal)**: at `θ₁ = 499/1000` and `D₁ = δ₂(α)` the diagonal margin is
`2·chenMarginGen α α (1/1000)`. -/
theorem chenMarginDiagL_level (α : ℝ) :
    chenMarginDiagL α (499 / 1000) (chenDelta2Gen α) = 2 * chenMarginGen α α (1 / 1000) := by
  have e : (1 : ℝ) / 2 - 1 / 1000 = 499 / 1000 := by norm_num
  unfold chenMarginDiagL chenMarginGen
  rw [chenDelta1Gen_diag]
  simp only [e]
  rw [integral_diag]
  ring

end PsiQ2.ChenMarginLevel
