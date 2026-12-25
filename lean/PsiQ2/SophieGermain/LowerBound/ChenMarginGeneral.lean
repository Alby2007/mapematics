import PsiQ2.SophieGermain.LowerBound.ChenMargin

/-!
# Brief 97, WS1: Chen's margin as a function of the exponents

`ChenMargin.lean` (Brief 73) defines Chen's constant comparison `chenMargin ε` at the
sifting exponent `α = 1/10` and the switching exponent `β = 1/3 − ε`. This file defines
the same comparison for general `(α, β, ε)`,

`M(α, β, ε) = f₀(θ/α) − ½∫_α^β F₀((θ − t)/α) dt/t − 6α·F₀(6θ)·(½δ₁(α, β) + δ₂(β))`,

with `θ = 1/2 − ε`, and the densities `δ₁(α, β)` and `δ₂(β)` of the triples with
`p₁ ∈ [x^α, x^β)`, `p₂ ⩾ x^β` and with `x^β ⩽ p₁ ⩽ x^{1/3}`.

The pieces are the project's own:
* `f₀(θ/α)` is the lower linear sieve at level `x^θ` and sifting level `x^α`;
* the `S₂` integral is the upper sieve on the pieces `A_p`, `p ∈ [x^α, x^β)`;
* the switched term is the upper sieve on the switched sums at sifting level
  `x^{1/6}` (`ySw`), level `x^θ` (so `s = 6θ`), renormalised by
  `V(x^{1/6})/V(x^α) → 6α`. Brief 76 proves this ratio at `α = 1/10`
  (`V1_ratio_tendsto_chen`, the `3/5`).

**The fidelity anchor** is `chenMarginGen_tenth`: at `α = 1/10`, `β = 1/3 − ε` the general
margin **is** `chenMargin ε`, for every `ε`. So `chenMargin_ge` is the case
`α = 1/10` of this definition (`chenMarginGen_tenth_ge`).

Since `F₀(s) = 1/s` for `s ⩽ 3`, the switched coefficient is `6α·F₀(6θ) = α/θ` for
`0 < θ ⩽ 1/2` (`switched_coeff_eq`). That is the coefficient `(α/θ₃)` of
`tools/chen_exponent/margin_levels.py` at three equal levels `θ`; notes §52.1 records the
comparison.

Everything here is **unconditional**: identities between explicit real functions. By
itself it proves nothing about primes; nothing here is new.
-/

namespace PsiQ2.ChenMarginGeneral

open Real intervalIntegral MeasureTheory Set PsiQ2.ChenMargin

/-! ### Definitions -/

/-- The density `δ₁(α, β)` of the triples `p₁p₂p₃` with `p₁ ∈ [x^α, x^β)` and
`p₂ ∈ [x^β, (x/p₁)^{1/2}]`. -/
noncomputable def chenDelta1Gen (α β : ℝ) : ℝ :=
  ∫ a₁ in α..β, ∫ a₂ in β..((1 - a₁) / 2), 1 / (a₁ * a₂ * (1 - a₁ - a₂))

/-- The density `δ₂(β)` of the triples with `x^β ⩽ p₁ ⩽ p₂ ⩽ (x/p₁)^{1/2}`. -/
noncomputable def chenDelta2Gen (β : ℝ) : ℝ :=
  ∫ a₁ in β..(1 / 3 : ℝ), ∫ a₂ in a₁..((1 - a₁) / 2), 1 / (a₁ * a₂ * (1 - a₁ - a₂))

/-- **Chen's margin for general exponents**, normalised by `2e^γ`: sifting exponent `α`,
switching exponent `β`, level slack `ε` (sieve level `x^{1/2 − ε}`). -/
noncomputable def chenMarginGen (α β ε : ℝ) : ℝ :=
  sieveSmallF0 ((1 / 2 - ε) / α)
    - 1 / 2 * (∫ t in α..β, sieveF0 ((1 / 2 - ε - t) / α) / t)
    - 6 * α * sieveF0 (6 * (1 / 2 - ε)) * (1 / 2 * chenDelta1Gen α β + chenDelta2Gen β)

/-! ### The reduction to Brief 73's margin -/

theorem chenDelta1Gen_tenth (ε : ℝ) : chenDelta1Gen (1 / 10) (1 / 3 - ε) = chenDelta1 ε := rfl

theorem chenDelta2Gen_tenth (ε : ℝ) : chenDelta2Gen (1 / 3 - ε) = chenDelta2 ε := rfl

/-- **The fidelity anchor**: at `α = 1/10` and `β = 1/3 − ε` the general margin is Brief
73's `chenMargin ε`, for every `ε`. -/
theorem chenMarginGen_tenth (ε : ℝ) : chenMarginGen (1 / 10) (1 / 3 - ε) ε = chenMargin ε := by
  unfold chenMarginGen chenMargin
  rw [chenDelta1Gen_tenth, chenDelta2Gen_tenth]
  have h1 : (1 / 2 - ε) / (1 / 10 : ℝ) = 5 - 10 * ε := by ring
  have h2 : (6 : ℝ) * (1 / 10) = 3 / 5 := by norm_num
  have h3 : (6 : ℝ) * (1 / 2 - ε) = 3 - 6 * ε := by ring
  have h4 : (∫ t in (1 / 10 : ℝ)..(1 / 3 - ε), sieveF0 ((1 / 2 - ε - t) / (1 / 10)) / t) =
      ∫ t in (1 / 10 : ℝ)..(1 / 3 - ε), sieveF0 (5 - 10 * ε - 10 * t) / t := by
    refine integral_congr fun t _ => ?_
    congr 2
    ring
  rw [h1, h2, h3, h4]

/-- The parameters of the frozen chain: `chenMarginGen (1/10) (997/3000) (1/1000)` is
`chenMargin (1/1000)`. -/
theorem chenMarginGen_chain :
    chenMarginGen (1 / 10) (997 / 3000) (1 / 1000) = chenMargin (1 / 1000) := by
  rw [← chenMarginGen_tenth]
  norm_num

/-- Brief 73's bound, read through the general margin. -/
theorem chenMarginGen_tenth_ge : (1 : ℝ) / 100 ≤ chenMarginGen (1 / 10) (997 / 3000) (1 / 1000) :=
  chenMarginGen_chain ▸ chenMargin_ge

/-- **The switched coefficient**: `6α·F₀(6θ) = α/θ` for `0 < θ ⩽ 1/2`, since
`F₀(s) = 1/s` for `s ⩽ 3`. This is `margin_levels.py`'s `α/θ₃` at equal levels. -/
theorem switched_coeff_eq (α θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    6 * α * sieveF0 (6 * θ) = α / θ := by
  rw [sieveF0_of_le (by linarith)]
  field_simp

/-! ### The densities as single integrals -/

/-- **`δ₁(α, β)` as a single integral**: `∫_α^β log((1 − a − β)/β)/(a(1 − a)) da`, for
`0 < α ⩽ β ⩽ 1/3`. -/
theorem chenDelta1Gen_eq {α β : ℝ} (h0 : 0 < α) (hab : α ≤ β) (hb : β ≤ 1 / 3) :
    chenDelta1Gen α β = ∫ a in α..β, Real.log ((1 - a - β) / β) / (a * (1 - a)) := by
  unfold chenDelta1Gen
  refine integral_congr fun a ha => ?_
  rw [uIcc_of_le hab] at ha
  obtain ⟨ha1, ha2⟩ := ha
  rw [inner_integral_eq a β ((1 - a) / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)]
  have hc : 1 - a ≠ 0 := by linarith
  have e1 : (1 - a) / 2 / (1 - a - (1 - a) / 2) = 1 := by
    rw [show 1 - a - (1 - a) / 2 = (1 - a) / 2 by ring]
    exact div_self (by positivity)
  rw [e1, Real.log_one, zero_sub, ← Real.log_inv, inv_div]

/-- **`δ₂(β)` as a single integral**: `∫_β^{1/3} log((1 − 2a)/a)/(a(1 − a)) da`, for
`0 < β ⩽ 1/3`. -/
theorem chenDelta2Gen_eq {β : ℝ} (h0 : 0 < β) (hb : β ≤ 1 / 3) :
    chenDelta2Gen β = ∫ a in β..(1 / 3 : ℝ), Real.log ((1 - 2 * a) / a) / (a * (1 - a)) := by
  unfold chenDelta2Gen
  refine integral_congr fun a ha => ?_
  rw [uIcc_of_le hb] at ha
  obtain ⟨ha1, ha2⟩ := ha
  rw [inner_integral_eq a a ((1 - a) / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)]
  have hc : 1 - a ≠ 0 := by linarith
  have e1 : (1 - a) / 2 / (1 - a - (1 - a) / 2) = 1 := by
    rw [show 1 - a - (1 - a) / 2 = (1 - a) / 2 by ring]
    exact div_self (by positivity)
  rw [e1, Real.log_one, zero_sub, ← Real.log_inv, inv_div]
  congr 2
  ring

end PsiQ2.ChenMarginGeneral
