import PsiQ2.SophieGermain.LowerBound.ChenMarginLevel
import PsiQ2.SophieGermain.LowerBound.SwitchedSieveGenL
import PsiQ2.SophieGermain.LowerBound.ChenMainTermsWF

/-!
# Brief 109, WS4: the Chen assembly with the lower sieve at a level parameter, on and off the
diagonal

New file; no frozen declaration is edited. `chenCountGen_lower_of` (Brief 102) derives the `S₁`
lower bound at level `499/1000` internally and needs `α < β`, `α ⩽ 1/6`, `α + β ⩽ 499/1000`.
Here the `S₁` lower bound is an **input**,

`hS1 : ∀ η > 0, ∀ᶠ x, X₁·V₁(x^α)·(2e^γ·f₀(θ₁/α) − η) ⩽ S1Gen α x`,

exactly the conclusion shape of `chenMainGen_lower` (at `θ₁ = 499/1000`) and of Brief 108's
`chenMainGenWF_lower` (at any `θ₁ < θ_H`, under the open `H`). Nothing else changes level: the
`S₂` upper bound and the switched upper bound keep `499/1000`.

* `dyadicWeightedGen_ge_abstract`: the budget arithmetic once, for any `α, β`, any real inputs
  `f, I, B`, and the three bounds on `S₁`, `S₂`, `½T₀ + T₁`;
* `chenCountGenL_lower_of` (`β > α`, `α ⩽ 1/5`) and `chenCountDiagL_lower_of` (`β = α`,
  `1/5 ⩽ α ⩽ 1995/6000`, `4α ⩾ 201/200`): the counts with the margin hypotheses
  `c ⩽ chenMarginGenL α β θ₁ D`, `c ⩽ chenMarginDiagL α θ₁ D₁` (`ChenMarginLevel.lean`);
* **consistency**: `chenCountGen_lower_of_viaL` re-derives `chenCountGen_lower_of`'s statement
  from the level-parameter assembly at `θ₁ = 499/1000` (`hS1` from `chenMainGen_lower`), and
  `chenCount8_lower_of_viaL` re-derives Brief 100's `chenCount8_lower_of` statement from it;
* `chenCount311_lower_of_margin`: **conditional on the open `wellFactorableLevel_obligation
  (29/50)`**, the diagonal assembly at `(α, θ₁) = (3/11, 579/1000)`, with the margin as an
  explicit premise. The margin is **not** verified here; Brief 110 supplies it.

`H` is not proved. Every statement here is an inequality about counts of primes `p` with
`Ω(2p + 1) ⩽ 2` and all prime factors at least `X^α`; the count at `X^{3/11}` is a conditional
conclusion of `chenCount311_lower_of_margin` **given** its margin hypothesis, which this brief
does not establish. Nothing here is evidence toward the Sophie Germain conjecture, and nothing
is new.
-/

namespace PsiQ2.ChenAssemblyL

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.ChenPositiveCount PsiQ2.ChenMainTerms
  PsiQ2.ChenParamsGen PsiQ2.ChenMainTermsGen PsiQ2.ChenSmallTermGen
  PsiQ2.SwitchedDistributionGen PsiQ2.SwitchedSieveGen PsiQ2.ChenCount PsiQ2.ChenDyadic8
  PsiQ2.ChenAssemblyGen PsiQ2.ChenDiagonal PsiQ2.ChenMarginLevel PsiQ2.SwitchedSieveGenL
  PsiQ2.SwitchedSieve PsiQ2.SwitchedMassGen PsiQ2.SwitchedBVGen PsiQ2.SwitchedGrid8
  PsiQ2.WellFactorableHyp PsiQ2.ChenMainTermsWF

/-! ### The abstract budget arithmetic -/

/-- **The quantitative positivity from three abstract bounds**: if `S₁ ⩾ X₁V₁(E f − η)`,
`S₂ ⩽ X₁V₁(E I + η)`, `½T₀ + T₁ ⩽ X₁V₁·E(B + η)` (`E = 2e^γ`, every `η > 0`, eventually) and
`c + 2B ⩽ 2f − I` with `c > 0`, then eventually `vConst·E·c/4 · x/(log x)² ⩽ Σ_p w(2p + 1)`.
The budget split is that of `dyadicWeightedGen_ge_quant`: `Ec/8` on `S₁`, `Ec/8` on `S₂`,
`c/16` on the switched part. Unconditional. -/
theorem dyadicWeightedGen_ge_abstract {α β f I B c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hc : 0 < c) (hm : c + 2 * B ≤ 2 * f - I)
    (hS1 : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) * (2 * Real.exp Real.eulerMascheroniConstant * f - η) ≤
        (S1Gen α x : ℝ))
    (hS2 : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (S2Gen α β x : ℝ) ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * I + η))
    (hT : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      1 / 2 * switchedTGen α β 0 x + switchedTGen α β 1 x ≤
        msLogWeightSum x * V1 (zChenGen α x) * (2 * Real.exp Real.eulerMascheroniConstant) *
          (B + η)) :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 * x /
      Real.log x ^ 2 ≤ dyadicWeightedGen α β x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  filter_upwards [hS1 (E * c / 8) (by positivity), hS2 (E * c / 8) (by positivity),
    hT (c / 16) (by positivity), eventually_ge_atTop 3] with x h1 h2 hT' hx3
  have hx2 : 2 ≤ x := by omega
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 / 2 * x / Real.log x ≤ msLogWeightSum x := msLogWeightSum_ge_half x hx2
  have hV : vConst / Real.log x ≤ V1 (zChenGen α x) := V1_zChenGen_ge hα0 hα1 hx2
  have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX
  have hXV0 : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX0 (V1_pos _).le
  have hXV : vConst * x / (2 * Real.log x ^ 2) ≤ msLogWeightSum x * V1 (zChenGen α x) := by
    calc vConst * x / (2 * Real.log x ^ 2) =
          (1 / 2 * x / Real.log x) * (vConst / Real.log x) := by field_simp
      _ ≤ msLogWeightSum x * V1 (zChenGen α x) :=
          mul_le_mul hX hV (div_nonneg vConst_pos.le hL0.le) hX0
  have hdec := dyadicWeightedGen_ge α β x
  set XV := msLogWeightSum x * V1 (zChenGen α x) with hXVdef
  have hXVm : XV * E * (c + 2 * B) ≤ XV * E * (2 * f - I) :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg hXV0 hE0.le)
  have hlow : XV * E * (c / 2) ≤ dyadicWeightedGen α β x := by
    nlinarith
  have hfin : vConst * E * c / 4 * x / Real.log x ^ 2 ≤ XV * E * (c / 2) := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E * (c / 2) by positivity)
    calc vConst * E * c / 4 * x / Real.log x ^ 2 =
          vConst * x / (2 * Real.log x ^ 2) * (E * (c / 2)) := by field_simp; ring
      _ ≤ XV * (E * (c / 2)) := h
      _ = XV * E * (c / 2) := by ring
  linarith

/-! ### `β > α`, level parameter -/

/-- **The quantitative positivity at `(α, β)` with `β > α` and the `S₁` level `θ₁`**, conditional
on `linearSieve_obligation` and `siegelWalfisz_obligation`. `dyadicWeightedGen_ge_quant` with
`α ⩽ 1/6` relaxed to `α ⩽ 1/5` and the `S₁` bound an input `hS1` at `θ₁`. -/
theorem dyadicWeightedGenL_ge_quant (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) {α β θ₁ : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α < β)
    (hα5 : α ≤ 1 / 5) (hab : 2 / 5 ≤ α + β) (hβθ : α + β ≤ 499 / 1000)
    (h6 : 499 / 1000 ≤ 6 * α) (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 1995 / 6000)
    (hS1 : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ₁ / α) - η) ≤
          (S1Gen α x : ℝ))
    (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c) (hm : c ≤ chenMarginGenL α β θ₁ D) :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 * x /
      Real.log x ^ 2 ≤ dyadicWeightedGen α β x := by
  have hα0 : 0 < α := by linarith
  refine dyadicWeightedGen_ge_abstract hα0 (by linarith) hc ?_ hS1
    (chenSmallGen_upper hLS hSW hα0 hαβ hβθ h6)
    (switchedSumGenL_upper hLS hSW hα hαβ.le hα5 hab hβ1 hβ2 D hD hmass)
  have := (le_chenMarginGenL_iff (α := α) (β := β) (θ₁ := θ₁) (c := c) (D := D)).mpr hm
  exact this

open scoped Classical in
/-- **The count at `(α, β)`, `β > α`, with the `S₁` level `θ₁` as a parameter.**
`chenCountGen_lower_of` with `α ⩽ 1/6` relaxed to `α ⩽ 1/5` and the `S₁` bound an input. -/
theorem chenCountGenL_lower_of (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α β θ₁ : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α < β) (hα5 : α ≤ 1 / 5) (hab : 2 / 5 ≤ α + β)
    (hβθ : α + β ≤ 499 / 1000) (h6 : 499 / 1000 ≤ 6 * α) (hβ1 : 1 / 4 ≤ β)
    (hβ2 : β ≤ 1995 / 6000) (hnum : 201 / 200 ≤ α + 3 * β)
    (hS1 : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ₁ / α) - η) ≤
          (S1Gen α x : ℝ))
    (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c) (hm : c ≤ chenMarginGenL α β θ₁ D) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c / (1 / 100) * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) *
          (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ α ≤ r).card : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hK1 : 0 < vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 := by
    have := vConst_pos; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((dyadicWeightedGenL_ge_quant hLS hSW hα hαβ hα5 hab hβθ h6 hβ1 hβ2 hS1 D hD hmass hc hm).and
      ((excGen_bound_small hα0 (half_pos hK1)).and
        ((NS_lt_zGen_mul_yGen_cubeGen hα0 hnum).and (eventually_ge_atTop 2))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hW, hE, hN, hX2⟩ := hX₀ X hX
  have hcnt := dyadicWeightedGen_sub_exc_le hαβ.le hX2 hN
  have hexc : 2 * ((dyadicExcGen α β X).card : ℝ) ≤
      2 * (4 * (X : ℝ) + 1) / ((zGen α X : ℝ) - 1) := by
    have := card_dyadicExcGen_le (β := β) hα0 hX2
    rw [mul_div_assoc]
    linarith
  rw [count_const_eq]
  linarith

/-! ### Consistency with Briefs 100 and 102 -/

open scoped Classical in
/-- **Consistency**: `chenCountGen_lower_of`'s statement, derived from the level-parameter
assembly at `θ₁ = 499/1000`, with `hS1` from `chenMainGen_lower`. -/
theorem chenCountGen_lower_of_viaL (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation)
    {α β : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α < β) (hα6 : α ≤ 1 / 6) (hab : 2 / 5 ≤ α + β)
    (hβθ : α + β ≤ 499 / 1000) (h6 : 499 / 1000 ≤ 6 * α) (hβ1 : 1 / 4 ≤ β)
    (hβ2 : β ≤ 1995 / 6000) (hnum : 201 / 200 ≤ α + 3 * β)
    (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c)
    (hm : c + 2 * (6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1)) ≤
      2 * ChenMargin.sieveSmallF0 ((499 / 1000) / α) -
        (∫ t in α..β, ChenMargin.sieveF0 ((499 / 1000 - t) / α) / t)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c / (1 / 100) * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) *
          (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ α ≤ r).card : ℝ) := by
  have hα0 : 0 < α := by linarith
  have h2 : 2 ≤ (499 / 1000) / α := by rw [le_div_iff₀ hα0]; linarith
  have h6' : (499 / 1000) / α ≤ 6 := by rw [div_le_iff₀ hα0]; linarith
  exact chenCountGenL_lower_of hLS hSW hα hαβ (by linarith) hab hβθ h6 hβ1 hβ2 hnum
    (chenMainGen_lower hLS hSW hα0 h2 h6') D hD hmass hc (le_chenMarginGenL_iff.mp hm)

open scoped Classical in
/-- **Consistency with Brief 100**: `chenCount8_lower_of`'s statement (as in
`chenCount8_lower_of_gen`), through the level-parameter assembly. -/
theorem chenCount8_lower_of_viaL (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
          Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCountGen_lower_of_viaL hLS hSW (α := 1 / 8) (β := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) SwitchedGrid8.switchedDensity8
    (fun j => by unfold SwitchedGrid8.switchedDensity8; split_ifs <;> norm_num)
    (fun j η hη => SwitchedGrid8.switchedMass8_le hSW j hη) (c := 1 / 100) (by norm_num)
    SwitchedGrid8.chenMarginD8_ge
  refine ⟨X₀, fun X hX => le_trans (le_of_eq ?_) (h X hX)⟩
  ring

/-! ### The diagonal `β = α` -/

/-- **The quantitative positivity on the diagonal**, with the `S₁` level `θ₁`: for
`1/5 ⩽ α ⩽ 1995/6000`, `S₁ ⩾ X₁V₁(E f₀(θ₁/α) − η)`, a density `D₁` for the `j = 1` mass and
`c ⩽ chenMarginDiagL α θ₁ D₁`, eventually `vConst·E·c/4 · x/(log x)² ⩽ Σ_p w(2p + 1)` at
`(α, α)`. Conditional on `linearSieve_obligation` and `siegelWalfisz_obligation`. -/
theorem dyadicWeightedGenDiagL_ge_quant (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) {α θ₁ : ℝ} (hα : 1 / 10 ≤ α) (hα2 : 1 / 5 ≤ α)
    (hα3 : α ≤ 1995 / 6000)
    (hS1 : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ₁ / α) - η) ≤
          (S1Gen α x : ℝ))
    (D₁ : ℝ) (hD : 0 ≤ D₁)
    (hmass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α α 1 x : ℝ) ≤ (D₁ + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c) (hm : c ≤ chenMarginDiagL α θ₁ D₁) :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 * x /
      Real.log x ^ 2 ≤ dyadicWeightedGen α α x := by
  have hα0 : 0 < α := by linarith
  have hE : 0 < 2 * Real.exp Real.eulerMascheroniConstant := by positivity
  refine dyadicWeightedGen_ge_abstract (β := α) (I := 0) (B := 6 * α *
    ChenMargin.sieveF0 (6 * (499 / 1000)) * D₁) hα0 (by linarith) hc ?_ hS1 ?_ ?_
  · have := (le_chenMarginDiagL_iff (α := α) (θ₁ := θ₁) (D₁ := D₁) (c := c)).mpr hm
    linarith
  · intro η hη
    filter_upwards [eventually_ge_atTop 2] with x hx2
    rw [S2Gen_diag]
    have hX0 : 0 ≤ msLogWeightSum x := by
      unfold msLogWeightSum
      refine sum_nonneg fun n hn => div_nonneg zero_le_one (Real.log_nonneg ?_)
      have := (mem_Ico.mp hn).1; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hXV : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX0 (V1_pos _).le
    push_cast
    nlinarith [mul_nonneg hXV hη.le]
  · intro η hη
    have hup := switchedTGen_one_upperL hLS hSW hα (le_refl α) (by linarith) (by linarith) hα3
      D₁ hD hmass ((2 * Real.exp Real.eulerMascheroniConstant) * η) (by positivity)
    filter_upwards [hup] with x hx
    rw [switchedTGen_zero_diag]
    rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
    nlinarith [hx]

open scoped Classical in
/-- **The count on the diagonal `β = α`, with the `S₁` level `θ₁` as a parameter.** For
`1/5 ⩽ α ⩽ 1995/6000` with `4α ⩾ 201/200`, the `S₁` lower bound `hS1` at level `θ₁`, a density
`D₁` for the `j = 1` switched mass and `c ⩽ chenMarginDiagL α θ₁ D₁`: eventually at least
`(c/(1/100))·vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]` have `Ω(2p + 1) ⩽ 2` and every
prime factor of `2p + 1` at least `X^α`. Conditional on `linearSieve_obligation` and
`siegelWalfisz_obligation`; the margin hypothesis is a premise, not verified. -/
theorem chenCountDiagL_lower_of (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α θ₁ : ℝ} (hα : 1 / 10 ≤ α) (hα2 : 1 / 5 ≤ α) (hα3 : α ≤ 1995 / 6000)
    (hnum : 201 / 200 ≤ 4 * α)
    (hS1 : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 (θ₁ / α) - η) ≤
          (S1Gen α x : ℝ))
    (D₁ : ℝ) (hD : 0 ≤ D₁)
    (hmass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α α 1 x : ℝ) ≤ (D₁ + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c) (hm : c ≤ chenMarginDiagL α θ₁ D₁) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c / (1 / 100) * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) *
          (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ α ≤ r).card : ℝ) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((dyadicWeightedGenDiagL_ge_quant hLS hSW hα hα2 hα3 hS1 D₁ hD hmass hc hm).and
      ((NS_lt_zGen_mul_yGen_cube_diag hα0 hnum).and (eventually_ge_atTop 2)))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hW, hN, hX2⟩ := hX₀ X hX
  have hcnt := diag_count_le hX2 hN
  have hpos : 0 ≤ vConst * (2 * Real.exp Real.eulerMascheroniConstant) * c / 4 / 2 * X /
      Real.log X ^ 2 := by
    have := vConst_pos; positivity
  rw [count_const_eq]
  linarith

/-! ### The instance shape at `(3/11, 579/1000)` -/

open scoped Classical in
/-- **The `3/11` diagonal count, conditional on `H` and on a margin premise.** Assume the open
`wellFactorableLevel_obligation (29/50)`. Then, for any density `D₁ ⩾ 0` of the `j = 1`
switched mass at `(3/11, 3/11)` and any `c > 0` with `c ⩽ chenMarginDiagL (3/11) (579/1000) D₁`,
eventually at least `(c/(1/100))·vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]` have
`Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `X^{3/11}`.

**Conditional twice over.** `H` is not proved. The margin hypothesis `hm` is a premise: it is the
numerical inequality `c + 2·(6α·F₀(2.994)·D₁) ⩽ 2f₀(θ₁/α)` at `θ₁ = 579/1000`, whose
verification (the lower bound for `f₀(6369/3000)`, the `j = 1` grid sum `D₁`, and the
inequality itself) is **not done here**. Nothing here asserts that a suitable `D₁` and `c`
exist. -/
theorem chenCount311_lower_of_margin (hH : wellFactorableLevel_obligation (29 / 50))
    (D₁ : ℝ) (hD : 0 ≤ D₁)
    (hmass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen (3 / 11) (3 / 11) 1 x : ℝ) ≤ (D₁ + η) * (2 * x / Real.log x))
    {c : ℝ} (hc : 0 < c) (hm : c ≤ chenMarginDiagL (3 / 11) (579 / 1000) D₁) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c / (1 / 100) * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) *
          (X : ℝ) / Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((3 : ℝ) / 11) ≤ r).card : ℝ) := by
  refine chenCountDiagL_lower_of linearSieve_proved siegelWalfisz_proved (α := 3 / 11)
    (θ₁ := 579 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ D₁ hD hmass
    hc hm
  exact chenMainGenWF_lower hH (θ' := 579 / 1000) (α := 3 / 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end PsiQ2.ChenAssemblyL
