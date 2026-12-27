import PsiQ2.SophieGermain.LowerBound.ChenAssemblyGen

/-!
# Brief 109, WS1: the switched sieve for all `α`, and the `j = 1` box up to `β ⩽ 1995/6000`

New file; no frozen declaration is edited. Brief 99/102's switched side
(`SwitchedSieveGen.lean`, `ChenAssemblyGen.lean`) carries two conditions that are not limits of
the mathematics but of the proofs:

* `α ⩽ 1/6` in `V1_ratio_tendsto_gen`. The Mertens limit `V₁(x^{1/6})/V₁(x^α) → 6α` holds for
  every `0 < α` (`V1_ratio_tendsto_all`: for `α > 1/6` invert `V₁(x^α)/V₁(x^{1/6}) → (1/6)/α`).
  `switched_upper_normalisedGenL` is `switched_upper_normalisedGen` with that hypothesis removed.
* `α ⩽ 1/5` in the boxes. The `j = 1` box `[x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000},
  x^{2002/6000})` lies in the `T₂` triples of `(α, β)` for `β ⩽ 1995/6000` and
  `α ⩽ 2002/6000` (`box_mem_one_genL`, `switchedWGen_one_geL`). The `j = 0` box keeps `α ⩽ 1/5`.

Consistency: `switchedSumGen_upper_viaL` is `switchedSumGen_upper`, re-derived from the
`α ⩽ 1/5` version `switchedSumGenL_upper`.

Conditional on `linearSieve_obligation` and `siegelWalfisz_obligation` where stated (both are
proved in the library). These are upper bounds for switched sums, not counts; nothing here
concerns Sophie Germain primes and nothing is new.
-/

namespace PsiQ2.SwitchedSieveGenL

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.ChenPositiveCount PsiQ2.ChenMainTerms
  PsiQ2.ChenParamsGen PsiQ2.ChenMainTermsGen PsiQ2.ChenSmallTermGen
  PsiQ2.SwitchedDistributionGen PsiQ2.SwitchedSieveGen PsiQ2.ChenCount PsiQ2.ChenDyadic8
  PsiQ2.ChenAssemblyGen PsiQ2.SwitchedSieve PsiQ2.SwitchedMassGen PsiQ2.SwitchedBVGen
  PsiQ2.SwitchedGrid8

variable {α β : ℝ}

/-- **`V₁(x^{1/6})/V₁(x^α) → 6α` for every `0 < α`** (Mertens). Unconditional. For `α ⩽ 1/6` it
is `V1_ratio_tendsto_gen`; for `α > 1/6` the inverse of `V₁(x^α)/V₁(x^{1/6}) → (1/6)/α`. -/
theorem V1_ratio_tendsto_all (hα0 : 0 < α) :
    Tendsto (fun x : ℕ => V1 (ySw x) / V1 (zChenGen α x)) atTop (nhds (6 * α)) := by
  rcases le_total α (1 / 6) with h | h
  · exact V1_ratio_tendsto_gen hα0 h
  · have h1 := V1_ratio_tendsto (a := 1 / 6) (b := α) (by norm_num) h
    have h2 := h1.inv₀ (by positivity)
    have e : ((1 : ℝ) / 6 / α)⁻¹ = 6 * α := by field_simp
    rw [e] at h2
    refine h2.congr fun x => ?_
    unfold ySw zChenGen
    rw [inv_div]

/-- Consistency: the limit of `V1_ratio_tendsto_gen`, from the general one. -/
theorem V1_ratio_tendsto_gen_viaAll (hα0 : 0 < α) (_hα6 : α ≤ 1 / 6) :
    Tendsto (fun x : ℕ => V1 (ySw x) / V1 (zChenGen α x)) atTop (nhds (6 * α)) :=
  V1_ratio_tendsto_all hα0

/-- **The switched sums, normalised, for every `α ⩾ 1/10`**: `switched_upper_normalisedGen` with
`α ⩽ 1/6` removed (through `V1_ratio_tendsto_all`). Same statement otherwise; not a count. -/
theorem switched_upper_normalisedGenL (hLS : linearSieve_obligation) (hα : 1 / 10 ≤ α)
    (hαβ : α ≤ β) (hSD : switchedDistributionGen_obligation α β) (j : Fin 2)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β j x : ℝ))
    (D : ℝ) (hD0 : 0 ≤ D)
    (hmass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D + η) * (2 * x / Real.log x)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedTGen α β j x ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (6 * α * ChenMargin.sieveF0 (2994 / 1000) * D) + η) := by
  intro η hη
  set F := 2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 (2994 / 1000) with hF
  have hF0 : 0 < F := two_exp_sieveF0_pos
  -- the choice of `ε`
  set g : ℝ → ℝ := fun ε => (D + ε) * (1 + ε) * (6 * α + ε) * (F + ε) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hlim : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hgε, hε⟩ := ((hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (g 0) hη))).and
    self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hε
  have hg0 : g 0 = 2 * Real.exp Real.eulerMascheroniConstant *
      (6 * α * ChenMargin.sieveF0 (2994 / 1000) * D) := by rw [hg, hF]; ring
  have hy : Tendsto (fun x : ℕ => ySw x) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hratio := (V1_ratio_tendsto_all (by linarith)).eventually
    (gt_mem_nhds (lt_add_of_pos_right (6 * α) hε))
  filter_upwards [switched_upperGen hLS hα hαβ hSD j hlow ε hε, hmass ε hε,
    div_log_le_msLogWeightSum hε, hratio, hy.eventually_gt_atTop 2, eventually_ge_atTop 2]
    with x hT hW hX hV hy2 hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hVz : 0 < V1 (zChenGen α x) := V1_pos _
  have hVy : 0 < V1 (ySw x) := V1_pos _
  have hVy' : V1 (ySw x) ≤ (6 * α + ε) * V1 (zChenGen α x) := by
    have : V1 (ySw x) / V1 (zChenGen α x) < 6 * α + ε := hV
    rw [div_lt_iff₀ hVz] at this; exact this.le
  have hX0 : 0 ≤ msLogWeightSum x := by
    unfold msLogWeightSum
    refine sum_nonneg fun n hn => div_nonneg zero_le_one (Real.log_nonneg ?_)
    have := (mem_Ico.mp hn).1; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rw [sieveV_P2 x hy2] at hT
  calc switchedTGen α β j x ≤ (switchedWGen α β j x : ℝ) * (1 / 2 * V1 (ySw x)) * (F + ε) := hT
    _ ≤ ((D + ε) * (2 * x / Real.log x)) * (1 / 2 * V1 (ySw x)) * (F + ε) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (by positivity)) ?_
        linarith
    _ = (D + ε) * ((x : ℝ) / Real.log x) * V1 (ySw x) * (F + ε) := by ring
    _ ≤ (D + ε) * ((1 + ε) * msLogWeightSum x) * ((6 * α + ε) * V1 (zChenGen α x)) * (F + ε) := by
        have h1 : 0 ≤ D + ε := by linarith
        have h2 : 0 ≤ F + ε := by linarith
        have h3 : 0 ≤ (x : ℝ) / Real.log x := by positivity
        gcongr
    _ = msLogWeightSum x * V1 (zChenGen α x) * g ε := by rw [hg]; ring
    _ ≤ msLogWeightSum x * V1 (zChenGen α x) * (g 0 + η) :=
        mul_le_mul_of_nonneg_left hgε.le (mul_nonneg hX0 hVz.le)
    _ = _ := by rw [hg0]


/-! ### The `j = 1` box -/

/-- Brief 75's `T₂` box `[x^{1995/6000}, x^{1996/6000}) × [x^{1997/6000}, x^{2002/6000})` lies in
`T₂` at `(α, β)` for `α ⩽ 2002/6000` and `β ⩽ 1995/6000`. `box_mem_one_gen` with `α ⩽ 1/5`
relaxed. -/
theorem box_mem_one_genL {α β : ℝ} (hα : α ≤ 2002 / 6000) (hβ : β ≤ 1995 / 6000) :
    ∀ᶠ x : ℕ in atTop, ∀ p₁ ∈ piece box1a x 0, ∀ p₂ ∈ piece box1b x 0,
      ∀ p₃ ∈ fiberPrimes x (p₁ * p₂), (p₁, p₂, p₃) ∈ switchedTriplesGen α β 1 x (p₁ * p₂ * p₃) := by
  filter_upwards [eventually_ge_atTop 1] with x hx p₁ h1 p₂ h2 p₃ h3
  obtain ⟨hp1, hl1, hu1⟩ := mem_primesRange.mp h1
  obtain ⟨hp2, hl2, hu2⟩ := mem_primesRange.mp h2
  simp only [box1a, box1b, ite_true] at hl1 hu1 hl2 hu2
  have hq : 1 ≤ p₁ * p₂ := Nat.mul_pos hp1.pos hp2.pos
  have hqs := prod_le_rpow_of_piece hx h1 h2
  simp only [box1a, box1b, one_ne_zero, ite_false] at hqs
  have hp3 := rpow_le_of_mem_fiber hx hq h3 hqs
  have h12 : (p₁ : ℝ) ≤ p₂ := hu1.le.trans ((rpow_le_of_le_exp hx (by norm_num)).trans hl2)
  rw [mem_switchedTriplesGen_one_real]
  refine ⟨hp1, hp2, (Finset.mem_filter.mp h3).2, rfl,
    (rpow_le_of_le_exp hx hβ).trans hl1, by exact_mod_cast h12, ?_,
    (rpow_le_of_le_exp hx (by linarith)).trans hp3⟩
  exact (sq_mul_lt_rpow hx hu1 hu2).le.trans (rpow_le_four_mul_add_three hx (by norm_num))


/-- **The `j = 1` lower bound `W₁ ⩾ c·x/log x`** for `α ⩽ 2002/6000`, `β ⩽ 1995/6000`;
conditional on `siegelWalfisz_obligation`. -/
theorem switchedWGen_one_geL (hSW : siegelWalfisz_obligation) (hα : α ≤ 2002 / 6000)
    (hβ : β ≤ 1995 / 6000) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * x / Real.log x ≤ (switchedWGen α β 1 x : ℝ) :=
  switchedWGen_ge_of_box hSW α β 1 box1a box1b (by norm_num [box1a])
    (by norm_num [box1a]) (by norm_num [box1b]) (by norm_num [box1b])
    (by norm_num [box1a, box1b]) (box_mem_one_genL hα hβ)

/-- **The `j = 1` switched sum, upper bound**, from a density bound `D` for `W₁`: eventually
`T₁ ⩽ X₁·V₁(x^α)·(2e^γ·6α·F₀(2.994)·D + η)`. Conditional on `linearSieve_obligation` and
`siegelWalfisz_obligation`; for `1/10 ⩽ α ⩽ β`, `2/5 ⩽ α + β`, `α ⩽ 2002/6000`,
`β ⩽ 1995/6000`. Not a positive count. -/
theorem switchedTGen_one_upperL (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hα : 1 / 10 ≤ α) (hαβ : α ≤ β) (hab : 2 / 5 ≤ α + β) (hα2 : α ≤ 2002 / 6000)
    (hβ2 : β ≤ 1995 / 6000) (D : ℝ) (hD : 0 ≤ D)
    (hmass : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β 1 x : ℝ) ≤ (D + η) * (2 * x / Real.log x)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      switchedTGen α β 1 x ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (6 * α * ChenMargin.sieveF0 (2994 / 1000) * D) + η) :=
  switched_upper_normalisedGenL hLS hα hαβ
    (SwitchedBVGen.switchedDistributionGen_of_siegelWalfisz hSW hα hαβ hab) 1
    (switchedWGen_one_geL hSW hα2 hβ2) D hD hmass

/-! ### Both pieces, `α ⩽ 1/5` -/

/-- **The switched part at `(α, β)`**, `α ⩽ 1/5` (not `1/6`): `switchedSumGen_upper` through
`switched_upper_normalisedGenL`. -/
theorem switchedSumGenL_upper (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α β : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α ≤ β) (hα5 : α ≤ 1 / 5) (hab : 2 / 5 ≤ α + β)
    (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 1995 / 6000) (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      1 / 2 * switchedTGen α β 0 x + switchedTGen α β 1 x ≤
        msLogWeightSum x * V1 (zChenGen α x) * (2 * Real.exp Real.eulerMascheroniConstant) *
          (6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1) + η) := by
  intro η hη
  have hSD := SwitchedBVGen.switchedDistributionGen_of_siegelWalfisz hSW hα hαβ hab
  have hup : ∀ j : Fin 2, ∀ᶠ x : ℕ in atTop,
      switchedTGen α β j x ≤ msLogWeightSum x * V1 (zChenGen α x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
          (6 * α * ChenMargin.sieveF0 (2994 / 1000) * D j) + η) := fun j =>
    switched_upper_normalisedGenL hLS hα hαβ hSD j
      (switchedWGen_ge_gen hSW hα5 hβ1 hβ2 j) (D j) (hD j) (hmass j) η hη
  have hE : 1 ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  filter_upwards [hup 0, hup 1, eventually_ge_atTop 2] with x h0 h1 hx2
  have hX0 : 0 ≤ msLogWeightSum x := by
    unfold msLogWeightSum
    refine sum_nonneg fun n hn => div_nonneg zero_le_one (Real.log_nonneg ?_)
    have := (mem_Ico.mp hn).1; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hXV : 0 ≤ msLogWeightSum x * V1 (zChenGen α x) := mul_nonneg hX0 (V1_pos _).le
  rw [show (6 : ℝ) * (499 / 1000) = 2994 / 1000 by norm_num]
  set XV := msLogWeightSum x * V1 (zChenGen α x)
  set E := Real.exp Real.eulerMascheroniConstant
  set c := 6 * α * ChenMargin.sieveF0 (2994 / 1000)
  have key : XV * (3 / 2 * η) ≤ XV * (2 * E * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hXV
  nlinarith [key]


/-- **Consistency**: `switchedSumGen_upper` (`α ⩽ 1/6`) re-derived from the `α ⩽ 1/5` version. -/
theorem switchedSumGen_upper_viaL (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    {α β : ℝ} (hα : 1 / 10 ≤ α) (hαβ : α ≤ β) (hα6 : α ≤ 1 / 6) (hab : 2 / 5 ≤ α + β)
    (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 1995 / 6000) (D : Fin 2 → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hmass : ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      (switchedWGen α β j x : ℝ) ≤ (D j + η) * (2 * x / Real.log x)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      1 / 2 * switchedTGen α β 0 x + switchedTGen α β 1 x ≤
        msLogWeightSum x * V1 (zChenGen α x) * (2 * Real.exp Real.eulerMascheroniConstant) *
          (6 * α * ChenMargin.sieveF0 (6 * (499 / 1000)) * (1 / 2 * D 0 + D 1) + η) :=
  switchedSumGenL_upper hLS hSW hα hαβ (by linarith) hab hβ1 hβ2 D hD hmass

end PsiQ2.SwitchedSieveGenL
