import PsiQ2.SophieGermain.LowerBound.ChenDyadic
import PsiQ2.SophieGermain.LowerBound.LinearSieveProof
import PsiQ2.Analytic.SiegelWalfiszPi

/-!
# The quantitative Chen endpoint for `2p + 1` (Brief 93)

`ChenDyadic.lean` (Brief 75, frozen) proves that the dyadic weighted sum exceeds twice the
exceptions, and extracts a single prime. Its proof gives more: the weighted sum is at least
`K₁·x/(log x)²` with `K₁ = vConst·E/400`, `E = 2e^γ`. This file keeps that quantity and
turns it into a count:

* `dyadicWeighted_ge_quant`: `K₁·x/(log x)² ⩽ Σ_p w(2p + 1)` eventually, conditional on the
  three obligations of the dyadic chain; `dyadicWeighted_ge_quant_proved`, the same with no
  premises (`linearSieve_proved`, `siegelWalfisz_proved`,
  `switchedDistribution_of_siegelWalfisz`);
* `chenCount`, `chenCountRough`: the primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2`, and those
  whose `2p + 1` also has every prime factor `⩾ X^{1/10}`;
* `dyadicWeighted_sub_exc_le`: `(Σ w − 2·#exceptions)/2 ⩽ chenCountRough x`;
* **`chenCount_lower`**: `vConst·E/1600 · X/(log X)² ⩽ chenCountRough X` for all large `X`,
  with no premises; the corollaries for `chenCount`, the cumulative count, and the old
  infinitude endpoint.

**The constant is explicit; the threshold is not.** `K = vConst·2e^γ/1600`, a closed form
(numerically about `3.6 × 10⁻⁸`, tiny). The threshold `X₀` comes through Siegel–Walfisz
(Siegel's theorem) and is **ineffective**. The size condition proved is `X^{1/10}`, weaker
than the `t^{3/11}` of the source.

This is a formalisation of a known theorem: the case `(a, b, c) = (2, 1, 1)` of
Friedlander–Iwaniec, *Opera de Cribro* Theorem 25.11, as reproduced by
Garcia–Luca–Shi–Udell (2020), Theorem 6, under the multiplicity reading recorded in
`docs/fidelity_audit.md` §3.1.1. It is not new. Nothing here concerns `2p + 1` prime; the
Sophie Germain conjecture remains open.
-/

namespace PsiQ2.ChenCount

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.SwitchedSieve PsiQ2.ChenPositiveCount
  PsiQ2.ChenMainTerms PsiQ2.ChenSmallTerm PsiQ2.ChenDyadic

/-! ### WS1: the quantitative positivity -/

/-- **The quantitative positivity of the dyadic Chen sum**, conditional on
`linearSieve_obligation`, `siegelWalfisz_obligation` and `switchedDistribution_obligation`:
eventually `vConst·2e^γ/400 · x/(log x)² ⩽ Σ_p w(2p + 1)`.

The proof is that of `dyadic_positive` (Brief 75) with the same filters and the same η
budget: the margin `E·m_D ⩾ E/100`; the main and small terms lose `E/400`
(`chenMainSmall_combined` at `η = 1/400`); the two switched bounds at `E/1200` each lose at
most `3·E/1200` in total (the factor 2 on `T₁`); this leaves `X₁·V₁·E/200`, and
`X₁ ⩾ x/(2 log x)`, `V₁ ⩾ vConst/log x` give `vConst·E/400 · x/(log x)²`. The lower bound is
kept instead of being compared with the exceptions. -/
theorem dyadicWeighted_ge_quant (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 * x /
      Real.log x ^ 2 ≤ dyadicWeighted x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  filter_upwards [chenMainSmall_combined hLS hSW (1 / 400) (by norm_num),
    switched_upper_normalised hLS hSW hSD 0 (E / 1200) (by positivity),
    switched_upper_normalised hLS hSW hSD 1 (E / 1200) (by positivity),
    eventually_ge_atTop 3] with x h12 hT0 hT1 hx3
  have hx2 : 2 ≤ x := by omega
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 / 2 * x / Real.log x ≤ msLogWeightSum x := msLogWeightSum_ge_half x hx2
  have hV : vConst / Real.log x ≤ V1 (zChen x) := V1_zChen_ge hx2
  have hX0 : 0 ≤ msLogWeightSum x := le_trans (by positivity) hX
  have hXV0 : 0 ≤ msLogWeightSum x * V1 (zChen x) := mul_nonneg hX0 (V1_pos _).le
  have hXV : vConst * x / (2 * Real.log x ^ 2) ≤ msLogWeightSum x * V1 (zChen x) := by
    calc vConst * x / (2 * Real.log x ^ 2) = (1 / 2 * x / Real.log x) * (vConst / Real.log x) := by
          field_simp
      _ ≤ msLogWeightSum x * V1 (zChen x) :=
          mul_le_mul hX hV (div_nonneg vConst_pos.le hL0.le) hX0
  have hm := chenMarginD_ge
  have hdec := dyadicWeighted_ge x
  set XV := msLogWeightSum x * V1 (zChen x) with hXVdef
  set m := 2 * ChenMargin.sieveSmallF0 (499 / 100) -
      (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
      6 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        (1 / 2 * switchedDensityBound 0 + switchedDensityBound 1) with hmdef
  have hlow : XV * E / 200 ≤ dyadicWeighted x := by
    have hXVm : XV * E * (1 / 100) ≤ XV * E * m :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hXV0 hE0.le)
    have hT0' : switchedT 0 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        switchedDensityBound 0) + E / 1200) := hT0
    have hT1' : switchedT 1 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        switchedDensityBound 1) + E / 1200) := hT1
    have h12' : XV * E * (2 * ChenMargin.sieveSmallF0 (499 / 100) -
        (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
        1 / 400) ≤ 2 * (S1 x : ℝ) - (S2 x : ℝ) := h12
    rw [hmdef] at hXVm
    linarith
  have hfin : vConst * E / 400 * x / Real.log x ^ 2 ≤ XV * E / 200 := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E / 200 by positivity)
    calc vConst * E / 400 * x / Real.log x ^ 2 = vConst * x / (2 * Real.log x ^ 2) * (E / 200) := by
          field_simp; ring
      _ ≤ XV * (E / 200) := h
      _ = XV * E / 200 := by ring
  linarith

/-- **The quantitative positivity, unconditional**: eventually
`vConst·2e^γ/400 · x/(log x)² ⩽ Σ_p w(2p + 1)`, with no premises. The threshold is
ineffective (Siegel–Walfisz). -/
theorem dyadicWeighted_ge_quant_proved :
    ∀ᶠ x : ℕ in atTop, vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 * x /
      Real.log x ^ 2 ≤ dyadicWeighted x :=
  dyadicWeighted_ge_quant linearSieve_proved siegelWalfisz_proved
    (switchedDistribution_of_siegelWalfisz siegelWalfisz_proved)

/-! ### WS2: the count -/

/-- `IsAlmostPrime k` is decidable: `n ≠ 0 ∧ Ω(n) ⩽ k`. -/
instance decidableIsAlmostPrime (k : ℕ) : DecidablePred (IsAlmostPrime k) := fun n => by
  unfold IsAlmostPrime; infer_instance

/-- The primes `p ∈ (X, 2X]` with `2p + 1` having at most two prime factors, counted with
multiplicity. -/
noncomputable def chenCount (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)).card

open scoped Classical in
/-- The same, with every prime factor of `2p + 1` at least `X^{1/10}` (a real condition,
decided classically). -/
noncomputable def chenCountRough (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ r).card

theorem chenCountRough_le_chenCount (X : ℕ) : chenCountRough X ≤ chenCount X := by
  unfold chenCountRough chenCount
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- `Ioc X (2X) = Ico (X + 1) (2X + 1)`, the window of the dyadic support. -/
theorem Ioc_eq_Ico_succ (X : ℕ) : Finset.Ioc X (2 * X) = Finset.Ico (X + 1) (2 * X + 1) := by
  ext p; simp only [mem_Ioc, mem_Ico]; omega

/-- Each weight is at most twice the indicator of its positivity. -/
theorem weight_le_two_ite (z y N m : ℕ) :
    (chenWeight2 z y N m : ℝ) ≤ if (0 : ℝ) < chenWeight2 z y N m then 2 else 0 := by
  split_ifs with h
  · exact_mod_cast chenWeight2_le_two z y N m
  · exact not_lt.mp h

/-- The weighted sum splits over the non-exceptional and the exceptional support. -/
theorem dyadicWeighted_split (x : ℕ) :
    dyadicWeighted x =
      ∑ p ∈ (dyadicSupport x).filter (fun p => p ∉ dyadicExc x),
        (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) +
      ∑ p ∈ dyadicExc x, (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) := by
  unfold dyadicWeighted
  rw [← sum_filter_add_sum_filter_not (dyadicSupport x) (fun p => p ∉ dyadicExc x)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, not_not, dyadicExc]
  tauto

/-- The exceptional part is at most `2·#exceptions`. -/
theorem sum_exc_le (x : ℕ) :
    ∑ p ∈ dyadicExc x, (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) ≤
      2 * ((dyadicExc x).card : ℝ) := by
  calc ∑ p ∈ dyadicExc x, (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ)
      ≤ ∑ _p ∈ dyadicExc x, (2 : ℝ) := sum_le_sum fun p _ => by
        exact_mod_cast chenWeight2_le_two _ _ _ _
    _ = 2 * ((dyadicExc x).card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring

/-- The non-exceptional support elements of positive weight. -/
noncomputable def goodPos (x : ℕ) : Finset ℕ :=
  ((dyadicSupport x).filter (fun p => p ∉ dyadicExc x)).filter
    fun p => (0 : ℝ) < chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1)

/-- The non-exceptional part is at most `2·#(positive weights)`. -/
theorem sum_good_le (x : ℕ) :
    ∑ p ∈ (dyadicSupport x).filter (fun p => p ∉ dyadicExc x),
        (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) ≤ 2 * ((goodPos x).card : ℝ) := by
  calc ∑ p ∈ (dyadicSupport x).filter (fun p => p ∉ dyadicExc x),
        (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ)
      ≤ ∑ p ∈ (dyadicSupport x).filter (fun p => p ∉ dyadicExc x),
          (if (0 : ℝ) < chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) then (2 : ℝ) else 0) :=
        sum_le_sum fun p _ => weight_le_two_ite _ _ _ _
    _ = 2 * ((goodPos x).card : ℝ) := by
        rw [goodPos, ← sum_filter, sum_const, nsmul_eq_mul]; ring

/-- The size condition: a prime factor of `2p + 1`, `p` in the support, is `⩾ x^{1/10}`. -/
theorem rpow_le_of_dvd_support {x p r : ℕ} (hp : p ∈ dyadicSupport x) (hr : r.Prime)
    (hrd : r ∣ 2 * p + 1) : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ r := by
  have hz : (x : ℝ) ^ ((1 : ℝ) / 10) ≤ zN x := Nat.le_ceil _
  have hzr : (zN x : ℝ) ≤ r := by exact_mod_cast zN_le_of_dvd_support hp hr hrd
  linarith

open scoped Classical in
/-- Every non-exceptional support element of positive weight is counted by
`chenCountRough`. -/
theorem goodPos_subset {x : ℕ} (hx : 2 ≤ x) (hN : NS x < zN x * yN x ^ 3) :
    goodPos x ⊆
      (Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ ((1 : ℝ) / 10) ≤ r := by
  intro p hp
  obtain ⟨hp1, hw⟩ := mem_filter.mp hp
  obtain ⟨hps, hpne⟩ := mem_filter.mp hp1
  have hps' := mem_dyadicSupport.mp hps
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hps'.1.2.2, ?_,
    fun r hr hrd => rpow_le_of_dvd_support hps hr hrd⟩
  refine chenWeight2_pos_isAlmostPrime (zN_le_yN x (by omega)) hN ?_ (by omega)
    (fun r hr hrd => zN_le_of_dvd_support hps hr hrd) ?_ (by exact_mod_cast hw)
  · unfold NS; omega
  · intro r hr hz hy hsq
    exact hpne (mem_filter.mpr ⟨hps, r, mem_Ico.mpr ⟨hz, hy⟩, hr, hsq⟩)

/-- **The counting lemma**: for `x ⩾ 2` with `N < z·y³`,
`(Σ_p w(2p + 1) − 2·#exceptions)/2 ⩽ chenCountRough x`. Unconditional. -/
theorem dyadicWeighted_sub_exc_le {x : ℕ} (hx : 2 ≤ x) (hN : NS x < zN x * yN x ^ 3) :
    (dyadicWeighted x - 2 * ((dyadicExc x).card : ℝ)) / 2 ≤ chenCountRough x := by
  have hsplit := dyadicWeighted_split x
  have he := sum_exc_le x
  have hg := sum_good_le x
  have hc : ((goodPos x).card : ℝ) ≤ chenCountRough x := by
    unfold chenCountRough
    exact_mod_cast card_le_card (goodPos_subset hx hN)
  linarith

/-! ### The headline and its corollaries -/

/-- The constant of the headline is a quarter of the positivity constant. -/
theorem headline_const_eq (X L : ℝ) :
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * X / L ^ 2 =
      (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 * X / L ^ 2 -
        vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 / 2 * X / L ^ 2) / 2 := by
  ring

/-- **The quantitative Chen endpoint for `2p + 1`, with no premises.** For all large `X`, at
least `K·X/(log X)²` primes `p ∈ (X, 2X]` have `2p + 1` a product of at most two primes
(counted with multiplicity), each of them at least `X^{1/10}`, where
`K = vConst·2e^γ/1600` and `vConst = exp(−(6/log 2 + 2 − log log 2))`.

**`K` is explicit** (a closed form, numerically about `3.6 × 10⁻⁸`; it is tiny, not good).
**`X₀` is ineffective**: it comes through Siegel–Walfisz, hence Siegel's theorem. The size
condition `X^{1/10}` is weaker than the `t^{3/11}` of the published theorem.

A formalisation of a known theorem: the case `(2, 1, 1)` of Friedlander–Iwaniec, *Opera de
Cribro* Theorem 25.11, as reproduced by Garcia–Luca–Shi–Udell (2020), Theorem 6, under the
multiplicity reading of `docs/fidelity_audit.md` §3.1.1; not new. It says nothing about
primes `p` with `2p + 1` prime; the Sophie Germain conjecture remains open. -/
theorem chenCount_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountRough X := by
  have hK1 : 0 < vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 := by
    have := vConst_pos; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (dyadicWeighted_ge_quant_proved.and
    ((exc_small (half_pos hK1)).and (NS_lt_zN_mul_yN_cube.and (eventually_ge_atTop 2))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hW, hE, hN, hX2⟩ := hX₀ X hX
  have hc := dyadicWeighted_sub_exc_le hX2 hN
  have hexc : 2 * ((dyadicExc X).card : ℝ) ≤ 2 * (4 * (X : ℝ) + 1) / ((zN X : ℝ) - 1) := by
    have := card_dyadicExc_le hX2
    rw [mul_div_assoc]
    linarith
  rw [headline_const_eq]
  linarith

/-- **The same for `chenCount`**, without the size condition: for all large `X`, at least
`vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]` have `Ω(2p + 1) ⩽ 2`. No premises;
explicit constant, ineffective threshold. -/
theorem chenCount_lower_plain : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount X := by
  obtain ⟨X₀, h⟩ := chenCount_lower
  exact ⟨X₀, fun X hX => le_trans (h X hX) (by exact_mod_cast chenCountRough_le_chenCount X)⟩

/-- The primes `p ⩽ X` with `Ω(2p + 1) ⩽ 2`. -/
noncomputable def chenCountUpTo (X : ℕ) : ℕ :=
  ((Finset.Iic X).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)).card

/-- The dyadic count at `⌊X/2⌋` is at most the cumulative count at `X`. -/
theorem chenCount_half_le_upTo (X : ℕ) : chenCount (X / 2) ≤ chenCountUpTo X := by
  unfold chenCount chenCountUpTo
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_Ioc, mem_Iic] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- `X/4 ⩽ ⌊X/2⌋` for `X ⩾ 2`. -/
theorem quarter_le_half_floor {X : ℕ} (hX : 2 ≤ X) : (X : ℝ) / 4 ≤ ((X / 2 : ℕ) : ℝ) := by
  have h : X ≤ 4 * (X / 2) := by omega
  have h' : (X : ℝ) ≤ 4 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- For `4 ⩽ X`, `(X/4)/(log X)² ⩽ ⌊X/2⌋/(log ⌊X/2⌋)²`. -/
theorem quarter_div_log_sq_le {X : ℕ} (hX : 4 ≤ X) :
    (X : ℝ) / 4 / Real.log X ^ 2 ≤ ((X / 2 : ℕ) : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) ^ 2 := by
  have hY2 : (2 : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by
    have : 2 ≤ X / 2 := by omega
    exact_mod_cast this
  have hYX : ((X / 2 : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X 2
  have hLY : 0 < Real.log ((X / 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hLYX : Real.log ((X / 2 : ℕ) : ℝ) ≤ Real.log X := Real.log_le_log (by linarith) hYX
  have hsq : Real.log ((X / 2 : ℕ) : ℝ) ^ 2 ≤ Real.log X ^ 2 :=
    pow_le_pow_left₀ hLY.le hLYX 2
  exact div_le_div₀ (Nat.cast_nonneg _) (quarter_le_half_floor (by omega)) (by positivity) hsq

/-- **The cumulative form, with no premises**: for all large `X`, at least
`vConst·2e^γ/6400 · X/(log X)²` primes `p ⩽ X` have `Ω(2p + 1) ⩽ 2`. Explicit constant,
ineffective threshold. -/
theorem chenCountUpTo_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 6400 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountUpTo X := by
  obtain ⟨X₀, h⟩ := chenCount_lower_plain
  refine ⟨max (2 * X₀) 4, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_right _ _) hX
  have hY : X₀ ≤ X / 2 := by have := le_trans (le_max_left _ _) hX; omega
  set K := vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 with hKdef
  have hK : 0 ≤ K := by have := vConst_pos; positivity
  have hq := mul_le_mul_of_nonneg_left (quarter_div_log_sq_le hX4) hK
  have hb := h (X / 2) hY
  have hc : (chenCount (X / 2) : ℝ) ≤ chenCountUpTo X := by
    exact_mod_cast chenCount_half_le_upTo X
  have he : vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 6400 * (X : ℝ) /
      Real.log X ^ 2 = K * ((X : ℝ) / 4 / Real.log X ^ 2) := by
    rw [hKdef]; ring
  have he2 : K * ((X / 2 : ℕ) : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) ^ 2 =
      K * (((X / 2 : ℕ) : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) ^ 2) := by ring
  rw [he]
  linarith

/-- The cumulative form with an existential constant, as the brief states it. -/
theorem chenCountUpTo_lower_exists : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    c * (X : ℝ) / Real.log X ^ 2 ≤ chenCountUpTo X :=
  ⟨_, by have := vConst_pos; positivity, chenCountUpTo_lower⟩

/-- **Consistency**: the quantitative endpoint implies the infinitude endpoint
`exists_prime_almostPrime_two_mul_add_one` (Brief 90), which is kept unchanged. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_chenCount :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  intro P₀
  obtain ⟨X₀, h⟩ := chenCount_lower_plain
  set X := max X₀ (P₀ + 2) with hXdef
  have hb := h X (le_max_left _ _)
  have hX2 : (2 : ℝ) ≤ X := by
    have : 2 ≤ X := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast this
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hpos : 0 < vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
      Real.log X ^ 2 := by
    have := vConst_pos
    exact div_pos (by positivity) (pow_pos hL 2)
  have hc : 0 < chenCount X := by exact_mod_cast lt_of_lt_of_le hpos hb
  unfold chenCount at hc
  obtain ⟨p, hp⟩ := card_pos.mp hc
  simp only [mem_filter, mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2⟩

end PsiQ2.ChenCount
