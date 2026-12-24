import PsiQ2.SophieGermain.LowerBound.ChenCountExponent

/-!
# The quantitative Chen endpoint with factor size `X^{103/1000}` (Brief 95, WS1)

`ChenCountExponent.lean` (Brief 94, frozen) reached the factor size `X^{51/500}` by the
subtraction route. This file takes the same route to `X^{103/1000}`, the limit that notes
§50.0 compute for it against the proved margin `chenMarginD_ge` (`⩾ 1/100`). The changes
from Brief 94:
- `[x^{1/10}, x^{103/1000})` is exactly the first **nine** pieces of `ChenSmallTerm` at
  `J = 697` (`t_i = (300 + i)/3000`, `t₉ = 103/1000`);
- each piece uses `log(t_{i+1}/t_i) ⩽ t_{i+1}/t_i − 1 = 1/(300 + i)`
  (`log_ratio_697_le_inv`), not Brief 94's uniform `1/300`. With the uniform bound the nine
  pieces would cost exactly `1/100` and leave no room;
- the `η` budget is smaller: `1/100000` on the main and small terms, `1/300000` on each
  switched bound, `1/300000` on each `F₀` and `10⁻⁶` on each Mertens sum.

The resulting endpoint:
- **`chenCountExp2_lower`**, with no premises: for all large `X`, at least
  `vConst·2e^γ/80000 · X/(log X)²` primes `p ∈ (X, 2X]` have `Ω(2p + 1) ⩽ 2`, with every
  prime factor of `2p + 1` at least `X^{103/1000}`.

**The constant is explicit; the threshold is not.** `K = vConst·2e^γ/80000`, about
`7 × 10⁻¹⁰`: 25 times smaller than Brief 94's, because the slack left in the margin is
`10⁻⁴` against `1/400`. `X₀` comes through Siegel–Walfisz and is ineffective.

`X^{103/1000}` is still far from the `t^{3/11}` of the source; notes §49 and §50 explain why
this weighting cannot reach it. A formalisation of a known kind of argument, not new.
Nothing here concerns `2p + 1` prime; the Sophie Germain conjecture remains open.
-/

namespace PsiQ2.ChenCountExponent2

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.SwitchedSieve PsiQ2.ChenPositiveCount
  PsiQ2.ChenMainTerms PsiQ2.ChenSmallTerm PsiQ2.ChenDyadic PsiQ2.ChenCount
  PsiQ2.ChenCountExponent

/-! ### The nine pieces `[1/10, 103/1000)` -/

/-- `t₉ = 103/1000`. -/
theorem tJ_697_nine : tJ 697 9 = 103 / 1000 := by rw [tJ_697]; norm_num

/-- The level parameter of the first nine pieces lies in `[3, 4]`. -/
theorem uJ_697_mem_nine {i : ℕ} (hi : i < 9) : 3 ≤ uJ 697 i ∧ uJ 697 i ≤ 4 := by
  unfold uJ
  rw [tJ_697]
  have hi' : ((i + 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show i + 1 ≤ 9 by omega)
  have hi0 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- `log(t_{i+1}/t_i) ⩽ 1/(300 + i)` at `J = 697`. -/
theorem log_ratio_697_le_inv (i : ℕ) :
    Real.log (tJ 697 (i + 1) / tJ 697 i) ≤ 1 / (300 + (i : ℝ)) := by
  have hpos := tJ_pos 697 i
  have h1 := Real.log_le_sub_one_of_pos (div_pos (tJ_pos 697 (i + 1)) hpos)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hq : tJ 697 (i + 1) / tJ 697 i - 1 = 1 / (300 + (i : ℝ)) := by
    rw [tJ_697, tJ_697]; push_cast; field_simp; ring
  linarith

/-! ### The small-factor set and its size -/

/-- The support primes `p` for which some prime `q ∈ [x^{1/10}, x^{103/1000})` divides
`2p + 1`. -/
noncomputable def smallFactorSet2 (x : ℕ) : Finset ℕ :=
  (dyadicSupport x).filter fun p =>
    ∃ q ∈ primesRange (zChen x) ((x : ℝ) ^ ((103 : ℝ) / 1000)), q ∣ 2 * p + 1

/-- A prime of `[x^{1/10}, x^{103/1000})` lies in one of the first nine pieces. -/
theorem exists_piece_nine {x q : ℕ} (hx : 2 ≤ x)
    (hq : q ∈ primesRange (zChen x) ((x : ℝ) ^ ((103 : ℝ) / 1000))) :
    ∃ i ∈ range 9, q ∈ Rp 697 i x := by
  obtain ⟨hqp, hzq, hqb⟩ := mem_primesRange.mp hq
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hq' : q ∈ primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000)) := by
    refine mem_primesRange.mpr ⟨hqp, hzq, lt_of_lt_of_le hqb ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  obtain ⟨i, -, hi⟩ := exists_piece (by norm_num : 1 ≤ 697) hx hq'
  refine ⟨i, mem_range.mpr ?_, hi⟩
  obtain ⟨-, hlo, -⟩ := mem_primesRange.mp hi
  by_contra hge
  have h9 : 9 ≤ i := by omega
  have ht : (103 : ℝ) / 1000 ≤ tJ 697 i := by
    rw [tJ_697]
    have : (9 : ℝ) ≤ i := by exact_mod_cast h9
    linarith
  have := Real.rpow_le_rpow_of_exponent_le hx1.le ht
  linarith

/-- `#B` is at most the sum of the sifted sums of the first nine pieces. -/
theorem card_smallFactorSet2_le {x : ℕ} (hx : 2 ≤ x) :
    ((smallFactorSet2 x).card : ℝ) ≤
      ∑ i ∈ range 9, LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) := by
  simp only [siftedSum_seqB]
  set R := primesRange (zChen x) ((x : ℝ) ^ ((103 : ℝ) / 1000)) with hR
  set f : ℕ → Finset ℕ := fun q => (primesIn x).filter fun p =>
    (∀ r ∈ P1 x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1 with hf
  have hsub : smallFactorSet2 x ⊆ R.biUnion f := by
    intro p hp
    obtain ⟨hps, q, hq, hqd⟩ := mem_filter.mp hp
    obtain ⟨hpi, hsift⟩ := mem_filter.mp hps
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hpi, hsift, hqd⟩⟩
  have h1 : ((smallFactorSet2 x).card : ℝ) ≤ ∑ q ∈ R, ((f q).card : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast this
  refine h1.trans ?_
  have hnn : ∀ q, (0 : ℝ) ≤ ((f q).card : ℝ) := fun q => Nat.cast_nonneg _
  calc ∑ q ∈ R, ((f q).card : ℝ)
      ≤ ∑ q ∈ R, ∑ i ∈ range 9, if q ∈ Rp 697 i x then ((f q).card : ℝ) else 0 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨i, hi, hqi⟩ := exists_piece_nine hx hq
        have := single_le_sum (f := fun i => if q ∈ Rp 697 i x then ((f q).card : ℝ) else 0)
          (fun j _ => by split_ifs; exacts [hnn q, le_rfl]) hi
        simp only [hqi, ite_true] at this
        exact this
    _ = ∑ i ∈ range 9, ∑ q ∈ R.filter (fun q => q ∈ Rp 697 i x), ((f q).card : ℝ) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (sum_filter _ _).symm
    _ ≤ ∑ i ∈ range 9, ∑ q ∈ Rp 697 i x, ((f q).card : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
          (fun q hq => (mem_filter.mp hq).2) (fun q _ _ => hnn q)

/-- The nine-piece cost, as an exact rational: `Σ_{i<9} (1/3 + 1/300000)(1/(300 + i) + 10⁻⁶)`
is at most `499/50000 − 1/10000`. -/
theorem nine_piece_cost_le :
    ∑ i ∈ range 9, (100001 / 300000 : ℝ) * (1 / (300 + (i : ℝ)) + 1 / 1000000) ≤
      499 / 50000 - 1 / 10000 := by
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num

/-- **The small-factor count, upper bound**, conditional on `linearSieve_obligation` and
`siegelWalfisz_obligation`: eventually
`#B ⩽ X₁·V₁(x^{1/10})·2e^γ·Σ_{i<9} (1/3 + 1/300000)(1/(300 + i) + 10⁻⁶)`. -/
theorem card_smallFactorSet2_upper (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∀ᶠ x : ℕ in atTop, ((smallFactorSet2 x).card : ℝ) ≤
      msLogWeightSum x * V1 (zChen x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        ∑ i ∈ range 9, (100001 / 300000 : ℝ) * (1 / (300 + (i : ℝ)) + 1 / 1000000) := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hEdef
  have hE : 0 < E := by positivity
  have hpiece : ∀ i ∈ range 9, ∀ᶠ x : ℕ in atTop,
      LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) ≤
        XB 697 i x * sieveV gInst (P1 x) * (E * ChenMargin.sieveF0 (uJ 697 i) + E / 300000) := by
    intro i hi
    have hi' : i < 697 := by have := mem_range.mp hi; omega
    filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_piece hSW (by norm_num) hi') (E / 300000)
      (by positivity)] with x hx
    exact hx.2 (uJ_mem (by norm_num) hi').1 (uJ_mem (by norm_num) hi').2
  have hsum : ∀ i ∈ range 9, ∀ᶠ x : ℕ in atTop,
      ∑ q ∈ Rp 697 i x, gInst q ≤ Real.log (tJ 697 (i + 1) / tJ 697 i) + 1 / 1000000 := by
    intro i _
    filter_upwards [sum_primesRange_inv_pred_bounds (tJ_pos 697 i)
      (tJ_lt_succ (by norm_num) i).le (by norm_num : (0 : ℝ) < 1 / 1000000)] with x hx
    unfold Rp gInst; exact hx.2
  filter_upwards [(eventually_all_finset (range 9)).mpr hpiece,
    (eventually_all_finset (range 9)).mpr hsum, eventually_ge_atTop 2] with x hP hS hx2
  have hX0 : 0 ≤ msLogWeightSum x :=
    le_trans (by have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
                 have : 0 < Real.log x := Real.log_pos (by linarith)
                 positivity) (msLogWeightSum_ge_half x hx2)
  have hV0 : 0 ≤ V1 (zChen x) := (V1_pos _).le
  have hone : ∀ i ∈ range 9, LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) ≤
      msLogWeightSum x * V1 (zChen x) * E *
        ((100001 / 300000 : ℝ) * (1 / (300 + (i : ℝ)) + 1 / 1000000)) := by
    intro i hi
    have hi9 := mem_range.mp hi
    have hF := sieveF0_le_third (uJ_697_mem_nine hi9).1 (uJ_697_mem_nine hi9).2
    have hg : ∑ q ∈ Rp 697 i x, gInst q ≤ 1 / (300 + (i : ℝ)) + 1 / 1000000 :=
      (hS i hi).trans (by linarith [log_ratio_697_le_inv i])
    have hg0 : 0 ≤ ∑ q ∈ Rp 697 i x, gInst q :=
      sum_nonneg fun q hq => by
        have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_primesRange.mp hq).1.two_le
        unfold gInst
        exact div_nonneg zero_le_one (by linarith)
    have hstep := hP i hi
    rw [sieveV_P1] at hstep
    unfold XB at hstep
    have hE1 : E * ChenMargin.sieveF0 (uJ 697 i) + E / 300000 ≤ E * (100001 / 300000) := by
      nlinarith
    have hA : 0 ≤ msLogWeightSum x * (∑ q ∈ Rp 697 i x, gInst q) * V1 (zChen x) :=
      mul_nonneg (mul_nonneg hX0 hg0) hV0
    calc LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x)
        ≤ msLogWeightSum x * (∑ q ∈ Rp 697 i x, gInst q) * V1 (zChen x) *
            (E * ChenMargin.sieveF0 (uJ 697 i) + E / 300000) := hstep
      _ ≤ msLogWeightSum x * (∑ q ∈ Rp 697 i x, gInst q) * V1 (zChen x) *
            (E * (100001 / 300000)) :=
          mul_le_mul_of_nonneg_left hE1 hA
      _ ≤ msLogWeightSum x * (1 / (300 + (i : ℝ)) + 1 / 1000000) * V1 (zChen x) *
            (E * (100001 / 300000)) := by
          have hc : 0 ≤ V1 (zChen x) * (E * (100001 / 300000)) := by positivity
          have := mul_le_mul_of_nonneg_left hg hX0
          nlinarith
      _ = msLogWeightSum x * V1 (zChen x) * E *
            ((100001 / 300000 : ℝ) * (1 / (300 + (i : ℝ)) + 1 / 1000000)) := by ring
  calc ((smallFactorSet2 x).card : ℝ)
      ≤ ∑ i ∈ range 9, LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) :=
        card_smallFactorSet2_le hx2
    _ ≤ ∑ i ∈ range 9, msLogWeightSum x * V1 (zChen x) * E *
          ((100001 / 300000 : ℝ) * (1 / (300 + (i : ℝ)) + 1 / 1000000)) :=
        sum_le_sum hone
    _ = _ := by rw [← mul_sum]

/-! ### The weighted sum with the smaller `η` budget -/

/-- **The positivity of the dyadic Chen sum in the units `X₁·V₁·2e^γ`, with the budget of
Brief 95**, conditional on `linearSieve_obligation`, `siegelWalfisz_obligation` and
`switchedDistribution_obligation`: eventually `X₁·V₁(x^{1/10})·2e^γ·(499/50000) ⩽
Σ_p w(2p + 1)`. The margin `chenMarginD_ge` gives `1/100`; the main and small terms lose
`1/100000`; the two switched bounds lose `3·(1/300000) = 1/100000`. -/
theorem dyadicWeighted_ge_XV2 (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) :
    ∀ᶠ x : ℕ in atTop, msLogWeightSum x * V1 (zChen x) *
      (2 * Real.exp Real.eulerMascheroniConstant) * (499 / 50000) ≤ dyadicWeighted x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  filter_upwards [chenMainSmall_combined hLS hSW (1 / 100000) (by norm_num),
    switched_upper_normalised hLS hSW hSD 0 (E / 300000) (by positivity),
    switched_upper_normalised hLS hSW hSD 1 (E / 300000) (by positivity),
    eventually_ge_atTop 2] with x h12 hT0 hT1 hx2
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hX0 : 0 ≤ msLogWeightSum x :=
    le_trans (by positivity) (msLogWeightSum_ge_half x hx2)
  have hXV0 : 0 ≤ msLogWeightSum x * V1 (zChen x) := mul_nonneg hX0 (V1_pos _).le
  have hm := chenMarginD_ge
  have hdec := dyadicWeighted_ge x
  set XV := msLogWeightSum x * V1 (zChen x) with hXVdef
  set m := 2 * ChenMargin.sieveSmallF0 (499 / 100) -
      (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
      6 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
        (1 / 2 * switchedDensityBound 0 + switchedDensityBound 1) with hmdef
  have hXVm : XV * E * (1 / 100) ≤ XV * E * m :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg hXV0 hE0.le)
  have hT0' : switchedT 0 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
      switchedDensityBound 0) + E / 300000) := hT0
  have hT1' : switchedT 1 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
      switchedDensityBound 1) + E / 300000) := hT1
  have h12' : XV * E * (2 * ChenMargin.sieveSmallF0 (499 / 100) -
      (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
      1 / 100000) ≤ 2 * (S1 x : ℝ) - (S2 x : ℝ) := h12
  rw [hmdef] at hXVm
  linarith

/-! ### The count with factor size `X^{103/1000}` -/

open scoped Classical in
/-- The primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at
least `X^{103/1000}` (a real condition, decided classically). -/
noncomputable def chenCountExp2 (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((103 : ℝ) / 1000) ≤ r).card

/-- The new count is at most Brief 94's, for `X ⩾ 1`: `X^{51/500} ⩽ X^{103/1000}`. -/
theorem chenCountExp2_le_chenCountExp {X : ℕ} (hX : 1 ≤ X) :
    chenCountExp2 X ≤ chenCountExp X := by
  classical
  unfold chenCountExp2 chenCountExp
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrd => le_trans ?_ (hp.2.2.2 r hr hrd)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

/-- On the small-factor set, Chen's integer weight is at most `1`. -/
theorem weight_le_one_of_small2 {x p : ℕ} (hx : 1 ≤ x) (hp : p ∈ smallFactorSet2 x) :
    (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) ≤ 1 := by
  obtain ⟨-, q, hq, hqd⟩ := mem_filter.mp hp
  obtain ⟨hqp, hzq, hqb⟩ := mem_primesRange.mp hq
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hzN : zN x ≤ q := le_zN_iff.mpr hzq
  have hyN : q < yN x := lt_yN_iff.mpr (lt_of_lt_of_le hqb
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
  have hcount : 1 ≤ chenSmallCount (zN x) (yN x) (2 * p + 1) := by
    unfold chenSmallCount
    exact card_pos.mpr ⟨q, mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩, hzN, hyN⟩⟩
  rw [chenWeight2_cast]
  have h1 : (1 : ℝ) ≤ chenSmallCount (zN x) (yN x) (2 * p + 1) := by exact_mod_cast hcount
  have h2 : (0 : ℝ) ≤ ((chenTriplesSmall (zN x) (yN x) (NS x) (2 * p + 1)).card : ℝ) :=
    Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((chenTriplesLarge (zN x) (yN x) (NS x) (2 * p + 1)).card : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- The support elements that are neither exceptional nor in the small-factor set and have
positive weight. -/
noncomputable def goodPosExp2 (x : ℕ) : Finset ℕ :=
  (dyadicSupport x).filter fun p => p ∉ dyadicExc x ∧ p ∉ smallFactorSet2 x ∧
    (0 : ℝ) < chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1)

/-- The weighted sum is at most `2·#good + 2·#exc + #B`. -/
theorem dyadicWeighted_le_good2 {x : ℕ} (hx : 1 ≤ x) :
    dyadicWeighted x ≤ 2 * ((goodPosExp2 x).card : ℝ) + 2 * ((dyadicExc x).card : ℝ) +
      ((smallFactorSet2 x).card : ℝ) := by
  classical
  set w : ℕ → ℝ := fun p => (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) with hw
  have hpt : ∀ p ∈ dyadicSupport x, w p ≤
      (if p ∈ goodPosExp2 x then 2 else 0) + (if p ∈ dyadicExc x then 2 else 0) +
        (if p ∈ smallFactorSet2 x then 1 else 0) := by
    intro p hp
    have h2 : w p ≤ 2 := by
      simp only [hw]; exact_mod_cast chenWeight2_le_two (zN x) (yN x) (NS x) (2 * p + 1)
    by_cases he : p ∈ dyadicExc x
    · have : (0 : ℝ) ≤ (if p ∈ goodPosExp2 x then 2 else 0) := by split_ifs <;> norm_num
      have : (0 : ℝ) ≤ (if p ∈ smallFactorSet2 x then 1 else 0) := by split_ifs <;> norm_num
      simp only [he, ite_true]; linarith
    · by_cases hs : p ∈ smallFactorSet2 x
      · have h1 := weight_le_one_of_small2 hx hs
        have : (0 : ℝ) ≤ (if p ∈ goodPosExp2 x then 2 else 0) := by split_ifs <;> norm_num
        simp only [he, hs, ite_true, ite_false]; linarith
      · by_cases hpos : (0 : ℝ) < w p
        · have hg : p ∈ goodPosExp2 x := mem_filter.mpr ⟨hp, he, hs, hpos⟩
          simp only [hg, he, hs, ite_true, ite_false]; linarith
        · have hg : p ∉ goodPosExp2 x := fun h => hpos (mem_filter.mp h).2.2.2
          simp only [hg, he, hs, ite_false]; linarith [not_lt.mp hpos]
  have hsubE : dyadicExc x ⊆ dyadicSupport x := filter_subset _ _
  have hsubB : smallFactorSet2 x ⊆ dyadicSupport x := filter_subset _ _
  have hsubG : goodPosExp2 x ⊆ dyadicSupport x := filter_subset _ _
  have hcnt : ∀ (A : Finset ℕ) (c : ℝ), A ⊆ dyadicSupport x →
      ∑ p ∈ dyadicSupport x, (if p ∈ A then c else 0) = c * (A.card : ℝ) := by
    intro A c hA
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA, sum_const, nsmul_eq_mul]
    ring
  calc dyadicWeighted x = ∑ p ∈ dyadicSupport x, w p := rfl
    _ ≤ ∑ p ∈ dyadicSupport x, ((if p ∈ goodPosExp2 x then (2 : ℝ) else 0) +
          (if p ∈ dyadicExc x then 2 else 0) + (if p ∈ smallFactorSet2 x then 1 else 0)) :=
        sum_le_sum hpt
    _ = 2 * ((goodPosExp2 x).card : ℝ) + 2 * ((dyadicExc x).card : ℝ) +
          1 * ((smallFactorSet2 x).card : ℝ) := by
        rw [sum_add_distrib, sum_add_distrib, hcnt _ _ hsubG, hcnt _ _ hsubE, hcnt _ _ hsubB]
    _ = _ := by ring

open scoped Classical in
/-- Every good element is counted by `chenCountExp2`. -/
theorem goodPosExp2_subset {x : ℕ} (hx : 2 ≤ x) (hN : NS x < zN x * yN x ^ 3) :
    goodPosExp2 x ⊆
      (Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ ((103 : ℝ) / 1000) ≤ r := by
  intro p hp
  obtain ⟨hps, hpne, hpnb, hw⟩ := mem_filter.mp hp
  have hps' := mem_dyadicSupport.mp hps
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hps'.1.2.2, ?_, ?_⟩
  · refine chenWeight2_pos_isAlmostPrime (zN_le_yN x (by omega)) hN ?_ (by omega)
      (fun r hr hrd => zN_le_of_dvd_support hps hr hrd) ?_ (by exact_mod_cast hw)
    · unfold NS; omega
    · intro r hr hz hy hsq
      exact hpne (mem_filter.mpr ⟨hps, r, mem_Ico.mpr ⟨hz, hy⟩, hr, hsq⟩)
  · intro r hr hrd
    by_contra hlt
    rw [not_le] at hlt
    have hz : zChen x ≤ (r : ℝ) := rpow_le_of_dvd_support hps hr hrd
    exact hpnb (mem_filter.mpr ⟨hps, r, mem_primesRange.mpr ⟨hr, hz, hlt⟩, hrd⟩)

/-- **The counting lemma**: for `x ⩾ 2` with `N < z·y³`,
`(Σ_p w(2p + 1) − #B − 2·#exceptions)/2 ⩽ chenCountExp2 x`. Unconditional. -/
theorem dyadicWeighted_sub_le_exp2 {x : ℕ} (hx : 2 ≤ x) (hN : NS x < zN x * yN x ^ 3) :
    (dyadicWeighted x - ((smallFactorSet2 x).card : ℝ) - 2 * ((dyadicExc x).card : ℝ)) / 2 ≤
      chenCountExp2 x := by
  have h := dyadicWeighted_le_good2 (x := x) (by omega)
  have hc : ((goodPosExp2 x).card : ℝ) ≤ chenCountExp2 x := by
    unfold chenCountExp2
    exact_mod_cast card_le_card (goodPosExp2_subset hx hN)
  linarith

/-! ### The headline -/

/-- **The quantitative Chen endpoint with factor size `X^{103/1000}`**, conditional on
`linearSieve_obligation`, `siegelWalfisz_obligation` and `switchedDistribution_obligation`:
for all large `X`, `vConst·2e^γ/80000 · X/(log X)² ⩽ chenCountExp2 X`. -/
theorem chenCountExp2_lower_of (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 80000 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountExp2 X := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hEdef
  have hE0 : 0 < E := by positivity
  have hK : 0 < vConst * E / 40000 := by have := vConst_pos; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((dyadicWeighted_ge_XV2 hLS hSW hSD).and
    ((card_smallFactorSet2_upper hLS hSW).and ((exc_small hK).and
      (NS_lt_zN_mul_yN_cube.and (eventually_ge_atTop 2)))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hW, hB, hE, hN, hX2⟩ := hX₀ X hX
  have hc := dyadicWeighted_sub_le_exp2 hX2 hN
  have hxr : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hXh : 1 / 2 * X / Real.log X ≤ msLogWeightSum X := msLogWeightSum_ge_half X hX2
  have hV : vConst / Real.log X ≤ V1 (zChen X) := V1_zChen_ge hX2
  have hX0 : 0 ≤ msLogWeightSum X := le_trans (by positivity) hXh
  have hXV : vConst * X / (2 * Real.log X ^ 2) ≤ msLogWeightSum X * V1 (zChen X) := by
    calc vConst * X / (2 * Real.log X ^ 2) = (1 / 2 * X / Real.log X) * (vConst / Real.log X) := by
          field_simp
      _ ≤ msLogWeightSum X * V1 (zChen X) :=
          mul_le_mul hXh hV (div_nonneg vConst_pos.le hL0.le) hX0
  have hexc : 2 * ((dyadicExc X).card : ℝ) ≤ 2 * (4 * (X : ℝ) + 1) / ((zN X : ℝ) - 1) := by
    have := card_dyadicExc_le hX2
    rw [mul_div_assoc]
    linarith
  set XV := msLogWeightSum X * V1 (zChen X) with hXVdef
  have hlow : vConst * E / 20000 * X / Real.log X ^ 2 ≤ XV * E / 10000 := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E / 10000 by positivity)
    calc vConst * E / 20000 * X / Real.log X ^ 2 =
          vConst * X / (2 * Real.log X ^ 2) * (E / 10000) := by
          field_simp; ring
      _ ≤ XV * (E / 10000) := h
      _ = XV * E / 10000 := by ring
  have hXVE : 0 ≤ XV * E := mul_nonneg (mul_nonneg hX0 (V1_pos _).le) hE0.le
  have hcost := nine_piece_cost_le
  have hB' : ((smallFactorSet2 X).card : ℝ) ≤ XV * E * (499 / 50000 - 1 / 10000) :=
    hB.trans (mul_le_mul_of_nonneg_left hcost hXVE)
  have hfin : vConst * E / 80000 * (X : ℝ) / Real.log X ^ 2 =
      (vConst * E / 20000 * X / Real.log X ^ 2 - vConst * E / 40000 * X / Real.log X ^ 2) / 2 := by
    ring
  have hW' : XV * E * (499 / 50000) ≤ dyadicWeighted X := hW
  rw [hfin]
  linarith

/-- **The quantitative Chen endpoint with factor size `X^{103/1000}`, with no premises.** For
all large `X`, at least `K·X/(log X)²` primes `p ∈ (X, 2X]` have `2p + 1` a product of at
most two primes (counted with multiplicity), each at least `X^{103/1000}`, where
`K = vConst·2e^γ/80000` and `vConst = exp(−(6/log 2 + 2 − log log 2))`.

**`K` is explicit** (a closed form, about `7 × 10⁻¹⁰`; tiny, and 25 times smaller than
`chenCountExp_lower`'s). **`X₀` is ineffective**: it comes through Siegel–Walfisz, hence
Siegel's theorem.

The exponent `103/1000 = 0.103` is the limit of the subtraction route against the proved
margin `chenMarginD_ge` (notes §50.0). It is far below the `t^{3/11}` of the published
theorem (Friedlander–Iwaniec, *Opera de Cribro* Theorem 25.11, as reproduced by
Garcia–Luca–Shi–Udell (2020), Theorem 6), which this weighting cannot reach (notes §49, §50).
A formalisation of a known kind of argument; not new. It says nothing about primes `p` with
`2p + 1` prime; the Sophie Germain conjecture remains open. -/
theorem chenCountExp2_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 80000 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountExp2 X :=
  chenCountExp2_lower_of linearSieve_proved siegelWalfisz_proved
    (switchedDistribution_of_siegelWalfisz siegelWalfisz_proved)

/-- The same bound for `chenCountExp` (Brief 94's size condition), with the smaller
constant `vConst·2e^γ/80000`; a consistency check against `chenCountExp_lower`. -/
theorem chenCountExp_lower_of_exp2 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 80000 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountExp X := by
  obtain ⟨X₀, h⟩ := chenCountExp2_lower
  refine ⟨max X₀ 1, fun X hX => le_trans (h X (le_trans (le_max_left _ _) hX)) ?_⟩
  exact_mod_cast chenCountExp2_le_chenCountExp (le_trans (le_max_right _ _) hX)

end PsiQ2.ChenCountExponent2
