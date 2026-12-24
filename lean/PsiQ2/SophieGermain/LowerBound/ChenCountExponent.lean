import PsiQ2.SophieGermain.LowerBound.ChenCount

/-!
# The quantitative Chen endpoint with factor size `X^{51/500}` (Brief 94, WS4)

`ChenCount.lean` (Brief 93, frozen) counts primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and
every prime factor of `2p + 1` at least `X^{1/10}`. The exponent `1/10` is Chen's sifting
level, and the weight does not exclude a factor just above it. This file raises the
exponent slightly by the **subtraction route** of `docs/sg_character_large_sieve.md` §49.3:
- keep the sifting at `z = x^{1/10}`;
- let `B` be the support primes `p` for which some prime `q ∈ [x^{1/10}, x^{51/500})`
  divides `2p + 1`. On `B`, Chen's integer weight is at most `1`, because `q` is one of
  its small primes;
- bound `#B` by the upper linear sieve on the first six pieces `[1/10 + i/3000,
  1/10 + (i+1)/3000)` of `ChenSmallTerm` at `J = 697`. Each piece has `u_i ⩾ 3.97`, so
  `F₀(u_i) ⩽ 1/3`;
- compare with the proved margin `chenMarginD_ge` (`⩾ 1/100`).

The resulting endpoint:
- **`chenCountExp_lower`**, with no premises: for all large `X`, at least
  `vConst·2e^γ/3200 · X/(log X)²` primes `p ∈ (X, 2X]` have `Ω(2p + 1) ⩽ 2`, with every
  prime factor of `2p + 1` at least `X^{51/500}`.
- `X^{51/500}`, i.e. `0.102`, is still far from the `t^{3/11}` of the source. §49 explains
  why this weighting cannot reach `3/11`.

**The constant is explicit; the threshold is not.** `K = vConst·2e^γ/3200`, about
`1.8 × 10⁻⁸`, tiny. `X₀` comes through Siegel–Walfisz and is ineffective.

A formalisation of a known kind of argument, not new. Nothing here concerns `2p + 1`
prime; the Sophie Germain conjecture remains open.
-/

namespace PsiQ2.ChenCountExponent

open Finset Filter Real PsiQ2.LinearSieve PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.SwitchedMass PsiQ2.SwitchedSieve PsiQ2.ChenPositiveCount
  PsiQ2.ChenMainTerms PsiQ2.ChenSmallTerm PsiQ2.ChenDyadic PsiQ2.ChenCount

/-! ### The upper sieve function on `[3, 4]` -/

/-- `φ(u) ⩽ 1/3` for `u ⩽ 3`: `log(u − 1) ⩽ u − 2 ⩽ u/3`. -/
theorem phiC_le_third {u : ℝ} (hu : u ≤ 3) : ChenMargin.phiC u ≤ 1 / 3 := by
  rcases le_total u 2 with h | h
  · rw [ChenMargin.phiC_of_le h]; norm_num
  · rw [ChenMargin.phiC_of_ge h]
    unfold ChenMargin.phiI
    have hu0 : 0 < u := by linarith
    rw [div_le_iff₀ hu0]
    have := Real.log_le_sub_one_of_pos (show 0 < u - 1 by linarith)
    linarith

/-- `Iu v ⩽ (v − 2)/3` for `2 ⩽ v ⩽ 3`. -/
theorem Iu_le {v : ℝ} (h2 : 2 ≤ v) (h3 : v ≤ 3) : ChenMargin.Iu v ≤ (v - 2) / 3 := by
  unfold ChenMargin.Iu
  have hle : ∫ u in (2 : ℝ)..v, ChenMargin.phiC u ≤ ∫ u in (2 : ℝ)..v, (1 / 3 : ℝ) :=
    intervalIntegral.integral_mono_on h2
      (ChenMargin.phiC_continuous.intervalIntegrable _ _) intervalIntegrable_const
      (fun u hu => phiC_le_third (le_trans hu.2 h3))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

/-- **`F₀(s) ⩽ 1/3` on `[3, 4]`**: `F₀(s) = (1 + I(s))/s` and `I(s) ⩽ (s − 3)/3`. -/
theorem sieveF0_le_third {s : ℝ} (h3 : 3 ≤ s) (h4 : s ≤ 4) : ChenMargin.sieveF0 s ≤ 1 / 3 := by
  rw [ChenMargin.sieveF0_eq, max_eq_left h3]
  have hI := Iu_le (v := s - 1) (by linarith) (by linarith)
  have hs : 0 < s := by linarith
  rw [div_le_iff₀ hs]
  linarith

/-! ### The six pieces `[1/10, 51/500)` -/

/-- The partition points at `J = 697`: `t_i = 1/10 + i/3000`. -/
theorem tJ_697 (i : ℕ) : tJ 697 i = 1 / 10 + i / 3000 := by
  unfold tJ; ring

/-- `t₆ = 51/500`. -/
theorem tJ_697_six : tJ 697 6 = 51 / 500 := by rw [tJ_697]; norm_num

/-- The level parameter of the first six pieces lies in `[3, 4]`. -/
theorem uJ_697_mem {i : ℕ} (hi : i < 6) : 3 ≤ uJ 697 i ∧ uJ 697 i ≤ 4 := by
  unfold uJ
  rw [tJ_697]
  have hi' : ((i + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show i + 1 ≤ 6 by omega)
  have hi0 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- `log(t_{i+1}/t_i) ⩽ 1/300` at `J = 697`. -/
theorem log_ratio_697_le (i : ℕ) : Real.log (tJ 697 (i + 1) / tJ 697 i) ≤ 1 / 300 := by
  have hpos := tJ_pos 697 i
  have h1 := Real.log_le_sub_one_of_pos (div_pos (tJ_pos 697 (i + 1)) hpos)
  have hge : (1 : ℝ) / 10 ≤ tJ 697 i := tJ_ge 697 i
  have hst : tJ 697 (i + 1) = tJ 697 i + 1 / 3000 := by rw [tJ_697, tJ_697]; push_cast; ring
  have hq : tJ 697 (i + 1) / tJ 697 i - 1 = 1 / 3000 / tJ 697 i := by
    rw [hst]; field_simp; ring
  have hq2 : 1 / 3000 / tJ 697 i ≤ 1 / 300 := by
    rw [div_le_iff₀ hpos]; linarith
  linarith

/-! ### The small-factor set and its size -/

/-- The support primes `p` for which some prime `q ∈ [x^{1/10}, x^{51/500})` divides
`2p + 1`. -/
noncomputable def smallFactorSet (x : ℕ) : Finset ℕ :=
  (dyadicSupport x).filter fun p =>
    ∃ q ∈ primesRange (zChen x) ((x : ℝ) ^ ((51 : ℝ) / 500)), q ∣ 2 * p + 1

/-- A prime of `[x^{1/10}, x^{51/500})` lies in one of the first six pieces. -/
theorem exists_piece_six {x q : ℕ} (hx : 2 ≤ x)
    (hq : q ∈ primesRange (zChen x) ((x : ℝ) ^ ((51 : ℝ) / 500))) :
    ∃ i ∈ range 6, q ∈ Rp 697 i x := by
  obtain ⟨hqp, hzq, hqb⟩ := mem_primesRange.mp hq
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hq' : q ∈ primesRange (zChen x) ((x : ℝ) ^ ((997 : ℝ) / 3000)) := by
    refine mem_primesRange.mpr ⟨hqp, hzq, lt_of_lt_of_le hqb ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  obtain ⟨i, -, hi⟩ := exists_piece (by norm_num : 1 ≤ 697) hx hq'
  refine ⟨i, mem_range.mpr ?_, hi⟩
  obtain ⟨-, hlo, -⟩ := mem_primesRange.mp hi
  by_contra hge
  have h6 : 6 ≤ i := by omega
  have ht : (51 : ℝ) / 500 ≤ tJ 697 i := by
    rw [tJ_697]
    have : (6 : ℝ) ≤ i := by exact_mod_cast h6
    linarith
  have := Real.rpow_le_rpow_of_exponent_le hx1.le ht
  linarith

/-- `#B` is at most the sum of the sifted sums of the first six pieces. -/
theorem card_smallFactorSet_le {x : ℕ} (hx : 2 ≤ x) :
    ((smallFactorSet x).card : ℝ) ≤
      ∑ i ∈ range 6, LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) := by
  simp only [siftedSum_seqB]
  set R := primesRange (zChen x) ((x : ℝ) ^ ((51 : ℝ) / 500)) with hR
  set f : ℕ → Finset ℕ := fun q => (primesIn x).filter fun p =>
    (∀ r ∈ P1 x, ¬ r ∣ 2 * p + 1) ∧ q ∣ 2 * p + 1 with hf
  have hsub : smallFactorSet x ⊆ R.biUnion f := by
    intro p hp
    obtain ⟨hps, q, hq, hqd⟩ := mem_filter.mp hp
    obtain ⟨hpi, hsift⟩ := mem_filter.mp hps
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hpi, hsift, hqd⟩⟩
  have h1 : ((smallFactorSet x).card : ℝ) ≤ ∑ q ∈ R, ((f q).card : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast this
  refine h1.trans ?_
  have hnn : ∀ q, (0 : ℝ) ≤ ((f q).card : ℝ) := fun q => Nat.cast_nonneg _
  calc ∑ q ∈ R, ((f q).card : ℝ)
      ≤ ∑ q ∈ R, ∑ i ∈ range 6, if q ∈ Rp 697 i x then ((f q).card : ℝ) else 0 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨i, hi, hqi⟩ := exists_piece_six hx hq
        have := single_le_sum (f := fun i => if q ∈ Rp 697 i x then ((f q).card : ℝ) else 0)
          (fun j _ => by split_ifs; exacts [hnn q, le_rfl]) hi
        simp only [hqi, ite_true] at this
        exact this
    _ = ∑ i ∈ range 6, ∑ q ∈ R.filter (fun q => q ∈ Rp 697 i x), ((f q).card : ℝ) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (sum_filter _ _).symm
    _ ≤ ∑ i ∈ range 6, ∑ q ∈ Rp 697 i x, ((f q).card : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
          (fun q hq => (mem_filter.mp hq).2) (fun q _ _ => hnn q)

/-- **The small-factor count, upper bound**, conditional on `linearSieve_obligation` and
`siegelWalfisz_obligation`: eventually `#B ⩽ X₁·V₁(x^{1/10})·2e^γ·(101101/15000000)`. Six
pieces, each `⩽ X₁·(1/300 + 1/30000)·V₁·2e^γ·(1/3 + 1/3000)`. -/
theorem card_smallFactorSet_upper (hLS : linearSieve_obligation)
    (hSW : siegelWalfisz_obligation) :
    ∀ᶠ x : ℕ in atTop, ((smallFactorSet x).card : ℝ) ≤
      msLogWeightSum x * V1 (zChen x) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (101101 / 15000000) := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hEdef
  have hE : 0 < E := by positivity
  have hpiece : ∀ i ∈ range 6, ∀ᶠ x : ℕ in atTop,
      LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) ≤
        XB 697 i x * sieveV gInst (P1 x) * (E * ChenMargin.sieveF0 (uJ 697 i) + E / 3000) := by
    intro i hi
    have hi' : i < 697 := by have := mem_range.mp hi; omega
    filter_upwards [hLS _ _ _ _ _ _ _ _ (linearSieveHyp_piece hSW (by norm_num) hi') (E / 3000)
      (by positivity)] with x hx
    exact hx.2 (uJ_mem (by norm_num) hi').1 (uJ_mem (by norm_num) hi').2
  have hsum : ∀ i ∈ range 6, ∀ᶠ x : ℕ in atTop,
      ∑ q ∈ Rp 697 i x, gInst q ≤ Real.log (tJ 697 (i + 1) / tJ 697 i) + 1 / 30000 := by
    intro i _
    filter_upwards [sum_primesRange_inv_pred_bounds (tJ_pos 697 i)
      (tJ_lt_succ (by norm_num) i).le (by norm_num : (0 : ℝ) < 1 / 30000)] with x hx
    unfold Rp gInst; exact hx.2
  filter_upwards [(eventually_all_finset (range 6)).mpr hpiece,
    (eventually_all_finset (range 6)).mpr hsum, eventually_ge_atTop 2] with x hP hS hx2
  have hX0 : 0 ≤ msLogWeightSum x :=
    le_trans (by have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
                 have : 0 < Real.log x := Real.log_pos (by linarith)
                 positivity) (msLogWeightSum_ge_half x hx2)
  have hV0 : 0 ≤ V1 (zChen x) := (V1_pos _).le
  have hone : ∀ i ∈ range 6, LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) ≤
      msLogWeightSum x * V1 (zChen x) * E * (101101 / 90000000) := by
    intro i hi
    have hi6 := mem_range.mp hi
    have hF := sieveF0_le_third (uJ_697_mem hi6).1 (uJ_697_mem hi6).2
    have hg : ∑ q ∈ Rp 697 i x, gInst q ≤ 1 / 300 + 1 / 30000 :=
      (hS i hi).trans (by linarith [log_ratio_697_le i])
    have hg0 : 0 ≤ ∑ q ∈ Rp 697 i x, gInst q :=
      sum_nonneg fun q hq => by
        have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_primesRange.mp hq).1.two_le
        unfold gInst
        exact div_nonneg zero_le_one (by linarith)
    have hstep := hP i hi
    rw [sieveV_P1] at hstep
    unfold XB at hstep
    have hE1 : E * ChenMargin.sieveF0 (uJ 697 i) + E / 3000 ≤ E * (1001 / 3000) := by nlinarith
    have hA : 0 ≤ msLogWeightSum x * (∑ q ∈ Rp 697 i x, gInst q) * V1 (zChen x) :=
      mul_nonneg (mul_nonneg hX0 hg0) hV0
    calc LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x)
        ≤ msLogWeightSum x * (∑ q ∈ Rp 697 i x, gInst q) * V1 (zChen x) *
            (E * ChenMargin.sieveF0 (uJ 697 i) + E / 3000) := hstep
      _ ≤ msLogWeightSum x * (∑ q ∈ Rp 697 i x, gInst q) * V1 (zChen x) * (E * (1001 / 3000)) :=
          mul_le_mul_of_nonneg_left hE1 hA
      _ ≤ msLogWeightSum x * (1 / 300 + 1 / 30000) * V1 (zChen x) * (E * (1001 / 3000)) := by
          have hc : 0 ≤ V1 (zChen x) * (E * (1001 / 3000)) := by positivity
          have := mul_le_mul_of_nonneg_left hg hX0
          nlinarith
      _ = msLogWeightSum x * V1 (zChen x) * E * (101101 / 90000000) := by ring
  calc ((smallFactorSet x).card : ℝ)
      ≤ ∑ i ∈ range 6, LinearSieve.siftedSum (seqB 697 i x) (NChen x) (P1 x) :=
        card_smallFactorSet_le hx2
    _ ≤ ∑ _i ∈ range 6, msLogWeightSum x * V1 (zChen x) * E * (101101 / 90000000) :=
        sum_le_sum hone
    _ = msLogWeightSum x * V1 (zChen x) * E * (101101 / 15000000) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ### The weighted sum, kept in the units `X₁·V₁·2e^γ` -/

/-- **The positivity of the dyadic Chen sum in the units `X₁·V₁·2e^γ`**, conditional on
`linearSieve_obligation`, `siegelWalfisz_obligation` and `switchedDistribution_obligation`:
eventually `X₁·V₁(x^{1/10})·2e^γ·(19/2000) ⩽ Σ_p w(2p + 1)`. It is `dyadic_positive`'s
argument with a smaller `η` budget:
- the margin `chenMarginD_ge` gives `1/100`;
- the main and small terms lose `1/4000`;
- the two switched bounds lose `3·(1/12000) = 1/4000`. -/
theorem dyadicWeighted_ge_XV (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) :
    ∀ᶠ x : ℕ in atTop, msLogWeightSum x * V1 (zChen x) *
      (2 * Real.exp Real.eulerMascheroniConstant) * (19 / 2000) ≤ dyadicWeighted x := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hE
  have hE0 : 0 < E := by positivity
  filter_upwards [chenMainSmall_combined hLS hSW (1 / 4000) (by norm_num),
    switched_upper_normalised hLS hSW hSD 0 (E / 12000) (by positivity),
    switched_upper_normalised hLS hSW hSD 1 (E / 12000) (by positivity),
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
      switchedDensityBound 0) + E / 12000) := hT0
  have hT1' : switchedT 1 x ≤ XV * (E * (3 / 5 * ChenMargin.sieveF0 (2994 / 1000) *
      switchedDensityBound 1) + E / 12000) := hT1
  have h12' : XV * E * (2 * ChenMargin.sieveSmallF0 (499 / 100) -
      (∫ t in (1 / 10 : ℝ)..(997 / 3000), ChenMargin.sieveF0 (499 / 100 - 10 * t) / t) -
      1 / 4000) ≤ 2 * (S1 x : ℝ) - (S2 x : ℝ) := h12
  rw [hmdef] at hXVm
  linarith

/-! ### The count with factor size `X^{51/500}` -/

open scoped Classical in
/-- The primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at
least `X^{51/500}` (a real condition, decided classically). -/
noncomputable def chenCountExp (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((51 : ℝ) / 500) ≤ r).card

/-- The new count is at most Brief 93's, for `X ⩾ 1`: `X^{1/10} ⩽ X^{51/500}`. -/
theorem chenCountExp_le_chenCountRough {X : ℕ} (hX : 1 ≤ X) :
    chenCountExp X ≤ chenCountRough X := by
  classical
  unfold chenCountExp chenCountRough
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrd => le_trans ?_ (hp.2.2.2 r hr hrd)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

/-- On the small-factor set, Chen's integer weight is at most `1`. -/
theorem weight_le_one_of_small {x p : ℕ} (hx : 1 ≤ x) (hp : p ∈ smallFactorSet x) :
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
noncomputable def goodPosExp (x : ℕ) : Finset ℕ :=
  (dyadicSupport x).filter fun p => p ∉ dyadicExc x ∧ p ∉ smallFactorSet x ∧
    (0 : ℝ) < chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1)

/-- The weighted sum is at most `2·#good + 2·#exc + #B`. -/
theorem dyadicWeighted_le_good {x : ℕ} (hx : 1 ≤ x) :
    dyadicWeighted x ≤ 2 * ((goodPosExp x).card : ℝ) + 2 * ((dyadicExc x).card : ℝ) +
      ((smallFactorSet x).card : ℝ) := by
  classical
  set w : ℕ → ℝ := fun p => (chenWeight2 (zN x) (yN x) (NS x) (2 * p + 1) : ℝ) with hw
  have hpt : ∀ p ∈ dyadicSupport x, w p ≤
      (if p ∈ goodPosExp x then 2 else 0) + (if p ∈ dyadicExc x then 2 else 0) +
        (if p ∈ smallFactorSet x then 1 else 0) := by
    intro p hp
    have h2 : w p ≤ 2 := by
      simp only [hw]; exact_mod_cast chenWeight2_le_two (zN x) (yN x) (NS x) (2 * p + 1)
    by_cases he : p ∈ dyadicExc x
    · have : (0 : ℝ) ≤ (if p ∈ goodPosExp x then 2 else 0) := by split_ifs <;> norm_num
      have : (0 : ℝ) ≤ (if p ∈ smallFactorSet x then 1 else 0) := by split_ifs <;> norm_num
      simp only [he, ite_true]; linarith
    · by_cases hs : p ∈ smallFactorSet x
      · have h1 := weight_le_one_of_small hx hs
        have : (0 : ℝ) ≤ (if p ∈ goodPosExp x then 2 else 0) := by split_ifs <;> norm_num
        simp only [he, hs, ite_true, ite_false]; linarith
      · by_cases hpos : (0 : ℝ) < w p
        · have hg : p ∈ goodPosExp x := mem_filter.mpr ⟨hp, he, hs, hpos⟩
          simp only [hg, he, hs, ite_true, ite_false]; linarith
        · have hg : p ∉ goodPosExp x := fun h => hpos (mem_filter.mp h).2.2.2
          simp only [hg, he, hs, ite_false]; linarith [not_lt.mp hpos]
  have hsubE : dyadicExc x ⊆ dyadicSupport x := filter_subset _ _
  have hsubB : smallFactorSet x ⊆ dyadicSupport x := filter_subset _ _
  have hsubG : goodPosExp x ⊆ dyadicSupport x := filter_subset _ _
  have hcnt : ∀ (A : Finset ℕ) (c : ℝ), A ⊆ dyadicSupport x →
      ∑ p ∈ dyadicSupport x, (if p ∈ A then c else 0) = c * (A.card : ℝ) := by
    intro A c hA
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA, sum_const, nsmul_eq_mul]
    ring
  calc dyadicWeighted x = ∑ p ∈ dyadicSupport x, w p := rfl
    _ ≤ ∑ p ∈ dyadicSupport x, ((if p ∈ goodPosExp x then (2 : ℝ) else 0) +
          (if p ∈ dyadicExc x then 2 else 0) + (if p ∈ smallFactorSet x then 1 else 0)) :=
        sum_le_sum hpt
    _ = 2 * ((goodPosExp x).card : ℝ) + 2 * ((dyadicExc x).card : ℝ) +
          1 * ((smallFactorSet x).card : ℝ) := by
        rw [sum_add_distrib, sum_add_distrib, hcnt _ _ hsubG, hcnt _ _ hsubE, hcnt _ _ hsubB]
    _ = _ := by ring

open scoped Classical in
/-- Every good element is counted by `chenCountExp`. -/
theorem goodPosExp_subset {x : ℕ} (hx : 2 ≤ x) (hN : NS x < zN x * yN x ^ 3) :
    goodPosExp x ⊆
      (Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ ((51 : ℝ) / 500) ≤ r := by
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
`(Σ_p w(2p + 1) − #B − 2·#exceptions)/2 ⩽ chenCountExp x`. Unconditional. -/
theorem dyadicWeighted_sub_le_exp {x : ℕ} (hx : 2 ≤ x) (hN : NS x < zN x * yN x ^ 3) :
    (dyadicWeighted x - ((smallFactorSet x).card : ℝ) - 2 * ((dyadicExc x).card : ℝ)) / 2 ≤
      chenCountExp x := by
  have h := dyadicWeighted_le_good (x := x) (by omega)
  have hc : ((goodPosExp x).card : ℝ) ≤ chenCountExp x := by
    unfold chenCountExp
    exact_mod_cast card_le_card (goodPosExp_subset hx hN)
  linarith

/-! ### The headline -/

/-- **The quantitative Chen endpoint with factor size `X^{51/500}`**, conditional on
`linearSieve_obligation`, `siegelWalfisz_obligation` and `switchedDistribution_obligation`:
for all large `X`, `vConst·2e^γ/3200 · X/(log X)² ⩽ chenCountExp X`. -/
theorem chenCountExp_lower_of (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 3200 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountExp X := by
  set E := 2 * Real.exp Real.eulerMascheroniConstant with hEdef
  have hE0 : 0 < E := by positivity
  have hK : 0 < vConst * E / 1600 := by have := vConst_pos; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((dyadicWeighted_ge_XV hLS hSW hSD).and
    ((card_smallFactorSet_upper hLS hSW).and ((exc_small hK).and
      (NS_lt_zN_mul_yN_cube.and (eventually_ge_atTop 2)))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hW, hB, hE, hN, hX2⟩ := hX₀ X hX
  have hc := dyadicWeighted_sub_le_exp hX2 hN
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
  have hlow : vConst * E / 800 * X / Real.log X ^ 2 ≤ XV * E / 400 := by
    have h := mul_le_mul_of_nonneg_right hXV (show 0 ≤ E / 400 by positivity)
    calc vConst * E / 800 * X / Real.log X ^ 2 = vConst * X / (2 * Real.log X ^ 2) * (E / 400) := by
          field_simp; ring
      _ ≤ XV * (E / 400) := h
      _ = XV * E / 400 := by ring
  have hXVE : 0 ≤ XV * E := mul_nonneg (mul_nonneg hX0 (V1_pos _).le) hE0.le
  have hgap : XV * E / 400 ≤ XV * E * (19 / 2000) - XV * E * (101101 / 15000000) := by
    nlinarith
  have hfin : vConst * E / 3200 * (X : ℝ) / Real.log X ^ 2 =
      (vConst * E / 800 * X / Real.log X ^ 2 - vConst * E / 1600 * X / Real.log X ^ 2) / 2 := by
    ring
  rw [hfin]
  linarith

/-- **The quantitative Chen endpoint with factor size `X^{51/500}`, with no premises.** For
all large `X`, at least `K·X/(log X)²` primes `p ∈ (X, 2X]` have `2p + 1` a product of at
most two primes (counted with multiplicity), each at least `X^{51/500}`, where
`K = vConst·2e^γ/3200` and `vConst = exp(−(6/log 2 + 2 − log log 2))`.

**`K` is explicit** (a closed form, about `1.8 × 10⁻⁸`; tiny, not good). **`X₀` is
ineffective**: it comes through Siegel–Walfisz, hence Siegel's theorem.

The exponent `51/500 = 0.102` is obtained by subtracting the `p` with a prime factor of
`2p + 1` in `[X^{1/10}, X^{51/500})`, from the proved margin (notes §49.3). It is far below
the `t^{3/11}` of the published theorem (Friedlander–Iwaniec, *Opera de Cribro* Theorem
25.11, as reproduced by Garcia–Luca–Shi–Udell (2020), Theorem 6). This weighting cannot
reach `3/11`: notes §49.2 show the margin is negative from `α = 4/25` on, by interval
computation. A formalisation of a known kind of argument; not new. It says nothing about
primes `p` with `2p + 1` prime; the Sophie Germain conjecture remains open. -/
theorem chenCountExp_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 3200 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountExp X :=
  chenCountExp_lower_of linearSieve_proved siegelWalfisz_proved
    (switchedDistribution_of_siegelWalfisz siegelWalfisz_proved)

/-- The same bound for `chenCountRough` (Brief 93's size condition), with the smaller
constant `vConst·2e^γ/3200`; a consistency check against `chenCount_lower`. -/
theorem chenCountRough_lower_of_exp : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 3200 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountRough X := by
  obtain ⟨X₀, h⟩ := chenCountExp_lower
  refine ⟨max X₀ 1, fun X hX => le_trans (h X (le_trans (le_max_left _ _) hX)) ?_⟩
  exact_mod_cast chenCountExp_le_chenCountRough (le_trans (le_max_right _ _) hX)

end PsiQ2.ChenCountExponent
