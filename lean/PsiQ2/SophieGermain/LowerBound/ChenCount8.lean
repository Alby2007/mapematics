import PsiQ2.SophieGermain.LowerBound.ChenException8
import PsiQ2.SophieGermain.LowerBound.ChenCountExponent2

/-!
# The quantitative Chen endpoint with factor size `X^{1/8}` (Brief 100, WS3–WS4)

`ChenDyadic8.lean` proves that the dyadic weighted sum at `(1/8, 3/10)` is at least
`vConst·2e^γ/400 · x/(log x)²`, and `ChenException8.lean` that the exceptions are
negligible. This file turns them into a count, with the counted set written out in the
statement:

* **`chenCount8_lower`**: for all large `X`, at least `vConst·2e^γ/1600 · X/(log X)²`
  primes `p ∈ (X, 2X]` have `2p + 1` with at most two prime factors counted with
  multiplicity, every prime factor `r` of `2p + 1` satisfying `X^{1/8} ⩽ r`; no premises;
* `chenCount8_lower_omega`: the same with `IsAlmostPrime 2` unfolded;
* `chenCount8_lower_of`: the conditional form, on `linearSieve_obligation` and
  `siegelWalfisz_obligation`;
* `chenCount8` with `chenCount8_eq` (by `rfl`), and the chain
  `chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽ chenCountRough ⩽ chenCount` with the
  bounds it gives for the earlier counts.

**The constant.** `K₈ = vConst·2e^γ/1600 ≈ 3.6·10⁻⁸`, with
`vConst = exp(−(6/log 2 + 2 − log log 2))`. It equals Theorem 41's `K` (`chenCount_lower`):
the margin keeps the frozen `1/100` budget (`chenMarginD8_ge`), the η budget leaves
`E/200` as in the frozen chain, `V₁(x^{1/8}) ⩾ vConst/log x` as at `x^{1/10}`, and the
exceptions take the same share. **`X₀` is ineffective**: it comes through Siegel–Walfisz,
hence Siegel's theorem.

`X^{1/8}` is the sifting level of the textbook expositions of Chen's theorem; this is a
formalisation of a known argument, not new. The literature's `t^{3/11}` is not reached.
Nothing here concerns `2p + 1` prime; the Sophie Germain conjecture remains open.
-/

namespace PsiQ2.ChenCount8

open Finset Filter Real PsiQ2.MertensPowerRange PsiQ2.MertensTwoSided
  PsiQ2.SwitchedDistribution PsiQ2.ChenPositiveCount PsiQ2.ChenParamsGen PsiQ2.ChenCount
  PsiQ2.ChenDyadic8 PsiQ2.ChenException8 PsiQ2.ChenCountExponent PsiQ2.ChenCountExponent2

/-! ### The counting lemma -/

/-- The weighted sum splits over the non-exceptional and the exceptional support. -/
theorem dyadicWeighted8_split (x : ℕ) :
    dyadicWeighted8 x =
      ∑ p ∈ (dyadicSupport8 x).filter (fun p => p ∉ dyadicExc8 x),
        (chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1) : ℝ) +
      ∑ p ∈ dyadicExc8 x,
        (chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1) : ℝ) := by
  unfold dyadicWeighted8
  rw [← sum_filter_add_sum_filter_not (dyadicSupport8 x) (fun p => p ∉ dyadicExc8 x)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, not_not, dyadicExc8]
  tauto

/-- The exceptional part is at most `2·#exceptions`. -/
theorem sum_exc8_le (x : ℕ) :
    ∑ p ∈ dyadicExc8 x,
        (chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1) : ℝ) ≤
      2 * ((dyadicExc8 x).card : ℝ) := by
  calc ∑ p ∈ dyadicExc8 x,
        (chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1) : ℝ)
      ≤ ∑ _p ∈ dyadicExc8 x, (2 : ℝ) := sum_le_sum fun p _ => by
        exact_mod_cast chenWeight2_le_two _ _ _ _
    _ = 2 * ((dyadicExc8 x).card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring

/-- The non-exceptional support elements of positive weight. -/
noncomputable def goodPos8 (x : ℕ) : Finset ℕ :=
  ((dyadicSupport8 x).filter (fun p => p ∉ dyadicExc8 x)).filter
    fun p => (0 : ℝ) < chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1)

/-- The non-exceptional part is at most `2·#(positive weights)`. -/
theorem sum_good8_le (x : ℕ) :
    ∑ p ∈ (dyadicSupport8 x).filter (fun p => p ∉ dyadicExc8 x),
        (chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1) : ℝ) ≤
      2 * ((goodPos8 x).card : ℝ) := by
  calc ∑ p ∈ (dyadicSupport8 x).filter (fun p => p ∉ dyadicExc8 x),
        (chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1) : ℝ)
      ≤ ∑ p ∈ (dyadicSupport8 x).filter (fun p => p ∉ dyadicExc8 x),
          (if (0 : ℝ) < chenWeight2 (zGen (1 / 8) x) (yGen (3 / 10) x) (NS x) (2 * p + 1)
            then (2 : ℝ) else 0) :=
        sum_le_sum fun p _ => weight_le_two_ite _ _ _ _
    _ = 2 * ((goodPos8 x).card : ℝ) := by
        rw [goodPos8, ← sum_filter, sum_const, nsmul_eq_mul]; ring

open scoped Classical in
/-- Every non-exceptional support element of positive weight is counted. -/
theorem goodPos8_subset {x : ℕ} (hx : 2 ≤ x)
    (hN : NS x < zGen (1 / 8) x * yGen (3 / 10) x ^ 3) :
    goodPos8 x ⊆
      (Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ ((1 : ℝ) / 8) ≤ r := by
  intro p hp
  obtain ⟨hp1, hw⟩ := mem_filter.mp hp
  obtain ⟨hps, hpne⟩ := mem_filter.mp hp1
  have hps' := mem_dyadicSupport8.mp hps
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hps'.1.2.2, ?_,
    fun r hr hrd => rpow8_le_of_dvd_support hps hr hrd⟩
  refine chenWeight2_pos_isAlmostPrime
    (SwitchedBVGen.zGen_le_yGen (by norm_num) (by omega)) hN ?_ (by omega)
    (fun r hr hrd => zGen8_le_of_dvd_support hps hr hrd) ?_ (by exact_mod_cast hw)
  · unfold NS; omega
  · intro r hr hz hy hsq
    exact hpne (mem_filter.mpr ⟨hps, r, mem_Ico.mpr ⟨hz, hy⟩, hr, hsq⟩)

open scoped Classical in
/-- **The counting lemma at `x^{1/8}`**: for `x ⩾ 2` with `N < z·y³`,
`(Σ_p w(2p + 1) − 2·#exceptions)/2` is at most the number of primes `p ∈ (x, 2x]` with
`Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `x^{1/8}`. Unconditional. -/
theorem dyadicWeighted8_sub_exc_le {x : ℕ} (hx : 2 ≤ x)
    (hN : NS x < zGen (1 / 8) x * yGen (3 / 10) x ^ 3) :
    (dyadicWeighted8 x - 2 * ((dyadicExc8 x).card : ℝ)) / 2 ≤
      (((Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
  have hsplit := dyadicWeighted8_split x
  have he := sum_exc8_le x
  have hg := sum_good8_le x
  have hc : ((goodPos8 x).card : ℝ) ≤
      (((Finset.Ioc x (2 * x)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (x : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
    exact_mod_cast card_le_card (goodPos8_subset hx hN)
  linarith

/-! ### WS3: the count -/

open scoped Classical in
/-- **The count at `X^{1/8}`, conditional** on `linearSieve_obligation` (GSM 203 p. 202)
and `siegelWalfisz_obligation`: for all large `X`, at least
`vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]` have `2p + 1` with at most two prime
factors (counted with multiplicity), every one of them at least `X^{1/8}`. Both
obligations are proved in the library (`linearSieve_proved`, `siegelWalfisz_proved`);
`chenCount8_lower` is the instance. -/
theorem chenCount8_lower_of (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
          Real.log X ^ 2 ≤
        (((Finset.Ioc X (2 * X)).filter fun p =>
            p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
            ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
  have hK1 : 0 < vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 400 := by
    have := vConst_pos; positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((dyadicWeighted8_ge_quant hLS hSW).and
    ((exc8_bound_small (half_pos hK1)).and
      (NS_lt_zGen_mul_yGen_cube8.and (eventually_ge_atTop 2))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hW, hE, hN, hX2⟩ := hX₀ X hX
  have hc := dyadicWeighted8_sub_exc_le hX2 hN
  have hexc : 2 * ((dyadicExc8 X).card : ℝ) ≤
      2 * (4 * (X : ℝ) + 1) / ((zGen (1 / 8) X : ℝ) - 1) := by
    have := card_dyadicExc8_le hX2
    rw [mul_div_assoc]
    linarith
  rw [headline_const_eq]
  linarith

open scoped Classical in
/-- **The quantitative Chen endpoint for `2p + 1` with factor size `X^{1/8}`, with no
premises.** For all large `X`, at least `K₈·X/(log X)²` primes `p ∈ (X, 2X]` have
`2p + 1` a product of at most two primes (counted with multiplicity), every prime factor `r`
of `2p + 1` satisfying `X^{1/8} ⩽ r`, where

`K₈ = vConst·2e^γ/1600 ≈ 3.6·10⁻⁸`, `vConst = exp(−(6/log 2 + 2 − log log 2))`.

`K₈` equals the constant of `chenCount_lower` (Theorem 41). **`X₀` is ineffective**
(Siegel–Walfisz, hence Siegel's theorem). `X^{1/8}` is the textbook sifting level; this is
a formalisation of a known argument, not new, and the literature's `t^{3/11}` is not
reached. It says nothing about primes `p` with `2p + 1` prime; the Sophie Germain
conjecture remains open. -/
theorem chenCount8_lower : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) :=
  chenCount8_lower_of linearSieve_proved siegelWalfisz_proved

open scoped Classical in
/-- **The same, with multiplicity in the statement**: `IsAlmostPrime 2 (2p + 1)` unfolded to
`2p + 1 ≠ 0 ∧ (2p + 1).primeFactorsList.length ⩽ 2`; `primeFactorsList` lists the prime
factors with multiplicity. No premises. -/
theorem chenCount8_lower_omega : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      (((Finset.Ioc X (2 * X)).filter fun p =>
          p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card : ℝ) := by
  obtain ⟨X₀, h⟩ := chenCount8_lower
  refine ⟨X₀, fun X hX => le_trans (h X hX) ?_⟩
  have hsub : ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r) ⊆
      ((Finset.Ioc X (2 * X)).filter fun p =>
        p.Prime ∧ (2 * p + 1 ≠ 0 ∧ (2 * p + 1).primeFactorsList.length ≤ 2) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r) := fun p hp => by
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  exact Nat.cast_le.mpr (card_le_card hsub)

open scoped Classical in
/-- The count of `chenCount8_lower` as a named definition. -/
noncomputable def chenCount8 (X : ℕ) : ℕ :=
  ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
     ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card

open scoped Classical in
/-- `chenCount8` is the explicit filter of `chenCount8_lower`, by definition. -/
theorem chenCount8_eq (X : ℕ) :
    chenCount8 X =
      ((Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * p + 1 → (X : ℝ) ^ ((1 : ℝ) / 8) ≤ r).card := rfl

/-- `chenCount8_lower` for the named count. No premises. -/
theorem chenCount8_lower_named : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount8 X :=
  chenCount8_lower

/-! ### WS4: consistency with the earlier counts -/

/-- `chenCount8 ⩽ chenCountExp2` for `X ⩾ 1`: `X^{103/1000} ⩽ X^{1/8}`. -/
theorem chenCount8_le_chenCountExp2 {X : ℕ} (hX : 1 ≤ X) : chenCount8 X ≤ chenCountExp2 X := by
  classical
  unfold chenCount8 chenCountExp2
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrd => le_trans ?_ (hp.2.2.2 r hr hrd)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

/-- **The chain of inclusions**, for `X ⩾ 1`:
`chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽ chenCountRough ⩽ chenCount`
(factor sizes `X^{1/8} ⩾ X^{103/1000} ⩾ X^{51/500} ⩾ X^{1/10}`, then none). -/
theorem chenCount8_chain {X : ℕ} (hX : 1 ≤ X) :
    chenCount8 X ≤ chenCountExp2 X ∧ chenCountExp2 X ≤ chenCountExp X ∧
      chenCountExp X ≤ chenCountRough X ∧ chenCountRough X ≤ chenCount X :=
  ⟨chenCount8_le_chenCountExp2 hX, chenCountExp2_le_chenCountExp hX,
    chenCountExp_le_chenCountRough hX, chenCountRough_le_chenCount X⟩

/-- Transfer of a lower bound along `chenCount8 ⩽ f` (for `X ⩾ 1`). -/
theorem lower_of_8 {f : ℕ → ℕ} (hf : ∀ X : ℕ, 1 ≤ X → chenCount8 X ≤ f X) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
        Real.log X ^ 2 ≤ f X := by
  obtain ⟨X₀, h⟩ := chenCount8_lower_named
  exact ⟨max X₀ 1, fun X hX => le_trans (h X (le_trans (le_max_left _ _) hX))
    (by exact_mod_cast hf X (le_trans (le_max_right _ _) hX))⟩

/-- `chenCountExp2` (Brief 95, `X^{103/1000}`) with constant `K₈`: the constant of
`chenCountExp2_lower`, `vConst·2e^γ/80000`, improves fiftyfold. No premises. -/
theorem chenCountExp2_lower_of_8 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountExp2 X :=
  lower_of_8 fun _ hX => chenCount8_le_chenCountExp2 hX

/-- `chenCountExp` (Brief 94, `X^{51/500}`) with constant `K₈`. No premises. -/
theorem chenCountExp_lower_of_8 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountExp X :=
  lower_of_8 fun _ hX => (chenCount8_chain hX).1.trans (chenCount8_chain hX).2.1

/-- `chenCountRough` (Brief 93, `X^{1/10}`) with constant `K₈`. Since `K₈` equals the
constant of `chenCount_lower`, this re-derives that statement; `chenCount_lower` itself is
kept unchanged. No premises. -/
theorem chenCount_lower_of_8 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCountRough X :=
  lower_of_8 fun _ hX =>
    ((chenCount8_chain hX).1.trans (chenCount8_chain hX).2.1).trans (chenCount8_chain hX).2.2.1

/-- `chenCount` (no size condition) with constant `K₈`. No premises. -/
theorem chenCount_plain_lower_of_8 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount X :=
  lower_of_8 fun _ hX => (((chenCount8_chain hX).1.trans (chenCount8_chain hX).2.1).trans
    (chenCount8_chain hX).2.2.1).trans (chenCount8_chain hX).2.2.2

/-- **Consistency**: the infinitude endpoint `exists_prime_almostPrime_two_mul_add_one`
(Brief 90), re-derived from `chenCount8_lower`; the Brief 90 theorem is kept unchanged. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_chenCount8 :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  intro P₀
  obtain ⟨X₀, h⟩ := chenCount8_lower_named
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
  have hc : 0 < chenCount8 X := by exact_mod_cast lt_of_lt_of_le hpos hb
  classical
  rw [chenCount8_eq] at hc
  obtain ⟨p, hp⟩ := card_pos.mp hc
  simp only [mem_filter, mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2.1⟩

end PsiQ2.ChenCount8
