import PsiQ2.SophieGermain.LowerBound.SwitchedBV
import PsiQ2.SophieGermain.LowerBound.SwitchedDistributionGen
import PsiQ2.Analytic.SiegelWalfiszPi

/-!
# Brief 99, WS3: the switched distribution from Siegel–Walfisz, general exponents

**Conditional file.** Its endpoint `switchedDistributionGen_of_siegelWalfisz` assumes
`siegelWalfisz_obligation` (Koukoulopoulos' Theorem 12.1, in a form his printed
statement implies); the `_proved` forms discharge it with `siegelWalfisz_proved`
(Brief 90). Siegel–Walfisz is ineffective, so no threshold here is effective.

Brief 76's proof (`SwitchedBV.lean`, frozen) at `z = ⌈x^α⌉`, `y = ⌈x^β⌉`. The
parameter-free lemmas of that file (the prime character sums, the window theorem's
inputs, the level and the bracket inequalities) are used unchanged; every declaration
that mentions `z`, `y` or the switched weights is restated here with the suffix `Gen`
and the exponents as parameters. The exponents enter only through
* `α ⩽ β`, for `z ⩽ y` (`zGen_le_yGen`);
* `2/5 ⩽ α + β`, for the lower end `x^{2/5}` of the support of `α_j`
  (`rpow_two_fifths_le_zGen_mul_yGen`);
* `1/10 ⩽ α`, for `z ⩾ 3`, `z − 1 ⩾ x^{1/25}` and `log(z − 1) ⩾ (log x)/25`
  (`zGen_facts`, the proof of the frozen `zN_facts` with `x^{1/10} ⩽ x^α`).

The brief's range also lists `β ⩽ 1/3`; the proof does not use it, so it is not a
hypothesis. Instance: `switchedDistribution8_of_siegelWalfisz` at `(1/8, 3/10)`.

The analogue of Chen's theorem for `2p + 1` is known; this is the textbook argument
formalised, not new, and not evidence about Sophie Germain primes.
-/

namespace PsiQ2

open Finset

namespace SwitchedBVGen

open Vaughan TypeI BVAssembly SmallConductor ConvolutionBV SwitchedDistribution
  SwitchedDistributionGen SwitchedBV ChenParamsGen

attribute [local instance] Classical.propDecidable

variable {α β : ℝ}

/-- The constraints on the pair `(p₁, p₂)` of a triple of `T_j`. -/
def pairOKGen (α β : ℝ) (j : Fin 2) (x p₁ p₂ : ℕ) : Prop :=
  p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ ^ 2 ≤ NS x ∧
    (if j = 0 then zGen α x ≤ p₁ ∧ p₁ < yGen β x ∧ yGen β x ≤ p₂ else yGen β x ≤ p₁ ∧ p₁ ≤ p₂)


/-- The pairs `(p₁, p₂)` with product `k` satisfying the constraints of `T_j`. -/
noncomputable def switchedPairsGen (α β : ℝ) (j : Fin 2) (x k : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 0 k) ×ˢ (Icc 0 k)).filter fun t => t.1 * t.2 = k ∧ pairOKGen α β j x t.1 t.2


/-- `α_j(k)`: the number of admissible pairs `(p₁, p₂)` with `p₁p₂ = k`. -/
noncomputable def switchedAlphaGen (α β : ℝ) (j : Fin 2) (x k : ℕ) : ℂ := ((switchedPairsGen α β j x k).card : ℂ)


/-- `β(n) = 1` for a prime `n ⩾ z`, else `0`. -/
noncomputable def switchedBetaGen (α : ℝ) (x n : ℕ) : ℂ := if n.Prime ∧ zGen α x ≤ n then 1 else 0


theorem mem_switchedPairsGen {j : Fin 2} {x k p₁ p₂ : ℕ} :
    (p₁, p₂) ∈ switchedPairsGen α β j x k ↔ p₁ * p₂ = k ∧ pairOKGen α β j x p₁ p₂ := by
  unfold switchedPairsGen
  simp only [mem_filter, mem_product, mem_Icc, zero_le, true_and]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨hk, hok⟩
    have h1 := hok.1.pos
    have h2 := hok.2.1.pos
    refine ⟨⟨?_, ?_⟩, hk, hok⟩
    · rw [← hk]; exact Nat.le_mul_of_pos_right _ h2
    · rw [← hk]; exact Nat.le_mul_of_pos_left _ h1


/-- `z ⩽ y` for `x ⩾ 1`. -/
theorem zGen_le_yGen (hαβ : α ≤ β) {x : ℕ} (hx : 1 ≤ x) : zGen α x ≤ yGen β x := by
  unfold zGen yGen
  apply Nat.ceil_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) hαβ


/-- In both cases the pair is ordered and both factors are at least `z`. -/
theorem pairOK_boundsGen (hαβ : α ≤ β) {j : Fin 2} {x p₁ p₂ : ℕ} (hx : 1 ≤ x) (h : pairOKGen α β j x p₁ p₂) :
    p₁ ≤ p₂ ∧ zGen α x ≤ p₁ ∧ yGen β x ≤ p₂ := by
  obtain ⟨-, -, -, hj⟩ := h
  have hzy := zGen_le_yGen hαβ hx
  by_cases hj0 : j = 0
  · rw [ite_eq_left hj0] at hj
    -- the `if` is resolved through `if_pos`-free rewriting
    exact ⟨by omega, hj.1, hj.2.2⟩
  · rw [ite_eq_right hj0] at hj
    exact ⟨hj.2, hzy.trans hj.1, hj.1.trans hj.2⟩


theorem mem_switchedTriples_iff_pairGen {j : Fin 2} {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriplesGen α β j x m ↔
      p₁ * p₂ * p₃ = m ∧ pairOKGen α β j x p₁ p₂ ∧ p₃.Prime ∧ zGen α x ≤ p₃ := by
  fin_cases j
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, mem_switchedTriplesGen_zero]
    unfold pairOKGen
    rw [ite_eq_left rfl]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -⟩
      exact ⟨h4, ⟨h1, h2, h8, h5, h6, h7⟩, h3, h9⟩
    · rintro ⟨h4, ⟨h1, h2, h8, h5, h6, h7⟩, h3, h9⟩
      have hp1 := h1.pos
      have hp2 := h2.pos
      have hp3 := h3.pos
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_⟩
      · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
      · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
      · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, mem_switchedTriplesGen_one]
    unfold pairOKGen
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩
      exact ⟨h4, ⟨h1, h2, h7, h5, h6⟩, h3, h8⟩
    · rintro ⟨h4, ⟨h1, h2, h7, h5, h6⟩, h3, h8⟩
      have hp1 := h1.pos
      have hp2 := h2.pos
      have hp3 := h3.pos
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_⟩
      · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
      · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
      · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)


/-- **The factorisation** `a_j(x, m) = (α_j ∗ β)(m)` for `m ⩾ 1`: a triple
`(p₁, p₂, p₃)` is a pair `(p₁, p₂)` with product `k ∣ m` together with the prime
`p₃ = m/k ⩾ z`. -/
theorem switchedA_eq_convGen (j : Fin 2) (x m : ℕ) (hm : 1 ≤ m) :
    (switchedAGen α β j x m : ℂ) = dirichletConvC (switchedAlphaGen α β j x) (switchedBetaGen α x) m := by
  unfold switchedAGen dirichletConvC
  have hmaps : ((switchedTriplesGen α β j x m : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)).MapsTo
      (fun t => t.1 * t.2.1) (m.divisors : Set ℕ) := by
    rintro ⟨p₁, p₂, p₃⟩ ht
    have ht' := mem_switchedTriples_iff_pairGen.mp (mem_coe.mp ht)
    rw [mem_coe, Nat.mem_divisors]
    exact ⟨⟨p₃, ht'.1.symm⟩, by omega⟩
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  have hkm : k ∣ m := Nat.dvd_of_mem_divisors hk
  have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
  unfold switchedAlphaGen switchedBetaGen
  by_cases hβ : (m / k).Prime ∧ zGen α x ≤ m / k
  · rw [ite_eq_left hβ, mul_one]
    congr 1
    apply card_nbij' (fun t => (t.1, t.2.1)) (fun p => (p.1, p.2, m / k))
    · rintro ⟨p₁, p₂, p₃⟩ ht
      rw [mem_coe, mem_filter] at ht
      obtain ⟨ht, hkk⟩ := ht
      have ht' := mem_switchedTriples_iff_pairGen.mp ht
      rw [mem_coe, mem_switchedPairsGen]
      exact ⟨hkk, ht'.2.1⟩
    · rintro ⟨p₁, p₂⟩ hp
      rw [mem_coe, mem_switchedPairsGen] at hp
      rw [mem_coe, mem_filter, mem_switchedTriples_iff_pairGen]
      refine ⟨⟨?_, hp.2, hβ.1, hβ.2⟩, hp.1⟩
      rw [hp.1]
      exact Nat.mul_div_cancel' hkm
    · rintro ⟨p₁, p₂, p₃⟩ ht
      rw [mem_coe, mem_filter] at ht
      obtain ⟨ht, hkk⟩ := ht
      have ht' := mem_switchedTriples_iff_pairGen.mp ht
      simp only at hkk ⊢
      have h3 : p₃ = m / k := by
        rw [← ht'.1, ← hkk, Nat.mul_div_cancel_left _ (hkk ▸ hk0)]
      rw [h3]
    · rintro ⟨p₁, p₂⟩ _
      rfl
  · rw [ite_eq_right hβ, mul_zero, Nat.cast_eq_zero, card_eq_zero]
    apply filter_eq_empty_iff.mpr
    rintro ⟨p₁, p₂, p₃⟩ ht hkk
    have ht' := mem_switchedTriples_iff_pairGen.mp ht
    simp only at hkk
    have h3 : p₃ = m / k := by
      rw [← ht'.1, ← hkk, Nat.mul_div_cancel_left _ (hkk ▸ hk0)]
    exact hβ ⟨h3 ▸ ht'.2.2.1, h3 ▸ ht'.2.2.2⟩


/-- `|α_j(k)| ⩽ 1`: the smaller prime of an ordered pair is determined by `k`. -/
theorem norm_switchedAlpha_leGen (hαβ : α ≤ β) (j : Fin 2) (x k : ℕ) (hx : 1 ≤ x) : ‖switchedAlphaGen α β j x k‖ ≤ 1 := by
  unfold switchedAlphaGen
  rw [Complex.norm_natCast]
  have h : (switchedPairsGen α β j x k).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq
    rw [mem_switchedPairsGen] at hp hq
    have hpb := pairOK_boundsGen hαβ hx hp.2
    have hqb := pairOK_boundsGen hαβ hx hq.2
    have hu := ordered_prime_pair_unique hp.2.1 hp.2.2.1 hq.2.1 hq.2.2.1 hpb.1 hqb.1
      (hp.1.trans hq.1.symm)
    rw [hu.1, hu.2]
  exact_mod_cast h


theorem norm_switchedBeta_leGen (x n : ℕ) : ‖switchedBetaGen α x n‖ ≤ 1 := by
  unfold switchedBetaGen
  split_ifs
  · rw [norm_one]
  · rw [norm_zero]; exact zero_le_one


theorem switchedBeta_zeroGen (x : ℕ) : switchedBetaGen α x 0 = 0 := by
  unfold switchedBetaGen
  rw [ite_eq_right (fun h => Nat.not_prime_zero h.1)]


/-- The admissible pairs of a nonzero `α_j(k)`. -/
theorem exists_pair_of_switchedAlpha_ne_zeroGen {j : Fin 2} {x k : ℕ}
    (h : switchedAlphaGen α β j x k ≠ 0) :
    ∃ p₁ p₂, p₁ * p₂ = k ∧ pairOKGen α β j x p₁ p₂ := by
  unfold switchedAlphaGen at h
  rw [Nat.cast_ne_zero, ← pos_iff_ne_zero, card_pos] at h
  obtain ⟨⟨p₁, p₂⟩, hp⟩ := h
  exact ⟨p₁, p₂, (mem_switchedPairsGen.mp hp)⟩


/-- `x^{2/5} ⩽ z·y` once `2/5 ⩽ α + β`. -/
theorem rpow_two_fifths_le_zGen_mul_yGen (hab : 2 / 5 ≤ α + β) {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) ^ ((2 : ℝ) / 5) ≤ (zGen α x : ℝ) * (yGen β x : ℝ) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hz : (x : ℝ) ^ α ≤ zGen α x := Nat.le_ceil _
  have hy : (x : ℝ) ^ β ≤ yGen β x := Nat.le_ceil _
  have hsum : (x : ℝ) ^ α * (x : ℝ) ^ β = (x : ℝ) ^ (α + β) := (Real.rpow_add hx0 α β).symm
  have hmono : (x : ℝ) ^ ((2 : ℝ) / 5) ≤ (x : ℝ) ^ (α + β) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hab
  calc (x : ℝ) ^ ((2 : ℝ) / 5) ≤ (x : ℝ) ^ (α + β) := hmono
    _ = (x : ℝ) ^ α * (x : ℝ) ^ β := hsum.symm
    _ ≤ (zGen α x : ℝ) * (yGen β x : ℝ) :=
        mul_le_mul hz hy (by positivity) (Nat.cast_nonneg _)

/-- **The support of `α_j`**: `2 ⩽ k`, `x^{2/5} ⩽ k ⩽ 7x^{2/3}`. The upper bound is
`k³ = (p₁p₂)³ ⩽ (p₁p₂²)² ⩽ (4x + 3)² ⩽ 49x²`, from `p₁ ⩽ p₂`. -/
theorem switchedAlpha_supportGen (hαβ : α ≤ β) (hab : 2 / 5 ≤ α + β) {j : Fin 2} {x k : ℕ}
    (hx : 1 ≤ x)
    (h : switchedAlphaGen α β j x k ≠ 0) :
    2 ≤ k ∧ (x : ℝ) ^ ((2 : ℝ) / 5) ≤ k ∧ (k : ℝ) ≤ 7 * (x : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨p₁, p₂, hk, hok⟩ := exists_pair_of_switchedAlpha_ne_zeroGen h
  have hb := pairOK_boundsGen hαβ hx hok
  have hp₁ := hok.1
  have hp₂ := hok.2.1
  have hN := hok.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hk]
    exact le_trans hp₁.two_le (Nat.le_mul_of_pos_right _ hp₂.pos)
  · rw [← hk, Nat.cast_mul]
    exact (rpow_two_fifths_le_zGen_mul_yGen hab hx).trans
      (mul_le_mul (by exact_mod_cast hb.2.1) (by exact_mod_cast hb.2.2) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))
  · -- `k³ ⩽ 49x² ⩽ (7x^{2/3})³`
    have hcube : k ^ 3 ≤ (NS x) ^ 2 := by
      rw [← hk]
      have h1 : (p₁ * p₂) ^ 3 ≤ (p₁ * p₂ ^ 2) ^ 2 := by
        have : (p₁ * p₂) ^ 3 = p₁ ^ 2 * p₂ ^ 3 * p₁ := by ring
        have h2 : (p₁ * p₂ ^ 2) ^ 2 = p₁ ^ 2 * p₂ ^ 3 * p₂ := by ring
        rw [this, h2]
        exact Nat.mul_le_mul_left _ hb.1
      exact h1.trans (Nat.pow_le_pow_left hN 2)
    have hcube' : (k : ℝ) ^ 3 ≤ 343 * (x : ℝ) ^ 2 := by
      have h1 : ((k ^ 3 : ℕ) : ℝ) ≤ ((NS x ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcube
      push_cast [NS] at h1
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
      nlinarith
    rw [← seven_rpow_two_thirds_cube x] at hcube'
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp hcube'


/-- **Even values carry no weight** once `z ⩾ 3`: every factor of a triple is a prime
`⩾ z`, hence odd. -/
theorem switchedA_eq_zero_of_evenGen (hαβ : α ≤ β) {j : Fin 2} {x m : ℕ} (hx : 1 ≤ x) (hz : 3 ≤ zGen α x)
    (hm : Even m) : switchedAGen α β j x m = 0 := by
  unfold switchedAGen
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨p₁, p₂, p₃⟩ ht
  have ht' := mem_switchedTriples_iff_pairGen.mp ht
  have hb := pairOK_boundsGen hαβ hx ht'.2.1
  have hodd : ∀ p, p.Prime → zGen α x ≤ p → Odd p := fun p hp hzp =>
    hp.odd_of_ne_two (by omega)
  have h1 := hodd p₁ ht'.2.1.1 hb.2.1
  have h2 := hodd p₂ ht'.2.1.2.1 (hb.2.1.trans hb.1)
  have h3 := hodd p₃ ht'.2.2.1 ht'.2.2.2
  have hodd' : Odd m := by rw [← ht'.1]; exact (h1.mul h2).mul h3
  exact (Nat.not_even_iff_odd.mpr hodd') hm


/-- The switched window convolution `c = 1_{[2x+3, 4x+2]}·(α_j ∗ β)`. -/
noncomputable def switchedConvGen (α β : ℝ) (j : Fin 2) (x : ℕ) : ℕ → ℂ :=
  windowConv (switchedAlphaGen α β j x) (switchedBetaGen α x) (2 * x + 3) (4 * x + 2)


/-- On the window the convolution is `a_j`. -/
theorem sum_filter_switchedConvGen (j : Fin 2) (x : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Icc 1 (4 * x + 2)).filter P, switchedConvGen α β j x n =
      ((∑ m ∈ (switchedValues x).filter P, switchedAGen α β j x m : ℕ) : ℂ) := by
  unfold switchedConvGen
  rw [sum_filter_windowConv _ _ _ _ (by omega), Nat.cast_sum]
  have hw : Ico (2 * x + 3) (4 * x + 2 + 1) = switchedValues x := rfl
  rw [hw]
  apply sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := by
    have := (mem_Ico.mp (mem_filter.mp hm).1).1
    omega
  rw [switchedA_eq_convGen j x m hm1]


/-- Coprimality to `2r` and to `r` agree on the weighted values (all odd once `z ⩾ 3`). -/
theorem switchedWCoprime_eq_two_mulGen (hαβ : α ≤ β) (j : Fin 2) (x r : ℕ) (hx : 1 ≤ x) (hz : 3 ≤ zGen α x) :
    ∑ m ∈ (switchedValues x).filter (fun m => Nat.Coprime m (2 * r)), switchedAGen α β j x m =
      switchedWCoprimeGen α β j x r := by
  unfold switchedWCoprimeGen
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases ha : switchedAGen α β j x m = 0
  · rw [ha]
    simp only [ite_self]
  have hodd : Odd m := by
    rcases Nat.even_or_odd m with he | ho
    · exact absurd (switchedA_eq_zero_of_evenGen hαβ hx hz he) ha
    · exact ho
  have hiff : Nat.Coprime m (2 * r) ↔ Nat.Coprime m r := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Nat.coprime_two_right.mpr hodd, h⟩
  by_cases hc : Nat.Coprime m r
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]


/-- **One modulus**: the switched remainder at `r` is the discrepancy of the window
convolution at `q = 2r`, class `1`. -/
theorem switched_term_eqGen (hαβ : α ≤ β) (j : Fin 2) (x r : ℕ) (hx : 1 ≤ x) (hz : 3 ≤ zGen α x) :
    |(switchedClassGen α β j x r : ℝ) - (switchedWCoprimeGen α β j x r : ℝ) / (Nat.totient (2 * r) : ℝ)| =
      ‖apDiscrepancy (switchedConvGen α β j x) (4 * x + 2) (2 * r) 1‖ := by
  unfold apDiscrepancy
  rw [sum_filter_switchedConvGen, sum_filter_switchedConvGen, switchedWCoprime_eq_two_mulGen hαβ j x r hx hz]
  have hcl : ∑ m ∈ (switchedValues x).filter (fun m => Nat.ModEq (2 * r) m 1), switchedAGen α β j x m =
      switchedClassGen α β j x r := rfl
  rw [hcl]
  have hc : ((switchedClassGen α β j x r : ℕ) : ℂ) -
      ((Nat.totient (2 * r) : ℕ) : ℂ)⁻¹ * ((switchedWCoprimeGen α β j x r : ℕ) : ℂ) =
        (((switchedClassGen α β j x r : ℝ) -
          (switchedWCoprimeGen α β j x r : ℝ) / (Nat.totient (2 * r) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs]


/-- **The expansion**: for `x ⩾ 1` and `z ⩾ 3`, the switched remainder sum is at most
`Σ_{q ⩽ 2⌊D⌋} |Δ(c; 4x + 2, q, 1)|`. -/
theorem switchedRemSum_leGen (hαβ : α ≤ β) (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (hz : 3 ≤ zGen α x) :
    switchedRemSumGen α β j x ≤ ∑ q ∈ Icc 1 (2 * ⌊switchedLevel x⌋₊),
      ‖apDiscrepancy (switchedConvGen α β j x) (4 * x + 2) q 1‖ := by
  unfold switchedRemSumGen
  rw [sum_congr rfl (fun r _ => switched_term_eqGen hαβ j x r hx hz)]
  set S := (Icc 1 ⌊switchedLevel x⌋₊).filter Squarefree with hS
  have himg : ∑ r ∈ S, ‖apDiscrepancy (switchedConvGen α β j x) (4 * x + 2) (2 * r) 1‖ =
      ∑ q ∈ S.image (fun r => 2 * r), ‖apDiscrepancy (switchedConvGen α β j x) (4 * x + 2) q 1‖ := by
    rw [sum_image]
    intro a _ b _ hab
    simp only at hab
    omega
  rw [himg]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    have hr' := mem_Icc.mp (mem_filter.mp hr).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro q _ _
    exact norm_nonneg _


/-- The inner window sum of `β` is a prime sum over `(a, b]` with
`a = max(⌊(Y₁ − 1)/k⌋, z − 1)` and `b = ⌊Y/k⌋`. -/
theorem betaWindowSum_switchedBeta_eqGen (x : ℕ) {d : ℕ} (ξ : DirichletCharacter ℂ d)
    (Y₁ Y k l : ℕ) (hk : 1 ≤ k) (hY₁ : 1 ≤ Y₁) (hz : 1 ≤ zGen α x) :
    betaWindowSum (switchedBetaGen α x) ξ Y₁ Y k l =
      ∑ n ∈ (range (Y / k + 1)).filter
        (fun n => max ((Y₁ - 1) / k) (zGen α x - 1) < n ∧ (n.Prime ∧ Nat.Coprime n l)),
        ξ (n : ZMod d) := by
  unfold betaWindowSum switchedBetaGen
  have hstep : ∀ n ∈ (range (Y + 1)).filter (fun n => Y₁ ≤ k * n ∧ k * n ≤ Y ∧ Nat.Coprime n l),
      (if n.Prime ∧ zGen α x ≤ n then (1 : ℂ) else 0) * ξ (n : ZMod d) =
        if n.Prime ∧ zGen α x ≤ n then ξ (n : ZMod d) else 0 := by
    intro n _
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl hstep, ← sum_filter, filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, mem_range]
  have hk0 : 0 < k := hk
  have h1 : Y₁ ≤ k * n ↔ (Y₁ - 1) / k < n := by
    rw [Nat.div_lt_iff_lt_mul hk0, mul_comm]
    generalize n * k = t
    omega
  have h2 : k * n ≤ Y ↔ n ≤ Y / k := by
    rw [Nat.le_div_iff_mul_le hk0, mul_comm]
  have h3 : n ≤ Y / k → n < Y + 1 := fun h => by
    have := Nat.div_le_self Y k
    omega
  rw [h1, h2]
  constructor
  · rintro ⟨_, ⟨ha, hb, hc⟩, hp, hzn⟩
    exact ⟨by omega, max_lt ha (by omega), hp, hc⟩
  · rintro ⟨hb, hmax, hp, hc⟩
    obtain ⟨ha, hzn⟩ := max_lt_iff.mp hmax
    exact ⟨h3 (by omega), ⟨ha, by omega, hc⟩, hp, by omega⟩


/-- **The window bound from a prime-sum bound**: if `|Σ_{p ⩽ T, (p,l)=1} ξ(p)| ⩽ MT + ν'`
for every `T ⩾ T_min`, with `T_min ⩽ z − 1`, then the inner window sum of `β` at `k` is at
most `2M·Y/k + 2ν'`. -/
theorem norm_betaWindowSum_switchedBeta_leGen (x : ℕ) {d : ℕ} (ξ : DirichletCharacter ℂ d)
    (Y₁ Y k l : ℕ) (hk : 1 ≤ k) (hY₁ : 1 ≤ Y₁) (hz : 1 ≤ zGen α x) (Tmin : ℕ)
    (hTmin : Tmin ≤ zGen α x - 1) (M ν' : ℝ) (hM : 0 ≤ M) (hν' : 0 ≤ ν')
    (hS : ∀ T, Tmin ≤ T → ‖primeSumCoprime ξ l T‖ ≤ M * T + ν') :
    ‖betaWindowSum (switchedBetaGen α x) ξ Y₁ Y k l‖ ≤ 2 * M * ((Y : ℝ) / k) + 2 * ν' := by
  rw [betaWindowSum_switchedBeta_eqGen x ξ Y₁ Y k l hk hY₁ hz]
  set a := max ((Y₁ - 1) / k) (zGen α x - 1) with ha
  set b := Y / k with hb
  have hbY : (b : ℝ) ≤ (Y : ℝ) / k := Nat.cast_div_le
  have hRHS : 0 ≤ 2 * M * ((Y : ℝ) / k) + 2 * ν' := by positivity
  by_cases hab : a ≤ b
  · rw [sum_Ioc_filter_eq_sub _ _ a b hab]
    have hTa : Tmin ≤ a := hTmin.trans (le_max_right _ _)
    have hSb := hS b (hTa.trans hab)
    have hSa := hS a hTa
    unfold primeSumCoprime at hSb hSa
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    refine (norm_sub_le _ _).trans ?_
    have h1 : M * (b : ℝ) ≤ M * ((Y : ℝ) / k) := mul_le_mul_of_nonneg_left hbY hM
    have h2 : M * (a : ℝ) ≤ M * ((Y : ℝ) / k) := mul_le_mul_of_nonneg_left (hab'.trans hbY) hM
    linarith
  · have hempty : (range (b + 1)).filter (fun n => a < n ∧ (n.Prime ∧ Nat.Coprime n l)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n hn h
      rw [mem_range] at hn
      omega
    rw [hempty, sum_empty, norm_zero]
    exact hRHS


/-- With `t = x^{1/50} ⩾ 2` and `α ⩾ 1/10`: `z ⩾ 3`, `z − 1 ⩾ t²` and `log(z − 1) ⩾ (log x)/25`. -/
theorem zGen_facts (hα : 1 / 10 ≤ α) (x : ℕ) (ht : 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 50)) :
    3 ≤ zGen α x ∧ ((x : ℝ) ^ ((1 : ℝ) / 50)) ^ 2 ≤ ((zGen α x - 1 : ℕ) : ℝ) ∧
      Real.log x / 25 ≤ Real.log ((zGen α x - 1 : ℕ) : ℝ) := by
  set t := (x : ℝ) ^ ((1 : ℝ) / 50) with htdef
  have hx0 : (0 : ℝ) < x := by
    by_contra h
    have hx : (x : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [htdef, hx, Real.zero_rpow (by norm_num)] at ht
    linarith
  have h5 : t ^ 5 = (x : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hx1 : (1 : ℝ) ≤ x := by
    have : 0 < x := by exact_mod_cast hx0
    exact_mod_cast this
  have hz : t ^ 5 ≤ (zGen α x : ℝ) := by
    rw [h5]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 hα).trans (Nat.le_ceil _)
  have ht3 : 8 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have ht5 : t ^ 2 + 2 ≤ t ^ 5 := by
    have : t ^ 5 = t ^ 2 * t ^ 3 := by ring
    rw [this]
    nlinarith
  have hz3 : (3 : ℝ) ≤ zGen α x := by nlinarith [sq_nonneg t]
  have hz3' : 3 ≤ zGen α x := by exact_mod_cast hz3
  have hcast : ((zGen α x - 1 : ℕ) : ℝ) = (zGen α x : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsq : t ^ 2 ≤ ((zGen α x - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  refine ⟨hz3', hsq, ?_⟩
  have ht0 : 0 < t ^ 2 := by positivity
  have hlog := Real.log_le_log ht0 hsq
  have hlt : Real.log (t ^ 2) = Real.log x / 25 := by
    rw [Real.log_pow, htdef, Real.log_rpow hx0]
    push_cast
    ring
  linarith


/-- **The small-conductor hypothesis at the instance**: with the WS2 bound `hW` at
exponent `B`, `T_min = z − 1 ⩾ T₀` and `L ⩽ (log T_min)^B`, every inner window sum of `β`
is at most `κY/k + ν` with `κ = 2LC·exp(−c√(log T_min))`, `ν = 4 log Q`. -/
theorem switched_smallGen (j : Fin 2) (x : ℕ) (hx : 1 ≤ x) (B C c : ℝ) (hB : 0 ≤ B) (hc : 0 < c)
    (hC : 0 < C) (T₀ : ℕ)
    (hW : ∀ T : ℕ, T₀ ≤ T → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log T ^ B →
      ∀ ξ : DirichletCharacter ℂ d, ξ ≠ 1 →
        ‖∑ p ∈ (range (T + 1)).filter Nat.Prime, ξ (p : ZMod d)‖ ≤
          d * (C * T * Real.exp (-c * Real.sqrt (Real.log T))))
    (hT0 : T₀ ≤ zGen α x - 1) (hT1 : 1 ≤ zGen α x - 1) (L : ℝ)
    (hLB : L ≤ Real.log ((zGen α x - 1 : ℕ) : ℝ) ^ B) (Q : ℕ) :
    ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ L → ∀ ξ : DirichletCharacter ℂ d, ξ ≠ 1 →
      ∀ l : ℕ, 1 ≤ l → l ≤ Q → ∀ k, switchedAlphaGen α β j x k ≠ 0 →
        ‖betaWindowSum (switchedBetaGen α x) ξ (2 * x + 3) (4 * x + 2) k l‖ ≤
          2 * L * C * Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) *
            ((4 * x + 2 : ℕ) : ℝ) / k + 4 * Real.log Q := by
  intro d hd2 hdL ξ hξ l hl1 hlQ k hk
  set E := Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hk1 : 1 ≤ k := by
    obtain ⟨p₁, p₂, hk', hok⟩ := exists_pair_of_switchedAlpha_ne_zeroGen hk
    rw [← hk']
    exact Nat.mul_pos hok.1.pos hok.2.1.pos
  have hz1 : 1 ≤ zGen α x := by omega
  have hdB : (d : ℝ) ≤ Real.log ((zGen α x - 1 : ℕ) : ℝ) ^ B := hdL.trans hLB
  have hl0 : (0 : ℝ) ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl1)
  have hbound := norm_betaWindowSum_switchedBeta_leGen x ξ (2 * x + 3) (4 * x + 2) k l hk1
    (by omega) hz1 (zGen α x - 1) le_rfl (d * C * E) (2 * Real.log l) (by positivity)
    (by linarith)
    (fun T hT => norm_primeSumCoprime_le B C c hB hc hC T₀ hW (zGen α x - 1) hT0 hT1
      (by omega) hdB ξ hξ l hl1 T hT)
  refine hbound.trans ?_
  have hYk : 0 ≤ ((4 * x + 2 : ℕ) : ℝ) / k := by positivity
  have hd : 2 * (d * C * E) * (((4 * x + 2 : ℕ) : ℝ) / k) ≤
      2 * L * C * E * ((4 * x + 2 : ℕ) : ℝ) / k := by
    have h1 : 2 * (d * C * E) * (((4 * x + 2 : ℕ) : ℝ) / k) =
        (d : ℝ) * (2 * C * E * (((4 * x + 2 : ℕ) : ℝ) / k)) := by ring
    have h2 : 2 * L * C * E * ((4 * x + 2 : ℕ) : ℝ) / k =
        L * (2 * C * E * (((4 * x + 2 : ℕ) : ℝ) / k)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hdL (by positivity)
  have hlQ' : Real.log l ≤ Real.log Q :=
    Real.log_le_log (by exact_mod_cast hl1) (by exact_mod_cast hlQ)
  linarith


/-- The exponential piece: `108eC·ℓ^{3n+12}·E·x ⩽ x/3`. -/
theorem piece_exp_leGen (x n : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (ℓ : ℝ)
    (hlogT : ℓ / 25 ≤ Real.log ((zGen α x - 1 : ℕ) : ℝ))
    (hP1 : ℓ ^ (3 * n + 12) * Real.exp (-(c / 5 * Real.sqrt ℓ)) ≤ 1 / (324 * Real.exp 1 * C))
    (hℓ0 : 0 ≤ ℓ) :
    108 * Real.exp 1 * C * ((ℓ ^ n) ^ 3 * ℓ ^ 12) *
        Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) * x ≤ (x : ℝ) / 3 := by
  have hpow : (ℓ ^ n) ^ 3 * ℓ ^ 12 = ℓ ^ (3 * n + 12) := by ring
  have hsq : Real.sqrt ℓ / 5 ≤ Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ)) := by
    have h25 : Real.sqrt ℓ / 5 = Real.sqrt (ℓ / 25) := by
      rw [Real.sqrt_div' ℓ (by norm_num : (0 : ℝ) ≤ 25),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h25]
    exact Real.sqrt_le_sqrt hlogT
  have hEle : Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) ≤
      Real.exp (-(c / 5 * Real.sqrt ℓ)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsq hc.le
    linarith
  have hpos : 0 ≤ ℓ ^ (3 * n + 12) := by positivity
  have h1 : ℓ ^ (3 * n + 12) * Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) ≤
      1 / (324 * Real.exp 1 * C) :=
    (mul_le_mul_of_nonneg_left hEle hpos).trans hP1
  have hk : 0 ≤ 108 * Real.exp 1 * C * (x : ℝ) := by positivity
  calc 108 * Real.exp 1 * C * ((ℓ ^ n) ^ 3 * ℓ ^ 12) *
        Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) * x
      = (108 * Real.exp 1 * C * x) *
          (ℓ ^ (3 * n + 12) * Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ)))) := by
        rw [hpow]; ring
    _ ≤ (108 * Real.exp 1 * C * x) * (1 / (324 * Real.exp 1 * C)) :=
        mul_le_mul_of_nonneg_left h1 hk
    _ = (x : ℝ) / 3 := by field_simp; ring


/-- **The instance bound**: at `x` satisfying the eventual conditions, the general
theorem's right side at the instance is at most `x/(log x)^n`. -/
theorem switched_rhs_leGen (x n : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (hx : 7 ≤ x)
    (hℓ1 : 1 ≤ Real.log x) (hℓbig : 4665600 * Real.exp 1 ≤ Real.log x)
    (hlogT : Real.log x / 25 ≤ Real.log ((zGen α x - 1 : ℕ) : ℝ))
    (hP1 : Real.log x ^ (3 * n + 12) * Real.exp (-(c / 5 * Real.sqrt (Real.log x))) ≤
      1 / (324 * Real.exp 1 * C))
    (hP3 : Real.log x ^ (2 * n + 7) * (x : ℝ) ^ ((999 : ℝ) / 1000) ≤
      1 / (3 * 3888168 * Real.exp 1) * x) :
    Real.exp 1 * (1 + Real.log (switchedQ x)) *
      (Real.log x ^ (n + 5) *
          (2 * Real.log x ^ (n + 5) * C *
              Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) *
              ((4 * x + 2 : ℕ) : ℝ) * (1 + Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3))) +
            4 * Real.log (switchedQ x) * (7 * (x : ℝ) ^ ((2 : ℝ) / 3))) +
        5400 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 3 *
          (2 * ((4 * x + 2 : ℕ) : ℝ) / Real.log x ^ (n + 5) +
            2 * Real.sqrt (7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ)) +
            2 * ((4 * x + 2 : ℕ) : ℝ) / Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5))) +
        7200 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 2 * (switchedQ x : ℝ) *
          Real.sqrt ((4 * x + 2 : ℕ) : ℝ)) ≤
      (x : ℝ) / Real.log x ^ n := by
  have hx1 : 1 ≤ x := by omega
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hX0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hXθ0 : 0 ≤ (x : ℝ) ^ ((999 : ℝ) / 1000) := Real.rpow_nonneg hX0 _
  have hE0 : 0 ≤ Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))) :=
    (Real.exp_pos _).le
  obtain ⟨hlQ0, hlQ⟩ := log_switchedQ_le (by omega : 2 ≤ x)
  have hlY := log_four_mul_add_two_le (by omega : 5 ≤ x)
  have hlY0 : 0 ≤ Real.log ((4 * x + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * x + 2))
  obtain ⟨hK1, hKθ, hlK⟩ := K₁_facts hx
  have hlK0 : 0 ≤ Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)) := Real.log_nonneg hK1
  have hY : ((4 * x + 2 : ℕ) : ℝ) ≤ 6 * x := by
    push_cast
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    linarith
  have hu1 : 1 ≤ Real.log x ^ n := one_le_pow₀ hℓ1
  have hu0 : 0 < Real.log x ^ n := by linarith
  have hL : 0 < Real.log x ^ (n + 5) := by positivity
  have hbr := bracket_le (Real.log x ^ (n + 5)) (Real.log x) x ((x : ℝ) ^ ((999 : ℝ) / 1000)) C
    (Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ)))) (Real.log (switchedQ x))
    (Real.log ((4 * x + 2 : ℕ) : ℝ)) (Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)))
    ((4 * x + 2 : ℕ) : ℝ) (7 * (x : ℝ) ^ ((2 : ℝ) / 3))
    (Real.sqrt (7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ)))
    (2 * ((4 * x + 2 : ℕ) : ℝ) / Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5)))
    ((switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ))
    hL hℓ1 hX0 hC.le hE0 hlQ hlY0 hlY hlK0 hlK (Nat.cast_nonneg _) hY (by linarith) hKθ
    (Real.sqrt_nonneg _) (sqrt_K₁_mul_Y_le hx1) (by positivity) (two_Y_div_sqrt_K₀_le hx1)
    (by positivity) (switchedQ_mul_sqrt_le hx1)
  have hbr0 := bracket_nonneg (Real.log x ^ (n + 5)) C
    (Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ)))) (Real.log (switchedQ x))
    (Real.log ((4 * x + 2 : ℕ) : ℝ)) (Real.log (7 * (x : ℝ) ^ ((2 : ℝ) / 3)))
    ((4 * x + 2 : ℕ) : ℝ) (7 * (x : ℝ) ^ ((2 : ℝ) / 3))
    (Real.sqrt (7 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((4 * x + 2 : ℕ) : ℝ)))
    (2 * ((4 * x + 2 : ℕ) : ℝ) / Real.sqrt ((x : ℝ) ^ ((2 : ℝ) / 5)))
    ((switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ))
    hL hC.le hE0 hlQ0 hlY0 hlK0 (Nat.cast_nonneg _) (by linarith) (Real.sqrt_nonneg _)
    (by positivity) (by positivity)
  have hexp := expanded_le (Real.log x ^ n) (Real.log x) x ((x : ℝ) ^ ((999 : ℝ) / 1000)) C
    (Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ)))) hu1 hℓ1 hXθ0
  rw [← pow_add] at hexp
  have h1 := piece_exp_leGen x n C c hC hc (Real.log x) hlogT hP1 (by linarith)
  have h2 := piece_main_le x (Real.log x) hℓbig
  have h3 := piece_power_le x n (Real.log x) hP3
  have hF : Real.exp 1 * (1 + Real.log (switchedQ x)) ≤ Real.exp 1 * (3 * Real.log x) :=
    mul_le_mul_of_nonneg_left (by linarith) he0.le
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul hF hbr hbr0 (by positivity)) hu0.le
  rw [le_div_iff₀ hu0]
  have hassoc : 7200 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 2 * (switchedQ x : ℝ) *
      Real.sqrt ((4 * x + 2 : ℕ) : ℝ) = 7200 * Real.log ((4 * x + 2 : ℕ) : ℝ) ^ 2 *
      ((switchedQ x : ℝ) * Real.sqrt ((4 * x + 2 : ℕ) : ℝ)) := by ring
  rw [hassoc]
  refine hstep.trans (hexp.trans ?_)
  linarith only [h1, h2, h3]


/-- `L = (log x)^{n+5} ⩽ (log T_min)^{n+6}` once `log T_min ⩾ (log x)/25` and
`log x ⩾ 25^{n+6}`. -/
theorem logL_leGen (x n : ℕ) (hℓ25 : (25 : ℝ) ^ (n + 6) ≤ Real.log x)
    (hlogT : Real.log x / 25 ≤ Real.log ((zGen α x - 1 : ℕ) : ℝ)) :
    Real.log x ^ (n + 5) ≤ Real.log ((zGen α x - 1 : ℕ) : ℝ) ^ ((n : ℝ) + 6) := by
  have hℓ0 : 0 ≤ Real.log x := le_trans (by positivity) hℓ25
  rw [show ((n : ℝ) + 6) = ((n + 6 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact (pow_le_div_pow_succ (Real.log x) (n + 5) hℓ25).trans
    (pow_le_pow_left₀ (by positivity) hlogT (n + 6))


/-- **The switched distribution from Siegel–Walfisz, general exponents** (Brief 99, WS3).
`switchedDistributionGen_obligation α β` (Brief 99, WS1) holds under
`siegelWalfisz_obligation` for `1/10 ⩽ α ⩽ β` with `2/5 ⩽ α + β`. Brief 76's proof of
`switchedDistribution_of_siegelWalfisz`, with the exponents as parameters.

The route: the switched weights factor exactly as `a_j = α_j ∗ β` on the window
`[2x + 3, 4x + 2]` (`switchedA_eq_convGen`), with `|α_j| ⩽ 1` supported in
`[x^{2/5}, 7x^{2/3}]` and `β` the primes `⩾ z`; the remainder sum is a sum of
discrepancies at the moduli `q = 2r ⩽ 2x^{499/1000}` (`switchedRemSum_leGen`); the general
window theorem `sum_norm_apDiscrepancy_windowConv_le` (Brief 76, WS1, unconditional)
bounds that sum, its small-conductor input coming from Siegel–Walfisz
(`primeCharSum_small_of_siegelWalfisz`, WS2) and its large conductors from the
corrected type-II estimate; the result is `⩽ x/(log x)^A` eventually.

**Conditional** on `siegelWalfisz_obligation` (Koukoulopoulos' Theorem 12.1, in a form
his printed statement implies), not proved here. It is ineffective (Siegel's theorem),
so no threshold here is effective. This is a Bombieri–Vinogradov-type estimate for a
bilinear convolution, of a classical kind; it is not new, and it says nothing about
Sophie Germain primes. -/
theorem switchedDistributionGen_of_siegelWalfisz (hSW : siegelWalfisz_obligation)
    (hα : 1 / 10 ≤ α) (hαβ : α ≤ β) (hab : 2 / 5 ≤ α + β) :
    switchedDistributionGen_obligation α β := by
  intro j A hA
  set n := ⌈A⌉₊ with hn
  obtain ⟨C, c, hC, hc, T₀, hW⟩ :=
    primeCharSum_small_of_siegelWalfisz hSW ((n : ℝ) + 6) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop 7,
    eventually_rpow_ge (θ := (1 : ℝ) / 50) (by norm_num) (max 2 ((T₀ : ℝ) + 1)),
    eventually_log_ge 1, eventually_log_ge ((25 : ℝ) ^ (n + 6)),
    eventually_log_ge (4665600 * Real.exp 1),
    eventually_log_pow_mul_exp_le (3 * n + 12) (a := c / 5) (by positivity)
      (ε := 1 / (324 * Real.exp 1 * C)) (by positivity),
    eventually_log_pow_mul_rpow_le (2 * n + 7) (θ := (999 : ℝ) / 1000) (by norm_num)
      (ε := 1 / (3 * 3888168 * Real.exp 1)) (by positivity)]
    with x hx7 ht hℓ1 hℓ25 hℓbig hP1 hP3
  have hx1 : 1 ≤ x := by omega
  obtain ⟨hz3, hsq, hlogT⟩ := zGen_facts hα x ((le_max_left _ _).trans ht)
  -- `T_min = z − 1` is at least `T₀ + 1` and at least `1`
  have ht1 : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 50) := le_trans (by norm_num) ((le_max_left _ _).trans ht)
  have htt : (x : ℝ) ^ ((1 : ℝ) / 50) ≤ ((x : ℝ) ^ ((1 : ℝ) / 50)) ^ 2 := by nlinarith
  have hTr : (T₀ : ℝ) + 1 ≤ ((zGen α x - 1 : ℕ) : ℝ) :=
    ((le_max_right _ _).trans ht).trans (htt.trans hsq)
  have hT0 : T₀ ≤ zGen α x - 1 := by
    have : (T₀ : ℝ) < ((zGen α x - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this.le
  have hT1 : 1 ≤ zGen α x - 1 := by omega
  have hLB := logL_leGen x n hℓ25 hlogT
  have hsmall := switched_smallGen (β := β) j x hx1 ((n : ℝ) + 6) C c (by positivity) hc hC T₀ hW hT0 hT1
    (Real.log x ^ (n + 5)) hLB (switchedQ x)
  have hgen := sum_norm_apDiscrepancy_windowConv_le (switchedAlphaGen α β j x) (switchedBetaGen α x)
    (2 * x + 3) (4 * x + 2) (switchedQ x) ((x : ℝ) ^ ((2 : ℝ) / 5))
    (7 * (x : ℝ) ^ ((2 : ℝ) / 3)) (Real.log x ^ (n + 5))
    (2 * Real.log x ^ (n + 5) * C * Real.exp (-c * Real.sqrt (Real.log ((zGen α x - 1 : ℕ) : ℝ))))
    (4 * Real.log (switchedQ x)) (by omega) (by omega) (by omega)
    ((switchedQ_le hx1).trans (by omega)) (one_le_pow₀ hℓ1)
    (by positivity) (by linarith [(log_switchedQ_le (by omega : 2 ≤ x)).1])
    (Real.rpow_pos_of_pos (by exact_mod_cast hx1) _) (K₁_facts hx7).1
    (fun k => norm_switchedAlpha_leGen hαβ j x k hx1) (norm_switchedBeta_leGen x) (switchedBeta_zeroGen x)
    (fun k hk => switchedAlpha_supportGen hαβ hab hx1 hk) hsmall
  have hrhs := switched_rhs_leGen x n C c hC hc hx7 hℓ1 hℓbig hlogT hP1 hP3
  calc switchedRemSumGen α β j x
      ≤ ∑ q ∈ Icc 1 (switchedQ x), ‖TypeI.apDiscrepancy (switchedConvGen α β j x) (4 * x + 2) q 1‖ :=
        switchedRemSum_leGen hαβ j x hx1 hz3
    _ ≤ _ := hgen
    _ ≤ (x : ℝ) / Real.log x ^ n := hrhs
    _ ≤ (x : ℝ) / Real.log x ^ A := div_log_pow_le_div_log_rpow x n A (Nat.le_ceil A) hℓ1

/-- `switchedDistributionGen_of_siegelWalfisz` with `siegelWalfisz_proved` (Brief 90).
Unconditional; ineffective. -/
theorem switchedDistributionGen_proved (hα : 1 / 10 ≤ α) (hαβ : α ≤ β) (hab : 2 / 5 ≤ α + β) :
    switchedDistributionGen_obligation α β :=
  switchedDistributionGen_of_siegelWalfisz siegelWalfisz_proved hα hαβ hab

/-- **The switched distribution at `(1/8, 3/10)`**, conditional on
`siegelWalfisz_obligation`: `1/10 ⩽ 1/8 ⩽ 3/10` and `1/8 + 3/10 = 17/40 ⩾ 2/5`. -/
theorem switchedDistribution8_of_siegelWalfisz (hSW : siegelWalfisz_obligation) :
    switchedDistributionGen_obligation (1 / 8) (3 / 10) :=
  switchedDistributionGen_of_siegelWalfisz hSW (by norm_num) (by norm_num) (by norm_num)

/-- `switchedDistribution8_of_siegelWalfisz` with `siegelWalfisz_proved`. Unconditional;
ineffective. -/
theorem switchedDistribution8_proved : switchedDistributionGen_obligation (1 / 8) (3 / 10) :=
  switchedDistribution8_of_siegelWalfisz siegelWalfisz_proved

/-- **Consistency**: the frozen `switchedDistribution_of_siegelWalfisz` (Brief 76), rederived
from the general theorem at `(1/10, 997/3000)`. A check, not a replacement. -/
theorem switchedDistribution_of_siegelWalfisz_viaGen (hSW : siegelWalfisz_obligation) :
    switchedDistribution_obligation :=
  switchedDistributionGen_frozen_iff.mp
    (switchedDistributionGen_of_siegelWalfisz hSW (by norm_num) (by norm_num) (by norm_num))

end SwitchedBVGen

end PsiQ2
