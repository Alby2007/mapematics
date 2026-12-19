import PsiQ2.SophieGermain.SieveAP
import PsiQ2.SophieGermain.MertensUpper

/-!
# Survivors stratified by a large prime factor

This file separates two statements which are easy to conflate.  The upper
progression sieve controls prime inputs whose companion is divisible by a
specified large prime **and** whose whole polynomial value survives the small
prime sieve.  It does not, without additional input, control arbitrary prime
inputs whose companion merely has a large prime factor, since the cofactor may
also have small prime factors.  The counting definitions below therefore carry
the survivor hypothesis explicitly.
-/

noncomputable section

open Nat hiding log
open Finset Real
open scoped Nat.Prime

namespace PsiQ2

/-- Primes in the real interval `(x^α, x^β]`, encoded using the fact that an
integer `p` satisfies `a < p` exactly when `⌊a⌋₊ < p`. -/
noncomputable def sgPrimePowerInterval (x : ℕ) (α β : ℝ) : Finset ℕ :=
  (Finset.Ico (⌊((x : ℝ) ^ α)⌋₊ + 1) (⌊((x : ℝ) ^ β)⌋₊ + 1)).filter Nat.Prime

/-- The part of the prime-power interval above the sieve height.  For actual
survivors this is not a restriction: a prime at most `z` cannot divide the
companion `2n + 1`. -/
noncomputable def sgPrimePowerIntervalLarge
    (x z : ℕ) (α β : ℝ) : Finset ℕ :=
  (sgPrimePowerInterval x α β).filter fun ℓ => z < ℓ

theorem prime_of_mem_sgPrimePowerInterval
    {x ℓ : ℕ} {α β : ℝ} (hℓ : ℓ ∈ sgPrimePowerInterval x α β) :
    ℓ.Prime :=
  (Finset.mem_filter.mp hℓ).2

theorem z_lt_of_mem_sgPrimePowerIntervalLarge
    {x z ℓ : ℕ} {α β : ℝ} (hℓ : ℓ ∈ sgPrimePowerIntervalLarge x z α β) :
    z < ℓ :=
  (Finset.mem_filter.mp hℓ).2

theorem prime_of_mem_sgPrimePowerIntervalLarge
    {x z ℓ : ℕ} {α β : ℝ} (hℓ : ℓ ∈ sgPrimePowerIntervalLarge x z α β) :
    ℓ.Prime :=
  prime_of_mem_sgPrimePowerInterval (Finset.mem_filter.mp hℓ).1

theorem ne_two_of_mem_sgPrimePowerIntervalLarge
    {x z ℓ : ℕ} {α β : ℝ} (hz : 2 ≤ z)
    (hℓ : ℓ ∈ sgPrimePowerIntervalLarge x z α β) :
    ℓ ≠ 2 := by
  have hlt := z_lt_of_mem_sgPrimePowerIntervalLarge hℓ
  omega

/-- When `β ≤ 1/2`, every prime in `(x^α, x^β]` is at most `x` for `x ≥ 1`. -/
theorem mem_sgPrimePowerInterval_le_self_of_beta_le_half
    {x ℓ : ℕ} {α β : ℝ} (hℓ : ℓ ∈ sgPrimePowerInterval x α β)
    (hx : 1 ≤ (x : ℝ)) (hβ : β ≤ 1 / 2) :
    ℓ ≤ x := by
  have hmem := (Finset.mem_filter.mp hℓ).1
  have hlt : ℓ < ⌊((x : ℝ) ^ β)⌋₊ + 1 := (Finset.mem_Ico.mp hmem).2
  have hlefloor : ℓ ≤ ⌊((x : ℝ) ^ β)⌋₊ := Nat.le_of_lt_succ hlt
  have hlefloorreal : (ℓ : ℝ) ≤ ⌊((x : ℝ) ^ β)⌋₊ := by exact_mod_cast hlefloor
  have hfloorle : (⌊((x : ℝ) ^ β)⌋₊ : ℝ) ≤ (x : ℝ) ^ β :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) β)
  have hβone : β ≤ 1 := hβ.trans (by norm_num)
  have hexp : (x : ℝ) ^ β ≤ (x : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx hβone
  rw [Real.rpow_one] at hexp
  have hreal : (ℓ : ℝ) ≤ x := hlefloorreal.trans (hfloorle.trans hexp)
  exact_mod_cast hreal

/-- Survivors of the Sophie Germain sieve whose companion has a prime divisor
in the real interval `(x^α, x^β]`.  The explicit `sgSurvivor` hypothesis is
essential: it is what makes the upper-sieve union bound valid. -/
noncomputable def sgSurvivorFactorIntervalCount
    (x z : ℕ) (α β : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ sgSurvivor x z n ∧
      ∃ ℓ ∈ sgPrimePowerInterval x α β, ℓ ∣ 2 * n + 1).card

/-- Union bound over the possible large prime divisors of the companion. -/
theorem sgSurvivorFactorIntervalCount_le_sum_piSGAP
    (x z : ℕ) (α β : ℝ) :
    sgSurvivorFactorIntervalCount x z α β ≤
      ∑ ℓ ∈ sgPrimePowerInterval x α β, piSGAP x z ℓ := by
  classical
  let P : Finset ℕ := sgPrimePowerInterval x α β
  let A : ℕ → Finset ℕ := fun ℓ =>
    (Finset.Icc 0 x).filter fun n =>
      n.Prime ∧ ℓ ∣ 2 * n + 1 ∧ sgSurvivor x z n
  let T : Finset ℕ := (Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ sgSurvivor x z n ∧ ∃ ℓ ∈ P, ℓ ∣ 2 * n + 1
  have hT_subset : T ⊆ P.biUnion A := by
    intro n hn
    have hnT := Finset.mem_filter.mp hn
    rcases hnT with ⟨hnIcc, hp, hsurv, ℓ, hℓP, hℓdvd⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨ℓ, hℓP, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨hnIcc, hp, hℓdvd, hsurv⟩
  have hcard : T.card ≤ (P.biUnion A).card := Finset.card_le_card hT_subset
  have hub : (P.biUnion A).card ≤ ∑ ℓ ∈ P, (A ℓ).card := Finset.card_biUnion_le
  have hcount : sgSurvivorFactorIntervalCount x z α β = T.card := rfl
  have hA : ∀ ℓ, (A ℓ).card = piSGAP x z ℓ := fun ℓ => rfl
  calc
    sgSurvivorFactorIntervalCount x z α β = T.card := hcount
    _ ≤ ∑ ℓ ∈ P, (A ℓ).card := hcard.trans hub
    _ = ∑ ℓ ∈ P, piSGAP x z ℓ := Finset.sum_congr rfl fun ℓ _ => hA ℓ

/-- Union bound over only the large prime divisors above the sieve height.
This refinement is exact for survivors: smaller interval primes cannot divide
their companions. -/
theorem sgSurvivorFactorIntervalCount_le_sum_piSGAP_large
    (x z : ℕ) (α β : ℝ) :
    sgSurvivorFactorIntervalCount x z α β ≤
      ∑ ℓ ∈ sgPrimePowerIntervalLarge x z α β, piSGAP x z ℓ := by
  classical
  let P : Finset ℕ := sgPrimePowerInterval x α β
  let PL : Finset ℕ := sgPrimePowerIntervalLarge x z α β
  let A : ℕ → Finset ℕ := fun ℓ =>
    (Finset.Icc 0 x).filter fun n =>
      n.Prime ∧ ℓ ∣ 2 * n + 1 ∧ sgSurvivor x z n
  let T : Finset ℕ := (Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ sgSurvivor x z n ∧ ∃ ℓ ∈ P, ℓ ∣ 2 * n + 1
  have hT_subset : T ⊆ PL.biUnion A := by
    intro n hn
    have hnT := Finset.mem_filter.mp hn
    rcases hnT with ⟨hnIcc, hp, hsurv, ℓ, hℓP, hℓdvd⟩
    have hℓprime : ℓ.Prime := prime_of_mem_sgPrimePowerInterval hℓP
    have hzℓ : z < ℓ := by
      by_contra hnot
      have hle : ℓ ≤ z := by omega
      have hdivprod : ℓ ∣ n * (2 * n + 1) := dvd_mul_of_dvd_right hℓdvd n
      exact (hsurv.2 ℓ hℓprime hle) hdivprod
    have hℓPL : ℓ ∈ PL := by
      dsimp [PL, sgPrimePowerIntervalLarge]
      exact Finset.mem_filter.mpr ⟨hℓP, hzℓ⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨ℓ, hℓPL, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨hnIcc, hp, hℓdvd, hsurv⟩
  have hcard : T.card ≤ (PL.biUnion A).card := Finset.card_le_card hT_subset
  have hub : (PL.biUnion A).card ≤ ∑ ℓ ∈ PL, (A ℓ).card := Finset.card_biUnion_le
  have hcount : sgSurvivorFactorIntervalCount x z α β = T.card := rfl
  have hA : ∀ ℓ, (A ℓ).card = piSGAP x z ℓ := fun ℓ => rfl
  calc
    sgSurvivorFactorIntervalCount x z α β = T.card := hcount
    _ ≤ ∑ ℓ ∈ PL, (A ℓ).card := hcard.trans hub
    _ = ∑ ℓ ∈ PL, piSGAP x z ℓ := Finset.sum_congr rfl fun ℓ _ => hA ℓ

/-- Pointwise application of the arithmetic-progression Selberg bound over a
finite set of large primes. -/
theorem sum_piSGAP_le_sum_truncated_error
    (x z R : ℕ) (P : Finset ℕ) (hR : 1 ≤ R)
    (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ z < ℓ ∧ ℓ ≠ 2) :
    (∑ ℓ ∈ P, (piSGAP x z ℓ : ℝ)) ≤
      ∑ ℓ ∈ P, ((z + 1 : ℝ) +
        (((x : ℝ) / ℓ + 1) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) +
        (R : ℝ) ^ 8) := by
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rcases hP ℓ hℓ with ⟨hprime, hzℓ, hℓ2⟩
  exact piSG_AP_le x z R ℓ hR hprime hzℓ hℓ2


/-- The factor-stratified survivor count is trivially bounded by the total
survivor count at the same sieve height. -/
theorem sgSurvivorFactorIntervalCount_le_sgSurvivorCount
    (x z : ℕ) (α β : ℝ) :
    sgSurvivorFactorIntervalCount x z α β ≤ sgSurvivorCount x z := by
  classical
  unfold sgSurvivorFactorIntervalCount sgSurvivorCount
  apply Finset.card_le_card
  intro n hn
  have hnT := Finset.mem_filter.mp hn
  rcases hnT with ⟨hnIcc, hp, hsurv, -⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨hp.one_le, (Finset.mem_Icc.mp hnIcc).2⟩, hsurv⟩

/-- A uniform large-`x` upper bound for survivor counts stratified by the
location of a companion prime factor.  This version uses only the total
survivor bound; sharper width-dependent sieve estimates can be inserted
alongside it without changing the statement. -/
theorem sgSurvivorFactorIntervalCount_le_width_bound
    {x : ℕ} (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (hx : 2 ^ 99 ≤ x) :
    (sgSurvivorFactorIntervalCount x (sgNinthDyadic x) α β : ℝ) ≤
      (8000 * (Real.log (β / α) + 1)) * x / Real.log x ^ 2 := by
  have hsub := sgSurvivorFactorIntervalCount_le_sgSurvivorCount x (sgNinthDyadic x) α β
  have htotal := card_survivors_le hx
  have hcountreal : (sgSurvivorFactorIntervalCount x (sgNinthDyadic x) α β : ℝ) ≤
      (sgSurvivorCount x (sgNinthDyadic x) : ℝ) := by exact_mod_cast hsub
  have hratio : 1 < β / α := by
    rw [one_lt_div hα]
    exact hαβ
  have hlognonneg : 0 ≤ Real.log (β / α) := (Real.log_pos hratio).le
  have hxlognonneg : 0 ≤ (x : ℝ) / Real.log x ^ 2 := by positivity
  have hscale : (8000 : ℝ) * x / Real.log x ^ 2 ≤
      (8000 * (Real.log (β / α) + 1)) * x / Real.log x ^ 2 := by
    have hfac : (1 : ℝ) ≤ Real.log (β / α) + 1 := by linarith
    have hq := mul_le_mul_of_nonneg_right hfac hxlognonneg
    have hq8 := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 8000)
    calc
      (8000 : ℝ) * x / Real.log x ^ 2 = 8000 * (1 * ((x : ℝ) / Real.log x ^ 2)) := by ring
      _ ≤ 8000 * ((Real.log (β / α) + 1) * ((x : ℝ) / Real.log x ^ 2)) := hq8
      _ = (8000 * (Real.log (β / α) + 1)) * x / Real.log x ^ 2 := by ring
  exact (hcountreal.trans htotal).trans hscale



/-- Finite arithmetic-progression sieve estimate summed over a set of large
primes.  The hypothesis `ℓ ≤ x` lets the harmless `+1` in the progression
mean be absorbed into a factor `2` in the reciprocal main term. -/
theorem sum_piSGAP_le_const_mul_height_error_add_main_inverse_sum
    (x z R : ℕ) (P : Finset ℕ) (hR : 1 ≤ R)
    (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ z < ℓ ∧ ℓ ≠ 2 ∧ ℓ ≤ x) :
    (∑ ℓ ∈ P, (piSGAP x z ℓ : ℝ)) ≤
      (P.card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) *
          ∑ ℓ ∈ P, (1 : ℝ) / ℓ := by
  let D : ℝ := truncatedSelbergDenominator (sgBoundingSieve x z) R
  have hpoint : ∀ ℓ ∈ P, (piSGAP x z ℓ : ℝ) ≤
      ((z + 1 : ℝ) + (R : ℝ) ^ 8) + (2 * (x : ℝ) / D) * (1 / ℓ) := by
    intro ℓ hℓP
    rcases hP ℓ hℓP with ⟨hprime, hzℓ, hℓ2, hlex⟩
    have hbase := piSG_AP_le x z R ℓ hR hprime hzℓ hℓ2
    have hDpos : 0 < D := by
      dsimp [D]
      exact truncatedSelbergDenominator_pos (sgBoundingSieve x z) hR
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hprime.pos
    have hxfrac : (1 : ℝ) ≤ (x : ℝ) / ℓ := by
      rw [le_div_iff₀ hℓpos]
      have hcast : (1 : ℝ) * ℓ ≤ x := by
        rw [one_mul]
        exact_mod_cast hlex
      simpa using hcast
    have hnum : (x : ℝ) / ℓ + 1 ≤ 2 * (x : ℝ) / ℓ := by
      calc
        (x : ℝ) / ℓ + 1 ≤ (x : ℝ) / ℓ + (x : ℝ) / ℓ :=
          add_le_add_right hxfrac _
        _ = 2 * ((x : ℝ) / ℓ) := by ring
        _ = 2 * (x : ℝ) / ℓ := by ring
    have hmainle : (((x : ℝ) / ℓ + 1) / D) ≤ (2 * (x : ℝ) / ℓ) / D :=
      div_le_div_of_nonneg_right hnum hDpos.le
    have hrewrite : (2 * (x : ℝ) / ℓ) / D = (2 * (x : ℝ) / D) * (1 / ℓ) := by ring
    linarith
  have hsum := Finset.sum_le_sum hpoint
  have hsplit :
      (∑ ℓ ∈ P, (((z + 1 : ℝ) + (R : ℝ) ^ 8) + (2 * (x : ℝ) / D) * (1 / ℓ))) =
        (P.card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
          (2 * (x : ℝ) / D) * ∑ ℓ ∈ P, (1 : ℝ) / ℓ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  calc
    (∑ ℓ ∈ P, (piSGAP x z ℓ : ℝ)) ≤
        ∑ ℓ ∈ P, (((z + 1 : ℝ) + (R : ℝ) ^ 8) + (2 * (x : ℝ) / D) * (1 / ℓ)) := hsum
    _ = (P.card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
          (2 * (x : ℝ) / D) * ∑ ℓ ∈ P, (1 : ℝ) / ℓ := hsplit
    _ = (P.card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) *
          ∑ ℓ ∈ P, (1 : ℝ) / ℓ := rfl

/-- The union of the factor strata therefore satisfies the same finite
arithmetic-progression sieve estimate. -/
theorem sgSurvivorFactorIntervalCount_le_finite_AP_bound
    (x z R : ℕ) (α β : ℝ) (hR : 1 ≤ R)
    (hP : ∀ ℓ ∈ sgPrimePowerInterval x α β, ℓ.Prime ∧ z < ℓ ∧ ℓ ≠ 2 ∧ ℓ ≤ x) :
    (sgSurvivorFactorIntervalCount x z α β : ℝ) ≤
      ((sgPrimePowerInterval x α β).card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) *
          ∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ := by
  have hnat := sgSurvivorFactorIntervalCount_le_sum_piSGAP x z α β
  have hcountreal : (sgSurvivorFactorIntervalCount x z α β : ℝ) ≤
      ∑ ℓ ∈ sgPrimePowerInterval x α β, (piSGAP x z ℓ : ℝ) := by
    exact_mod_cast hnat
  exact hcountreal.trans
    (sum_piSGAP_le_const_mul_height_error_add_main_inverse_sum x z R
      (sgPrimePowerInterval x α β) hR hP)



/-- The reciprocal sum over the prime powers interval is the corresponding
difference of Abel prime-reciprocal sums. -/
theorem sum_inv_sgPrimePowerInterval_eq_primeReciprocalSum_sub
    (x : ℕ) {α β : ℝ} (hab : ((x : ℝ) ^ α) ≤ (x : ℝ) ^ β) :
    (∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ) =
      primeReciprocalSum ((x : ℝ) ^ β) - primeReciprocalSum ((x : ℝ) ^ α) := by
  unfold sgPrimePowerInterval
  exact (primeReciprocalSum_sub_eq_sum_prime_floor_Ioc hab).symm



/-- The logarithm of the ratio of endpoint logarithms is exactly the width
parameter `log (β / α)`. -/
theorem log_log_rpow_ratio_eq_log_ratio
    (x : ℕ) {α β : ℝ} (hx : 1 < (x : ℝ)) :
    Real.log (Real.log ((x : ℝ) ^ β) / Real.log ((x : ℝ) ^ α)) =
      Real.log (β / α) := by
  have hxpos : 0 < (x : ℝ) := by linarith
  rw [Real.log_rpow hxpos, Real.log_rpow hxpos]
  have hlogx : Real.log (x : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hx)
  rw [mul_div_mul_right _ _ hlogx]

/-- Width-dependent finite arithmetic-progression bound.  The power-sum error
is retained exactly, while the reciprocal main term is already controlled by
`log (β / α)` through the explicit upper Mertens estimate. -/
theorem sgSurvivorFactorIntervalCount_le_finite_width_bound
    (x z R : ℕ) (α β : ℝ) (hR : 1 ≤ R)
    (hP : ∀ ℓ ∈ sgPrimePowerInterval x α β, ℓ.Prime ∧ z < ℓ ∧ ℓ ≠ 2 ∧ ℓ ≤ x)
    (hx : 1 < (x : ℝ)) (hαβ : α < β)
    (hlower : 2 ≤ (x : ℝ) ^ α) :
    (sgSurvivorFactorIntervalCount x z α β : ℝ) ≤
      ((sgPrimePowerInterval x α β).card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) *
          (8 * Real.log (β / α) + 8 / (α * Real.log x)) := by
  have hab : ((x : ℝ) ^ α) ≤ (x : ℝ) ^ β :=
    (Real.rpow_lt_rpow_of_exponent_lt hx hαβ).le
  have hfinite := sgSurvivorFactorIntervalCount_le_finite_AP_bound x z R α β hR hP
  have hsumEq := sum_inv_sgPrimePowerInterval_eq_primeReciprocalSum_sub x hab
  have hmertens := primeReciprocalSum_sub_le_eight_log_log_ratio_add_eight_inv_log
    hlower hab
  rw [← hsumEq] at hmertens
  have hlogratio := log_log_rpow_ratio_eq_log_ratio x (α := α) (β := β) hx
  have hxpos : 0 < (x : ℝ) := by linarith
  have hloglower : Real.log ((x : ℝ) ^ α) = α * Real.log (x : ℝ) :=
    Real.log_rpow hxpos α
  have hrec : (∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ) ≤
      8 * Real.log (β / α) + 8 / (α * Real.log x) := by
    calc
      (∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ) ≤
          8 * Real.log (Real.log ((x : ℝ) ^ β) / Real.log ((x : ℝ) ^ α)) +
            8 / Real.log ((x : ℝ) ^ α) := hmertens
      _ = 8 * Real.log (β / α) + 8 / (α * Real.log x) := by
        rw [hlogratio, hloglower]
  have hDpos : 0 < truncatedSelbergDenominator (sgBoundingSieve x z) R :=
    truncatedSelbergDenominator_pos (sgBoundingSieve x z) hR
  have hcoeff_nonneg : 0 ≤ (2 * (x : ℝ)) /
      truncatedSelbergDenominator (sgBoundingSieve x z) R :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg x)) hDpos.le
  have hmain := mul_le_mul_of_nonneg_left hrec hcoeff_nonneg
  linarith



/-- The prime-power reciprocal sum over `(x^α, x^β]` is controlled by the
explicit upper Mertens interval estimate. -/
theorem sum_inv_sgPrimePowerInterval_le_width_mertens
    (x : ℕ) {α β : ℝ} (hx : 1 < (x : ℝ)) (hαβ : α < β)
    (hlower : 2 ≤ (x : ℝ) ^ α) :
    (∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ) ≤
      8 * Real.log (β / α) + 8 / (α * Real.log x) := by
  have hab : ((x : ℝ) ^ α) ≤ (x : ℝ) ^ β :=
    (Real.rpow_lt_rpow_of_exponent_lt hx hαβ).le
  have hsumEq := sum_inv_sgPrimePowerInterval_eq_primeReciprocalSum_sub x hab
  have hmertens := primeReciprocalSum_sub_le_eight_log_log_ratio_add_eight_inv_log
    hlower hab
  rw [← hsumEq] at hmertens
  have hlogratio := log_log_rpow_ratio_eq_log_ratio x (α := α) (β := β) hx
  have hxpos : 0 < (x : ℝ) := by linarith
  have hloglower : Real.log ((x : ℝ) ^ α) = α * Real.log (x : ℝ) :=
    Real.log_rpow hxpos α
  calc
    (∑ ℓ ∈ sgPrimePowerInterval x α β, (1 : ℝ) / ℓ) ≤
        8 * Real.log (Real.log ((x : ℝ) ^ β) / Real.log ((x : ℝ) ^ α)) +
          8 / Real.log ((x : ℝ) ^ α) := hmertens
    _ = 8 * Real.log (β / α) + 8 / (α * Real.log x) := by
      rw [hlogratio, hloglower]

/-- Finite width-dependent survivor bound over the primes above the sieve
height.  All progression hypotheses are verified from the interval membership;
the remaining error is the exact power-sieving error displayed on the right. -/
theorem sgSurvivorFactorIntervalCount_le_finite_width_bound_large
    (x z R : ℕ) (α β : ℝ) (hR : 1 ≤ R) (hz : 2 ≤ z)
    (hx : 1 < (x : ℝ)) (hαβ : α < β) (hβ : β ≤ 1 / 2)
    (hlower : 2 ≤ (x : ℝ) ^ α) :
    (sgSurvivorFactorIntervalCount x z α β : ℝ) ≤
      ((sgPrimePowerIntervalLarge x z α β).card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) *
          (8 * Real.log (β / α) + 8 / (α * Real.log x)) := by
  let PL : Finset ℕ := sgPrimePowerIntervalLarge x z α β
  let P : Finset ℕ := sgPrimePowerInterval x α β
  have hprops : ∀ ℓ ∈ PL, ℓ.Prime ∧ z < ℓ ∧ ℓ ≠ 2 ∧ ℓ ≤ x := by
    intro ℓ hℓ
    refine ⟨prime_of_mem_sgPrimePowerIntervalLarge hℓ,
      z_lt_of_mem_sgPrimePowerIntervalLarge hℓ,
      ne_two_of_mem_sgPrimePowerIntervalLarge hz hℓ, ?_⟩
    exact mem_sgPrimePowerInterval_le_self_of_beta_le_half
      (Finset.mem_filter.mp hℓ).1 hx.le hβ
  have hpointsum :=
    sum_piSGAP_le_const_mul_height_error_add_main_inverse_sum x z R PL hR hprops
  have hunionnat := sgSurvivorFactorIntervalCount_le_sum_piSGAP_large x z α β
  have hfinite : (sgSurvivorFactorIntervalCount x z α β : ℝ) ≤
      (PL.card : ℝ) * ((z + 1 : ℝ) + (R : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) R) *
          ∑ ℓ ∈ PL, (1 : ℝ) / ℓ := by
    have hcountreal : (sgSurvivorFactorIntervalCount x z α β : ℝ) ≤
        ∑ ℓ ∈ PL, (piSGAP x z ℓ : ℝ) := by
      exact_mod_cast hunionnat
    exact hcountreal.trans hpointsum
  have hsubsum : (∑ ℓ ∈ PL, (1 : ℝ) / ℓ) ≤
      ∑ ℓ ∈ P, (1 : ℝ) / ℓ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ℓ hℓ
      exact (Finset.mem_filter.mp hℓ).1
    · intro ℓ _ _
      positivity
  have hwidth := sum_inv_sgPrimePowerInterval_le_width_mertens x hx hαβ hlower
  have hrec : (∑ ℓ ∈ PL, (1 : ℝ) / ℓ) ≤
      8 * Real.log (β / α) + 8 / (α * Real.log x) := hsubsum.trans hwidth
  have hDpos : 0 < truncatedSelbergDenominator (sgBoundingSieve x z) R :=
    truncatedSelbergDenominator_pos (sgBoundingSieve x z) hR
  have hcoeff_nonneg : 0 ≤ (2 * (x : ℝ)) /
      truncatedSelbergDenominator (sgBoundingSieve x z) R :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg x)) hDpos.le
  have hmain := mul_le_mul_of_nonneg_left hrec hcoeff_nonneg
  dsimp [PL, P] at hfinite hmain ⊢
  linarith


end PsiQ2
