import PsiQ2.SophieGermain.SurvivorWidth

/-!
# Rough Sophie Germain companions

This file isolates the elementary structural consequences of a positive
smallest-prime-factor threshold for the companion `2n+1`.  The density bounds
are upper-sieve consequences only; no lower-bound or parity-breaking input is
used.
-/

noncomputable section

open Nat hiding log
open Finset Real
open scoped Nat.Prime

namespace PsiQ2

/-- Every prime factor of `m` is greater than the real threshold `y`. -/
def minFacAbove (m : ℕ) (y : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Prime inputs whose companion has no prime factor at most `x^θ`. -/
noncomputable def roughCompanionCount (x : ℕ) (θ : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ minFacAbove (2 * n + 1) ((x : ℝ) ^ θ)).card

/-- Prime inputs whose companion is an ordered product of two primes, both
forced to exceed `x^θ` by the size condition on the smaller factor. -/
noncomputable def P2CompanionCount (x : ℕ) (θ : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ 2 * n + 1 = p₁ * p₂ ∧
      ((x : ℝ) ^ θ) < p₁ ∧ p₁ ≤ p₂).card

/-- Natural-number form of a least-prime-factor threshold. -/
def minFacAboveNat (m y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → y ≤ p

/-- If all prime factors of `m` are at least `y` and `y^k` exceeds `m`, then
`m` has fewer than `k` prime factors counted with multiplicity.  This integer
form avoids all real-power asymptotics. -/
theorem omega_lt_of_minFacAboveNat_of_pow_gt {m y k : ℕ}
    (hy : 2 ≤ y) (hk : 0 < k) (hmin : minFacAboveNat m y)
    (hpow : m < y ^ k) :
    m.primeFactorsList.length < k := by
  by_contra hnot
  have hkle : k ≤ m.primeFactorsList.length := Nat.le_of_not_lt hnot
  by_cases hm0 : m = 0
  · subst m
    simp at hkle
    omega
  · have hall : ∀ q ∈ m.primeFactorsList, y ≤ q := by
      intro q hq
      exact hmin q (Nat.prime_of_mem_primeFactorsList hq)
        (Nat.dvd_of_mem_primeFactorsList hq)
    have hprodlow := pow_le_list_prod_of_forall_le y m.primeFactorsList hall
    rw [Nat.prod_primeFactorsList hm0] at hprodlow
    have hpowmono : y ^ k ≤ y ^ m.primeFactorsList.length :=
      Nat.pow_le_pow_right (by omega : 0 < y) hkle
    have hmle : y ^ k ≤ m := hpowmono.trans hprodlow
    exact not_lt_of_ge hmle hpow

/-- The natural number just above the real floor of a nonnegative quantity is
a lower bound for every natural number strictly above that quantity. -/
theorem floor_add_one_le_of_real_lt {a : ℝ} {p : ℕ}
    (ha : 0 ≤ a) (h : a < p) : ⌊a⌋₊ + 1 ≤ p := by
  by_contra hnot
  have hpfl : p ≤ ⌊a⌋₊ := by omega
  have hpreal : (p : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hpfl
  have hfloor : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  linarith

/-- Integer consequence of roughness for the Sophie Germain companion.  The
explicit power hypothesis is part of the input, so no asymptotic cutoff or real
power comparison is needed. -/
theorem omega_companion_le_of_rough
    {x n k : ℕ} {θ : ℝ}
    (hx : 1 ≤ x) (hθ : 0 ≤ θ) (hk : 0 < k)
    (hrough : minFacAbove (2 * n + 1) ((x : ℝ) ^ θ))
    (hpow : 2 * n + 1 < (⌊(x : ℝ) ^ θ⌋₊ + 1) ^ k) :
    (2 * n + 1).primeFactorsList.length < k := by
  let y : ℕ := ⌊(x : ℝ) ^ θ⌋₊ + 1
  have hxreal : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpowone : (1 : ℝ) ≤ (x : ℝ) ^ θ := Real.one_le_rpow hxreal hθ
  have hy : 2 ≤ y := by
    have hfloorone : 1 ≤ ⌊(x : ℝ) ^ θ⌋₊ := by
      rw [Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ θ)]
      exact hpowone
    dsimp [y]
    omega
  have hnonneg : (0 : ℝ) ≤ (x : ℝ) ^ θ := by positivity
  have hminnat : minFacAboveNat (2 * n + 1) y := by
    intro p hp hpdvd
    dsimp [y]
    exact floor_add_one_le_of_real_lt hnonneg (hrough p hp hpdvd)
  exact omega_lt_of_minFacAboveNat_of_pow_gt hy hk hminnat hpow

/-- At the width-adapted level, the unstratified eighth-power sieve error is
negligible after multiplication by `(log x)^2`. -/
theorem sgMDyadic_eighth_pow_mul_log_sq_le_x {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    (sgMDyadic x M : ℝ) ^ 8 * (Real.log x) ^ 2 ≤ (x : ℝ) := by
  let z : ℕ := sgMDyadic x M
  let C : ℝ := (M + 2 : ℝ) ^ 2
  have hx1real : (1 : ℝ) ≤ x := by
    have htwox0 : 2 ≤ sgWidthX0 M := by
      unfold sgWidthX0
      have hexp : 1 ≤ M * sgWidthQ0 M := by
        have hq0pos : 0 < sgWidthQ0 M := by
          have h36 := sgWidthQ0_ge_thirtysix M
          omega
        exact Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0 < M) hq0pos)
      have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
      simpa using hpow
    have hx2 : 2 ≤ x := htwox0.trans hx
    have hx2real : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith
  have hlogsq := sq_log_x_le_width_factor_sq_mul_sgMDyadic hM hx
  change (Real.log x) ^ 2 ≤ C * (z : ℝ) at hlogsq
  have hz8nonneg : (0 : ℝ) ≤ (z : ℝ) ^ 8 := by positivity
  have hmul : (z : ℝ) ^ 8 * (Real.log x) ^ 2 ≤
      (z : ℝ) ^ 8 * (C * (z : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogsq hz8nonneg
  have hfactor := width_error_factor_le_sqrt hM hx
  change (6 * C) * (z : ℝ) ^ 9 ≤ Real.sqrt x at hfactor
  have hCnonneg : 0 ≤ C := by positivity
  have hz9nonneg : (0 : ℝ) ≤ (z : ℝ) ^ 9 := by positivity
  have hone_le_six : (1 : ℝ) ≤ 6 := by norm_num
  have hCz9 : C * (z : ℝ) ^ 9 ≤ (6 * C) * (z : ℝ) ^ 9 := by
    have hcoef : C ≤ 6 * C := by
      calc
        C = 1 * C := by ring
        _ ≤ 6 * C := mul_le_mul_of_nonneg_right hone_le_six hCnonneg
    exact mul_le_mul_of_nonneg_right hcoef hz9nonneg
  have hsqrt_le_x : Real.sqrt x ≤ (x : ℝ) := by
    have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1real
    calc
      Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
        le_mul_of_one_le_left (Real.sqrt_nonneg x) hs1
      _ = x := by
        calc
          Real.sqrt x * Real.sqrt x = (Real.sqrt x) ^ 2 := by ring
          _ = x := Real.sq_sqrt (Nat.cast_nonneg x)
  have hCz9x : C * (z : ℝ) ^ 9 ≤ x :=
    (hCz9.trans hfactor).trans hsqrt_le_x
  calc
    (sgMDyadic x M : ℝ) ^ 8 * (Real.log x) ^ 2
        = (z : ℝ) ^ 8 * (Real.log x) ^ 2 := rfl
    _ ≤ (z : ℝ) ^ 8 * (C * (z : ℝ)) := hmul
    _ = C * (z : ℝ) ^ 9 := by ring
    _ ≤ x := hCz9x

/-- Division form of the width-adapted eighth-power error estimate. -/
theorem sgMDyadic_eighth_pow_le_x_div_log_sq {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    (sgMDyadic x M : ℝ) ^ 8 ≤ (x : ℝ) / (Real.log x) ^ 2 := by
  have hx2 : 2 ≤ x := by
    have htwox0 : 2 ≤ sgWidthX0 M := by
      unfold sgWidthX0
      have hexp : 1 ≤ M * sgWidthQ0 M := by
        have hq0pos : 0 < sgWidthQ0 M := by
          have h36 := sgWidthQ0_ge_thirtysix M
          omega
        exact Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0 < M) hq0pos)
      have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
      simpa using hpow
    exact htwox0.trans hx
  have hxgt1 : 1 < (x : ℝ) := by
    have hx2real : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith
  have hlogsqpos : 0 < (Real.log x) ^ 2 := pow_pos (Real.log_pos hxgt1) 2
  exact (le_div_iff₀ hlogsqpos).mpr
    (sgMDyadic_eighth_pow_mul_log_sq_le_x hM hx)

/-- Width-dependent upper bound for the entire Sophie Germain survivor
population.  This is the unstratified analogue of the width-adapted interval
bounds of Brief 31. -/
theorem sgSurvivorCount_le_width_sieve_bound {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    (sgSurvivorCount x (sgMDyadic x M) : ℝ) ≤
      (128 * ((M + 2 : ℝ) ^ 2) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by
  let z : ℕ := sgMDyadic x M
  have hMpos : 0 < M := by omega
  have hlarge := width_cutoff_large hMpos hx
  rcases hlarge with ⟨hz256, -, -⟩
  have hz1 : 1 ≤ z := by omega
  have hx2 : 2 ≤ x := by
    have htwox0 : 2 ≤ sgWidthX0 M := by
      unfold sgWidthX0
      have hexp : 1 ≤ M * sgWidthQ0 M := by
        have hq0pos : 0 < sgWidthQ0 M := by
          have h36 := sgWidthQ0_ge_thirtysix M
          omega
        exact Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0 < M) hq0pos)
      have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
      simpa using hpow
    exact htwox0.trans hx
  have hxgt1 : 1 < (x : ℝ) := by
    have hx2real : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos hxgt1
  rw [sgSurvivorCount_cast_eq_siftedSum x z]
  have hbase := sgSiftedSum_le_truncated_optimal_crude_error x z z hz1
  have hDpos : 0 < truncatedSelbergDenominator (sgBoundingSieve x z) z :=
    truncatedSelbergDenominator_pos (sgBoundingSieve x z) hz1
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hxle2x : (x : ℝ) ≤ 2 * x := by linarith
  have hdivhalf : (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) z ≤
      (2 * (x : ℝ)) / truncatedSelbergDenominator (sgBoundingSieve x z) z :=
    div_le_div_of_nonneg_right hxle2x hDpos.le
  have hmainwide := width_two_mul_x_div_denominator_le hM hx
  change (2 * (x : ℝ)) /
      truncatedSelbergDenominator (sgBoundingSieve x z) z ≤
    (128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2 at hmainwide
  have hmain : (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) z ≤
      (128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2 :=
    hdivhalf.trans hmainwide
  have herr := sgMDyadic_eighth_pow_le_x_div_log_sq hM hx
  change (z : ℝ) ^ 8 ≤ (x : ℝ) / (Real.log x) ^ 2 at herr
  have hxlognonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  calc
    (sgBoundingSieve x z).siftedSum ≤
        (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x z) z +
          (z : ℝ) ^ 8 := hbase
    _ ≤ (128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2 +
        (x : ℝ) / (Real.log x) ^ 2 := add_le_add hmain herr
    _ = (128 * ((M + 2 : ℝ) ^ 2) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by
      ring


/-- The dyadic width cutoff lies below the real power `x^θ` whenever
`1/M < θ`. -/
theorem sgMDyadic_lt_rpow_of_inv_lt {x M : ℕ} {θ : ℝ}
    (hM : 19 ≤ M) (hMθ : (1 : ℝ) / M < θ) (hx : sgWidthX0 M ≤ x) :
    (sgMDyadic x M : ℝ) < (x : ℝ) ^ θ := by
  let z : ℕ := sgMDyadic x M
  have hx0 : x ≠ 0 := by
    have hpos : 0 < sgWidthX0 M := sgWidthX0_pos M
    omega
  have hzMnat : z ^ M ≤ x := by
    dsimp [z]
    exact sgMDyadic_powM_le hx0
  have hznonneg : (0 : ℝ) ≤ z := by positivity
  have hxnonneg : (0 : ℝ) ≤ x := by positivity
  have hMpos : (0 : ℝ) < M := by positivity
  have hzpowreal : (z : ℝ) ^ (M : ℝ) ≤ x := by
    rw [Real.rpow_natCast]
    exact_mod_cast hzMnat
  have hzroot : (z : ℝ) ≤ (x : ℝ) ^ ((M : ℝ)⁻¹) :=
    (Real.le_rpow_inv_iff_of_pos hznonneg hxnonneg hMpos).mpr hzpowreal
  have hx2 : 2 ≤ x := by
    have htwox0 : 2 ≤ sgWidthX0 M := by
      unfold sgWidthX0
      have hexp : 1 ≤ M * sgWidthQ0 M := by
        have hq0pos : 0 < sgWidthQ0 M := by
          have h36 := sgWidthQ0_ge_thirtysix M
          omega
        exact Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0 < M) hq0pos)
      have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hexp
      simpa using hpow
    exact htwox0.trans hx
  have hxgt1 : (1 : ℝ) < x := by
    have hx2real : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith
  have hpowlt : (x : ℝ) ^ ((M : ℝ)⁻¹) < (x : ℝ) ^ θ := by
    have hminv : ((M : ℝ)⁻¹) = 1 / M := by rw [one_div]
    rw [hminv]
    exact Real.rpow_lt_rpow_of_exponent_lt hxgt1 hMθ
  exact hzroot.trans_lt hpowlt

/-- Apart from at most `z` small prime inputs, every rough companion is a
survivor of the two-coordinate sieve at height `z`. -/
theorem roughCompanionCount_le_survivor_add_height
    {x M : ℕ} {θ : ℝ}
    (hM : 19 ≤ M) (hMθ : (1 : ℝ) / M < θ) (hx : sgWidthX0 M ≤ x) :
    roughCompanionCount x θ ≤
      sgSurvivorCount x (sgMDyadic x M) + sgMDyadic x M := by
  classical
  let z : ℕ := sgMDyadic x M
  let T : Finset ℕ := (Finset.Icc 0 x).filter fun n =>
    n.Prime ∧ minFacAbove (2 * n + 1) ((x : ℝ) ^ θ)
  let S : Finset ℕ := (Finset.Icc 1 x).filter fun n => sgSurvivor x z n
  let E : Finset ℕ := Finset.Icc 1 z
  have hztheta : (z : ℝ) < (x : ℝ) ^ θ := by
    dsimp [z]
    exact sgMDyadic_lt_rpow_of_inv_lt hM hMθ hx
  have hTdef : roughCompanionCount x θ = T.card := rfl
  have hSdef : sgSurvivorCount x z = S.card := rfl
  have hsub : T ⊆ E ∪ S := by
    intro n hn
    have hnT := Finset.mem_filter.mp hn
    rcases hnT with ⟨hnIcc, hnprime, hrough⟩
    have hnIcc' := Finset.mem_Icc.mp hnIcc
    by_cases hnz : n ≤ z
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_Icc.mpr ⟨hnprime.pos, hnz⟩
    · apply Finset.mem_union.mpr
      right
      have hngtz : z < n := Nat.lt_of_not_ge hnz
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnprime.pos, hnIcc'.2⟩, ?_⟩
      refine ⟨hnIcc'.2, ?_⟩
      intro p hp hpz hpdvd
      rcases hp.dvd_mul.mp hpdvd with hpn | hpm
      · have hpeq : p = n := (prime_dvd_prime_iff_eq hp hnprime).mp hpn
        omega
      · have hr := hrough p hp hpm
        have hpreal : (p : ℝ) ≤ z := by exact_mod_cast hpz
        linarith
  calc
    roughCompanionCount x θ = T.card := hTdef
    _ ≤ (E ∪ S).card := Finset.card_le_card hsub
    _ ≤ E.card + S.card := Finset.card_union_le E S
    _ = z + S.card := by simp [E]
    _ = sgSurvivorCount x z + z := by rw [hSdef, add_comm]

/-- Width-dependent upper bound for rough companions.  The final additive
height term is absorbed into the same `x/(log x)^2` scale. -/
theorem roughCompanionCount_le_width_sieve_bound
    {x M : ℕ} {θ : ℝ}
    (hM : 19 ≤ M) (hMθ : (1 : ℝ) / M < θ) (hx : sgWidthX0 M ≤ x) :
    (roughCompanionCount x θ : ℝ) ≤
      (128 * ((M + 2 : ℝ) ^ 2) + 2) * (x : ℝ) / (Real.log x) ^ 2 := by
  let z : ℕ := sgMDyadic x M
  have hnat := roughCompanionCount_le_survivor_add_height (x := x) (M := M)
    (θ := θ) hM hMθ hx
  have hreal : (roughCompanionCount x θ : ℝ) ≤
      (sgSurvivorCount x z : ℝ) + z := by
    exact_mod_cast hnat
  have hmain := sgSurvivorCount_le_width_sieve_bound (x := x) (M := M) hM hx
  change (sgSurvivorCount x z : ℝ) ≤
    (128 * ((M + 2 : ℝ) ^ 2) + 1) * (x : ℝ) / (Real.log x) ^ 2 at hmain
  have hzle8 : (z : ℝ) ≤ (z : ℝ) ^ 8 := by
    have hz1real : (1 : ℝ) ≤ z := by
      have hzpos : 0 < z := by
        dsimp [z]
        exact sgMDyadic_pos x M
      have hz1nat : 1 ≤ z := Nat.succ_le_of_lt hzpos
      exact_mod_cast hz1nat
    have hpowmono := pow_le_pow_right₀ hz1real (show 1 ≤ 8 by norm_num)
    simpa using hpowmono
  have herr8 := sgMDyadic_eighth_pow_le_x_div_log_sq (x := x) (M := M) hM hx
  change (z : ℝ) ^ 8 ≤ (x : ℝ) / (Real.log x) ^ 2 at herr8
  have hzscale : (z : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 2 := hzle8.trans herr8
  calc
    (roughCompanionCount x θ : ℝ) ≤ (sgSurvivorCount x z : ℝ) + z := hreal
    _ ≤ ((128 * ((M + 2 : ℝ) ^ 2) + 1) * (x : ℝ) / (Real.log x) ^ 2) +
        (x : ℝ) / (Real.log x) ^ 2 := add_le_add hmain hzscale
    _ = (128 * ((M + 2 : ℝ) ^ 2) + 2) * (x : ℝ) / (Real.log x) ^ 2 := by
      ring


/-- Every ordered two-prime companion satisfying the smaller-factor threshold is
in particular a rough companion. -/
theorem P2CompanionCount_le_roughCompanionCount (x : ℕ) (θ : ℝ) :
    P2CompanionCount x θ ≤ roughCompanionCount x θ := by
  classical
  unfold P2CompanionCount roughCompanionCount
  refine Finset.card_le_card fun n hn => ?_
  have hnT := Finset.mem_filter.mp hn
  rcases hnT with ⟨hnIcc, hnprime, p₁, p₂, hp₁, hp₂, hprod, hp₁gt, hp₁le⟩
  refine Finset.mem_filter.mpr ⟨hnIcc, hnprime, ?_⟩
  intro p hp hpdvd
  rw [hprod] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with hp1 | hp2
  · have heq : p = p₁ := (prime_dvd_prime_iff_eq hp hp₁).mp hp1
    rw [heq]
    exact hp₁gt
  · have heq : p = p₂ := (prime_dvd_prime_iff_eq hp hp₂).mp hp2
    rw [heq]
    have hp₁real : (p₁ : ℝ) ≤ p₂ := by exact_mod_cast hp₁le
    calc
      (x : ℝ) ^ θ < p₁ := hp₁gt
      _ ≤ p₂ := hp₁real

/-- A completely explicit integer width witness for a positive roughness
exponent.  The additive margin avoids rounding boundary issues. -/
noncomputable def sgRoughWidthWitness (θ : ℝ) : ℕ := ⌈(1 : ℝ) / θ⌉₊ + 20

theorem sgRoughWidthWitness_ge_nineteen (θ : ℝ) :
    19 ≤ sgRoughWidthWitness θ := by
  unfold sgRoughWidthWitness
  omega

theorem one_div_sgRoughWidthWitness_lt {θ : ℝ} (hθ : 0 < θ) :
    (1 : ℝ) / (sgRoughWidthWitness θ : ℝ) < θ := by
  unfold sgRoughWidthWitness
  have hinvpos : 0 < (1 : ℝ) / θ := div_pos zero_lt_one hθ
  have hceil : (1 : ℝ) / θ ≤ (⌈(1 : ℝ) / θ⌉₊ : ℝ) :=
    Nat.le_ceil ((1 : ℝ) / θ)
  have hltbase : (1 : ℝ) / θ < (((⌈(1 : ℝ) / θ⌉₊ + 20 : ℕ) : ℝ)) := by
    have hcast : (((⌈(1 : ℝ) / θ⌉₊ + 20 : ℕ) : ℝ)) =
        (⌈(1 : ℝ) / θ⌉₊ : ℝ) + 20 := by
      norm_num
    rw [hcast]
    linarith
  have hrec := one_div_lt_one_div_of_lt hinvpos hltbase
  have hinvinv : (1 : ℝ) / ((1 : ℝ) / θ) = θ := one_div_one_div θ
  rwa [hinvinv] at hrec

/-- The explicit constant in the rough-companion upper bound. -/
noncomputable def roughCompanionConstant (θ : ℝ) : ℝ :=
  128 * (((sgRoughWidthWitness θ : ℝ) + 2) ^ 2) + 2

/-- The explicit cutoff in the rough-companion upper bound. -/
noncomputable def roughCompanionCutoff (θ : ℝ) : ℕ :=
  sgWidthX0 (sgRoughWidthWitness θ)

/-- Rough companions are on the survivor scale `x/(log x)^2`, with an explicit
constant and cutoff for every fixed positive roughness exponent. -/
theorem roughCompanionCount_le
    (x : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hx : roughCompanionCutoff θ ≤ x) :
    (roughCompanionCount x θ : ℝ) ≤
      roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2 := by
  dsimp [roughCompanionCutoff] at hx
  exact roughCompanionCount_le_width_sieve_bound (x := x)
    (M := sgRoughWidthWitness θ) (θ := θ)
    (sgRoughWidthWitness_ge_nineteen θ) (one_div_sgRoughWidthWitness_lt hθ) hx

/-- Existential scale form of the rough-companion upper bound. -/
theorem roughCompanionCount_le_eventually {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (roughCompanionCount x θ : ℝ) ≤ C * x / (Real.log x) ^ 2 := by
  exact ⟨roughCompanionConstant θ, roughCompanionCutoff θ, fun x hx =>
    roughCompanionCount_le x hθ hx⟩

/-- The explicit constant currently used for the two-prime companion upper
bound.  Since `log(1/(2θ))+1 ≥ 1`, the rough-population constant already
suffices; the inequality is deliberately not a sharp factor-location analysis. -/
noncomputable def P2CompanionConstant (θ : ℝ) : ℝ := roughCompanionConstant θ

/-- The explicit cutoff for the two-prime companion upper bound. -/
noncomputable def P2CompanionCutoff (θ : ℝ) : ℕ := roughCompanionCutoff θ

/-- Two-prime companions are bounded on the survivor scale with the interval
logarithmic factor.  The proof uses the inclusion in the total rough population;
no lower-bound or parity-sensitive input is involved. -/
theorem P2CompanionCount_le
    (x : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθhalf : θ < 1 / 2)
    (hx : P2CompanionCutoff θ ≤ x) :
    (P2CompanionCount x θ : ℝ) ≤
      P2CompanionConstant θ * (Real.log (1 / (2 * θ)) + 1) *
        (x : ℝ) / (Real.log x) ^ 2 := by
  have hsubnat := P2CompanionCount_le_roughCompanionCount x θ
  have hsub : (P2CompanionCount x θ : ℝ) ≤ roughCompanionCount x θ := by
    exact_mod_cast hsubnat
  have hrough := roughCompanionCount_le x hθ hx
  have htwθpos : 0 < 2 * θ := by positivity
  have hdivgt : (1 : ℝ) < 1 / (2 * θ) := by
    rw [one_lt_div htwθpos]
    linarith
  have hlogpos : 0 < Real.log (1 / (2 * θ)) := Real.log_pos hdivgt
  have hfactor : (1 : ℝ) ≤ Real.log (1 / (2 * θ)) + 1 := by linarith
  have hCnonneg : 0 ≤ roughCompanionConstant θ := by
    unfold roughCompanionConstant
    positivity
  have hxscalenonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  have hbasicnonneg : 0 ≤ roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2 := by
    positivity
  have hscale :
      roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2 ≤
        (Real.log (1 / (2 * θ)) + 1) *
          (roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hfactor hbasicnonneg
    calc
      roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2 ≤
          (roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2) *
            (Real.log (1 / (2 * θ)) + 1) := by
        simpa using hmul
      _ = (Real.log (1 / (2 * θ)) + 1) *
          (roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2) := by ring
  have hcountbase := hsub.trans hrough
  have htargeteq : P2CompanionConstant θ *
        (Real.log (1 / (2 * θ)) + 1) * (x : ℝ) / (Real.log x) ^ 2 =
      (Real.log (1 / (2 * θ)) + 1) *
        (roughCompanionConstant θ * (x : ℝ) / (Real.log x) ^ 2) := by
    unfold P2CompanionConstant
    ring
  rw [htargeteq]
  exact hcountbase.trans hscale

end PsiQ2
