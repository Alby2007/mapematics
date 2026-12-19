import PsiQ2.SophieGermain.SurvivorStructure
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Width-dependent large-scale survivor bounds

This file packages the finite arithmetic-progression bounds of
`SurvivorStructure.lean` at a dyadic sieve height adapted to the width
parameters.  The constants are extremely permissive: the purpose of the file is
a complete unconditional chain, not numerical efficiency.
-/

noncomputable section

open Nat hiding log
open Finset Real
open scoped Nat.Prime

namespace PsiQ2

/-- A deliberately large logarithmic cutoff parameter.  The final `+ M` makes
the elementary comparisons `M ≤ sgWidthQ0 M` and `36 (M+2)^4 ≤ sgWidthQ0 M`
immediate. -/
def sgWidthQ0 (M : ℕ) : ℕ := 36 * ((M + 2) ^ 4 + 1) + M

/-- The power-of-two threshold at which the width-adapted sieve is applied. -/
def sgWidthX0 (M : ℕ) : ℕ := 2 ^ (M * sgWidthQ0 M)

/-- The dyadic `x^(1/M)` cutoff used for the width-adapted sieve. -/
def sgMDyadic (x M : ℕ) : ℕ := 2 ^ (Nat.log 2 x / M)

theorem sgWidthQ0_ge_self (M : ℕ) : M ≤ sgWidthQ0 M := by
  unfold sgWidthQ0
  omega

theorem sgWidthQ0_ge_thirtysix_pow (M : ℕ) :
    36 * (M + 2) ^ 4 ≤ sgWidthQ0 M := by
  unfold sgWidthQ0
  omega

theorem sgWidthQ0_ge_thirtysix (M : ℕ) : 36 ≤ sgWidthQ0 M := by
  unfold sgWidthQ0
  have hpos : 1 ≤ (M + 2) ^ 4 := Nat.one_le_pow 4 (M + 2) (by omega : 0 < M + 2)
  omega

theorem sgMDyadic_pos (x M : ℕ) : 0 < sgMDyadic x M := by
  unfold sgMDyadic
  positivity

theorem sgMDyadic_ne_zero (x M : ℕ) : sgMDyadic x M ≠ 0 :=
  ne_of_gt (sgMDyadic_pos x M)

theorem sgMDyadic_powM_le {x M : ℕ} (hx : x ≠ 0) :
    sgMDyadic x M ^ M ≤ x := by
  unfold sgMDyadic
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 hx)

theorem log_sgMDyadic (x M : ℕ) :
    Real.log (sgMDyadic x M : ℝ) =
      ((Nat.log 2 x / M : ℕ) : ℝ) * Real.log 2 := by
  unfold sgMDyadic
  have hcast : ((2 ^ (Nat.log 2 x / M) : ℕ) : ℝ) =
      (2 : ℝ) ^ (Nat.log 2 x / M) := by norm_cast
  rw [hcast, Real.log_pow]

/-- The division-algorithm estimate behind the comparison of `log x` with the
logarithm of the dyadic `x^(1/M)` cutoff. -/
theorem nat_succ_le_add_two_mul_div {N M : ℕ} (hM : 0 < M)
    (hMq : M ≤ N / M) :
    N + 1 ≤ (M + 2) * (N / M) := by
  let q := N / M
  have hdiv : M * q + N % M = N := by
    dsimp [q]
    exact Nat.div_add_mod N M
  have hmod : N % M + 1 ≤ M := Nat.succ_le_of_lt (Nat.mod_lt N hM)
  have hM2q : M ≤ 2 * q := by
    have hq2 : q ≤ 2 * q := by omega
    exact hMq.trans hq2
  calc
    N + 1 = M * q + N % M + 1 := by rw [hdiv]
    _ ≤ M * q + M := by omega
    _ ≤ M * q + 2 * q := Nat.add_le_add_left hM2q _
    _ = (M + 2) * q := by ring


theorem sgWidthX0_pos (M : ℕ) : 0 < sgWidthX0 M := by
  unfold sgWidthX0
  positivity

theorem sgWidthQ0_le_log_div_of_width_threshold {x M : ℕ}
    (hM : 0 < M) (hx : sgWidthX0 M ≤ x) :
    sgWidthQ0 M ≤ Nat.log 2 x / M := by
  have hx0 : x ≠ 0 := by
    have hpos : 0 < sgWidthX0 M := sgWidthX0_pos M
    omega
  have hN : M * sgWidthQ0 M ≤ Nat.log 2 x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  exact (Nat.le_div_iff_mul_le hM).mpr (by simpa [mul_comm] using hN)

theorem width_cutoff_large {x M : ℕ} (hM : 0 < M) (hx : sgWidthX0 M ≤ x) :
    256 ≤ sgMDyadic x M ∧ M ≤ Nat.log 2 x / M ∧
      36 * (M + 2) ^ 4 ≤ Nat.log 2 x / M := by
  have hq0 := sgWidthQ0_le_log_div_of_width_threshold hM hx
  have hq36 : 36 ≤ Nat.log 2 x / M :=
    (sgWidthQ0_ge_thirtysix M).trans hq0
  have hMle : M ≤ Nat.log 2 x / M :=
    (sgWidthQ0_ge_self M).trans hq0
  have hconst : 36 * (M + 2) ^ 4 ≤ Nat.log 2 x / M :=
    (sgWidthQ0_ge_thirtysix_pow M).trans hq0
  have h8q : 8 ≤ Nat.log 2 x / M := by omega
  have hpow : (2 : ℕ) ^ 8 ≤ 2 ^ (Nat.log 2 x / M) :=
    Nat.pow_le_pow_right (by omega : 0 < 2) h8q
  have h256 : 256 ≤ sgMDyadic x M := by
    have hnum : 256 ≤ (2 : ℕ) ^ 8 := by norm_num
    exact hnum.trans hpow
  exact ⟨h256, hMle, hconst⟩



/-- At the dyadic `x^(1/M)` cutoff, `log x` is at most a fixed multiple of
the cutoff logarithm. -/
theorem log_x_lt_width_factor_log_sgMDyadic {x M : ℕ}
    (hM : 0 < M) (hx0 : x ≠ 0) (hMq : M ≤ Nat.log 2 x / M) :
    Real.log x < (M + 2 : ℝ) * Real.log (sgMDyadic x M : ℝ) := by
  let N : ℕ := Nat.log 2 x
  let q : ℕ := N / M
  have hNle : N + 1 ≤ (M + 2) * q := by
    dsimp [N, q] at *
    exact nat_succ_le_add_two_mul_div hM hMq
  have huppernat : x < 2 ^ N.succ := by
    dsimp [N]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two x
  have hupperreal : (x : ℝ) < ((2 ^ N.succ : ℕ) : ℝ) := by exact_mod_cast huppernat
  have hxpos : 0 < (x : ℝ) := by positivity
  have hloglt : Real.log x < Real.log (((2 ^ N.succ : ℕ) : ℝ)) :=
    Real.log_lt_log hxpos hupperreal
  have hpowcast : ((2 ^ N.succ : ℕ) : ℝ) = (2 : ℝ) ^ N.succ := by norm_cast
  rw [hpowcast, Real.log_pow] at hloglt
  have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hNleReal : ((N + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) * q : ℕ) := by
    exact_mod_cast hNle
  have hscaled : ((N + 1 : ℕ) : ℝ) * Real.log 2 ≤
      (((M + 2 : ℕ) * q : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hNleReal hlog2nonneg
  have hsucc : ((N + 1 : ℕ) : ℝ) = (N.succ : ℝ) := by norm_num [Nat.succ_eq_add_one]
  have htargetcast : (((M + 2 : ℕ) * q : ℕ) : ℝ) = (M + 2 : ℝ) * q := by norm_cast
  calc
    Real.log x < (N.succ : ℝ) * Real.log 2 := hloglt
    _ = ((N + 1 : ℕ) : ℝ) * Real.log 2 := by rw [hsucc]
    _ ≤ (((M + 2 : ℕ) * q : ℕ) : ℝ) * Real.log 2 := hscaled
    _ = (M + 2 : ℝ) * (((q : ℕ) : ℝ) * Real.log 2) := by
      rw [htargetcast]
      ring
    _ = (M + 2 : ℝ) * Real.log (sgMDyadic x M : ℝ) := by
      dsimp [q, N]
      rw [← log_sgMDyadic x M]

/-- Squared logarithm control in terms of the dyadic cutoff itself. -/
theorem sq_log_x_le_width_factor_sq_mul_sgMDyadic {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    (Real.log x) ^ 2 ≤ ((M + 2 : ℝ) ^ 2) * (sgMDyadic x M : ℝ) := by
  have hMpos : 0 < M := by omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < sgWidthX0 M := sgWidthX0_pos M
    omega
  have hlarge := width_cutoff_large hMpos hx
  rcases hlarge with ⟨hz256, hMq, hqconst⟩
  let N : ℕ := Nat.log 2 x
  let q : ℕ := N / M
  let z : ℕ := sgMDyadic x M
  have hzdef : z = 2 ^ q := rfl
  have hlogcomp := log_x_lt_width_factor_log_sgMDyadic hMpos hx0 hMq
  have hzgt1 : 1 < (z : ℝ) := by
    have hzreal : (256 : ℝ) ≤ z := by exact_mod_cast hz256
    norm_num at hzreal ⊢
    linarith
  have hlogznonneg : 0 ≤ Real.log (z : ℝ) := (Real.log_pos hzgt1).le
  have hxgt1 : 1 < (x : ℝ) := by
    have x2 : 2 ≤ x := by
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
    have hxreal : (2 : ℝ) ≤ x := by exact_mod_cast x2
    norm_num at hxreal ⊢
    linarith
  have hlogxnonneg : 0 ≤ Real.log x := (Real.log_pos hxgt1).le
  have hfacnonneg : 0 ≤ (M + 2 : ℝ) * Real.log (z : ℝ) := by positivity
  have hsqlog : (Real.log x) ^ 2 ≤
      ((M + 2 : ℝ) * Real.log (z : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogxnonneg hlogcomp.le 2
  have h2le_exp : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hlog2le1 : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2le_exp
      _ = 1 := by simp
  have hqnonneg : 0 ≤ (q : ℝ) := by positivity
  have hlogz_le_q : Real.log (z : ℝ) ≤ q := by
    have hmul := mul_le_mul_of_nonneg_left hlog2le1 hqnonneg
    calc
      Real.log (z : ℝ) = (q : ℝ) * Real.log 2 := by
        dsimp [z, q, N]
        exact log_sgMDyadic x M
      _ ≤ (q : ℝ) * 1 := hmul
      _ = q := by ring
  have hq10 : 10 ≤ q := by
    have hq36 : 36 ≤ q := (sgWidthQ0_ge_thirtysix M).trans
      (sgWidthQ0_le_log_div_of_width_threshold hMpos hx)
    omega
  have hq1 : 1 ≤ q := by omega
  have hqsqcube : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq1 (by omega)
  have hqcube : q ^ 3 ≤ z := by
    rw [hzdef]
    exact nat_cube_le_two_pow_of_ten_le hq10
  have hqsqz_nat : q ^ 2 ≤ z := hqsqcube.trans hqcube
  have hqsqz : ((q ^ 2 : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hqsqz_nat
  have hlogzsq : (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) := by
    have hsq := pow_le_pow_left₀ hlogznonneg hlogz_le_q 2
    have hqsquare : ((q : ℝ)) ^ 2 = ((q ^ 2 : ℕ) : ℝ) := by norm_num [sq]
    calc
      (Real.log (z : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 := hsq
      _ = ((q ^ 2 : ℕ) : ℝ) := hqsquare
      _ ≤ z := hqsqz
  calc
    (Real.log x) ^ 2 ≤ ((M + 2 : ℝ) * Real.log (z : ℝ)) ^ 2 := hsqlog
    _ = ((M + 2 : ℝ) ^ 2) * (Real.log (z : ℝ)) ^ 2 := by ring
    _ ≤ ((M + 2 : ℝ) ^ 2) * (z : ℝ) := by
      exact mul_le_mul_of_nonneg_left hlogzsq (by positivity)



/-- Coarse cardinality control for the large-prime interval: since
`β ≤ 1/2`, there are at most about `sqrt x` available primes. -/
theorem sgPrimePowerIntervalLarge_card_le_two_sqrt
    (x z : ℕ) (α β : ℝ) (hx : 1 ≤ (x : ℝ)) (hβ : β ≤ 1 / 2) :
    ((sgPrimePowerIntervalLarge x z α β).card : ℝ) ≤ 2 * Real.sqrt x := by
  classical
  let P : Finset ℕ := sgPrimePowerInterval x α β
  let PL : Finset ℕ := sgPrimePowerIntervalLarge x z α β
  have hsub : PL ⊆ P := by
    intro ℓ hℓ
    exact (Finset.mem_filter.mp hℓ).1
  have hcardsub : PL.card ≤ P.card := Finset.card_le_card hsub
  have hPleB : P.card ≤ ⌊((x : ℝ) ^ β)⌋₊ + 1 := by
    dsimp [P, sgPrimePowerInterval]
    calc
      ((Finset.Ico (⌊((x : ℝ) ^ α)⌋₊ + 1) (⌊((x : ℝ) ^ β)⌋₊ + 1)).filter
          Nat.Prime).card ≤
          (Finset.Ico (⌊((x : ℝ) ^ α)⌋₊ + 1) (⌊((x : ℝ) ^ β)⌋₊ + 1)).card :=
        Finset.card_filter_le _ _
      _ = (⌊((x : ℝ) ^ β)⌋₊ + 1) - (⌊((x : ℝ) ^ α)⌋₊ + 1) := by simp
      _ ≤ ⌊((x : ℝ) ^ β)⌋₊ + 1 := Nat.sub_le _ _
  have hPLB : PL.card ≤ ⌊((x : ℝ) ^ β)⌋₊ + 1 := hcardsub.trans hPleB
  have hPLreal : (PL.card : ℝ) ≤ ((⌊((x : ℝ) ^ β)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hPLB
  have hfloor : ((⌊((x : ℝ) ^ β)⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) ^ β :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) β)
  have hxβsqrt : (x : ℝ) ^ β ≤ Real.sqrt x := by
    calc
      (x : ℝ) ^ β ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx hβ
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have hsqrt1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hcardpow : (PL.card : ℝ) ≤ (x : ℝ) ^ β + 1 := by
    calc
      (PL.card : ℝ) ≤ ((⌊((x : ℝ) ^ β)⌋₊ + 1 : ℕ) : ℝ) := hPLreal
      _ = ((⌊((x : ℝ) ^ β)⌋₊ : ℕ) : ℝ) + 1 := by norm_cast
      _ ≤ (x : ℝ) ^ β + 1 := add_le_add_left hfloor _
  calc
    ((sgPrimePowerIntervalLarge x z α β).card : ℝ) = (PL.card : ℝ) := rfl
    _ ≤ (x : ℝ) ^ β + 1 := hcardpow
    _ ≤ Real.sqrt x + 1 := add_le_add_left hxβsqrt _
    _ ≤ 2 * Real.sqrt x := by linarith



/-- The dyadic cutoff is large enough to absorb the square of the fixed
error-comparison constant. -/
theorem width_constant_sq_le_sgMDyadic {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    36 * (M + 2) ^ 4 ≤ sgMDyadic x M := by
  have hMpos : 0 < M := by omega
  have hqconst := (width_cutoff_large hMpos hx).2.2
  have hqpow : Nat.log 2 x / M ≤ 2 ^ (Nat.log 2 x / M) := by
    exact (Nat.lt_pow_self (a := 2) (by norm_num)).le
  exact hqconst.trans hqpow

/-- The squared form of the error comparison. -/
theorem width_error_factor_sq_le_x {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    ((6 * ((M + 2 : ℝ) ^ 2)) * (sgMDyadic x M : ℝ) ^ 9) ^ 2 ≤ (x : ℝ) := by
  let z : ℕ := sgMDyadic x M
  have hx0 : x ≠ 0 := by
    have hpos : 0 < sgWidthX0 M := sgWidthX0_pos M
    omega
  have hconstnat := width_constant_sq_le_sgMDyadic hM hx
  have hconstreal_aux : ((36 * (M + 2) ^ 4 : ℕ) : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast hconstnat
  have hAeq : (6 * ((M + 2 : ℝ) ^ 2)) ^ 2 =
      ((36 * (M + 2) ^ 4 : ℕ) : ℝ) := by
    norm_num
    ring
  have hconstreal : (6 * ((M + 2 : ℝ) ^ 2)) ^ 2 ≤ (z : ℝ) := by
    rwa [hAeq]
  have hz1nat : 1 ≤ z := by
    dsimp [z]
    exact Nat.succ_le_of_lt (sgMDyadic_pos x M)
  have hzMnat : z ^ M ≤ x := by
    dsimp [z]
    exact sgMDyadic_powM_le hx0
  have hz19M_nat : z ^ 19 ≤ z ^ M :=
    Nat.pow_le_pow_right (sgMDyadic_pos x M) (by omega)
  have hz19M : ((z ^ 19 : ℕ) : ℝ) ≤ ((z ^ M : ℕ) : ℝ) := by
    exact_mod_cast hz19M_nat
  have hzM : ((z ^ M : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hzMnat
  have hzpow_nonneg : 0 ≤ (z : ℝ) ^ 18 := by positivity
  calc
    ((6 * ((M + 2 : ℝ) ^ 2)) * (z : ℝ) ^ 9) ^ 2
        = (6 * ((M + 2 : ℝ) ^ 2)) ^ 2 * (z : ℝ) ^ 18 := by ring
    _ ≤ (z : ℝ) * (z : ℝ) ^ 18 :=
      mul_le_mul_of_nonneg_right hconstreal hzpow_nonneg
    _ = ((z ^ 19 : ℕ) : ℝ) := by
      norm_cast
      ring
    _ ≤ ((z ^ M : ℕ) : ℝ) := hz19M
    _ ≤ x := hzM

/-- Consequently the error-comparison constant times `z^9` is at most
`sqrt x`. -/
theorem width_error_factor_le_sqrt {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    (6 * ((M + 2 : ℝ) ^ 2)) * (sgMDyadic x M : ℝ) ^ 9 ≤ Real.sqrt x :=
  Real.le_sqrt_of_sq_le (width_error_factor_sq_le_x hM hx)



/-- The accumulated height/error term in the width-adapted sieve is negligible
even after multiplication by `(log x)^2`. -/
theorem width_power_error_mul_log_sq_le_x {x M : ℕ} (α β : ℝ)
    (hβ : β ≤ 1 / 2) (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    (((sgPrimePowerIntervalLarge x (sgMDyadic x M) α β).card : ℝ) *
        (((sgMDyadic x M : ℝ) + 1) + (sgMDyadic x M : ℝ) ^ 8)) *
        (Real.log x) ^ 2 ≤ (x : ℝ) := by
  let z : ℕ := sgMDyadic x M
  have hMpos : 0 < M := by omega
  have hlarge := width_cutoff_large hMpos hx
  rcases hlarge with ⟨hz256, -, -⟩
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
  have hx1real : (1 : ℝ) ≤ x := by
    have hx2real : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith
  have hxgt1 : 1 < (x : ℝ) := by
    have hx2real : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos hxgt1
  have hlogsqpos : 0 < (Real.log x) ^ 2 := by positivity
  have hz1real : (1 : ℝ) ≤ z := by
    have hz256real : (256 : ℝ) ≤ z := by exact_mod_cast hz256
    linarith
  have hzz8 : (z : ℝ) ≤ (z : ℝ) ^ 8 := by
    have h := pow_le_pow_right₀ hz1real (show 1 ≤ 8 by norm_num)
    simpa using h
  have h1z8 : (1 : ℝ) ≤ (z : ℝ) ^ 8 := one_le_pow₀ hz1real
  have herr : ((z : ℝ) + 1) + (z : ℝ) ^ 8 ≤ 3 * (z : ℝ) ^ 8 := by
    nlinarith
  have herrnonneg : 0 ≤ ((z : ℝ) + 1) + (z : ℝ) ^ 8 := by positivity
  have hcard := sgPrimePowerIntervalLarge_card_le_two_sqrt x z α β hx1real hβ
  let E : ℝ := ((sgPrimePowerIntervalLarge x z α β).card : ℝ) *
    (((z : ℝ) + 1) + (z : ℝ) ^ 8)
  have hE : E ≤ 6 * Real.sqrt x * (z : ℝ) ^ 8 := by
    have hstep1 : E ≤ (2 * Real.sqrt x) *
        ((((z : ℝ) + 1) + (z : ℝ) ^ 8)) := by
      dsimp [E]
      exact mul_le_mul_of_nonneg_right hcard herrnonneg
    have hstep2 : (2 * Real.sqrt x) *
        ((((z : ℝ) + 1) + (z : ℝ) ^ 8)) ≤
        (2 * Real.sqrt x) * (3 * (z : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    calc
      E ≤ (2 * Real.sqrt x) * ((((z : ℝ) + 1) + (z : ℝ) ^ 8)) := hstep1
      _ ≤ (2 * Real.sqrt x) * (3 * (z : ℝ) ^ 8) := hstep2
      _ = 6 * Real.sqrt x * (z : ℝ) ^ 8 := by ring
  have hEnonneg : 0 ≤ E := by
    dsimp [E]
    positivity
  have hlogsq := sq_log_x_le_width_factor_sq_mul_sgMDyadic hM hx
  have hCznonneg : 0 ≤ ((M + 2 : ℝ) ^ 2) * (z : ℝ) := by positivity
  have hElog : E * (Real.log x) ^ 2 ≤
      (6 * Real.sqrt x * (z : ℝ) ^ 8) * (((M + 2 : ℝ) ^ 2) * (z : ℝ)) := by
    have hmul1 : E * (Real.log x) ^ 2 ≤
        E * (((M + 2 : ℝ) ^ 2) * (z : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogsq hEnonneg
    have hmul2 : E * (((M + 2 : ℝ) ^ 2) * (z : ℝ)) ≤
        (6 * Real.sqrt x * (z : ℝ) ^ 8) * (((M + 2 : ℝ) ^ 2) * (z : ℝ)) :=
      mul_le_mul_of_nonneg_right hE hCznonneg
    exact hmul1.trans hmul2
  have hfactor := width_error_factor_le_sqrt hM hx
  have hsqrtnonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hfactormul : ((6 * ((M + 2 : ℝ) ^ 2)) * (z : ℝ) ^ 9) * Real.sqrt x ≤
      Real.sqrt x * Real.sqrt x :=
    mul_le_mul_of_nonneg_right hfactor hsqrtnonneg
  have hsqrtsq : Real.sqrt x * Real.sqrt x = (x : ℝ) := by
    calc
      Real.sqrt x * Real.sqrt x = (Real.sqrt x) ^ 2 := by ring
      _ = x := Real.sq_sqrt (Nat.cast_nonneg x)
  have halg : (6 * Real.sqrt x * (z : ℝ) ^ 8) *
        (((M + 2 : ℝ) ^ 2) * (z : ℝ)) =
      ((6 * ((M + 2 : ℝ) ^ 2)) * (z : ℝ) ^ 9) * Real.sqrt x := by ring
  have hfinal : E * (Real.log x) ^ 2 ≤ x := by
    calc
      E * (Real.log x) ^ 2 ≤
          (6 * Real.sqrt x * (z : ℝ) ^ 8) * (((M + 2 : ℝ) ^ 2) * (z : ℝ)) := hElog
      _ = ((6 * ((M + 2 : ℝ) ^ 2)) * (z : ℝ) ^ 9) * Real.sqrt x := halg
      _ ≤ Real.sqrt x * Real.sqrt x := hfactormul
      _ = x := hsqrtsq
  change (((sgPrimePowerIntervalLarge x z α β).card : ℝ) *
    (((z : ℝ) + 1) + (z : ℝ) ^ 8)) * (Real.log x) ^ 2 ≤ x
  dsimp [E] at hfinal
  exact hfinal

/-- Division form of the preceding error estimate. -/
theorem width_power_error_le_x_div_log_sq {x M : ℕ} (α β : ℝ)
    (hβ : β ≤ 1 / 2) (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    ((sgPrimePowerIntervalLarge x (sgMDyadic x M) α β).card : ℝ) *
        (((sgMDyadic x M : ℝ) + 1) + (sgMDyadic x M : ℝ) ^ 8) ≤
      (x : ℝ) / (Real.log x) ^ 2 := by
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
    (width_power_error_mul_log_sq_le_x α β hβ hM hx)



/-- At the width-adapted threshold, the lower endpoint `x^α` is already at
least `2`.  This is what permits direct use of the upper Mertens interval
estimate. -/
theorem two_le_rpow_width_alpha {x M : ℕ} {α : ℝ}
    (hM : 19 ≤ M) (hMα : (1 : ℝ) / M < α) (hx : sgWidthX0 M ≤ x) :
    2 ≤ (x : ℝ) ^ α := by
  let q0 : ℕ := sgWidthQ0 M
  let E : ℕ := M * q0
  have hxpowreal : (((2 ^ E : ℕ) : ℝ)) ≤ (x : ℝ) := by
    have hx' : sgWidthX0 M ≤ x := hx
    unfold sgWidthX0 at hx'
    dsimp [E, q0] at hx' ⊢
    exact_mod_cast hx'
  have hpowpos : (0 : ℝ) < ((2 ^ E : ℕ) : ℝ) := by positivity
  have hlogmon : Real.log (((2 ^ E : ℕ) : ℝ)) ≤ Real.log x :=
    Real.log_le_log hpowpos hxpowreal
  have hpowcast : ((2 ^ E : ℕ) : ℝ) = (2 : ℝ) ^ E := by norm_cast
  rw [hpowcast, Real.log_pow] at hlogmon
  have hq0real : (36 : ℝ) ≤ q0 := by
    have h := sgWidthQ0_ge_thirtysix M
    dsimp [q0]
    exact_mod_cast h
  have hlog2half : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    have hhalf : (1 / 2 : ℝ) < (0.6931471803 : ℝ) := by norm_num
    linarith
  have hqlog : (18 : ℝ) ≤ (q0 : ℝ) * Real.log 2 := by
    calc
      (18 : ℝ) = 36 * (1 / 2 : ℝ) := by norm_num
      _ ≤ (q0 : ℝ) * Real.log 2 :=
        mul_le_mul hq0real hlog2half.le (by norm_num) (by positivity)
  have hlogxge : (18 : ℝ) * (M : ℝ) ≤ Real.log x := by
    calc
      (18 : ℝ) * M ≤ ((q0 : ℝ) * Real.log 2) * M :=
        mul_le_mul_of_nonneg_right hqlog (Nat.cast_nonneg M)
      _ = (E : ℝ) * Real.log 2 := by
        dsimp [E]
        have hmcast : (((M * q0 : ℕ)) : ℝ) = (M : ℝ) * q0 := by norm_cast
        rw [hmcast]
        ring
      _ ≤ Real.log x := hlogmon
  have hMposreal : (0 : ℝ) < M := by
    have hMpos : 0 < M := by omega
    exact_mod_cast hMpos
  have hscaled : (18 : ℝ) ≤ (1 / (M : ℝ)) * Real.log x := by
    have hmul := mul_le_mul_of_nonneg_left hlogxge (by positivity : (0 : ℝ) ≤ 1 / M)
    have hcancel : (1 / (M : ℝ)) * (18 * M) = 18 := by
      field_simp [ne_of_gt hMposreal]
    calc
      (18 : ℝ) = (1 / (M : ℝ)) * (18 * M) := hcancel.symm
      _ ≤ (1 / (M : ℝ)) * Real.log x := hmul
  have hone : (1 : ℝ) < (1 / (M : ℝ)) * Real.log x := by linarith
  have hlogxpos : 0 < Real.log x := by linarith
  have hαmul : (1 / (M : ℝ)) * Real.log x < α * Real.log x :=
    mul_lt_mul_of_pos_right hMα hlogxpos
  have hexparg : (1 : ℝ) < Real.log x * α := by
    have h : (1 : ℝ) < α * Real.log x := hone.trans hαmul
    rwa [mul_comm] at h
  have hxposreal : 0 < (x : ℝ) := hpowpos.trans_le hxpowreal
  have hrpow : (x : ℝ) ^ α = Real.exp (Real.log x * α) :=
    Real.rpow_def_of_pos hxposreal α
  have hexpgt : Real.exp 1 < Real.exp (Real.log x * α) :=
    Real.exp_strictMono hexparg
  have htwoexp : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hmain : (2 : ℝ) < (x : ℝ) ^ α := by
    calc
      (2 : ℝ) < Real.exp 1 := htwoexp
      _ < Real.exp (Real.log x * α) := hexpgt
      _ = (x : ℝ) ^ α := hrpow.symm
  exact hmain.le



/-- The width threshold is comfortably large enough that `1 ≤ log x`. -/
theorem one_le_log_x_of_width_threshold {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    1 ≤ Real.log x := by
  let q0 : ℕ := sgWidthQ0 M
  let E : ℕ := M * q0
  have hq0pos : 0 < q0 := by
    have h36 : 36 ≤ sgWidthQ0 M := sgWidthQ0_ge_thirtysix M
    dsimp [q0]
    omega
  have hE19 : 19 ≤ E := by
    have hmul : 19 * q0 ≤ M * q0 := Nat.mul_le_mul_right q0 hM
    have h19 : 19 ≤ 19 * q0 := by omega
    exact h19.trans hmul
  have hE2 : 2 ≤ E := by omega
  have hfourx0 : 4 ≤ sgWidthX0 M := by
    unfold sgWidthX0
    dsimp [E, q0] at hE2
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hE2
    norm_num at hpow ⊢
    exact hpow
  have hx3 : 3 ≤ x := by
    have h34 : 3 ≤ 4 := by norm_num
    exact (h34.trans hfourx0).trans hx
  have hx3real : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hlog3gt1 : 1 < Real.log 3 := by
    have hlt : Real.log (Real.exp 1) < Real.log 3 :=
      Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa using hlt
  have hlog3le : Real.log 3 ≤ Real.log x :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx3real
  linarith

/-- Denominator inversion for the width-adapted Selberg sieve. -/
theorem width_two_mul_x_div_denominator_le {x M : ℕ}
    (hM : 19 ≤ M) (hx : sgWidthX0 M ≤ x) :
    (2 * (x : ℝ)) /
        truncatedSelbergDenominator (sgBoundingSieve x (sgMDyadic x M))
          (sgMDyadic x M) ≤
      (128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2 := by
  let z : ℕ := sgMDyadic x M
  have hMpos : 0 < M := by omega
  have hlarge := width_cutoff_large hMpos hx
  rcases hlarge with ⟨hz256, hMq, -⟩
  have hx0 : x ≠ 0 := by
    have hpos : 0 < sgWidthX0 M := sgWidthX0_pos M
    omega
  have hDlow := truncatedSelbergDenominator_ge_log_sq x z z le_rfl hz256
  have hlogcomp := log_x_lt_width_factor_log_sgMDyadic hMpos hx0 hMq
  have hzgt1 : 1 < (z : ℝ) := by
    have hzreal : (256 : ℝ) ≤ z := by exact_mod_cast hz256
    linarith
  have hlogzpos : 0 < Real.log (z : ℝ) := Real.log_pos hzgt1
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
  have hlogxnonneg : 0 ≤ Real.log x := hlogxpos.le
  have hsq : (Real.log x) ^ 2 ≤
      ((M + 2 : ℝ) * Real.log (z : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogxnonneg hlogcomp.le 2
  have hsq' : (Real.log x) ^ 2 ≤
      ((M + 2 : ℝ) ^ 2) * (Real.log (z : ℝ)) ^ 2 := by
    calc
      (Real.log x) ^ 2 ≤ ((M + 2 : ℝ) * Real.log (z : ℝ)) ^ 2 := hsq
      _ = ((M + 2 : ℝ) ^ 2) * (Real.log (z : ℝ)) ^ 2 := by ring
  have hcpos : 0 < ((M + 2 : ℝ) ^ 2) := by positivity
  have hden : (Real.log x) ^ 2 / ((M + 2 : ℝ) ^ 2) ≤ (Real.log (z : ℝ)) ^ 2 := by
    apply (div_le_iff₀ hcpos).mpr
    calc
      (Real.log x) ^ 2 ≤ ((M + 2 : ℝ) ^ 2) * (Real.log (z : ℝ)) ^ 2 := hsq'
      _ = (Real.log (z : ℝ)) ^ 2 * ((M + 2 : ℝ) ^ 2) := by ring
  have hsmallpos : 0 < (Real.log x) ^ 2 / ((M + 2 : ℝ) ^ 2) := by positivity
  have hAnonneg : 0 ≤ 128 * (x : ℝ) := by positivity
  have hratio := div_le_div_of_nonneg_left hAnonneg hsmallpos hden
  have hlogzsqpos : 0 < (Real.log (z : ℝ)) ^ 2 := pow_pos hlogzpos 2
  have hsmallDpos : 0 < (Real.log (z : ℝ)) ^ 2 / 64 := by positivity
  have h2xnonneg : 0 ≤ 2 * (x : ℝ) := by positivity
  have hDdiv := div_le_div_of_nonneg_left h2xnonneg hsmallDpos hDlow
  calc
    (2 * (x : ℝ)) /
        truncatedSelbergDenominator (sgBoundingSieve x z) z ≤
        (2 * (x : ℝ)) / ((Real.log (z : ℝ)) ^ 2 / 64) := hDdiv
    _ = (128 * (x : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hlogzpos]
      ring
    _ ≤ (128 * (x : ℝ)) /
        ((Real.log x) ^ 2 / ((M + 2 : ℝ) ^ 2)) := hratio
    _ = (128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2 := by
      field_simp [ne_of_gt hlogxpos]



/-- Width-dependent large-scale bound for survivors whose companion has a
prime divisor in `(x^α, x^β]`.  The cutoff parameter `M` must be small enough
that `x^(1/M)` lies below the interval and large enough that the accumulated
power-sieving error is negligible.  Both requirements are bundled into the
explicit dyadic threshold `sgWidthX0 M`. -/
theorem sgSurvivorFactorIntervalCount_le_width_sieve_bound
    {x M : ℕ} {α β : ℝ}
    (hM : 19 ≤ M) (hMα : (1 : ℝ) / M < α)
    (hαβ : α < β) (hβ : β ≤ 1 / 2) (hx : sgWidthX0 M ≤ x) :
    (sgSurvivorFactorIntervalCount x (sgMDyadic x M) α β : ℝ) ≤
      ((128 * ((M + 2 : ℝ) ^ 2)) * (8 + 8 / α) + 1) *
        (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by
  let z : ℕ := sgMDyadic x M
  have hMpos : 0 < M := by omega
  have hlarge := width_cutoff_large hMpos hx
  rcases hlarge with ⟨hz256, -, -⟩
  have hz2 : 2 ≤ z := by omega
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
  have hlower := two_le_rpow_width_alpha hM hMα hx
  have hfinite :=
    sgSurvivorFactorIntervalCount_le_finite_width_bound_large x z z α β hz1 hz2
      hxgt1 hαβ hβ hlower
  have hcoeff := width_two_mul_x_div_denominator_le hM hx
  have herr := width_power_error_le_x_div_log_sq α β hβ hM hx
  have hαpos : 0 < α := by
    have hinvpos : (0 : ℝ) < 1 / M := by positivity
    exact hinvpos.trans hMα
  have hratio : 1 < β / α := by
    rw [one_lt_div hαpos]
    exact hαβ
  have hLnonneg : 0 ≤ Real.log (β / α) := (Real.log_pos hratio).le
  have hfac1 : (1 : ℝ) ≤ Real.log (β / α) + 1 := by linarith
  have hlogx1 := one_le_log_x_of_width_threshold hM hx
  have hαle : α ≤ α * Real.log x := by
    calc
      α = α * 1 := by ring
      _ ≤ α * Real.log x := mul_le_mul_of_nonneg_left hlogx1 hαpos.le
  have hαlogpos : 0 < α * Real.log x := mul_pos hαpos hlogxpos
  have hinvterm : 8 / (α * Real.log x) ≤ 8 / α :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) hαpos hαle
  have hWnonneg : 0 ≤ 8 * Real.log (β / α) + 8 / (α * Real.log x) := by positivity
  have hWle : 8 * Real.log (β / α) + 8 / (α * Real.log x) ≤
      (8 + 8 / α) * (Real.log (β / α) + 1) := by
    have hfirst : 8 * Real.log (β / α) + 8 / (α * Real.log x) ≤
        8 * Real.log (β / α) + 8 / α :=
      add_le_add_right hinvterm _
    have hextra : 0 ≤ 8 + (8 / α) * Real.log (β / α) := by positivity
    calc
      8 * Real.log (β / α) + 8 / (α * Real.log x) ≤
          8 * Real.log (β / α) + 8 / α := hfirst
      _ ≤ (8 * Real.log (β / α) + 8 / α) + (8 + (8 / α) * Real.log (β / α)) :=
        le_add_of_nonneg_right hextra
      _ = (8 + 8 / α) * (Real.log (β / α) + 1) := by ring
  have hbasecoeffnonneg : 0 ≤
      (128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2 := by positivity
  have hmainstep1 :
      ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) z) *
          (8 * Real.log (β / α) + 8 / (α * Real.log x)) ≤
        ((128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2) *
          (8 * Real.log (β / α) + 8 / (α * Real.log x)) := by
    exact mul_le_mul_of_nonneg_right hcoeff hWnonneg
  have hmainstep2 :
      ((128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2) *
          (8 * Real.log (β / α) + 8 / (α * Real.log x)) ≤
        ((128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2) *
          ((8 + 8 / α) * (Real.log (β / α) + 1)) :=
    mul_le_mul_of_nonneg_left hWle hbasecoeffnonneg
  have hmain := hmainstep1.trans hmainstep2
  have hxlognonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  have herrscale :
      ((sgPrimePowerIntervalLarge x z α β).card : ℝ) *
          (((z : ℝ) + 1) + (z : ℝ) ^ 8) ≤
        (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by
    have hfacmul := mul_le_mul_of_nonneg_right hfac1 hxlognonneg
    calc
      ((sgPrimePowerIntervalLarge x z α β).card : ℝ) *
          (((z : ℝ) + 1) + (z : ℝ) ^ 8) ≤
          (x : ℝ) / (Real.log x) ^ 2 := herr
      _ = 1 * ((x : ℝ) / (Real.log x) ^ 2) := by ring
      _ ≤ (Real.log (β / α) + 1) * ((x : ℝ) / (Real.log x) ^ 2) := hfacmul
      _ = (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by ring
  have hmainrewrite :
      ((128 * ((M + 2 : ℝ) ^ 2)) * (x : ℝ) / (Real.log x) ^ 2) *
          ((8 + 8 / α) * (Real.log (β / α) + 1)) =
        ((128 * ((M + 2 : ℝ) ^ 2)) * (8 + 8 / α)) *
          (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by ring
  have hsum :
      ((sgPrimePowerIntervalLarge x z α β).card : ℝ) *
          (((z : ℝ) + 1) + (z : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) z) *
          (8 * Real.log (β / α) + 8 / (α * Real.log x)) ≤
        ((128 * ((M + 2 : ℝ) ^ 2)) * (8 + 8 / α) + 1) *
          (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by
    have hmain' := hmain
    rw [hmainrewrite] at hmain'
    calc
      ((sgPrimePowerIntervalLarge x z α β).card : ℝ) *
          (((z : ℝ) + 1) + (z : ℝ) ^ 8) +
        ((2 * (x : ℝ)) /
          truncatedSelbergDenominator (sgBoundingSieve x z) z) *
          (8 * Real.log (β / α) + 8 / (α * Real.log x))
          ≤ (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 +
            ((128 * ((M + 2 : ℝ) ^ 2)) * (8 + 8 / α)) *
              (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 :=
        add_le_add herrscale hmain'
      _ = ((128 * ((M + 2 : ℝ) ^ 2)) * (8 + 8 / α) + 1) *
          (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by ring
  exact hfinite.trans hsum



/-- For every admissible width interval one may choose a cutoff denominator
`M` satisfying the two competing requirements.  The displayed parameters are
explicit once the Archimedean choice of `M` is unpacked. -/
theorem exists_width_sieve_parameters
    {α : ℝ} (hα : 0 < α) :
    ∃ M : ℕ, 19 ≤ M ∧ (1 : ℝ) / M < α := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (19 : ℝ) (1 / α))
  have hm19real : (19 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm19 : 19 ≤ m := by exact_mod_cast hm19real.le
  have hmposreal : (0 : ℝ) < m := by linarith
  have hinv : (1 / α : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have h1 : (1 : ℝ) < (m : ℝ) * α := (div_lt_iff₀ hα).mp hinv
  have htarget : (1 : ℝ) / m < α := by
    apply (div_lt_iff₀ hmposreal).mpr
    simpa [mul_comm] using h1
  exact ⟨m, hm19, htarget⟩

/-- Width-dependent survivor bound with the cutoff parameter packaged
existentially. -/
theorem sgSurvivorFactorIntervalCount_le_width_sieve_bound_exists
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1 / 2) :
    ∃ M : ℕ, 19 ≤ M ∧ (1 : ℝ) / M < α ∧
      ∀ x : ℕ, sgWidthX0 M ≤ x →
        (sgSurvivorFactorIntervalCount x (sgMDyadic x M) α β : ℝ) ≤
          ((128 * ((M + 2 : ℝ) ^ 2)) * (8 + 8 / α) + 1) *
            (Real.log (β / α) + 1) * (x : ℝ) / (Real.log x) ^ 2 := by
  rcases exists_width_sieve_parameters hα with ⟨M, hM, hMα⟩
  exact ⟨M, hM, hMα, fun x hx =>
    sgSurvivorFactorIntervalCount_le_width_sieve_bound hM hMα hαβ hβ hx⟩


end PsiQ2
