import PsiQ2.SophieGermain.BrunTitchmarsh

/-!
# Explicit analytic packaging of the progression sieve

This file keeps the numerically explicit real-analytic estimates separate
from the combinatorial sieve construction in `BrunTitchmarsh.lean`.
-/

noncomputable section
namespace PsiQ2

/-- The finite Selberg bound with the sieve height and weight cutoff both
equal to `R`, using the crude polynomial error estimate. -/
theorem primeCountingAP_le_truncated_optimal_crude
    (x ℓ a R : ℕ) (hR : 1 ≤ R) (hℓ : ℓ.Prime) :
    (primeCountingAP x ℓ a : ℝ) ≤ (R + 1 : ℝ) +
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator
        (primesAPBoundingSieve x R ℓ a) R +
      (R : ℝ) ^ 6 := by
  have hparam := primeCountingAP_le_truncated_optimal_parametric x R ℓ a R hR
  have herr := primesAP_errSum_truncatedOptimal_le_sixth_pow x R ℓ a R hR hℓ
  linarith

/-- The integer quotient `x / ℓ` is within a factor of two of the real quotient
`x / ℓ` once the latter is at least two. -/
theorem natCast_div_ge_half_div (x ℓ : ℕ) (hℓ : 0 < ℓ)
    (hu : 2 ≤ (x : ℝ) / ℓ) :
    (x : ℝ) / ℓ / 2 ≤ ((x / ℓ : ℕ) : ℝ) := by
  let q : ℕ := x / ℓ
  have hmodlt : x % ℓ < ℓ := Nat.mod_lt x hℓ
  have hdm : ℓ * q + x % ℓ = x := by
    dsimp [q]
    exact Nat.div_add_mod x ℓ
  have hnlt : x < ℓ * (q + 1) := by
    calc
      x = ℓ * q + x % ℓ := hdm.symm
      _ < ℓ * q + ℓ := Nat.add_lt_add_left hmodlt _
      _ = ℓ * (q + 1) := by rw [mul_add, mul_one]
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hxlt : (x : ℝ) < (ℓ : ℝ) * ((q : ℝ) + 1) := by
    exact_mod_cast hnlt
  have hu_lt : (x : ℝ) / ℓ < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hℓR]
    rwa [mul_comm] at hxlt
  linarith

/-- If `log u` is bounded by a complementary fractional power, then the
remaining fractional power is bounded by `u/log u`.  This elementary lemma is
what controls the polynomial sieve error relative to the Brun--Titchmarsh main
scale. -/
theorem rpow_le_mul_div_log_of_log_le_complement
    {u r C : ℝ} (hu : 0 < u) (hlogu : 0 < Real.log u)
    (h : Real.log u ≤ C * u ^ (1 - r)) :
    u ^ r ≤ C * u / Real.log u := by
  have hprod : u ^ r * u ^ (1 - r) = u := by
    rw [← Real.rpow_add hu r (1 - r)]
    ring_nf
    exact Real.rpow_one u
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu.le r)
  have hright : u ^ r * (C * u ^ (1 - r)) = C * u := by
    calc
      u ^ r * (C * u ^ (1 - r)) = C * (u ^ r * u ^ (1 - r)) := by ring
      _ = C * u := by rw [hprod]
  have hmul' : u ^ r * Real.log u ≤ C * u := by
    rwa [hright] at hmul
  exact (le_div_iff₀ hlogu).mpr hmul'

theorem apSeventhDyadic_cast_le_rpow_seventh {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hu : 0 ≤ u) (hqu : (q : ℝ) ≤ u) :
    (apSeventhDyadic q : ℝ) ≤ u ^ (1 / 7 : ℝ) := by
  have hR7nat := apSeventhDyadic_pow_seven_le q hq
  have hR7base : (((apSeventhDyadic q ^ 7 : ℕ) : ℝ)) ≤ (q : ℝ) := by
    exact_mod_cast hR7nat
  rw [Nat.cast_pow] at hR7base
  have hR7 : (apSeventhDyadic q : ℝ) ^ 7 ≤ u := hR7base.trans hqu
  have hRnonneg : 0 ≤ (apSeventhDyadic q : ℝ) := by positivity
  have hR7r : (apSeventhDyadic q : ℝ) ^ (((7 : ℕ) : ℝ)) ≤ u := by
    rw [Real.rpow_natCast]
    exact hR7
  have h := (Real.le_rpow_inv_iff_of_pos hRnonneg hu (by norm_num : 0 < (((7 : ℕ) : ℝ)))).mpr hR7r
  simpa [one_div] using h

theorem apSeventhDyadic_pow_six_le_rpow {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hqu : (q : ℝ) ≤ u) :
    (apSeventhDyadic q : ℝ) ^ 6 ≤ u ^ (6 / 7 : ℝ) := by
  have hle := apSeventhDyadic_cast_le_rpow_seventh hq hu.le hqu
  have hRnonneg : 0 ≤ (apSeventhDyadic q : ℝ) := by positivity
  have hpow := pow_le_pow_left₀ hRnonneg hle 6
  have hEq : (u ^ (1 / 7 : ℝ)) ^ 6 = u ^ (6 / 7 : ℝ) := by
    calc
      (u ^ (1 / 7 : ℝ)) ^ 6 = (u ^ (1 / 7 : ℝ)) ^ (((6 : ℕ) : ℝ)) :=
        (Real.rpow_natCast _ 6).symm
      _ = u ^ ((1 / 7 : ℝ) * 6) := (Real.rpow_mul hu.le (1 / 7 : ℝ) (((6 : ℕ) : ℝ))).symm
      _ = u ^ (6 / 7 : ℝ) := by ring_nf
  calc
    (apSeventhDyadic q : ℝ) ^ 6 ≤ (u ^ (1 / 7 : ℝ)) ^ 6 := hpow
    _ = u ^ (6 / 7 : ℝ) := hEq


/-- Under the large-input hypothesis, the logarithm of the dyadic seventh
root of the integer quotient is at least one eighth of the logarithm of the
real quotient. -/
theorem log_apSeventhDyadic_ge_eighth_log_of_half {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hqhalf : u / 2 ≤ (q : ℝ))
    (hubig : (((2 ^ 256 : ℕ) : ℝ)) ≤ u) :
    (1 / 8 : ℝ) * Real.log u ≤ Real.log (apSeventhDyadic q) := by
  have hpowpos : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  have hu : 0 < u := hpowpos.trans_le hubig
  have hlogpow : Real.log (((2 ^ 256 : ℕ) : ℝ)) = (256 : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_two, Real.log_pow]
    norm_num
  have hlogmono := Real.log_le_log hpowpos hubig
  have hLlower : (256 : ℝ) * Real.log 2 ≤ Real.log u := by
    rw [← hlogpow]
    exact hlogmono
  have hu2 : 2 ≤ u := by
    have hnat : 2 ≤ 2 ^ 256 := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hreal : (2 : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := by exact_mod_cast hnat
    exact hreal.trans hubig
  have hqposR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhalfpos : 0 < u / 2 := by positivity
  have hqlog0 := Real.log_le_log hhalfpos hqhalf
  have hlogdiv : Real.log (u / 2) = Real.log u - Real.log 2 :=
    Real.log_div (ne_of_gt hu) (by norm_num)
  have hqlog : Real.log u - Real.log 2 ≤ Real.log (q : ℝ) := by
    rwa [hlogdiv] at hqlog0
  have hroot0 := log_apSeventhDyadic_ge q hq
  have hlog2gt := Real.log_two_gt_d9
  have hlog2lt1 : Real.log 2 < 1 :=
    lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num)
  linarith

/-- Once the logarithm of the weight cutoff is at least four, the additive
loss in the denominator estimate can be absorbed into one half of the main
logarithmic factor. -/
theorem truncatedSelbergDenominator_primesAP_half_lower
    (x ℓ a R : ℕ) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (hR : 1 ≤ R) (hlogR : 4 ≤ Real.log (R : ℝ)) :
    ((1 / 2 : ℝ) * (1 - (1 : ℝ) / ℓ) * Real.log R) ≤
      truncatedSelbergDenominator (primesAPBoundingSieve x R ℓ a) R := by
  have hdenfull := truncatedSelbergDenominator_primesAP_ge_log x R ℓ a R hℓ le_rfl hR
  have hℓge3 : 3 ≤ ℓ := by
    have h2 := hℓ.two_le
    omega
  have h3le : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓge3
  have hinvle : (1 : ℝ) / ℓ ≤ 1 / 3 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) h3le
  have hbase : (2 / 3 : ℝ) ≤ 1 - (1 : ℝ) / ℓ := by linarith
  have hhalfbase : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * (1 - (1 : ℝ) / ℓ) := by
    linarith
  have hhalfbase_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 - (1 : ℝ) / ℓ) := by linarith
  have hprod := mul_le_mul hhalfbase hlogR (by norm_num : (0 : ℝ) ≤ 4) hhalfbase_nonneg
  have hge1 : 1 ≤ ((1 / 2 : ℝ) * (1 - (1 : ℝ) / ℓ)) * Real.log (R : ℝ) := by
    nlinarith
  have hdouble : (1 - (1 : ℝ) / ℓ) * Real.log (R : ℝ) =
      2 * (((1 / 2 : ℝ) * (1 - (1 : ℝ) / ℓ)) * Real.log (R : ℝ)) := by
    ring
  linarith


/-- The polynomial error term is bounded by seven times the scale
`u/log u`, uniformly for `u > 1`. -/
theorem apSeventhDyadic_pow_six_le_seven_mul_div_log {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hu : 1 < u) (hqu : (q : ℝ) ≤ u) :
    (apSeventhDyadic q : ℝ) ^ 6 ≤ 7 * u / Real.log u := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlogpos : 0 < Real.log u := Real.log_pos hu
  have hsmall0 := log_le_rpow_div hu0 (show 0 < (1 / 7 : ℝ) by norm_num)
  have hcoef : ((1 / 7 : ℝ)⁻¹) = 7 := by norm_num
  have hsmall : Real.log u ≤ 7 * u ^ (1 / 7 : ℝ) := by
    rwa [hcoef] at hsmall0
  have hexp : (1 : ℝ) - 6 / 7 = 1 / 7 := by norm_num
  rw [← hexp] at hsmall
  have hcomp := rpow_le_mul_div_log_of_log_le_complement
    (u := u) (r := (6 / 7 : ℝ)) (C := 7) hu0 hlogpos hsmall
  exact (apSeventhDyadic_pow_six_le_rpow hq hu0 hqu).trans hcomp

/-- The height-loss term `R + 1` is bounded by `7/3` times the scale
`u/log u`, uniformly for `u > 1`. -/
theorem apSeventhDyadic_add_one_le_seven_thirds_mul_div_log {q : ℕ} {u : ℝ}
    (hq : 0 < q) (hu : 1 < u) (hqu : (q : ℝ) ≤ u) :
    (apSeventhDyadic q : ℝ) + 1 ≤ (7 / 3 : ℝ) * u / Real.log u := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlogpos : 0 < Real.log u := Real.log_pos hu
  have hsmall0 := log_le_rpow_div hu0 (show 0 < (6 / 7 : ℝ) by norm_num)
  have hcoef : ((6 / 7 : ℝ)⁻¹) = 7 / 6 := by norm_num
  have hsmall : Real.log u ≤ (7 / 6 : ℝ) * u ^ (6 / 7 : ℝ) := by
    rwa [hcoef] at hsmall0
  have hexp : (1 : ℝ) - 1 / 7 = 6 / 7 := by norm_num
  rw [← hexp] at hsmall
  have hcomp := rpow_le_mul_div_log_of_log_le_complement
    (u := u) (r := (1 / 7 : ℝ)) (C := (7 / 6 : ℝ)) hu0 hlogpos hsmall
  have hRle := (apSeventhDyadic_cast_le_rpow_seventh hq hu0.le hqu).trans hcomp
  have hR1 : (1 : ℝ) ≤ apSeventhDyadic q := by
    exact_mod_cast apSeventhDyadic_pos q
  calc
    (apSeventhDyadic q : ℝ) + 1 ≤ 2 * (apSeventhDyadic q : ℝ) := by linarith
    _ ≤ 2 * ((7 / 6 : ℝ) * u / Real.log u) := by
      exact mul_le_mul_of_nonneg_left hRle (by norm_num)
    _ = (7 / 3 : ℝ) * u / Real.log u := by ring

/-- Field-algebraic form of the inverse denominator main term. -/
theorem div_half_one_sub_inv_log_eq (x ℓ R : ℕ) (hℓ : 3 ≤ ℓ)
    (hlogR : 0 < Real.log (R : ℝ)) :
    ((x : ℝ) / ℓ) / ((1 / 2 : ℝ) * (1 - (1 : ℝ) / ℓ) * Real.log R) =
      2 * (x : ℝ) / (((ℓ : ℝ) - 1) * Real.log R) := by
  have hℓne : (ℓ : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    exact ne_of_gt hp
  have hm1ne : ((ℓ : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 2 ≤ ℓ)
    linarith
  have hlogne : Real.log (R : ℝ) ≠ 0 := ne_of_gt hlogR
  field_simp [hℓne, hm1ne, hlogne]


/-- The inverse-denominator main term has coefficient at most sixteen on the
Brun--Titchmarsh target scale. -/
theorem primesAP_main_le_sixteen_target
    (x ℓ a R : ℕ) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (hR : 1 ≤ R)
    (hrootlower : (1 / 8 : ℝ) * Real.log ((x : ℝ) / ℓ) ≤ Real.log (R : ℝ))
    (hlogR4 : 4 ≤ Real.log (R : ℝ))
    (hLpos : 0 < Real.log ((x : ℝ) / ℓ)) :
    ((x : ℝ) / ℓ) / truncatedSelbergDenominator
        (primesAPBoundingSieve x R ℓ a) R ≤
      16 * (x : ℝ) / (((ℓ : ℝ) - 1) * Real.log ((x : ℝ) / ℓ)) := by
  let u : ℝ := (x : ℝ) / ℓ
  let L : ℝ := Real.log u
  let fac : ℝ := (ℓ : ℝ) - 1
  let d0 : ℝ := (1 / 2 : ℝ) * (1 - (1 : ℝ) / ℓ) * Real.log (R : ℝ)
  have hℓge3 : 3 ≤ ℓ := by
    have h2 := hℓ.two_le
    omega
  have h3le : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓge3
  have hinvle : (1 : ℝ) / ℓ ≤ 1 / 3 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) h3le
  have hbasepos : 0 < 1 - (1 : ℝ) / ℓ := by linarith
  have hlogRpos : 0 < Real.log (R : ℝ) := by linarith
  have hd0pos : 0 < d0 := by
    dsimp [d0]
    positivity
  have hdenhalf := truncatedSelbergDenominator_primesAP_half_lower
    x ℓ a R hℓ hodd hR hlogR4
  change d0 ≤ truncatedSelbergDenominator (primesAPBoundingSieve x R ℓ a) R at hdenhalf
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    positivity
  have hmain0 := div_le_div_of_nonneg_left hu_nonneg hd0pos hdenhalf
  have halg : u / d0 = 2 * (x : ℝ) / (fac * Real.log (R : ℝ)) := by
    dsimp [u, d0, fac]
    exact div_half_one_sub_inv_log_eq x ℓ R hℓge3 hlogRpos
  have hfacnonneg : 0 ≤ fac := by
    dsimp [fac]
    have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    linarith
  have hrootlower' : (1 / 8 : ℝ) * L ≤ Real.log (R : ℝ) := by
    dsimp [L, u]
    exact hrootlower
  have hscale0 := mul_le_mul_of_nonneg_left hrootlower' hfacnonneg
  have hscale : (fac * L) / 8 ≤ fac * Real.log (R : ℝ) := by
    convert hscale0 using 1
    ring
  have hfacpos : 0 < fac := by
    dsimp [fac]
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 2 ≤ ℓ)
    linarith
  have hLpos' : 0 < L := by
    dsimp [L, u]
    exact hLpos
  have hcpos : 0 < (fac * L) / 8 := by positivity
  have hnumnonneg : 0 ≤ 2 * (x : ℝ) := by positivity
  have hmainlog := div_le_div_of_nonneg_left hnumnonneg hcpos hscale
  have hfacne : fac ≠ 0 := ne_of_gt hfacpos
  have hLne : L ≠ 0 := ne_of_gt hLpos'
  have hscaleq : 2 * (x : ℝ) / ((fac * L) / 8) =
      16 * (x : ℝ) / (fac * L) := by
    field_simp [hfacne, hLne]
    ring
  calc
    u / truncatedSelbergDenominator (primesAPBoundingSieve x R ℓ a) R ≤ u / d0 :=
      hmain0
    _ = 2 * (x : ℝ) / (fac * Real.log (R : ℝ)) := halg
    _ ≤ 2 * (x : ℝ) / ((fac * L) / 8) := hmainlog
    _ = 16 * (x : ℝ) / (fac * L) := hscaleq


/-- The scale `u/log u` is below the Brun--Titchmarsh target scale, since
`ℓ - 1 ≤ ℓ`. -/
theorem div_log_le_brun_titchmarsh_scale (x ℓ : ℕ) (hℓge3 : 3 ≤ ℓ)
    (hLpos : 0 < Real.log ((x : ℝ) / ℓ)) :
    ((x : ℝ) / ℓ) / Real.log ((x : ℝ) / ℓ) ≤
      (x : ℝ) / (((ℓ : ℝ) - 1) * Real.log ((x : ℝ) / ℓ)) := by
  let u : ℝ := (x : ℝ) / ℓ
  let L : ℝ := Real.log u
  let fac : ℝ := (ℓ : ℝ) - 1
  have hAeq : u / L = (x : ℝ) / ((ℓ : ℝ) * L) := by
    dsimp [u, L]
    exact div_div (x : ℝ) (ℓ : ℝ) (Real.log ((x : ℝ) / ℓ))
  have hfac_le : fac ≤ ℓ := by
    dsimp [fac]
    have h0 : (0 : ℝ) ≤ ℓ := by positivity
    linarith
  have hfacpos : 0 < fac := by
    dsimp [fac]
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 2 ≤ ℓ)
    linarith
  have hLpos' : 0 < L := by
    dsimp [L, u]
    exact hLpos
  have hdenle : fac * L ≤ (ℓ : ℝ) * L :=
    mul_le_mul_of_nonneg_right hfac_le hLpos'.le
  have hcpos : 0 < fac * L := by positivity
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_left hxnonneg hcpos hdenle
  calc
    u / L = (x : ℝ) / ((ℓ : ℝ) * L) := hAeq
    _ ≤ (x : ℝ) / (fac * L) := hdiv

/-- The explicit input threshold used in the dyadic Brun--Titchmarsh package. -/
def brunTitchmarshY0 : ℕ := 2 ^ 256

/-- A crude but explicit Brun--Titchmarsh inequality for prime moduli,
obtained directly from the one-dimensional Selberg sieve.  The sharp leading
constant `2` is neither needed nor claimed. -/
theorem primeCountingAP_le_twentySix
    (x ℓ a : ℕ) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (_ha : ¬ ℓ ∣ a)
    (hy0 : (brunTitchmarshY0 : ℝ) ≤ (x : ℝ) / ℓ) :
    (primeCountingAP x ℓ a : ℝ) ≤
      26 * (x : ℝ) / ((((ℓ - 1 : ℕ) : ℝ)) * Real.log ((x : ℝ) / ℓ)) := by
  let q : ℕ := x / ℓ
  let R : ℕ := apSeventhDyadic q
  let u : ℝ := (x : ℝ) / ℓ
  let L : ℝ := Real.log u
  let fac : ℝ := (ℓ : ℝ) - 1
  let B : ℝ := (x : ℝ) / (fac * L)
  have hubig : (((2 ^ 256 : ℕ) : ℝ)) ≤ u := by
    dsimp [u]
    simpa [brunTitchmarshY0] using hy0
  have hpowpos : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  have hu0 : 0 < u := hpowpos.trans_le hubig
  have hu1 : 1 < u := by
    have hone : (1 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by
      exact_mod_cast (by norm_num : 1 < 2 ^ 256)
    exact hone.trans_le hubig
  have hu2 : 2 ≤ u := by
    have htwo : (2 : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := by
      exact_mod_cast (by norm_num : 2 ≤ 2 ^ 256)
    exact htwo.trans hubig
  have hqhalf : u / 2 ≤ (q : ℝ) := by
    dsimp [q, u]
    exact natCast_div_ge_half_div x ℓ hℓ.pos hu2
  have hqposR : (0 : ℝ) < q := by
    have hhalfpos : 0 < u / 2 := by positivity
    exact hhalfpos.trans_le hqhalf
  have hq : 0 < q := Nat.cast_pos.mp hqposR
  have hqu : (q : ℝ) ≤ u := by
    dsimp [q, u]
    exact Nat.cast_div_le
  have hRpos : 0 < R := by
    dsimp [R]
    exact apSeventhDyadic_pos q
  have hR : 1 ≤ R := hRpos
  have hℓge3 : 3 ≤ ℓ := by
    have h2 := hℓ.two_le
    omega
  have hrootlower := log_apSeventhDyadic_ge_eighth_log_of_half
    (q := q) (u := u) hq hqhalf hubig
  have hrootlowerR : (1 / 8 : ℝ) * Real.log ((x : ℝ) / ℓ) ≤ Real.log (R : ℝ) := by
    dsimp [R, u] at hrootlower ⊢
    exact hrootlower
  have hlogpow : Real.log (((2 ^ 256 : ℕ) : ℝ)) = (256 : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_two, Real.log_pow]
    norm_num
  have hlogmono := Real.log_le_log hpowpos hubig
  have hLlower : (256 : ℝ) * Real.log 2 ≤ L := by
    dsimp [L]
    rw [← hlogpow]
    exact hlogmono
  have hlogR4 : 4 ≤ Real.log (R : ℝ) := by
    have hlog2gt := Real.log_two_gt_d9
    linarith
  have hLpos : 0 < Real.log ((x : ℝ) / ℓ) := by
    dsimp [u] at hu1 ⊢
    exact Real.log_pos hu1
  have hmain := primesAP_main_le_sixteen_target x ℓ a R hℓ hodd hR
    hrootlowerR hlogR4 hLpos
  have hmainB : ((x : ℝ) / ℓ) / truncatedSelbergDenominator
      (primesAPBoundingSieve x R ℓ a) R ≤ 16 * B := by
    dsimp [B, fac, L, u]
    calc
      ((x : ℝ) / ℓ) / truncatedSelbergDenominator
          (primesAPBoundingSieve x R ℓ a) R ≤
        16 * (x : ℝ) / (((ℓ : ℝ) - 1) * Real.log ((x : ℝ) / ℓ)) := hmain
      _ = 16 * ((x : ℝ) / (((ℓ : ℝ) - 1) * Real.log ((x : ℝ) / ℓ))) := by ring
  have hA_le_B := div_log_le_brun_titchmarsh_scale x ℓ hℓge3 hLpos
  have hA_le_B' : u / L ≤ B := by
    dsimp [u, L, B, fac]
    exact hA_le_B
  have herrA := apSeventhDyadic_pow_six_le_seven_mul_div_log
    (q := q) (u := u) hq hu1 hqu
  have herrB : (R : ℝ) ^ 6 ≤ 7 * B := by
    have hscale := mul_le_mul_of_nonneg_left hA_le_B' (by norm_num : (0 : ℝ) ≤ 7)
    dsimp [R]
    calc
      (apSeventhDyadic q : ℝ) ^ 6 ≤ 7 * u / L := herrA
      _ = 7 * (u / L) := by ring
      _ ≤ 7 * B := hscale
  have hzA := apSeventhDyadic_add_one_le_seven_thirds_mul_div_log
    (q := q) (u := u) hq hu1 hqu
  have hzB : (R : ℝ) + 1 ≤ (7 / 3 : ℝ) * B := by
    have hscale := mul_le_mul_of_nonneg_left hA_le_B'
      (by norm_num : (0 : ℝ) ≤ 7 / 3)
    dsimp [R]
    calc
      (apSeventhDyadic q : ℝ) + 1 ≤ (7 / 3 : ℝ) * u / L := hzA
      _ = (7 / 3 : ℝ) * (u / L) := by ring
      _ ≤ (7 / 3 : ℝ) * B := hscale
  have hfinite := primeCountingAP_le_truncated_optimal_crude x ℓ a R hR hℓ
  have hBfac : (((ℓ - 1 : ℕ) : ℝ)) = fac := by
    dsimp [fac]
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
    norm_num
  have htotal : (primeCountingAP x ℓ a : ℝ) ≤ 26 * B := by
    linarith
  dsimp [B] at htotal
  rw [← hBfac] at htotal
  have hnormalize : 26 * ((x : ℝ) / ((((ℓ - 1 : ℕ) : ℝ)) * L)) =
      26 * (x : ℝ) / ((((ℓ - 1 : ℕ) : ℝ)) * Real.log ((x : ℝ) / ℓ)) := by
    dsimp [L, u]
    ring
  rwa [hnormalize] at htotal


/-- The requested explicit Brun--Titchmarsh endpoint.  This is the same proved
bound as `primeCountingAP_le_twentySix`, with the numerical constant made
visible in that more specific name. -/
theorem primeCountingAP_le
    (x ℓ a : ℕ) (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (ha : ¬ ℓ ∣ a)
    (hy0 : (brunTitchmarshY0 : ℝ) ≤ (x : ℝ) / ℓ) :
    (primeCountingAP x ℓ a : ℝ) ≤
      26 * (x : ℝ) / ((((ℓ - 1 : ℕ) : ℝ)) * Real.log ((x : ℝ) / ℓ)) :=
  primeCountingAP_le_twentySix x ℓ a hℓ hodd ha hy0

end PsiQ2





