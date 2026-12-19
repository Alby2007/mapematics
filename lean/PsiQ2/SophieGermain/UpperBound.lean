import PsiQ2.SophieGermain.DenominatorBound
import Mathlib.Tactic
import Mathlib.NumberTheory.Chebyshev

namespace PsiQ2

def sgNinthDyadic (x : ℕ) : ℕ := 2 ^ (Nat.log 2 x / 9)

theorem sgNinthDyadic_pos (x : ℕ) : 0 < sgNinthDyadic x := by
  unfold sgNinthDyadic
  positivity

theorem sgNinthDyadic_ne_zero (x : ℕ) : sgNinthDyadic x ≠ 0 :=
  ne_of_gt (sgNinthDyadic_pos x)

theorem sgNinthDyadic_pow9_le {x : ℕ} (hx : x ≠ 0) :
    sgNinthDyadic x ^ 9 ≤ x := by
  unfold sgNinthDyadic
  rw [← pow_mul]
  have h9k : (Nat.log 2 x / 9) * 9 ≤ Nat.log 2 x := by omega
  exact (Nat.pow_le_pow_right (by omega : 0 < 2) h9k).trans
    (Nat.pow_log_le_self 2 hx)

theorem nat_cube_le_two_pow_of_ten_le {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        have hn2 : 10 * n ≤ n ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_right n hn
        have hn3 : 10 * n ^ 2 ≤ n ^ 3 := by
          have hmul : 10 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn
          simpa [pow_succ, mul_assoc] using hmul
        nlinarith
      calc
        (n + 1) ^ 3 ≤ 2 * n ^ 3 := hstep
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]

theorem log_sgNinthDyadic (x : ℕ) :
    Real.log (sgNinthDyadic x : ℝ) =
      ((Nat.log 2 x / 9 : ℕ) : ℝ) * Real.log 2 := by
  unfold sgNinthDyadic
  have hcast : ((2 ^ (Nat.log 2 x / 9) : ℕ) : ℝ) =
      (2 : ℝ) ^ (Nat.log 2 x / 9) := by norm_cast
  rw [hcast, Real.log_pow]

theorem log_x_lt_eleven_log_sgNinthDyadic {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    Real.log x < 11 * Real.log (sgNinthDyadic x : ℝ) := by
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 2 ^ 99 := by positivity
    omega
  have hL99 : 99 ≤ Nat.log 2 x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hle11 : Nat.log 2 x + 1 ≤ 11 * (Nat.log 2 x / 9) := by omega
  have huppernat : x < 2 ^ (Nat.log 2 x).succ :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two x
  have hupperreal : (x : ℝ) < ((2 ^ (Nat.log 2 x).succ : ℕ) : ℝ) := by
    exact_mod_cast huppernat
  have hxpos : 0 < (x : ℝ) := by positivity
  have hloglt : Real.log x < Real.log (((2 ^ (Nat.log 2 x).succ : ℕ) : ℝ)) :=
    Real.log_lt_log hxpos hupperreal
  have hpowcast : ((2 ^ (Nat.log 2 x).succ : ℕ) : ℝ) =
      (2 : ℝ) ^ (Nat.log 2 x).succ := by norm_cast
  rw [hpowcast, Real.log_pow] at hloglt
  have hle11real : (Nat.log 2 x + 1 : ℝ) ≤
      11 * ((Nat.log 2 x / 9 : ℕ) : ℝ) := by exact_mod_cast hle11
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [log_sgNinthDyadic]
  norm_num [Nat.succ_eq_add_one] at hloglt hle11real
  nlinarith


theorem sq_log_x_le_121_sgNinthDyadic {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    (Real.log x) ^ 2 ≤ 121 * (sgNinthDyadic x : ℝ) := by
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 2 ^ 99 := by positivity
    omega
  have hL99 : 99 ≤ Nat.log 2 x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk10 : 10 ≤ Nat.log 2 x / 9 := by omega
  have hkpos : 0 < Nat.log 2 x / 9 := by omega
  have hle11 : Nat.log 2 x + 1 ≤ 11 * (Nat.log 2 x / 9) := by omega
  have hsq0 : (Nat.log 2 x + 1) * (Nat.log 2 x + 1) ≤
      (11 * (Nat.log 2 x / 9)) * (11 * (Nat.log 2 x / 9)) :=
    Nat.mul_le_mul hle11 hle11
  have hsq1 : (Nat.log 2 x + 1) ^ 2 ≤ 121 * (Nat.log 2 x / 9) ^ 2 := by
    nlinarith [hsq0]
  have hk23 : (Nat.log 2 x / 9) ^ 2 ≤ (Nat.log 2 x / 9) ^ 3 :=
    Nat.pow_le_pow_right hkpos (by omega)
  have hkcube : (Nat.log 2 x / 9) ^ 3 ≤ sgNinthDyadic x := by
    unfold sgNinthDyadic
    exact nat_cube_le_two_pow_of_ten_le hk10
  have hnat : (Nat.log 2 x + 1) ^ 2 ≤ 121 * sgNinthDyadic x := by
    calc
      (Nat.log 2 x + 1) ^ 2 ≤ 121 * (Nat.log 2 x / 9) ^ 2 := hsq1
      _ ≤ 121 * (Nat.log 2 x / 9) ^ 3 := Nat.mul_le_mul_left 121 hk23
      _ ≤ 121 * sgNinthDyadic x := Nat.mul_le_mul_left 121 hkcube
  have hnatreal : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 2 ≤
      121 * (sgNinthDyadic x : ℝ) := by
    exact_mod_cast hnat
  have huppernat : x < 2 ^ (Nat.log 2 x).succ :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two x
  have hupperreal : (x : ℝ) < ((2 ^ (Nat.log 2 x).succ : ℕ) : ℝ) := by
    exact_mod_cast huppernat
  have hxpos : 0 < (x : ℝ) := by positivity
  have hloglt : Real.log x < Real.log (((2 ^ (Nat.log 2 x).succ : ℕ) : ℝ)) :=
    Real.log_lt_log hxpos hupperreal
  have hpowcast : ((2 ^ (Nat.log 2 x).succ : ℕ) : ℝ) =
      (2 : ℝ) ^ (Nat.log 2 x).succ := by norm_cast
  rw [hpowcast, Real.log_pow] at hloglt
  have hlogxnonneg : 0 ≤ Real.log x := by
    apply Real.log_nonneg
    have h2 : (2 : ℝ) ≤ (x : ℝ) := by
      have hxnat : 2 ≤ x := by
        have hpos : 2 ≤ 2 ^ 99 := by
          have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ 99 :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 99)
          simpa using hpow
        exact hpos.trans hx
      exact_mod_cast hxnat
    linarith
  have hsuccnonneg : 0 ≤ ((Nat.log 2 x).succ : ℝ) * Real.log 2 := by positivity
  have hlogsquares : (Real.log x) ^ 2 ≤
      (((Nat.log 2 x).succ : ℝ) * Real.log 2) ^ 2 := by
    exact pow_le_pow_left₀ hlogxnonneg hloglt.le 2
  have h2le_exp : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hlog2le1 : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2le_exp
      _ = 1 := by simp
  have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hscaled : (((Nat.log 2 x).succ : ℝ) * Real.log 2) ^ 2 ≤
      ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 2 := by
    let A : ℝ := ((Nat.log 2 x + 1 : ℕ) : ℝ)
    have hA : 0 ≤ A := by positivity
    have hsucc_eq : ((Nat.log 2 x).succ : ℝ) = A := by
      simp [A, Nat.succ_eq_add_one]
    rw [hsucc_eq]
    have hcsq : (Real.log 2) ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ hlog2nonneg hlog2le1 2
      simpa using h
    calc
      (A * Real.log 2) ^ 2 = A ^ 2 * (Real.log 2) ^ 2 := by ring
      _ ≤ A ^ 2 * 1 := mul_le_mul_of_nonneg_left hcsq (sq_nonneg A)
      _ = A ^ 2 := by ring
  exact (hlogsquares.trans hscaled).trans hnatreal

private theorem div_le_sixtyfour_of_denominator {x D L : ℝ} (hx : 0 ≤ x)
    (hL : 0 < L) (hDineq : L ^ 2 / 64 ≤ D) :
    x / D ≤ 64 * x / L ^ 2 := by
  have hsmallpos : 0 < L ^ 2 / 64 := by positivity
  have h := div_le_div_of_nonneg_left hx hsmallpos hDineq
  calc
    x / D ≤ x / (L ^ 2 / 64) := h
    _ = 64 * x / L ^ 2 := by
      field_simp [ne_of_gt hL]

private theorem sixtyfour_ratio_le_sevensevenfourfour {x lr lx : ℝ} (hx : 0 ≤ x)
    (hlx : 0 < lx) (hrel : lx ≤ 11 * lr) :
    64 * x / lr ^ 2 ≤ 7744 * x / lx ^ 2 := by
  have hsmallpos : 0 < (lx / 11) ^ 2 := by positivity
  have hden : (lx / 11) ^ 2 ≤ lr ^ 2 := by
    have h0 : 0 ≤ lx / 11 := by positivity
    have hle : lx / 11 ≤ lr := by nlinarith
    exact pow_le_pow_left₀ h0 hle 2
  have h := div_le_div_of_nonneg_left (show 0 ≤ 64 * x by positivity) hsmallpos hden
  calc
    64 * x / lr ^ 2 ≤ (64 * x) / ((lx / 11) ^ 2) := h
    _ = 7744 * x / lx ^ 2 := by
      field_simp [ne_of_gt hlx]
      ring

private theorem div_le_121_ratio_of_sq {x R L : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (hSq : L ^ 2 ≤ 121 * R) :
    x / R ≤ 121 * x / L ^ 2 := by
  have hsmallpos : 0 < L ^ 2 / 121 := by positivity
  have hden : L ^ 2 / 121 ≤ R := by
    nlinarith
  have h := div_le_div_of_nonneg_left hx hsmallpos hden
  calc
    x / R ≤ x / (L ^ 2 / 121) := h
    _ = 121 * x / L ^ 2 := by
      field_simp [ne_of_gt hL]

/-- The explicit unconditional Brun--Selberg upper bound for Sophie Germain primes.
The numerical constants are deliberately permissive; the important point is the
correct logarithmic power and a completely explicit range. -/
theorem piSG_le_8000_of_two_pow99_le {x : ℕ} (hx : 2 ^ 99 ≤ x) :
    (piSG x : ℝ) ≤ 8000 * x / (Real.log x) ^ 2 := by
  let R : ℕ := sgNinthDyadic x
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 2 ^ 99 := by positivity
    omega
  have hL99 : 99 ≤ Nat.log 2 x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hx0).mpr hx
  have hk11 : 11 ≤ Nat.log 2 x / 9 := by omega
  have hR256 : 256 ≤ R := by
    have hpow : (2 : ℕ) ^ 11 ≤ 2 ^ (Nat.log 2 x / 9) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hk11
    have hnum : 256 ≤ (2 : ℕ) ^ 11 := by norm_num
    exact hnum.trans hpow
  have hR1 : 1 ≤ R := by omega
  have hbase := piSG_le_truncated_optimal_crude_error x R R hR1
  have hDlow := truncatedSelbergDenominator_ge_log_sq x R R le_rfl hR256
  have hxnonneg : 0 ≤ (x : ℝ) := by positivity
  have hxpos : 0 < (x : ℝ) := by positivity
  have hRpos_nat : 0 < R := by omega
  have hRpos : 0 < (R : ℝ) := by positivity
  have hRgt1 : 1 < (R : ℝ) := by
    have h256real : (256 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR256
    norm_num at h256real ⊢
    linarith
  have hlRpos : 0 < Real.log (R : ℝ) := Real.log_pos hRgt1
  have hxgt1 : 1 < (x : ℝ) := by
    have h2x : (2 : ℝ) ≤ (x : ℝ) := by
      have h2xn : 2 ≤ x := by
        have hpowx : (2 : ℕ) ^ 1 ≤ 2 ^ 99 :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 99)
        have h2pow : 2 ≤ 2 ^ 99 := by simpa using hpowx
        exact h2pow.trans hx
      exact_mod_cast h2xn
    linarith
  have hlxpos : 0 < Real.log x := Real.log_pos hxgt1
  have hmaina :
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R ≤
        64 * (x : ℝ) / (Real.log (R : ℝ)) ^ 2 :=
    div_le_sixtyfour_of_denominator hxnonneg hlRpos hDlow
  have hlogrel : Real.log x ≤ 11 * Real.log (R : ℝ) :=
    (log_x_lt_eleven_log_sgNinthDyadic hx).le
  have hmainb :
      64 * (x : ℝ) / (Real.log (R : ℝ)) ^ 2 ≤
        7744 * (x : ℝ) / (Real.log x) ^ 2 :=
    sixtyfour_ratio_le_sevensevenfourfour hxnonneg hlxpos hlogrel
  have hmain :
      (x : ℝ) / truncatedSelbergDenominator (sgBoundingSieve x R) R ≤
        7744 * (x : ℝ) / (Real.log x) ^ 2 := hmaina.trans hmainb
  have hSq := sq_log_x_le_121_sgNinthDyadic hx
  change (Real.log x) ^ 2 ≤ 121 * (R : ℝ) at hSq
  have hdivratio :
      (x : ℝ) / (R : ℝ) ≤ 121 * (x : ℝ) / (Real.log x) ^ 2 :=
    div_le_121_ratio_of_sq hxnonneg hlxpos hSq
  have hpow9nat : R ^ 9 ≤ x := by
    change sgNinthDyadic x ^ 9 ≤ x
    exact sgNinthDyadic_pow9_le hx0
  have hpow9real : (R : ℝ) ^ 9 ≤ (x : ℝ) := by exact_mod_cast hpow9nat
  have hR8mul : (R : ℝ) ^ 8 * (R : ℝ) ≤ (x : ℝ) := by
    simpa [pow_succ] using hpow9real
  have hR8le : (R : ℝ) ^ 8 ≤ (x : ℝ) / (R : ℝ) :=
    (le_div_iff₀ hRpos).mpr hR8mul
  have hR8final : (R : ℝ) ^ 8 ≤ 121 * (x : ℝ) / (Real.log x) ^ 2 :=
    hR8le.trans hdivratio
  have hR2nat : R ^ 2 ≤ x := by
    calc
      R ^ 2 ≤ R ^ 9 := Nat.pow_le_pow_right hRpos_nat (by omega : 2 ≤ 9)
      _ ≤ x := hpow9nat
  have hR2real : (R : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast hR2nat
  have hRmul : (R : ℝ) * (R : ℝ) ≤ (x : ℝ) := by
    simpa [pow_two] using hR2real
  have hRle_xdiv : (R : ℝ) ≤ (x : ℝ) / (R : ℝ) :=
    (le_div_iff₀ hRpos).mpr hRmul
  have hRfinal : (R : ℝ) ≤ 121 * (x : ℝ) / (Real.log x) ^ 2 :=
    hRle_xdiv.trans hdivratio
  have h121RleR2 : 121 * (R : ℝ) ≤ (R : ℝ) ^ 2 := by
    have hR121 : (121 : ℝ) ≤ (R : ℝ) := by
      have h256real : (256 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR256
      linarith
    calc
      121 * (R : ℝ) ≤ (R : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_right hR121 hRpos.le
      _ = (R : ℝ) ^ 2 := by rw [pow_two]
  have hLsq_le_x : (Real.log x) ^ 2 ≤ (x : ℝ) :=
    (hSq.trans (h121RleR2.trans hR2real))
  have hLsqpos : 0 < (Real.log x) ^ 2 := by positivity
  have hone : (1 : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 2 := by
    rw [le_div_iff₀ hLsqpos]
    simpa using hLsq_le_x
  rw [mul_div_assoc] at hmain hRfinal hR8final
  have hRplus1 : (R + 1 : ℝ) ≤ 122 * ((x : ℝ) / (Real.log x) ^ 2) := by
    nlinarith
  have hsum : (piSG x : ℝ) ≤
      (122 + 7744 + 121) * ((x : ℝ) / (Real.log x) ^ 2) := by
    nlinarith
  norm_num at hsum
  rw [mul_div_assoc]
  nlinarith [show 0 ≤ (x : ℝ) / (Real.log x) ^ 2 by positivity]

/-- The unconditional Brun--Selberg upper bound, packaged existentially. -/
theorem piSG_le : ∃ C x₀, ∀ x ≥ x₀,
    (piSG x : ℝ) ≤ C * x / (Real.log x) ^ 2 := by
  exact ⟨8000, 2 ^ 99, fun x hx => piSG_le_8000_of_two_pow99_le hx⟩


open scoped Nat.Prime
open Filter Asymptotics

theorem piSG_isBigO :
    (fun x : ℕ => (piSG x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ) / (Real.log x) ^ 2) := by
  obtain ⟨C, x₀, hbound⟩ := piSG_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
  have hp := hbound x hx
  rw [mul_div_assoc] at hp
  rw [Real.norm_of_nonneg (show 0 ≤ (piSG x : ℝ) by positivity),
    Real.norm_of_nonneg (show 0 ≤ (x : ℝ) / (Real.log x) ^ 2 by positivity)]
  exact hp


theorem piSG_isLittleO_primeCounting :
    (fun x : ℕ => (piSG x : ℝ)) =o[atTop]
      (fun x : ℕ => (Nat.primeCounting x : ℝ)) := by
  obtain ⟨C, x₀, hbound⟩ := piSG_le
  let K : ℝ := max C 1
  have hKpos : 0 < K := by
    unfold K
    positivity
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := K / (ε * Real.log 2)
  let N : ℕ := ⌈Real.exp M⌉₊
  filter_upwards [Filter.eventually_ge_atTop x₀, Filter.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop N] with x hx0 hx4 hxN
  have hp0 := hbound x hx0
  rw [mul_div_assoc] at hp0
  have hQnonneg : 0 ≤ (x : ℝ) / (Real.log x) ^ 2 := by positivity
  have hCK : C ≤ K := le_max_left C 1
  have hscaleC : C * ((x : ℝ) / (Real.log x) ^ 2) ≤
      K * ((x : ℝ) / (Real.log x) ^ 2) :=
    mul_le_mul_of_nonneg_right hCK hQnonneg
  have hpK : (piSG x : ℝ) ≤ K * ((x : ℝ) / (Real.log x) ^ 2) :=
    hp0.trans hscaleC
  have hxrealN : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxN
  have hBlex : Real.exp M ≤ (x : ℝ) :=
    (Nat.le_ceil (Real.exp M)).trans hxrealN
  have hMle : M ≤ Real.log x := by
    have hlogle := Real.log_le_log (Real.exp_pos M) hBlex
    rwa [Real.log_exp M] at hlogle
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKfactor : K ≤ ε * Real.log 2 * Real.log x := by
    have hd : 0 < ε * Real.log 2 := mul_pos hε hlog2pos
    have hMle' : K / (ε * Real.log 2) ≤ Real.log x := by
      change M ≤ Real.log x at hMle
      exact hMle
    have h1 := (div_le_iff₀ hd).mp hMle'
    nlinarith
  have hscaled : K * ((x : ℝ) / (Real.log x) ^ 2) ≤
      ε * Real.log 2 * Real.log x * ((x : ℝ) / (Real.log x) ^ 2) :=
    mul_le_mul_of_nonneg_right hKfactor hQnonneg
  have hxgt1 : (1 : ℝ) < (x : ℝ) := by
    have h4real : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx4
    linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos hxgt1
  have halg : ε * Real.log 2 * Real.log x * ((x : ℝ) / (Real.log x) ^ 2) =
      ε * ((x : ℝ) * Real.log 2 / Real.log x) := by
    field_simp [ne_of_gt hlogxpos]
  have htoChebyshev : K * ((x : ℝ) / (Real.log x) ^ 2) ≤
      ε * ((x : ℝ) * Real.log 2 / Real.log x) := by
    exact hscaled.trans_eq halg
  have hcheb := Chebyshev.pi_ge_of_four_le hx4
  have hchebscaled : ε * ((x : ℝ) * Real.log 2 / Real.log x) ≤
      ε * (Nat.primeCounting x : ℝ) :=
    mul_le_mul_of_nonneg_left hcheb hε.le
  have hfinal : (piSG x : ℝ) ≤ ε * (Nat.primeCounting x : ℝ) :=
    hpK.trans (htoChebyshev.trans hchebscaled)
  rw [Real.norm_of_nonneg (show 0 ≤ (piSG x : ℝ) by positivity),
    Real.norm_of_nonneg (show 0 ≤ (Nat.primeCounting x : ℝ) by positivity)]
  exact hfinal

end PsiQ2
