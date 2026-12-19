import PsiQ2.Parametric.Classification
import PsiQ2.GeneralQ.Main
import Mathlib.Tactic.FieldSimp

/-!
# Sophie Germain arithmetic

This module discharges the numerical hypotheses of the v2 parametric framework
simultaneously for every Sophie Germain prime `q`.  With `p = 2q + 1`, the
extremal constant is the cyclic prime-power configuration value
`qConfigValue q p`.  The proofs are rational arithmetic: the prime lower
bound, monotonicity of the inverse cyclic prime-power weight, the exceptional
case-(iii) estimate, and the cyclic-divisor drop estimate together with its
equality case.
-/

namespace PsiQ2

/-! ## Exact cyclic prime-power formulae -/

lemma psiC_prime_pow_rat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (psiC (p ^ n) : ℚ) = ((p : ℚ) ^ (2 * n + 1) + 1) / ((p : ℚ) + 1) := by
  have hf : ((p : ℚ) + 1) * (psiC (p ^ n) : ℚ) = (p : ℚ) ^ (2 * n + 1) + 1 := by
    exact_mod_cast psiC_prime_pow hp n
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  rw [← hf]
  field_simp

lemma psiC_prime_rat {p : ℕ} (hp : p.Prime) :
    (psiC p : ℚ) = (p : ℚ) ^ 2 - p + 1 := by
  have hf : ((p : ℚ) + 1) * (psiC p : ℚ) = (p : ℚ) ^ 3 + 1 := by
    have h0 : (p + 1) * psiC p = p ^ 3 + 1 := by
      simpa using psiC_prime_pow hp 1
    exact_mod_cast h0
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  have hfact : (p : ℚ) ^ 3 + 1 = ((p : ℚ) + 1) * ((p : ℚ) ^ 2 - p + 1) := by ring
  exact mul_left_cancel₀ hp1 (by rw [hf, hfact])

lemma psiC_prime_sq_rat {p : ℕ} (hp : p.Prime) :
    (psiC (p ^ 2) : ℚ) =
      (p : ℚ) ^ 4 - p ^ 3 + p ^ 2 - p + 1 := by
  have hf : ((p : ℚ) + 1) * (psiC (p ^ 2) : ℚ) = (p : ℚ) ^ 5 + 1 := by
    have h0 : (p + 1) * psiC (p^2) = p ^ 5 + 1 := by
      simpa using psiC_prime_pow hp 2
    exact_mod_cast h0
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  have hfact : (p : ℚ) ^ 5 + 1 =
      ((p : ℚ) + 1) * ((p : ℚ) ^ 4 - p ^ 3 + p ^ 2 - p + 1) := by ring
  exact mul_left_cancel₀ hp1 (by rw [hf, hfact])

lemma psiC_prime_pow_div_eq {p a b : ℕ} (hp : p.Prime) :
    (psiC (p ^ b) : ℚ) / psiC (p ^ a) =
      ((p : ℚ) ^ (2 * b + 1) + 1) / ((p : ℚ) ^ (2 * a + 1) + 1) := by
  rw [psiC_prime_pow_rat hp a, psiC_prime_pow_rat hp b]
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  have hdena : ((p : ℚ) ^ (2 * a + 1) + 1) ≠ 0 := by positivity
  have hdenb : ((p : ℚ) ^ (2 * b + 1) + 1) ≠ 0 := by positivity
  field_simp

lemma u_prime_pow_formula {r a : ℕ} (hr : r.Prime) :
    u r a = (r : ℚ) ^ a * ((r : ℚ) + 1) / ((r : ℚ) ^ (2 * a + 1) + 1) := by
  rw [u, psiC_prime_pow_rat hr a]
  have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  have hden : ((r : ℚ) ^ (2 * a + 1) + 1) ≠ 0 := by positivity
  field_simp
  simp

lemma u_prime_one_eq {p : ℕ} (hp : p.Prime) :
    u p 1 = (p : ℚ) / ((p : ℚ) ^ 2 - p + 1) := by
  rw [u, pow_one, psiC_prime_rat hp]

lemma sg_z_ratio_eq {q : ℕ} (hq : q.Prime) :
    (psiC q : ℚ) / psiC (q ^ 2) =
      ((q : ℚ) ^ 2 - q + 1) /
        ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1) := by
  rw [psiC_prime_rat hq, psiC_prime_sq_rat hq]

/-! ## The Sophie Germain constant -/

/-- The extremal constant for a Sophie Germain prime `q`: the value of the
`(2q+1, q)` cyclic prime-power configuration. -/
def sgBound (q : ℕ) : ℚ := qConfigValue q (2 * q + 1)

/-- Closed form of `sgBound`. -/
theorem sgBound_closed_form {q : ℕ} (hq : q.Prime) (hp : (2 * q + 1).Prime) :
    sgBound q =
      (2 * (q : ℚ) ^ 5 + 3 * q ^ 4 - 3 * q ^ 3 + 3 * q ^ 2 + q + 1) /
        ((4 * (q : ℚ) ^ 2 + 2 * q + 1) *
          ((q : ℚ) ^ 4 - q ^ 3 + q ^ 2 - q + 1)) := by
  rw [sgBound, qConfigValue, u_prime_one_eq hp, sg_z_ratio_eq hq]
  set x : ℚ := (q : ℚ) with hxdef
  set A : ℚ := x ^ 2 - x + 1 with hAdef
  set D : ℚ := x ^ 4 - x ^ 3 + x ^ 2 - x + 1 with hDdef
  set U : ℚ := 4 * x ^ 2 + 2 * x + 1 with hUdef
  have hA : A ≠ 0 := by
    rw [hAdef, hxdef]
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    nlinarith
  have hD : D ≠ 0 := by
    rw [hDdef, hxdef]
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
    nlinarith [sq_nonneg ((q:ℚ)^2-q), sq_nonneg ((q:ℚ)-1)]
  have hU : U ≠ 0 := by
    rw [hUdef, hxdef]
    positivity
  have hpcast : ((2 * q + 1 : ℕ) : ℚ) = 2 * x + 1 := by
    rw [hxdef]
    norm_num
  rw [hpcast]
  have hUeq : (2 * x + 1) ^ 2 - (2 * x + 1) + 1 = U := by
    rw [hUdef]
    ring
  rw [hUeq]
  field_simp
  rw [hAdef, hDdef, hUdef]
  ring

/-! ## Prime lower bounds and monotonicity of `u` -/

/-- If a prime `ℓ ≥ q` divides `r - 1` in the odd smallest-prime-`q`
configuration, then `r ≥ 2q + 1`. -/
theorem prime_ge_two_mul_add_one {q r ℓ : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2) (hrprime : r.Prime) (hqr : q < r)
    (hℓprime : ℓ.Prime) (hqℓ : q ≤ ℓ) (hdiv : ℓ ∣ r - 1) :
    2 * q + 1 ≤ r := by
  have hq3 : 3 ≤ q := by
    have hq2 : 2 ≤ q := hqprime.two_le
    omega
  have hℓne2 : ℓ ≠ 2 := by omega
  have hℓodd : Odd ℓ := hℓprime.odd_of_ne_two hℓne2
  have hrne2 : r ≠ 2 := by omega
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  obtain ⟨t, ht⟩ := hrodd
  have hreven : Even (r - 1) := by
    use t
    omega
  obtain ⟨k, hk⟩ := hdiv
  have hkeven : Even k := by
    by_contra hknoteven
    have hkodd : Odd k := Nat.not_even_iff_odd.mp hknoteven
    have hprododd : Odd (ℓ * k) := Nat.odd_mul.mpr ⟨hℓodd, hkodd⟩
    have hm1odd : Odd (r - 1) := by
      rw [hk]
      exact hprododd
    exact (Nat.not_even_iff_odd.mpr hm1odd) hreven
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    have hrle1 : r ≤ 1 := by omega
    have hrg1 : 1 < r := hrprime.one_lt
    omega
  have hkge2 : 2 ≤ k := by
    have h2k : 2 ∣ k := even_iff_two_dvd.mp hkeven
    exact Nat.le_of_dvd hkpos h2k
  have hm1ge : 2 * q ≤ r - 1 := by
    calc
      r - 1 = ℓ * k := hk
      _ ≥ q * 2 := Nat.mul_le_mul hqℓ hkge2
      _ = 2 * q := by ring
  omega

lemma pow_corner_key {x : ℚ} (hx1 : 1 < x) {a : ℕ} (ha : 2 ≤ a) :
    x ^ (a - 1) * (x ^ 3 + 1) < x ^ (2 * a + 1) + 1 := by
  have e1 : x ^ (a - 1) * x ^ 3 = x ^ (a + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : x ^ (a - 1) * x ^ (a + 2) = x ^ (2 * a + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have e3 : x ^ (a - 1) * (x ^ 3 + 1) = x ^ (a + 2) + x ^ (a - 1) := by
    rw [mul_add, mul_one, e1]
  have hpos1 : 0 < x ^ (a - 1) - 1 := by
    have h1lt : (1 : ℚ) < x ^ (a - 1) := one_lt_pow₀ hx1 (by omega)
    linarith
  have hpos2 : 0 < x ^ (a + 2) - 1 := by
    have h1lt : (1 : ℚ) < x ^ (a + 2) := one_lt_pow₀ hx1 (by omega)
    linarith
  have hprodpos : 0 < (x ^ (a - 1) - 1) * (x ^ (a + 2) - 1) :=
    mul_pos hpos1 hpos2
  have hexpand : (x ^ (a - 1) - 1) * (x ^ (a + 2) - 1) =
      x ^ (2 * a + 1) - x ^ (a + 2) - x ^ (a - 1) + 1 := by
    calc
      (x ^ (a - 1) - 1) * (x ^ (a + 2) - 1)
          = x ^ (a - 1) * x ^ (a + 2) - x ^ (a - 1) - x ^ (a + 2) + 1 := by ring
      _ = x ^ (2 * a + 1) - x ^ (a - 1) - x ^ (a + 2) + 1 := by rw [e2]
      _ = x ^ (2 * a + 1) - x ^ (a + 2) - x ^ (a - 1) + 1 := by ring
  rw [e3]
  linarith

lemma u_prime_pow_lt_one_of_two_le {r a : ℕ} (hr : r.Prime) (ha : 2 ≤ a) :
    u r a < u r 1 := by
  rw [u_prime_pow_formula hr, u_prime_pow_formula (r := r) (a := 1) hr]
  have hr1q : (1 : ℚ) < r := by exact_mod_cast hr.one_lt
  have hrpos : (0 : ℚ) < r := by linarith
  have hpluspos : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  have hdena : (0 : ℚ) < (r : ℚ) ^ (2 * a + 1) + 1 := by positivity
  have hden1 : (0 : ℚ) < (r : ℚ) ^ (2 * 1 + 1) + 1 := by positivity
  rw [div_lt_div_iff₀ hdena hden1]
  have key : (r : ℚ) ^ (a - 1) * ((r : ℚ) ^ 3 + 1) <
      (r : ℚ) ^ (2 * a + 1) + 1 :=
    pow_corner_key hr1q ha
  have keymul : (r : ℚ) * ((r : ℚ) ^ (a - 1) * ((r : ℚ) ^ 3 + 1)) <
      (r : ℚ) * ((r : ℚ) ^ (2 * a + 1) + 1) :=
    mul_lt_mul_of_pos_left key hrpos
  have hpowa : (r : ℚ) ^ a = (r : ℚ) * (r : ℚ) ^ (a - 1) := by
    calc
      (r : ℚ) ^ a = (r : ℚ) ^ ((a - 1) + 1) := by congr 1; omega
      _ = (r : ℚ) ^ (a - 1) * (r : ℚ) := pow_succ _ _
      _ = (r : ℚ) * (r : ℚ) ^ (a - 1) := mul_comm _ _
  have hleft : (r : ℚ) ^ a * ((r : ℚ) + 1) * ((r : ℚ) ^ (2 * 1 + 1) + 1) =
      ((r : ℚ) + 1) * ((r : ℚ) * ((r : ℚ) ^ (a - 1) * ((r : ℚ) ^ 3 + 1))) := by
    rw [hpowa]
    norm_num
    ring
  have hright : (r : ℚ) ^ 1 * ((r : ℚ) + 1) * ((r : ℚ) ^ (2 * a + 1) + 1) =
      ((r : ℚ) + 1) * ((r : ℚ) * ((r : ℚ) ^ (2 * a + 1) + 1)) := by
    ring
  rw [hleft, hright]
  exact mul_lt_mul_of_pos_left keymul hpluspos

lemma u_prime_pow_le_one {r a : ℕ} (hr : r.Prime) (ha : 0 < a) :
    u r a ≤ u r 1 := by
  by_cases ha1 : a = 1
  · subst a
    exact le_rfl
  · have ha2 : 2 ≤ a := by omega
    exact (u_prime_pow_lt_one_of_two_le hr ha2).le

lemma u_prime_one_strict_anti {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxy : x < y) : u y 1 < u x 1 := by
  rw [u_prime_one_eq hx, u_prime_one_eq hy]
  have hxq : (1 : ℚ) < x := by exact_mod_cast hx.one_lt
  have hyq : (1 : ℚ) < y := by exact_mod_cast hy.one_lt
  have hxyq : (x : ℚ) < y := by exact_mod_cast hxy
  have hdY : (0 : ℚ) < (y : ℚ) ^ 2 - y + 1 := by nlinarith
  have hdX : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by nlinarith
  rw [div_lt_div_iff₀ hdY hdX]
  have hdiff : (x : ℚ) * ((y : ℚ) ^ 2 - y + 1) -
      (y : ℚ) * ((x : ℚ) ^ 2 - x + 1) =
      ((y : ℚ) - x) * ((x : ℚ) * y - 1) := by ring
  have hpos : 0 < ((y : ℚ) - x) * ((x : ℚ) * y - 1) := by
    have h1 : 0 < (y : ℚ) - x := by linarith
    have h2 : 0 < (x : ℚ) * y - 1 := by nlinarith
    exact mul_pos h1 h2
  linarith

lemma u_prime_one_antitone {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxy : x ≤ y) : u y 1 ≤ u x 1 := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (u_prime_one_strict_anti hx hy hlt).le

/-- Upper bound for the inverse cyclic prime-power weight in the Sophie
Germain case: the extremal prime is `p = 2q + 1` and the extremal exponent is
`1`. -/
theorem sg_u_bound {q r a : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2) (hp : (2 * q + 1).Prime)
    (hrprime : r.Prime) (hqr : q < r)
    (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) (ha : 0 < a) :
    u r a ≤ u (2 * q + 1) 1 := by
  obtain ⟨ℓ, hℓprime, hqℓ, hℓpred⟩ := hexp
  have hrgep : 2 * q + 1 ≤ r :=
    prime_ge_two_mul_add_one hqprime hqodd hrprime hqr hℓprime hqℓ hℓpred
  have hexpbound : u r a ≤ u r 1 := u_prime_pow_le_one hrprime ha
  have hprimebound : u r 1 ≤ u (2 * q + 1) 1 :=
    u_prime_one_antitone hp hrprime hrgep
  exact hexpbound.trans hprimebound

/-- Equality case of `sg_u_bound`: both the prime and the exponent are forced
to their extremal values. -/
theorem sg_u_bound_eq {q r a : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2) (hp : (2 * q + 1).Prime)
    (hrprime : r.Prime) (hqr : q < r)
    (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) (ha : 0 < a)
    (heq : u r a = u (2 * q + 1) 1) :
    r = 2 * q + 1 ∧ a = 1 := by
  obtain ⟨ℓ, hℓprime, hqℓ, hℓpred⟩ := hexp
  have hrgep : 2 * q + 1 ≤ r :=
    prime_ge_two_mul_add_one hqprime hqodd hrprime hqr hℓprime hqℓ hℓpred
  have ha1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have hstrictexp : u r a < u r 1 := u_prime_pow_lt_one_of_two_le hrprime ha2
    have hprimebound : u r 1 ≤ u (2 * q + 1) 1 :=
      u_prime_one_antitone hp hrprime hrgep
    linarith
  subst a
  have hrp : r = 2 * q + 1 := by
    by_contra hne
    have hplt : 2 * q + 1 < r := by omega
    have hstrictprime : u r 1 < u (2 * q + 1) 1 :=
      u_prime_one_strict_anti hp hrprime hplt
    linarith
  exact ⟨hrp, rfl⟩

lemma odd_prime_ge_add_two_of_lt {q r : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hr : r.Prime) (hqr : q < r) : q + 2 ≤ r := by
  have hq3 : 3 ≤ q := by
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hrne2 : r ≠ 2 := by omega
  have hqo : Odd q := hq.odd_of_ne_two hqodd
  have hro : Odd r := hr.odd_of_ne_two hrne2
  obtain ⟨a, ha⟩ := hqo
  obtain ⟨b, hb⟩ := hro
  omega

lemma sg_step1_core {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hp : (2 * q + 1).Prime) :
    ((q : ℚ) + 3) / (q + 2) < 2 * q * sgBound q := by
  have hq3nat : 3 ≤ q := by
    have hq2 : 2 ≤ q := hq.two_le
    omega
  rw [sgBound_closed_form hq hp]
  set x : ℚ := (q : ℚ) with hxdef
  set D : ℚ := x ^ 4 - x ^ 3 + x ^ 2 - x + 1 with hDdef
  set U : ℚ := 4 * x ^ 2 + 2 * x + 1 with hUdef
  set N0 : ℚ := 2 * x ^ 5 + 3 * x ^ 4 - 3 * x ^ 3 + 3 * x ^ 2 + x + 1 with hN0def
  have hx3 : (3 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast hq3nat
  have hD : D ≠ 0 := by
    rw [hDdef]
    nlinarith [sq_nonneg (x^2-x), sq_nonneg (x-1)]
  have hU : U ≠ 0 := by
    rw [hUdef]
    have hxpos : 0 < x := by linarith
    positivity
  have hx2 : x + 2 ≠ 0 := by positivity
  have hdenpos : 0 < (x + 2) * U * D := by
    have hUp : 0 < U := by
      rw [hUdef]
      have hxpos : 0 < x := by linarith
      positivity
    have hDp : 0 < D := by
      rw [hDdef]
      nlinarith [sq_nonneg (x^2-x), sq_nonneg (x-1)]
    positivity
  -- the difference is the shifted positive polynomial over a positive denominator
  have hdiff : 2 * x * (N0 / (U * D)) - (x + 3) / (x + 2) =
      (4 * x ^ 6 + 9 * x ^ 5 - 12 * x ^ 4 + 20 * x ^ 3 - 4 * x ^ 2 - 3) /
        ((x + 2) * U * D) := by
    field_simp
    rw [hN0def, hUdef, hDdef]
    ring
  have hnumpos : 0 < 4 * x ^ 6 + 9 * x ^ 5 - 12 * x ^ 4 + 20 * x ^ 3 - 4 * x ^ 2 - 3 := by
    set t : ℚ := x - 3 with htdef
    have ht : 0 ≤ t := by rw [htdef]; linarith
    have hshift : 4 * x ^ 6 + 9 * x ^ 5 - 12 * x ^ 4 + 20 * x ^ 3 - 4 * x ^ 2 - 3 =
        4 * t ^ 6 + 81 * t ^ 5 + 663 * t ^ 4 + 2846 * t ^ 3 +
          6818 * t ^ 2 + 8697 * t + 4632 := by
      rw [htdef]
      ring
    rw [hshift]
    positivity
  have hfracpos : 0 < (4 * x ^ 6 + 9 * x ^ 5 - 12 * x ^ 4 + 20 * x ^ 3 - 4 * x ^ 2 - 3) /
      ((x + 2) * U * D) := div_pos hnumpos hdenpos
  rw [← hdiff] at hfracpos
  linarith

/-- Step 1 uniformly in the Sophie Germain prime. -/
theorem sg_step1 {q r : ℕ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hp : (2 * q + 1).Prime)
    (hr : r.Prime) (hqr : q < r) :
    ((r : ℚ) + 1) < 2 * q * (r : ℚ) * sgBound q := by
  have hrge : q + 2 ≤ r := odd_prime_ge_add_two_of_lt hq hqodd hr hqr
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr.pos
  have hq2pos : (0 : ℚ) < (q : ℚ) + 2 := by positivity
  have hrgeQ : (q : ℚ) + 2 ≤ r := by
    have hcast : ((q + 2 : ℕ) : ℚ) ≤ r := by exact_mod_cast hrge
    norm_num at hcast ⊢
    exact hcast
  have hrecip : ((r : ℚ) + 1) / r ≤ ((q : ℚ) + 3) / (q + 2) := by
    rw [div_le_div_iff₀ hrpos hq2pos]
    nlinarith
  have hcore : ((q : ℚ) + 3) / (q + 2) < 2 * q * sgBound q :=
    sg_step1_core hq hqodd hp
  have hstrict : ((r : ℚ) + 1) / r < 2 * q * sgBound q :=
    lt_of_le_of_lt hrecip hcore
  have hmul := mul_lt_mul_of_pos_right hstrict hrpos
  have hrne : ((r : ℚ)) ≠ 0 := hrpos.ne'
  have hcancel : ((r : ℚ) + 1) / r * r = (r : ℚ) + 1 := by
    field_simp
  rw [hcancel] at hmul
  calc
    (r : ℚ) + 1 < (2 * q * sgBound q) * r := hmul
    _ = 2 * q * (r : ℚ) * sgBound q := by ring

lemma u_prime_one_sub_hlmF {r : ℕ} (hr : r.Prime) :
    u r 1 - hlmF r =
      ((r : ℚ) - 1) ^ 3 /
        (((r : ℚ) ^ 2 - r + 1) *
          ((r : ℚ) ^ 4 - r ^ 3 + r ^ 2 - r + 1)) := by
  rw [u_prime_one_eq hr]
  dsimp [hlmF]
  set x : ℚ := (r : ℚ) with hxdef
  set A : ℚ := x ^ 2 - x + 1 with hAdef
  set C : ℚ := x ^ 4 - x ^ 3 + x ^ 2 - x + 1 with hCdef
  set N : ℚ := x ^ 4 + x ^ 3 - x ^ 2 + 1 with hNdef
  have hx2 : (2 : ℚ) ≤ x := by
    rw [hxdef]
    exact_mod_cast hr.two_le
  have hA : A ≠ 0 := by
    rw [hAdef]
    nlinarith
  have hC : C ≠ 0 := by
    rw [hCdef]
    nlinarith [sq_nonneg (x^2-x), sq_nonneg (x-1)]
  have h5 : x ^ 5 + 1 ≠ 0 := by positivity
  field_simp
  rw [hAdef, hCdef, hNdef]
  ring

lemma hlmF_lt_u_prime_one {r : ℕ} (hr : r.Prime) :
    hlmF r < u r 1 := by
  have hid := u_prime_one_sub_hlmF hr
  have hqpos : (0 : ℚ) < (r : ℚ) ^ 2 - r + 1 := by
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hr.one_lt
    nlinarith
  have h4pos : (0 : ℚ) < (r : ℚ) ^ 4 - r ^ 3 + r ^ 2 - r + 1 := by
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hr.one_lt
    nlinarith [sq_nonneg ((r:ℚ)^2-r), sq_nonneg ((r:ℚ)-1)]
  have hnumpos : (0 : ℚ) < ((r : ℚ) - 1) ^ 3 := by
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hr.one_lt
    positivity
  have hdenpos : 0 < ((r : ℚ) ^ 2 - r + 1) *
      ((r : ℚ) ^ 4 - r ^ 3 + r ^ 2 - r + 1) := mul_pos hqpos h4pos
  have hpos : 0 < ((r : ℚ) - 1) ^ 3 /
      (((r : ℚ) ^ 2 - r + 1) *
        ((r : ℚ) ^ 4 - r ^ 3 + r ^ 2 - r + 1)) := div_pos hnumpos hdenpos
  rw [← hid] at hpos
  linarith

lemma sg_u_lt_sgBound {q : ℕ} (hq : q.Prime) (hp : (2 * q + 1).Prime) :
    u (2 * q + 1) 1 < sgBound q := by
  rw [sgBound, qConfigValue]
  have hu1 : u (2 * q + 1) 1 < 1 := by
    set P : ℕ := 2 * q + 1 with hPdef
    rw [u_prime_one_eq hp]
    have hp1nat : 1 < P := by
      rw [hPdef]
      have hq2 := hq.two_le
      omega
    have hp1cast : (1 : ℚ) < P := by exact_mod_cast hp1nat
    have hden : (0 : ℚ) < (P : ℚ) ^ 2 - P + 1 := by
      nlinarith [sq_nonneg ((P : ℚ) - 1)]
    rw [div_lt_one hden]
    nlinarith [sq_nonneg ((P : ℚ) - 1)]
  have hzpos : 0 < (psiC q : ℚ) / psiC (q ^ 2) := by
    have h1 : 0 < psiC q := psiC_pos hq.ne_zero
    have h2 : 0 < psiC (q ^ 2) := psiC_pos (pow_ne_zero 2 hq.ne_zero)
    have h1q : (0 : ℚ) < psiC q := by exact_mod_cast h1
    have h2q : (0 : ℚ) < psiC (q ^ 2) := by exact_mod_cast h2
    exact div_pos h1q h2q
  have hslack : 0 < (1 - u (2 * q + 1) 1) * ((psiC q : ℚ) / psiC (q ^ 2)) := by
    have hco : 0 < 1 - u (2 * q + 1) 1 := by linarith
    exact mul_pos hco hzpos
  linarith

/-- Case (iii) uniformly in the Sophie Germain prime. -/
theorem sg_case3 {q r : ℕ}
    (hqprime : q.Prime) (hqodd : q ≠ 2) (hp : (2 * q + 1).Prime)
    (hrprime : r.Prime) (hqr : q < r)
    (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) :
    hlmF r ≤ sgBound q := by
  obtain ⟨ℓ, hℓprime, hqℓ, hℓpred⟩ := hexp
  have hrgep : 2 * q + 1 ≤ r :=
    prime_ge_two_mul_add_one hqprime hqodd hrprime hqr hℓprime hqℓ hℓpred
  have huhlm : hlmF r < u r 1 := hlmF_lt_u_prime_one hrprime
  have hubprime : u r 1 ≤ u (2 * q + 1) 1 :=
    u_prime_one_antitone hp hrprime hrgep
  have hub : u (2 * q + 1) 1 < sgBound q := sg_u_lt_sgBound hqprime hp
  exact ((huhlm.trans_le hubprime).trans hub).le

end PsiQ2
